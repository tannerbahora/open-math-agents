import Mathlib

namespace OMA.R_Erdos406_erdos_406_R1

def H1 : Prop := ∀ m : ℕ, (((Nat.digits 3 m).filter (fun d => d != 0)).length ≤ 6 ∨ ∃ j : ℕ, 2*m+1 = 3^j) →
  Nat.digits 3 (4^m) ⊆ [0,1] → m=0 ∨ m=1 ∨ m=4

end OMA.R_Erdos406_erdos_406_R1

/- The original H1 formalization was accepted in #48851 by @xor2k.
This independent argument uses a sparse digit sieve and a parity-sensitive
congruence for the family of repunit exponents. The sieve establishes the stronger bound of seven nonzero ternary digits. -/
namespace Ternary406

def cost (d : ℕ) : ℕ := if d = 0 then 0 else 1
def weight (n : ℕ) : ℕ := ((Nat.digits 3 n).filter (fun d => d != 0)).length
def digit (n i : ℕ) : ℕ := n / 3^i % 3
def Hit (n : ℕ) : Prop := ∃ i, digit n i = 2

lemma weight_rec (n : ℕ) : weight n = cost (n%3) + weight (n/3) := by
  by_cases hn : n = 0
  · simp [hn, weight, cost]
  unfold weight
  rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hn)]
  by_cases h : n%3 = 0 <;> simp [h, cost, Nat.add_comm]

lemma weight_split (n k : ℕ) : weight n = weight (n%3^k) + weight (n/3^k) := by
  induction k generalizing n with
  | zero => simp [weight, Nat.mod_one]
  | succ k ih =>
    have full := weight_rec n
    have low := weight_rec (n % (3 * 3^k))
    rw [Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 3 (3^k))] at low
    have tail := ih (n/3)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    omega

lemma digit_congr {a b i : ℕ} (h : a ≡ b [MOD 3^(i+1)]) : digit a i = digit b i := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self a, ← Nat.mod_mul_right_div_self b]
  change a % (3^i*3) = b % (3^i*3) at h
  rw [h]

lemma digit_of_block (n j i : ℕ) : digit (n / 3^j) i = digit n (j+i) := by
  simp [digit, pow_add, Nat.div_div_eq_div_mul]

lemma no_hit {n : ℕ} (good : Nat.digits 3 n ⊆ [0,1]) (h : Hit n) : False := by
  obtain ⟨i, hi⟩ := h
  change n / 3^i % 3 = 2 at hi
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 3), List.getD_eq_getElem?_getD] at hi
  cases hd : (Nat.digits 3 n)[i]? with
  | none => simp [hd] at hi
  | some d =>
    simp [hd] at hi
    have bad := good (List.mem_of_getElem? hd)
    simp [hi] at bad

/-- The exact integer quotient (4^(3^j)-1)/3^(j+1). -/
def unitPart : ℕ → ℕ
  | 0 => 1
  | j+1 => let a := 3^j; let u := unitPart j; u + 3*a*(u^2+a*u^3)

lemma expand_four (j : ℕ) : 4^(3^j) = 1+3^(j+1)*unitPart j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3^(j+1) = 3^j*3 by rw [pow_succ], pow_mul, ih]
    simp only [unitPart, pow_succ]
    ring

lemma periodic (i a t : ℕ) : 4^(a+3^i*t) ≡ 4^a [MOD 3^(i+1)] := by
  have h : 4^(3^i) ≡ 1 [MOD 3^(i+1)] := by
    rw [expand_four]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  rw [pow_add 4 a (3^i*t), pow_mul 4 (3^i) t]
  simpa using (Nat.ModEq.refl (4^a)).mul (h.pow t)

def unitMod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | j+1 => let a := 3^j; let u := unitMod q j; (u+3*a*(u^2+a*u^3)) % q

lemma unitMod_ok (q j : ℕ) : unitMod q j ≡ unitPart j [MOD q] := by
  induction j with
  | zero => exact Nat.mod_modEq _ _
  | succ j ih =>
    apply (Nat.mod_modEq _ _).trans
    exact ih.add ((Nat.ModEq.refl _).mul ((ih.pow 2).add ((Nat.ModEq.refl _).mul (ih.pow 3))))

lemma unit_stable {L j : ℕ} (hj : L ≤ j) : unitPart j ≡ unitPart L [MOD 3^L] := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hd : 3^L ∣ 3*3^j := by rw [← pow_succ']; exact pow_dvd_pow _ (by omega)
    have z : 3*3^j*((unitPart j)^2 + 3^j*(unitPart j)^3) ≡ 0 [MOD 3^L] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
    simpa [unitPart] using ih.add z

lemma first_order (p v t : ℕ) : ∃ b, (1+p*v)^t = 1+p*v*t+p^2*b := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+v^2*t+p*b*v, ?_⟩
    rw [pow_succ, h]
    ring

/-- A whole block of L digits above a long gap in the exponent. -/
lemma moving_block {L j : ℕ} (r t : ℕ) (hj : L ≤ j) (hr : 4^r < 3^(j+1)) :
    4^(r+3^j*t) / 3^(j+1) ≡ 4^r*unitMod (3^L) L*t [MOD 3^L] := by
  let p := 3^(j+1)
  obtain ⟨b,h⟩ := first_order p (unitPart j) t
  have e : 4^(r+3^j*t) = p*(4^r*unitPart j*t + p*(4^r*b))+4^r := by
    rw [pow_add, pow_mul, expand_four, ← show p = 3^(j+1) by rfl, h]
    ring
  change 4^(r+3^j*t) / p ≡ _ [MOD 3^L]
  rw [e, Nat.mul_add_div (by dsimp [p]; positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hd : 3^L ∣ p := pow_dvd_pow _ (by omega)
  have z : p*(4^r*b) ≡ 0 [MOD 3^L] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
  have hU := (unit_stable hj).trans (unitMod_ok (3^L) L).symm
  simpa using (((Nat.ModEq.refl (4^r)).mul hU).mul (Nat.ModEq.refl t)).add z

/-- Every completion of the low exponent digits is accounted for, including
arbitrarily distant digits. State is used only to accelerate the calculation. -/
def sieve {S : Type} (stop : ℕ → ℕ → S → Bool) (advance : S → ℕ → S) :
    ℕ → ℕ → ℕ → ℕ → S → Bool
  | 0, _, i, a, s => stop i a s
  | fuel+1, budget, i, a, s => stop i a s ||
      (List.range 3).all (fun d => decide (budget < cost d) ||
        sieve stop advance fuel (budget-cost d) (i+1) (a+3^i*d) (advance s d))

lemma sieve_sound {S : Type} {stop : ℕ → ℕ → S → Bool} {advance : S → ℕ → S}
    {Inv : ℕ → ℕ → S → Prop} {P : ℕ → Prop}
    (yes : ∀ i a s, Inv i a s → stop i a s = true → ∀ t, P (a+3^i*t))
    (step : ∀ i a s d, Inv i a s → Inv (i+1) (a+3^i*d) (advance s d))
    (fuel budget i a : ℕ) (s : S) (t : ℕ) (hw : weight t ≤ budget)
    (hinv : Inv i a s) (h : sieve stop advance fuel budget i a s = true) : P (a+3^i*t) := by
  induction fuel generalizing budget i a s t with
  | zero => exact yes i a s hinv h t
  | succ f ih =>
    simp only [sieve, Bool.or_eq_true] at h
    rcases h with done | more
    · exact yes i a s hinv done t
    let d := t%3
    have hd : d < 3 := Nat.mod_lt _ (by decide)
    have hcount := weight_rec t
    change weight t = cost d + weight (t/3) at hcount
    have next := (List.all_eq_true.mp more) d (List.mem_range.mpr hd)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at next
    rcases next with high | go
    · omega
    have out := ih (budget-cost d) (i+1) (a+3^i*d) (advance s d) (t/3) (by omega)
      (step i a s d hinv) go
    have eqn : d+3*(t/3)=t := Nat.mod_add_div t 3
    have eq : a+3^i*t = (a+3^i*d)+3^(i+1)*(t/3) := calc
      _ = a+3^i*(d+3*(t/3)) := congrArg (fun z : ℕ => a+3^i*z) eqn.symm
      _ = _ := by rw [pow_succ]; ring
    rw [eq]
    exact out

def exceptions (m : ℕ) : Prop := m=0 ∨ m=1 ∨ m=4
instance (m : ℕ) : Decidable (exceptions m) := by unfold exceptions; infer_instance

lemma extend_mod (a i t : ℕ) : a+3^i*t ≡ a [MOD 3^i] :=
  Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

def linearStop (L C i a : ℕ) (_ : Unit) : Bool :=
  decide ((0 < i ∧ a % 3 = 0) ∨ (0 < i ∧ i ≤ L ∧ digit (C*a) (i-1) = 2))

def linearCheck (w L r : ℕ) : Bool :=
  sieve (linearStop L (4^r*unitMod (3^L) L)) (fun _ _ => ()) L w 0 0 ()

lemma linear_sound (w L r u : ℕ) (hw : weight u ≤ w) (hu : u%3 ≠ 0)
    (hc : linearCheck w L r = true) :
    ∃ i<L, digit (4^r*unitMod (3^L) L*u) i = 2 := by
  let C := 4^r*unitMod (3^L) L
  let P := fun x : ℕ => x%3=0 ∨ ∃ i<L, digit (C*x) i = 2
  have yes (i a : ℕ) (s : Unit) (_ : True) (h : linearStop L C i a s = true) (t : ℕ) :
      P (a+3^i*t) := by
    simp only [linearStop, decide_eq_true_eq] at h
    rcases h with ⟨hi,ha⟩ | ⟨hi, hL,ha⟩
    · left
      have e := (extend_mod a i t).of_dvd (show 3 ∣ 3^i from dvd_pow_self _ (by omega))
      have ee : (a+3^i*t)%3 = a%3 := e
      exact ee.trans ha
    · right
      refine ⟨i-1,by omega,?_⟩
      have e := (Nat.ModEq.refl C).mul (extend_mod a i t)
      have eq : i-1+1=i := by omega
      exact (digit_congr (i:=i-1) (eq ▸ e)).trans ha
  have h := sieve_sound (Inv:=fun _ _ (_ : Unit) => True) (P:=P) yes
    (fun _ _ _ _ _ => True.intro) L w 0 0 () u hw True.intro hc
  have hp : P u := by simpa using h
  exact hp.resolve_left hu

def ordinaryStop (L H i a : ℕ) (s : ℕ × ℕ) : Bool :=
  decide ((L ≤ i ∧ exceptions (a%3^L)) ∨ (i ≤ H ∧ digit s.1 i = 2))

def ordinaryNext (Q : ℕ) (s : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  (if d=0 then s.1 else s.1*s.2^d % Q, s.2^3 % Q)

def ordinaryCheck (w lo L H r : ℕ) : Bool :=
  let Q := 3^(H+1)
  sieve (ordinaryStop L H) (ordinaryNext Q)
    (H-lo) w lo r (4^r % Q, 1+3^(lo+1)*unitMod Q lo)

lemma ordinary_sound (w lo L H m : ℕ) (hw : weight m ≤ w)
    (hc : ordinaryCheck (w-weight (m%3^lo)) lo L H (m%3^lo) = true) :
    exceptions (m%3^L) ∨ Hit (4^m) := by
  let Q := 3^(H+1)
  let Inv := fun (i a : ℕ) (s : ℕ × ℕ) =>
    (s.1 ≡ 4^a [MOD Q]) ∧ (s.2 ≡ 4^(3^i) [MOD Q])
  let P := fun x : ℕ => exceptions (x%3^L) ∨ Hit (4^x)
  have yes (i a : ℕ) (s : ℕ × ℕ) (hInv : Inv i a s)
      (h : ordinaryStop L H i a s = true) (t : ℕ) : P (a+3^i*t) := by
    simp only [ordinaryStop, decide_eq_true_eq] at h
    rcases h with ⟨hi,he⟩ | ⟨hi,hd⟩
    · left
      have e := (extend_mod a i t).of_dvd (pow_dvd_pow 3 hi)
      exact e.symm ▸ he
    · right
      refine ⟨i,?_⟩
      have e := hInv.1.of_dvd (show 3^(i+1) ∣ Q from pow_dvd_pow _ (by omega))
      exact (digit_congr ((periodic i a t).trans e.symm)).trans hd
  have step (i a : ℕ) (s : ℕ × ℕ) (d : ℕ) (hs : Inv i a s) :
      Inv (i+1) (a+3^i*d) (ordinaryNext Q s d) := by
    constructor
    · change (if d=0 then s.1 else (s.1*s.2^d)%Q) ≡ 4^(a+3^i*d) [MOD Q]
      split_ifs with hd
      · simpa [hd] using hs.1
      rw [pow_add 4, pow_mul 4]
      exact (Nat.mod_modEq _ _).trans (hs.1.mul (hs.2.pow d))
    · change s.2^3%Q ≡ 4^(3^(i+1)) [MOD Q]
      rw [pow_succ 3 i, pow_mul 4]
      exact (Nat.mod_modEq _ _).trans (hs.2.pow 3)
  let r := m%3^lo
  have left : weight (m/3^lo) ≤ w-weight r := by
    have eqn := weight_split m lo
    dsimp [r]
    omega
  have init : Inv lo r (4^r % Q, 1+3^(lo+1)*unitMod Q lo) := by
    refine ⟨Nat.mod_modEq _ _, ?_⟩
    rw [expand_four]
    exact (Nat.ModEq.refl 1).add ((Nat.ModEq.refl _).mul (unitMod_ok Q lo))
  simpa only [P, r, Nat.mod_add_div] using sieve_sound (Inv:=Inv) (P:=P) yes step
    (H-lo) (w-weight r) lo r _ (m/3^lo) left init hc

theorem certified_sparse (w L : ℕ) (hL : 6 ≤ L)
    (ordinary : ∀ m, weight m ≤ w → exceptions (m%3^L) ∨ Hit (4^m))
    (linear : ∀ r, exceptions r → linearCheck w L r = true)
    (m : ℕ) (hw : weight m ≤ w) : exceptions m ∨ Hit (4^m) := by
  rcases ordinary m hw with small | found
  · let r := m%3^L
    have hr : exceptions r := small
    by_cases he : m = r
    · exact Or.inl (he ▸ hr)
    right
    have back : r+3^L*(m/3^L)=m := Nat.mod_add_div _ _
    have neq : m/3^L ≠ 0 := by intro hz; rw [hz] at back; simp at back; exact he back.symm
    obtain ⟨b,u,hunit,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd neq 3 (by decide)
    let j := L+b
    have hj : L ≤ j := by dsimp [j]; omega
    have em : m = r+3^j*u := by
      rw [hu] at back
      simpa [j,pow_add,Nat.mul_assoc] using back.symm
    have bound : 4^r < 3^(j+1) := by
      have hbig : 3^6 ≤ 3^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases hr with hr | hr | hr <;> rw [hr] <;> norm_num at * <;> omega
    have rsmall : r < 3^j := (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) hj)
    have hd : m / 3^j = u := by
      rw [em, Nat.add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt rsmall, Nat.add_zero]
    have wu := weight_split m j
    rw [hd] at wu
    obtain ⟨i,hi,h2⟩ := linear_sound w L r u (by omega)
      (fun h => hunit (Nat.dvd_of_mod_eq_zero h)) (linear r hr)
    have block := (moving_block r u hj bound).of_dvd
      (show 3^(i+1) ∣ 3^L from pow_dvd_pow _ (by omega))
    rw [← em] at block
    exact ⟨j+1+i, (digit_of_block (4^m) (j+1) i).symm.trans ((digit_congr block).trans h2)⟩
  · exact Or.inr found

/-- A slice resumes at the already classified exceptional residue. All other
low residues have a forbidden digit from an earlier slice. -/
def slice (b r : ℕ) : Bool :=
  if r < 3^(4*b) then ordinaryCheck (7-weight r) (4*b) (4*(b+1)) (4*b+80) r else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem certificate_seven : (∀ b < 15, slice b 0 = true ∧ slice b 1 = true ∧ slice b 4 = true) ∧
    linearCheck 7 60 0 = true ∧ linearCheck 7 60 1 = true ∧ linearCheck 7 60 4 = true := by
  refine ⟨?_, by decide +kernel⟩
  intro b hb
  interval_cases b <;> refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 4096 in
theorem sparse_seven (m : ℕ) (hm : weight m ≤ 7) (hg : Nat.digits 3 (4^m) ⊆ [0,1]) :
    m=0 ∨ m=1 ∨ m=4 := by
  obtain ⟨co,c0,c1,c4⟩ := certificate_seven
  have all r (h : exceptions r) : linearCheck 7 60 r = true := by
    rcases h with rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c4
  have ordinary (m : ℕ) (hw : weight m ≤ 7) : exceptions (m%3^60) ∨ Hit (4^m) := by
    have upto (b : ℕ) (hb : b ≤ 15) : exceptions (m%3^(4*b)) ∨ Hit (4^m) := by
      induction b with
      | zero => exact Or.inl (by simp [exceptions, Nat.mod_one])
      | succ b ih =>
        rcases ih (by omega) with low | done
        · obtain ⟨h0,h1,h4⟩ := co b (by omega)
          have h : slice b (m%3^(4*b)) = true := by
            rcases low with h | h | h <;> rw [h]
            · exact h0
            · exact h1
            · exact h4
          rw [slice, if_pos (Nat.mod_lt _ (by positivity))] at h
          exact ordinary_sound 7 (4*b) (4*(b+1)) (4*b+80) m hw h
        · exact Or.inr done
    exact upto 15 (by decide)
  exact (certified_sparse 7 60 (by decide) ordinary all m hm).resolve_right (no_hit hg)

/-- The residue 397 modulo 486 is preserved when the exponent is tripled.
The modulus keeps the parity needed to recover the quotient directly. -/
lemma repunit_lift (n : ℕ) : ∃ k : ℤ,
    (2 : ℤ) ^ (3 ^ (n + 4)) = 243 * (3 : ℤ)^n * (397 + 486*k) - 1 := by
  induction n with
  | zero =>
    exact ⟨((2 : ℤ)^81 + 1 - 243*397) / (243*486), by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨a, ha⟩ : Odd ((3 : ℤ)^n) := (show Odd (3 : ℤ) from ⟨1, by norm_num⟩).pow
    let u := 397 + 486*k
    -- With 3^n = 2a+1, correction is (81 * 3^n * u - 1) / 2.
    -- Cubing 243 * 3^n * u - 1 gives the next witness by a ring identity.
    let correction := 81*a*u + 81*(198 + 243*k) + 40
    refine ⟨k + (2*a+1)*u^2*correction, ?_⟩
    rw [show (3 : ℕ)^(n+1+4) = 3^(n+4)*3 from pow_succ 3 (n+4),
      pow_mul, hk, pow_succ (3 : ℤ) n, ha]
    dsimp [correction, u]
    ring

/-- Every index from four onwards has a forbidden digit five places above it. -/
theorem repunit_position (j : ℕ) (hj : 4 ≤ j) : digit (2^(3^j-1)) (j+5) = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n+4 := ⟨j-4, by omega⟩
  let Y : ℕ := 2^(3^(n+4)-1)
  let P : ℕ := 3^(n+5)
  obtain ⟨k, hk⟩ := repunit_lift n
  have hp : (1 : ℤ) ≤ (P : ℤ) := by
    have : 0 < P := by dsimp [P]; positivity
    omega
  have power : (2 : ℤ)^(3^(n+4)) = 2*(Y : ℤ) := by
    have : 0 < (3 : ℕ)^(n+4) := by positivity
    rw [show (3 : ℕ)^(n+4) = 3^(n+4)-1+1 by omega, pow_succ]
    simp [Y, mul_comm]
  have pcast : (P : ℤ) = 243*(3 : ℤ)^n := by norm_num [P, pow_add, mul_comm]
  have val : 2*(Y : ℤ)+1 = (P : ℤ)*(397+486*k) := by
    rw [power, ← pcast] at hk
    linarith
  -- The remainder is (P-1)/2, so the quotient is 198 modulo 243.
  have quotient : (↑(Y/P) : ℤ) = 198+243*k := by
    rw [Int.natCast_ediv]
    apply (Int.ediv_eq_iff_of_pos (by omega : 0 < (P : ℤ))).mpr
    constructor <;> nlinarith only [val, hp]
  have tail : Y/P ≡ 198 [MOD 3^(4+1)] := by
    change Y/P % 243 = 198
    omega
  exact (digit_of_block Y (n+5) 4).symm.trans ((digit_congr tail).trans (by decide))

end Ternary406

theorem OMA.solution : OMA.R_Erdos406_erdos_406_R1.H1 := by
  intro m h good
  rcases h with sparse | ⟨j, hj⟩
  · exact Ternary406.sparse_seven m (Nat.le_trans sparse (by decide)) good
  · have eqn : 3^j-1 = 2*m := by omega
    have digits : Nat.digits 3 (2^(3^j-1)) ⊆ [0,1] := by
      rw [eqn, pow_mul]
      exact good
    have small : j ≤ 2 := by
      by_contra! larger
      apply Ternary406.no_hit digits
      by_cases h : j = 3
      · subst j
        exact ⟨10, by decide⟩
      · exact ⟨j+5, Ternary406.repunit_position j (by omega)⟩
    interval_cases j <;> norm_num at hj <;> omega
