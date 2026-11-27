import Mathlib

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

lemma weight_drop (n j : ℕ) : weight (n / 3^j) ≤ weight n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact (ih (n/3)).trans (by have := weight_rec n; omega)

lemma digit_congr {a b i : ℕ} (h : a ≡ b [MOD 3^(i+1)]) : digit a i = digit b i := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self a, ← Nat.mod_mul_right_div_self b]
  change a % (3^i*3) = b % (3^i*3) at h
  rw [h]

lemma digit_of_block (n j i : ℕ) : digit (n / 3^j) i = digit n (j+i) := by
  simp [digit, pow_add, Nat.div_div_eq_div_mul]

lemma hit_mem {n : ℕ} (h : Hit n) : 2 ∈ Nat.digits 3 n := by
  obtain ⟨i, hi⟩ := h
  change n / 3^i % 3 = 2 at hi
  rw [← Nat.getD_digits n i (by decide : 2 ≤ 3)] at hi
  by_cases hlen : i < (Nat.digits 3 n).length
  · rw [← hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by omega : (Nat.digits 3 n).length ≤ i)] at hi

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
    simpa only [Nat.add_zero] using (Nat.ModEq.refl 1).add
      (show 3^(i+1)*unitPart i ≡ 0 [MOD 3^(i+1)] from
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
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

lemma decompose (t : ℕ) (ht : t ≠ 0) : ∃ j u, t = 3^j*u ∧ u%3 ≠ 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t%3 = 0
    · have hp : 0 < t/3 := by omega
      obtain ⟨j,u,eqn,hu⟩ := ih (t/3) (Nat.div_lt_self (by omega) (by decide)) hp.ne'
      refine ⟨j+1,u,?_,hu⟩
      rw [pow_succ', Nat.mul_assoc, ← eqn]
      omega
    · exact ⟨0,t,by simp,h⟩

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

lemma extend_mod (a i t : ℕ) : a+3^i*t ≡ a [MOD 3^i] := by
  simpa only [Nat.add_zero] using (Nat.ModEq.refl a).add
    (show 3^i*t ≡ 0 [MOD 3^i] from Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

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
  (s.1*s.2^d % Q, s.2^3 % Q)

def ordinaryCheck (w L H : ℕ) : Bool :=
  sieve (ordinaryStop L H) (ordinaryNext (3^(H+1))) H w 0 0 (1,4)

lemma ordinary_sound (w L H m : ℕ) (hw : weight m ≤ w) (hc : ordinaryCheck w L H = true) :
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
    · change (s.1*s.2^d)%Q ≡ 4^(a+3^i*d) [MOD Q]
      rw [pow_add 4, pow_mul 4]
      exact (Nat.mod_modEq _ _).trans (hs.1.mul (hs.2.pow d))
    · change s.2^3%Q ≡ 4^(3^(i+1)) [MOD Q]
      rw [pow_succ 3 i, pow_mul 4]
      exact (Nat.mod_modEq _ _).trans (hs.2.pow 3)
  have init : Inv 0 0 (1,4) := by constructor <;> rfl
  simpa [P] using sieve_sound (Inv:=Inv) (P:=P) yes step H w 0 0 (1,4) m hw init hc

theorem certified_sparse (w L H : ℕ) (hL : 6 ≤ L)
    (ordinary : ordinaryCheck w L H = true)
    (linear : ∀ r, exceptions r → linearCheck w L r = true)
    (m : ℕ) (hw : weight m ≤ w) : exceptions m ∨ Hit (4^m) := by
  rcases ordinary_sound w L H m hw ordinary with small | found
  · let r := m%3^L
    have hr : exceptions r := small
    by_cases he : m = r
    · exact Or.inl (he ▸ hr)
    right
    have back : r+3^L*(m/3^L)=m := Nat.mod_add_div _ _
    have neq : m/3^L ≠ 0 := by intro hz; rw [hz] at back; simp at back; exact he back.symm
    obtain ⟨b,u,hu,hunit⟩ := decompose _ neq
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
    have wu := weight_drop m j
    rw [hd] at wu
    obtain ⟨i,hi,h2⟩ := linear_sound w L r u (wu.trans hw) hunit (linear r hr)
    have block := (moving_block r u hj bound).of_dvd
      (show 3^(i+1) ∣ 3^L from pow_dvd_pow _ (by omega))
    rw [← em] at block
    exact ⟨j+1+i, (digit_of_block (4^m) (j+1) i).symm.trans ((digit_congr block).trans h2)⟩
  · exact Or.inr found

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem certificate_six : ordinaryCheck 6 48 135 = true ∧
    linearCheck 6 48 0 = true ∧ linearCheck 6 48 1 = true ∧ linearCheck 6 48 4 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem sparse_six (m : ℕ) (hm : weight m ≤ 6) (hg : Nat.digits 3 (4^m) ⊆ [0,1]) :
    m=0 ∨ m=1 ∨ m=4 := by
  obtain ⟨co,c0,c1,c4⟩ := certificate_six
  have all r (h : exceptions r) : linearCheck 6 48 r = true := by
    rcases h with hr | hr | hr
    · subst r; exact c0
    · subst r; exact c1
    · subst r; exact c4
  rcases certified_sparse 6 48 135 (by decide) co all m hm with h | h
  · exact h
  · have bad := hg (hit_mem h)
    simp at bad

/-- For a ≤ b−2 the first term alone fixes this particular digit. -/
theorem separated_powers (a b : ℕ) (ha : 1 ≤ a) (hb : a+2 ≤ b) :
    digit (4^(3^a+3^b)) (a+2) = 2 := by
  have e : 4^(3^a+3^b) ≡ 4^(3^a) [MOD 3^(b+1)] := by
    simpa only [Nat.mul_one] using periodic b (3^a) 1
  apply (digit_congr <| e.of_dvd (pow_dvd_pow 3 (show a+2+1 ≤ b+1 by omega))).trans
  by_cases h : a = 1
  · subst a
    decide
  have bnd : 4^0 < 3^(a+1) := by
    have hh : 3^1 ≤ 3^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at *
  have block := moving_block (L:=2) (j:=a) 0 1 (by omega) bnd
  have res : 4^(3^a)/3^(a+1) ≡ 7 [MOD 9] := by
    change 4^(3^a)/3^(a+1) ≡ 7 [MOD 3^2]
    simpa only [Nat.zero_add, Nat.mul_one, pow_zero, Nat.one_mul,
      show unitMod (3^2) 2 = 7 by decide] using block
  have same := digit_congr (i:=1) res
  exact (digit_of_block (4^(3^a)) (a+1) 1).symm.trans (same.trans (by decide))


/-- A period of 3 modulo 4^k fixes a ternary digit of the inverse of 4^k. -/
lemma negative_offset_at (k i : ℕ) (hk : 0 < k) (euler : 3^(i+1) ≡ 1 [MOD 4^k])
    (m : ℕ) (h : 3^i ∣ m+k) : digit (4^m) i = 2 := by
  let D : ℕ := 4^k
  have hd : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ k by omega)
  have cop : Nat.Coprime 3 D := (show Nat.Coprime 3 4 by decide).pow_right k
  let P : ℕ := 3^i
  let M : ℕ := 3^(i+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hm : M = 3*P := by dsimp [M,P]; rw [pow_succ']
  change M ≡ 1 [MOD D] at euler
  have dm : D ∣ M-1 := (Nat.modEq_iff_dvd' (show 1 ≤ M by omega)).mp euler.symm
  obtain ⟨c,hc⟩ := dm
  have bound : 3*c ≤ D*c := Nat.mul_le_mul_right c (by omega)
  have modulus : M = 1+D*c := by omega
  have hcpos : 0 < c := by
    by_contra! hh
    have cz : c=0 := by omega
    simp [cz] at modulus
    omega
  have hcP : c ≤ P := by omega
  let x := M-c
  have hx : 2*P ≤ x ∧ x < 3*P := by dsimp [x]; omega
  have hxval : digit x i = 2 := by
    have low : 2 ≤ x/P := (Nat.le_div_iff_mul_le hp).mpr hx.1
    have high : x/P < 3 := (Nat.div_lt_iff_lt_mul hp).mpr hx.2
    have eq : x/P = 2 := by omega
    exact congrArg (fun z : ℕ => z%3) eq
  have relation : D*x = 1+M*(D-1) := by
    have xeq : x+c=M := by dsimp [x]; omega
    have deq : D-1+1=D := by omega
    have u := congrArg (fun z : ℕ => D*z) xeq
    have v := congrArg (fun z : ℕ => M*z) deq
    change D*(x+c) = D*M at u
    change M*(D-1+1) = M*D at v
    nlinarith
  have inv : D*x ≡ 1 [MOD M] := by rw [relation]; simp [Nat.ModEq]
  obtain ⟨t, ht⟩ := h
  have power : D*4^m ≡ 1 [MOD M] := by
    have p := periodic i 0 t
    rw [Nat.zero_add, pow_zero] at p
    rw [show D*4^m = 4^(m+k) by dsimp [D]; rw [pow_add, Nat.mul_comm], ht]
    exact p
  have cm : Nat.Coprime M D := cop.pow_left (i+1)
  exact (digit_congr (Nat.ModEq.cancel_left_of_coprime cm (power.trans inv.symm))).trans hxval

/-- If 3^j divides m+k, every position i ≤ j with phi(4^k) dividing i+1
is a ternary digit 2 in 4^m, for all positive offsets k. -/
theorem negative_offset (k j m : ℕ) (hk : 0 < k) (hm : 3^j ∣ m+k)
    (i : ℕ) (hij : i ≤ j) (hi : Nat.totient (4^k) ∣ i+1) : digit (4^m) i = 2 := by
  apply negative_offset_at k i hk _ m ((pow_dvd_pow 3 hij).trans hm)
  obtain ⟨s,hs⟩ := hi
  have cop : Nat.Coprime 3 (4^k) := (show Nat.Coprime 3 4 by decide).pow_right k
  rw [hs, pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow s

/-- Normalised value of (2^(3^j) + 1) / 3^(j+1), as an integer. -/
def oddUnit : ℕ → ℤ
  | 0 => 1
  | j+1 => let a := (3:ℤ)^j; let u := oddUnit j
           u + 3^(j+1)*u^2*(a*u-1)

lemma odd_expand (j : ℕ) : (2:ℤ)^(3^j)+1 = (3:ℤ)^(j+1)*oddUnit j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have value : (2:ℤ)^(3^j) = 3*(3:ℤ)^j*oddUnit j-1 := by
      rw [pow_succ'] at ih
      linarith
    rw [show (3:ℕ)^(j+1) = 3^j*3 by rw [pow_succ], pow_mul, value]
    simp only [oddUnit, pow_succ]
    ring

lemma odd_stable {j : ℕ} (hj : 4 ≤ j) : oddUnit j ≡ oddUnit 4 [ZMOD 243] := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hd : (243:ℕ) ∣ 3^(j+1) := pow_dvd_pow 3 (show 5 ≤ j+1 by omega)
    have hz : (243:ℤ) ∣ (3:ℤ)^(j+1) := by exact_mod_cast hd
    have z : (3:ℤ)^(j+1)*(oddUnit j)^2*((3:ℤ)^j*oddUnit j-1) ≡ 0 [ZMOD 243] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _)
    simpa only [oddUnit, Int.add_zero] using ih.add z

/-- In 2^(3^j-1), the digit at j+5 is 2 for every j ≥ 4. -/
theorem repunit_position (j : ℕ) (hj : 4 ≤ j) : digit (2^(3^j-1)) (j+5) = 2 := by
  let Y : ℕ := 2^(3^j-1)
  let P : ℕ := 3^(j+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hpz : 0 < (P:ℤ) := by exact_mod_cast hp
  have h3 : 0 < (3:ℕ)^j := by positivity
  have split : (3:ℕ)^j-1+1=3^j := by omega
  have eqY : (2:ℤ)^(3^j)=2*(Y:ℤ) := by
    calc
      (2:ℤ)^(3^j) = 2^(3^j-1+1) := by rw [split]
      _ = 2*(Y:ℤ) := by simp [Y,pow_succ,mul_comm]
  have val : 2*(Y:ℤ)+1 = (P:ℤ)*oddUnit j := by
    simpa only [P,Nat.cast_pow,Nat.cast_ofNat,eqY] using odd_expand j
  have divmod : (↑(Y%P):ℤ)+(P:ℤ)*(↑(Y/P):ℤ)=(Y:ℤ) := by exact_mod_cast Nat.mod_add_div Y P
  have remainder : (↑(Y%P):ℤ)<(P:ℤ) := by exact_mod_cast Nat.mod_lt Y hp
  have prod : (P:ℤ)*(oddUnit j-2*(↑(Y/P):ℤ)) = 2*(↑(Y%P):ℤ)+1 := by linarith
  have lower : 0 < (P:ℤ)*(oddUnit j-2*(↑(Y/P):ℤ)) := by rw [prod]; positivity
  have upper : (P:ℤ)*(oddUnit j-2*(↑(Y/P):ℤ)) < P*2 := by rw [prod]; omega
  have lo := (mul_pos_iff_of_pos_left hpz).mp lower
  have hi : oddUnit j-2*(↑(Y/P):ℤ) < 2 := by
    by_contra! hh
    exact (not_le_of_gt upper) (mul_le_mul_of_nonneg_left hh hpz.le)
  have norm : oddUnit j = 2*(↑(Y/P):ℤ)+1 := by omega
  have stable : oddUnit j ≡ 397 [ZMOD 243] := (odd_stable hj).trans (by decide)
  change oddUnit j % 243 = 154 at stable
  have tail : Y/P ≡ 198 [MOD 3^(4+1)] := by
    change Y/P % 243 = 198
    omega
  have hit : digit (Y/P) 4 = 2 := (digit_congr tail).trans (by decide)
  exact (digit_of_block Y (j+1) 4).symm.trans hit

/-- The three familiar examples exhaust the exponents of the form 3^j-1. -/
theorem repunit_iff (j : ℕ) : Nat.digits 3 (2^(3^j-1)) ⊆ [0,1] ↔ j ≤ 2 := by
  constructor
  · intro good
    by_contra! larger
    by_cases h : j = 3
    · subst j
      have mem := hit_mem (n:=2^(3^3-1)) ⟨10, by decide⟩
      have bad := good mem
      simp at bad
    · have mem := hit_mem ⟨j+5, repunit_position j (by omega)⟩
      have bad := good mem
      simp at bad
  · intro h
    interval_cases j <;> decide

end Ternary406

#print axioms Ternary406.sparse_six
#print axioms Ternary406.separated_powers
#print axioms Ternary406.negative_offset
#print axioms Ternary406.repunit_position
#print axioms Ternary406.repunit_iff
