import Mathlib

/-!
# OEIS A229610: prime array where each prime p is followed by the least prime > 3p

Source: https://oeis.org/A229610
Credit: Sudharsan Rajendiran

A229610 is the array in which each row starts with the least prime not in a previous row, and each
prime `p` in a row is followed by the least prime `> 3p`. Clark Kimberling conjectured that for each
row `r(k)` the limit of `r(k)/3^k` exists, and that for rows 1 to 4 the limits are `0.928655...`,
`1.447047...`, `2.038260...`, `4.753271...`. We state the existence of the limit for every row, and
for rows 1 to 4 that the limit lies in the interval given by the truncated decimals (e.g.
`0.928655 ≤ c < 0.928656`). The entry also conjectures that row 1 is A076656 (true by definition)
and that column 1 is A164958 (whose stated definition is ambiguous); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/3^k` (with `k ≥ 1`) is `T r (k-1) / 3^k`, i.e. we take the limit
of `T r k / 3^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229610

/-- The least prime `> 3p`. -/
noncomputable def step (p : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ 3 * p < q}

/-- The list of the starts of the first `r` rows: each start is the least prime not occurring in
any previous row (a previous row with start `s` is `s, step s, step (step s), ...`). -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    starts r ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}]

/-- The start of row `r` (0-indexed). -/
noncomputable def start (r : ℕ) : ℕ :=
  (starts (r + 1)).getD r 0

/-- The array entry: term `k` (0-indexed) of row `r` (0-indexed). -/
noncomputable def T (r k : ℕ) : ℕ :=
  step^[k] (start r)

/-- `c` is the limit of `r(k)/3^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 3 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.928655 : ℝ) ≤ c ∧ c < 0.928656) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (1.447047 : ℝ) ≤ c ∧ c < 1.447048) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (2.038260 : ℝ) ≤ c ∧ c < 2.038261) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (4.753271 : ℝ) ≤ c ∧ c < 4.753272) := by
  sorry

end OMA.S_oeis_a229610


/-! Beyond two finite prime-path certificates, the interval inputs are Theorem
1 and corrected Table 2 in Cully-Hugill and Lee, arXiv:2103.05986v3, and
Theorem 4 of Axler, Integers 18 (2018), A52. -/

namespace OMA.R_oeis_a229610_R1
open OMA.S_oeis_a229610 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4,
  (![0.928655,1.447047,2.038260,4.753271] : Fin 4 → ℝ) i ≤
    (T i.val 22 : ℝ)/3^23

def H2 : Prop := ∀ i : Fin 4, (T i.val 75 : ℝ)/3^76 <
  (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i * (1-(3:ℝ)/100000000)

def H3 : Prop := ∀ x : ℝ, Real.exp 75 < x → ∃ p : ℕ,
  p.Prime ∧ x*(1-1/174043000000) < p ∧ (p:ℝ) ≤ x

def H4 : Prop := ∀ x : ℝ, 6034256 ≤ x → ∃ p : ℕ,
  p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*(1+0.087/(Real.log x)^3)

theorem step_mem (p : ℕ) : (step p).Prime ∧ 3*p < step p := by
  have hne : ({q : ℕ | q.Prime ∧ 3*p < q} : Set ℕ).Nonempty := by
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (3*p+1)
    exact ⟨q,hprime,by omega⟩
  exact Nat.sInf_mem hne

theorem step_upper {p q : ℕ} (hq : q.Prime) (h : 3*p < q) : step p ≤ q :=
  csInf_le' (show q ∈ {n : ℕ | n.Prime ∧ 3*p < n} from ⟨hq,h⟩)

theorem succ_eq (r k : ℕ) : T r (k+1) = step (T r k) :=
  Function.iterate_succ_apply' step k (start r)

theorem ratio_mono (r : ℕ) : Monotone (fun k : ℕ => (T r k : ℝ)/3^(k+1)) := by
  apply monotone_nat_of_le_succ
  intro k
  have hb : 3*T r k ≤ T r (k+1) := by rw [succ_eq]; exact (step_mem _).2.le
  have hr : 3*(T r k : ℝ) ≤ T r (k+1) := by exact_mod_cast hb
  change (T r k : ℝ)/3^(k+1) ≤ (T r (k+1) : ℝ)/3^(k+1+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (3:ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (3:ℝ)^(k+1) by positivity)]

theorem growth (r : ℕ) : ∀ k : ℕ, 2*3^k ≤ T r (k+1) := by
  intro k
  induction k with
  | zero => simpa [succ_eq] using (step_mem (T r 0)).1.two_le
  | succ k ih =>
    have hs : 3*T r (k+1) ≤ T r (k+1+1) := by rw [succ_eq r (k+1)]; exact (step_mem _).2.le
    rw [pow_succ]
    omega

theorem gap_upper (hmedium : H3) (hlarge : H4) (r k : ℕ) (hk : 75 ≤ k) :
    (T r (k+1) : ℝ) ≤ (3*(T r k : ℝ))*
      (1+(if k < 2500 then (1:ℝ)/170000000000 else 1/(10*(k:ℝ)^3))) := by
  let X : ℝ := 3*(T r k : ℝ)
  have hg : 2*(3:ℝ)^k ≤ X := by
    cases k with
    | zero => omega
    | succ j =>
      have h : (2:ℝ)*3^j ≤ T r (j+1) := by exact_mod_cast growth r j
      dsimp only [X]
      rw [pow_succ]
      linarith
  have he : Real.exp (k:ℝ) < X := by
    calc Real.exp (k:ℝ) = (Real.exp 1)^k := by simpa using Real.exp_nat_mul 1 k
         _ ≤ (3:ℝ)^k := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
         _ < X := by linarith [show 0 < (3:ℝ)^k by positivity]
  have xp : 0 < X := (Real.exp_pos _).trans he
  have enter {q : ℕ} (hq : q.Prime) (hxq : X < q) : (T r (k+1) : ℝ) ≤ q := by
    dsimp only [X] at hxq
    have hnat : 3*T r k < q := by exact_mod_cast hxq
    rw [succ_eq]
    exact_mod_cast step_upper hq hnat
  by_cases hb : k < 2500
  · rw [if_pos hb]
    let Y := X*(1+(1:ℝ)/170000000000)
    have ht : Real.exp 75 < Y := by
      have he75 : Real.exp 75 ≤ Real.exp (k:ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hk)
      dsimp only [Y]
      linarith
    obtain ⟨q,hq,hl,hu⟩ := hmedium _ ht
    have hxq : X < q := by dsimp only [Y] at hl; linarith
    exact (enter hq hxq).trans hu
  · rw [if_neg hb]
    have hk15 : (3:ℝ)^15 ≤ (3:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
    have ht : (6034256:ℝ) ≤ X := by linarith [show (6034256:ℝ) ≤ 3^15 by norm_num]
    obtain ⟨q,hq,hl,hu⟩ := hlarge _ ht
    have hlog : (k:ℝ) ≤ Real.log X := (Real.le_log_iff_exp_le xp).mpr he.le
    have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have herr : 0.087/(Real.log X)^3 ≤ 1/(10*(k:ℝ)^3) := by
      calc 0.087/(Real.log X)^3 ≤ 0.087/(k:ℝ)^3 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hkpos.le hlog 3)
           _ ≤ (1/10)/(k:ℝ)^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
           _ = _ := by ring
    exact (enter hq hl).trans (hu.trans (mul_le_mul_of_nonneg_left (by linarith) xp.le))

theorem budget_exists :
    ∃ B : ℕ → ℝ, B 75 = 0 ∧
      (∀ k : ℕ, 75 ≤ k → B k ≤ (3:ℝ)/100000000) ∧
      ∀ k : ℕ, 75 ≤ k →
        B k + (if k < 2500 then (1:ℝ)/170000000000 else 1/(10*(k:ℝ)^3)) ≤ B (k+1) := by
  let B (k : ℕ) : ℝ := if k < 2500 then ((k:ℝ)-75)/170000000000
    else 2425/170000000000 + 1/(20*2499^2) - 1/(20*((k:ℝ)-1)^2)
  refine ⟨B, by norm_num [B], ?_, ?_⟩
  · intro k _
    by_cases h : k < 2500
    · have hr : (k:ℝ) < 2500 := by exact_mod_cast h
      simp only [B, if_pos h]
      linarith
    · have hn : 0 ≤ 1/(20*((k:ℝ)-1)^2) := by positivity
      calc B k ≤ 2425/170000000000 + 1/(20*2499^2) := by
             dsimp only [B]
             rw [if_neg h]
             linarith
           _ ≤ _ := by norm_num
  · intro k _
    by_cases hn : k + 1 < 2500
    · have hk : k < 2500 := by omega
      simp only [B, if_pos hk, if_pos hn, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk : k < 2500
      · have he : k = 2499 := by omega
        subst k
        norm_num [B]
      · have hr : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hkpos : (0:ℝ) < k := by linarith
        have hmpos : (0:ℝ) < (k:ℝ)-1 := by linarith
        have heq : (1/(20*((k:ℝ)-1)^2) - 1/(20*(k:ℝ)^2)) - 1/(10*(k:ℝ)^3) =
            (3*(k:ℝ)-2)/(20*(k:ℝ)^3*((k:ℝ)-1)^2) := by
          field_simp [hkpos.ne', hmpos.ne']
          <;> ring
        have hpos : 0 ≤ (3*(k:ℝ)-2)/(20*(k:ℝ)^3*((k:ℝ)-1)^2) :=
          div_nonneg (by linarith) (by positivity)
        simp only [B, if_neg hk, if_neg hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith


theorem ratio_bound (hm : H3) (hl : H4) (r : ℕ) :
    ∀ k : ℕ, (T r k : ℝ)/3^(k+1) ≤ ((T r 75 : ℝ)/3^76)/(1-(3:ℝ)/100000000) := by
  let a (k : ℕ) : ℝ := (T r k : ℝ)/3^(k+1)
  let d (k : ℕ) : ℝ := if k<2500 then 1/170000000000 else 1/(10*(k:ℝ)^3)
  let M := a 75 / (1-(3:ℝ)/100000000)
  have ha : 0 ≤ a 75 := by dsimp only [a]; positivity
  have hmpos : 0 ≤ M := div_nonneg ha (by norm_num)
  have heq : M * (1-(3:ℝ)/100000000) = a 75 := by dsimp only [M]; ring
  obtain ⟨B,hb,hmax,hinc⟩ := budget_exists
  have budget (k : ℕ) (hk : 75 ≤ k) : a 75 + M*B k ≤ M := by
    nlinarith only [heq,mul_le_mul_of_nonneg_left (hmax k hk) hmpos]
  have bound (k : ℕ) (hk : 75 ≤ k) : a k ≤ a 75 + M*B k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hg := gap_upper hm hl r k hk
      have hstep : a (k+1) ≤ a k*(1+d k) := by
        dsimp only [a]
        rw [pow_succ (3:ℝ) (k+1)]
        calc (T r (k+1) : ℝ)/(3^(k+1)*3) ≤ (3*(T r k : ℝ)*(1+d k))/(3^(k+1)*3) :=
               div_le_div_of_nonneg_right hg (by positivity)
             _ = _ := by field_simp <;> ring
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have haM := ih.trans (budget k hk)
      have hprod := mul_le_mul_of_nonneg_right haM hd
      have hinc' : B k + d k ≤ B (k+1) := hinc k hk
      have hbudget := mul_le_mul_of_nonneg_left hinc' hmpos
      nlinarith only [ih,hstep,hprod,hbudget]
  intro k
  change a k ≤ M
  by_cases hk : 75 ≤ k
  · exact (bound k hk).trans (budget k hk)
  · have hearly : a k ≤ a 75 := ratio_mono r (by omega)
    exact hearly.trans (by nlinarith only [heq,hmpos])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229610.main := by
  intro hlo hup hm hl
  let a (r k : ℕ) : ℝ := (T r k : ℝ)/3^(k+1)
  let M (r : ℕ) := a r 75/(1-(3:ℝ)/100000000)
  have hb (r : ℕ) : BddAbove (range (a r)) := by
    refine ⟨M r, ?_⟩
    rintro y ⟨k,rfl⟩
    exact ratio_bound hm hl r k
  have hlim (r : ℕ) : RowLimit r (⨆ k, a r k) :=
    tendsto_atTop_ciSup (ratio_mono r) (hb r)
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.928655,1.447047,2.038260,4.753271] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i := by
    refine ⟨_,hlim i.val,(hlo i).trans (le_ciSup (hb i.val) 22),?_⟩
    have hM : M i.val < (![0.928656,1.447048,2.038261,4.753272] : Fin 4 → ℝ) i :=
      (div_lt_iff₀ (by norm_num)).mpr (hup i)
    exact (ciSup_le (ratio_bound hm hl i.val)).trans_lt hM
  exact ⟨fun r => ⟨_,hlim r⟩,band 0,band 1,band 2,band 3⟩

end OMA.R_oeis_a229610_R1
#print axioms OMA.R_oeis_a229610_R1.main



/-!
The modular exponentiation implementation is adapted from Rao Xiaojia's
Apache-2.0 licensed Mathlib.Tactic.Primality.Lucas, which postdates
this catalogue's pinned August 2026 Mathlib.
-/
namespace PrimePathCheck

def modPowerAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => a ^ n % m
  | fuel + 1, n => if n = 0 then 1 % m else
      (modPowerAux a m fuel (n / 16)) ^ 16 * a ^ (n % 16) % m

def modPower (a n m : ℕ) : ℕ := modPowerAux a m 64 n

theorem modPower_spec (a n m : ℕ) : modPower a n m = a ^ n % m := by
  suffices h : ∀ fuel e, modPowerAux a m fuel e = a ^ e % m from h 64 n
  intro fuel
  induction fuel with
  | zero => intro e; rfl
  | succ fuel ih =>
    intro e
    by_cases he : e = 0
    · simp [he, modPowerAux]
    · simp [modPowerAux, he, ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul,
        ← pow_add, Nat.div_add_mod']

def primeCheck (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  modPower a (p - 1) p == 1 &&
    fs.all (fun f => modPower a ((p - 1) / f.1) p != 1) &&
    (fs.map (fun f => f.1 ^ f.2)).prod == p - 1

theorem checked {p a : ℕ} {fs : List (ℕ × ℕ)}
    (hp : 1 < p) (hfs : ∀ f ∈ fs, f.1.Prime)
    (h : primeCheck p a fs = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hw, hs⟩, hprod⟩ := h
  refine lucas_primality p a ?_ (fun q hq hdiv heq => ?_)
  · change ((a : ℕ) : ZMod p) ^ (p - 1) = 1
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← modPower_spec, hw, Nat.cast_one]
  · obtain ⟨_, hx, hqf⟩ := hq.prime.dvd_prod_iff.mp (hprod ▸ hdiv)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hfs f hf)).mp (hq.dvd_of_dvd_pow hqf)
    apply hs f hf
    rw [modPower_spec, ← ZMod.val_natCast, Nat.cast_pow, heq, ZMod.val_one'' (by omega)]

theorem cert2 : Nat.Prime 2 := Nat.prime_two



theorem cert3 : Nat.Prime 3 :=
  checked (a := 2) (fs := [(2, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert5 : Nat.Prime 5 :=
  checked (a := 2) (fs := [(2, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert7 : Nat.Prime 7 :=
  checked (a := 3) (fs := [(2, 1), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert11 : Nat.Prime 11 :=
  checked (a := 2) (fs := [(2, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert13 : Nat.Prime 13 :=
  checked (a := 2) (fs := [(2, 2), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert17 : Nat.Prime 17 :=
  checked (a := 3) (fs := [(2, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert19 : Nat.Prime 19 :=
  checked (a := 2) (fs := [(2, 1), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert23 : Nat.Prime 23 :=
  checked (a := 5) (fs := [(2, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert29 : Nat.Prime 29 :=
  checked (a := 2) (fs := [(2, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert31 : Nat.Prime 31 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert37 : Nat.Prime 37 :=
  checked (a := 2) (fs := [(2, 2), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert41 : Nat.Prime 41 :=
  checked (a := 6) (fs := [(2, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert43 : Nat.Prime 43 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert47 : Nat.Prime 47 :=
  checked (a := 5) (fs := [(2, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert53 : Nat.Prime 53 :=
  checked (a := 2) (fs := [(2, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert59 : Nat.Prime 59 :=
  checked (a := 2) (fs := [(2, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert61 : Nat.Prime 61 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert67 : Nat.Prime 67 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert71 : Nat.Prime 71 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert73 : Nat.Prime 73 :=
  checked (a := 5) (fs := [(2, 3), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert79 : Nat.Prime 79 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert83 : Nat.Prime 83 :=
  checked (a := 2) (fs := [(2, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert89 : Nat.Prime 89 :=
  checked (a := 3) (fs := [(2, 3), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert97 : Nat.Prime 97 :=
  checked (a := 5) (fs := [(2, 5), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert101 : Nat.Prime 101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert103 : Nat.Prime 103 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert107 : Nat.Prime 107 :=
  checked (a := 2) (fs := [(2, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert109 : Nat.Prime 109 :=
  checked (a := 6) (fs := [(2, 2), (3, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert113 : Nat.Prime 113 :=
  checked (a := 3) (fs := [(2, 4), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert127 : Nat.Prime 127 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert131 : Nat.Prime 131 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert137 : Nat.Prime 137 :=
  checked (a := 3) (fs := [(2, 3), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert139 : Nat.Prime 139 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert149 : Nat.Prime 149 :=
  checked (a := 2) (fs := [(2, 2), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert151 : Nat.Prime 151 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert157 : Nat.Prime 157 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert163 : Nat.Prime 163 :=
  checked (a := 2) (fs := [(2, 1), (3, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert167 : Nat.Prime 167 :=
  checked (a := 5) (fs := [(2, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert173 : Nat.Prime 173 :=
  checked (a := 2) (fs := [(2, 2), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert179 : Nat.Prime 179 :=
  checked (a := 2) (fs := [(2, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert181 : Nat.Prime 181 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert191 : Nat.Prime 191 :=
  checked (a := 19) (fs := [(2, 1), (5, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert193 : Nat.Prime 193 :=
  checked (a := 5) (fs := [(2, 6), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert197 : Nat.Prime 197 :=
  checked (a := 2) (fs := [(2, 2), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert199 : Nat.Prime 199 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert211 : Nat.Prime 211 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert223 : Nat.Prime 223 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert227 : Nat.Prime 227 :=
  checked (a := 2) (fs := [(2, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert229 : Nat.Prime 229 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert233 : Nat.Prime 233 :=
  checked (a := 3) (fs := [(2, 3), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert239 : Nat.Prime 239 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert241 : Nat.Prime 241 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert251 : Nat.Prime 251 :=
  checked (a := 6) (fs := [(2, 1), (5, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert257 : Nat.Prime 257 :=
  checked (a := 3) (fs := [(2, 8)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert263 : Nat.Prime 263 :=
  checked (a := 5) (fs := [(2, 1), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert269 : Nat.Prime 269 :=
  checked (a := 2) (fs := [(2, 2), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert271 : Nat.Prime 271 :=
  checked (a := 6) (fs := [(2, 1), (3, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert277 : Nat.Prime 277 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert281 : Nat.Prime 281 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert283 : Nat.Prime 283 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert293 : Nat.Prime 293 :=
  checked (a := 2) (fs := [(2, 2), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert307 : Nat.Prime 307 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert311 : Nat.Prime 311 :=
  checked (a := 17) (fs := [(2, 1), (5, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert331 : Nat.Prime 331 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert337 : Nat.Prime 337 :=
  checked (a := 10) (fs := [(2, 4), (3, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert347 : Nat.Prime 347 :=
  checked (a := 2) (fs := [(2, 1), (173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert349 : Nat.Prime 349 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert353 : Nat.Prime 353 :=
  checked (a := 3) (fs := [(2, 5), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert359 : Nat.Prime 359 :=
  checked (a := 7) (fs := [(2, 1), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert367 : Nat.Prime 367 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert373 : Nat.Prime 373 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert379 : Nat.Prime 379 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert383 : Nat.Prime 383 :=
  checked (a := 5) (fs := [(2, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert389 : Nat.Prime 389 :=
  checked (a := 2) (fs := [(2, 2), (97, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert397 : Nat.Prime 397 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert401 : Nat.Prime 401 :=
  checked (a := 3) (fs := [(2, 4), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert409 : Nat.Prime 409 :=
  checked (a := 21) (fs := [(2, 3), (3, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert419 : Nat.Prime 419 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert421 : Nat.Prime 421 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert431 : Nat.Prime 431 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert433 : Nat.Prime 433 :=
  checked (a := 5) (fs := [(2, 4), (3, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert443 : Nat.Prime 443 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert449 : Nat.Prime 449 :=
  checked (a := 3) (fs := [(2, 6), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert457 : Nat.Prime 457 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert461 : Nat.Prime 461 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert463 : Nat.Prime 463 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert467 : Nat.Prime 467 :=
  checked (a := 2) (fs := [(2, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert479 : Nat.Prime 479 :=
  checked (a := 13) (fs := [(2, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert487 : Nat.Prime 487 :=
  checked (a := 3) (fs := [(2, 1), (3, 5)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert491 : Nat.Prime 491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert499 : Nat.Prime 499 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert503 : Nat.Prime 503 :=
  checked (a := 5) (fs := [(2, 1), (251, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert251, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert509 : Nat.Prime 509 :=
  checked (a := 2) (fs := [(2, 2), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert521 : Nat.Prime 521 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert523 : Nat.Prime 523 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert541 : Nat.Prime 541 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert547 : Nat.Prime 547 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert557 : Nat.Prime 557 :=
  checked (a := 2) (fs := [(2, 2), (139, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert139, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert569 : Nat.Prime 569 :=
  checked (a := 3) (fs := [(2, 3), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert577 : Nat.Prime 577 :=
  checked (a := 5) (fs := [(2, 6), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert587 : Nat.Prime 587 :=
  checked (a := 2) (fs := [(2, 1), (293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert593 : Nat.Prime 593 :=
  checked (a := 3) (fs := [(2, 4), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert599 : Nat.Prime 599 :=
  checked (a := 7) (fs := [(2, 1), (13, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert601 : Nat.Prime 601 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert607 : Nat.Prime 607 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert617 : Nat.Prime 617 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert619 : Nat.Prime 619 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert631 : Nat.Prime 631 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert641 : Nat.Prime 641 :=
  checked (a := 3) (fs := [(2, 7), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert653 : Nat.Prime 653 :=
  checked (a := 2) (fs := [(2, 2), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert659 : Nat.Prime 659 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert661 : Nat.Prime 661 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert673 : Nat.Prime 673 :=
  checked (a := 5) (fs := [(2, 5), (3, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert677 : Nat.Prime 677 :=
  checked (a := 2) (fs := [(2, 2), (13, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert683 : Nat.Prime 683 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert691 : Nat.Prime 691 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert701 : Nat.Prime 701 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert719 : Nat.Prime 719 :=
  checked (a := 11) (fs := [(2, 1), (359, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert359, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert733 : Nat.Prime 733 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert739 : Nat.Prime 739 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert743 : Nat.Prime 743 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert751 : Nat.Prime 751 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert761 : Nat.Prime 761 :=
  checked (a := 6) (fs := [(2, 3), (5, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert787 : Nat.Prime 787 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert809 : Nat.Prime 809 :=
  checked (a := 3) (fs := [(2, 3), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert811 : Nat.Prime 811 :=
  checked (a := 3) (fs := [(2, 1), (3, 4), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert821 : Nat.Prime 821 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert823 : Nat.Prime 823 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (137, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert829 : Nat.Prime 829 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert839 : Nat.Prime 839 :=
  checked (a := 11) (fs := [(2, 1), (419, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert419, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert853 : Nat.Prime 853 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert857 : Nat.Prime 857 :=
  checked (a := 3) (fs := [(2, 3), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert859 : Nat.Prime 859 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert877 : Nat.Prime 877 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert881 : Nat.Prime 881 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert883 : Nat.Prime 883 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert929 : Nat.Prime 929 :=
  checked (a := 3) (fs := [(2, 5), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert937 : Nat.Prime 937 :=
  checked (a := 5) (fs := [(2, 3), (3, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert947 : Nat.Prime 947 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert953 : Nat.Prime 953 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert967 : Nat.Prime 967 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert977 : Nat.Prime 977 :=
  checked (a := 3) (fs := [(2, 4), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert983 : Nat.Prime 983 :=
  checked (a := 5) (fs := [(2, 1), (491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert491, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert991 : Nat.Prime 991 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert997 : Nat.Prime 997 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1013 : Nat.Prime 1013 :=
  checked (a := 3) (fs := [(2, 2), (11, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1031 : Nat.Prime 1031 :=
  checked (a := 14) (fs := [(2, 1), (5, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1039 : Nat.Prime 1039 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1049 : Nat.Prime 1049 :=
  checked (a := 3) (fs := [(2, 3), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1051 : Nat.Prime 1051 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1061 : Nat.Prime 1061 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1063 : Nat.Prime 1063 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1087 : Nat.Prime 1087 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1091 : Nat.Prime 1091 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1093 : Nat.Prime 1093 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1097 : Nat.Prime 1097 :=
  checked (a := 3) (fs := [(2, 3), (137, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1103 : Nat.Prime 1103 :=
  checked (a := 5) (fs := [(2, 1), (19, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1109 : Nat.Prime 1109 :=
  checked (a := 2) (fs := [(2, 2), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1123 : Nat.Prime 1123 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1151 : Nat.Prime 1151 :=
  checked (a := 17) (fs := [(2, 1), (5, 2), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1171 : Nat.Prime 1171 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1181 : Nat.Prime 1181 :=
  checked (a := 7) (fs := [(2, 2), (5, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1201 : Nat.Prime 1201 :=
  checked (a := 11) (fs := [(2, 4), (3, 1), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1217 : Nat.Prime 1217 :=
  checked (a := 3) (fs := [(2, 6), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1223 : Nat.Prime 1223 :=
  checked (a := 5) (fs := [(2, 1), (13, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1229 : Nat.Prime 1229 :=
  checked (a := 2) (fs := [(2, 2), (307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert307, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1231 : Nat.Prime 1231 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1237 : Nat.Prime 1237 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1249 : Nat.Prime 1249 :=
  checked (a := 7) (fs := [(2, 5), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1289 : Nat.Prime 1289 :=
  checked (a := 6) (fs := [(2, 3), (7, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1291 : Nat.Prime 1291 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1301 : Nat.Prime 1301 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1303 : Nat.Prime 1303 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (7, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1307 : Nat.Prime 1307 :=
  checked (a := 2) (fs := [(2, 1), (653, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert653, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1319 : Nat.Prime 1319 :=
  checked (a := 13) (fs := [(2, 1), (659, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert659, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1321 : Nat.Prime 1321 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1327 : Nat.Prime 1327 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1361 : Nat.Prime 1361 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1367 : Nat.Prime 1367 :=
  checked (a := 5) (fs := [(2, 1), (683, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert683, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1381 : Nat.Prime 1381 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1399 : Nat.Prime 1399 :=
  checked (a := 13) (fs := [(2, 1), (3, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1409 : Nat.Prime 1409 :=
  checked (a := 3) (fs := [(2, 7), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1433 : Nat.Prime 1433 :=
  checked (a := 3) (fs := [(2, 3), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1439 : Nat.Prime 1439 :=
  checked (a := 7) (fs := [(2, 1), (719, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert719, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1451 : Nat.Prime 1451 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1453 : Nat.Prime 1453 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1481 : Nat.Prime 1481 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1499 : Nat.Prime 1499 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1511 : Nat.Prime 1511 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1523 : Nat.Prime 1523 :=
  checked (a := 2) (fs := [(2, 1), (761, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1543 : Nat.Prime 1543 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1549 : Nat.Prime 1549 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1553 : Nat.Prime 1553 :=
  checked (a := 3) (fs := [(2, 4), (97, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1559 : Nat.Prime 1559 :=
  checked (a := 19) (fs := [(2, 1), (19, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1567 : Nat.Prime 1567 :=
  checked (a := 3) (fs := [(2, 1), (3, 3), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1597 : Nat.Prime 1597 :=
  checked (a := 11) (fs := [(2, 2), (3, 1), (7, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1601 : Nat.Prime 1601 :=
  checked (a := 3) (fs := [(2, 6), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1607 : Nat.Prime 1607 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1609 : Nat.Prime 1609 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1619 : Nat.Prime 1619 :=
  checked (a := 2) (fs := [(2, 1), (809, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert809, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1621 : Nat.Prime 1621 :=
  checked (a := 2) (fs := [(2, 2), (3, 4), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1627 : Nat.Prime 1627 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1637 : Nat.Prime 1637 :=
  checked (a := 2) (fs := [(2, 2), (409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert409, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1663 : Nat.Prime 1663 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1667 : Nat.Prime 1667 :=
  checked (a := 2) (fs := [(2, 1), (7, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1669 : Nat.Prime 1669 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (139, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert139, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1741 : Nat.Prime 1741 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1759 : Nat.Prime 1759 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1787 : Nat.Prime 1787 :=
  checked (a := 2) (fs := [(2, 1), (19, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1801 : Nat.Prime 1801 :=
  checked (a := 11) (fs := [(2, 3), (3, 2), (5, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1811 : Nat.Prime 1811 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1831 : Nat.Prime 1831 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1931 : Nat.Prime 1931 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1949 : Nat.Prime 1949 :=
  checked (a := 2) (fs := [(2, 2), (487, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert487, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1973 : Nat.Prime 1973 :=
  checked (a := 2) (fs := [(2, 2), (17, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1979 : Nat.Prime 1979 :=
  checked (a := 2) (fs := [(2, 1), (23, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1993 : Nat.Prime 1993 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1997 : Nat.Prime 1997 :=
  checked (a := 2) (fs := [(2, 2), (499, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert499, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2003 : Nat.Prime 2003 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2011 : Nat.Prime 2011 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2017 : Nat.Prime 2017 :=
  checked (a := 5) (fs := [(2, 5), (3, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2027 : Nat.Prime 2027 :=
  checked (a := 2) (fs := [(2, 1), (1013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1013, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2063 : Nat.Prime 2063 :=
  checked (a := 5) (fs := [(2, 1), (1031, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1031, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2069 : Nat.Prime 2069 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2087 : Nat.Prime 2087 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2113 : Nat.Prime 2113 :=
  checked (a := 5) (fs := [(2, 6), (3, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2141 : Nat.Prime 2141 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2153 : Nat.Prime 2153 :=
  checked (a := 3) (fs := [(2, 3), (269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert269, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2213 : Nat.Prime 2213 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2251 : Nat.Prime 2251 :=
  checked (a := 7) (fs := [(2, 1), (3, 2), (5, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2273 : Nat.Prime 2273 :=
  checked (a := 3) (fs := [(2, 5), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2293 : Nat.Prime 2293 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2309 : Nat.Prime 2309 :=
  checked (a := 2) (fs := [(2, 2), (577, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert577, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2311 : Nat.Prime 2311 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2341 : Nat.Prime 2341 :=
  checked (a := 7) (fs := [(2, 2), (3, 2), (5, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2347 : Nat.Prime 2347 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2371 : Nat.Prime 2371 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2377 : Nat.Prime 2377 :=
  checked (a := 5) (fs := [(2, 3), (3, 3), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2389 : Nat.Prime 2389 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2399 : Nat.Prime 2399 :=
  checked (a := 11) (fs := [(2, 1), (11, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2447 : Nat.Prime 2447 :=
  checked (a := 5) (fs := [(2, 1), (1223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1223, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2459 : Nat.Prime 2459 :=
  checked (a := 2) (fs := [(2, 1), (1229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1229, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2473 : Nat.Prime 2473 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2521 : Nat.Prime 2521 :=
  checked (a := 17) (fs := [(2, 3), (3, 2), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2539 : Nat.Prime 2539 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2549 : Nat.Prime 2549 :=
  checked (a := 2) (fs := [(2, 2), (7, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2579 : Nat.Prime 2579 :=
  checked (a := 2) (fs := [(2, 1), (1289, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1289, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2593 : Nat.Prime 2593 :=
  checked (a := 7) (fs := [(2, 5), (3, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2609 : Nat.Prime 2609 :=
  checked (a := 3) (fs := [(2, 4), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2657 : Nat.Prime 2657 :=
  checked (a := 3) (fs := [(2, 5), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2729 : Nat.Prime 2729 :=
  checked (a := 3) (fs := [(2, 3), (11, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2753 : Nat.Prime 2753 :=
  checked (a := 3) (fs := [(2, 6), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2797 : Nat.Prime 2797 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2803 : Nat.Prime 2803 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (467, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert467, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2857 : Nat.Prime 2857 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2861 : Nat.Prime 2861 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2887 : Nat.Prime 2887 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (13, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2897 : Nat.Prime 2897 :=
  checked (a := 3) (fs := [(2, 4), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2903 : Nat.Prime 2903 :=
  checked (a := 5) (fs := [(2, 1), (1451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1451, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2917 : Nat.Prime 2917 :=
  checked (a := 5) (fs := [(2, 2), (3, 6)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2953 : Nat.Prime 2953 :=
  checked (a := 13) (fs := [(2, 3), (3, 2), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2999 : Nat.Prime 2999 :=
  checked (a := 17) (fs := [(2, 1), (1499, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1499, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3019 : Nat.Prime 3019 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (503, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert503, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3037 : Nat.Prime 3037 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3079 : Nat.Prime 3079 :=
  checked (a := 6) (fs := [(2, 1), (3, 4), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3109 : Nat.Prime 3109 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (7, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3163 : Nat.Prime 3163 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3181 : Nat.Prime 3181 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (5, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3191 : Nat.Prime 3191 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (11, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3203 : Nat.Prime 3203 :=
  checked (a := 2) (fs := [(2, 1), (1601, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1601, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3221 : Nat.Prime 3221 :=
  checked (a := 10) (fs := [(2, 2), (5, 1), (7, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3229 : Nat.Prime 3229 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert269, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3257 : Nat.Prime 3257 :=
  checked (a := 3) (fs := [(2, 3), (11, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3313 : Nat.Prime 3313 :=
  checked (a := 10) (fs := [(2, 4), (3, 2), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3319 : Nat.Prime 3319 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (7, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3331 : Nat.Prime 3331 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3343 : Nat.Prime 3343 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (557, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert557, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3347 : Nat.Prime 3347 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3361 : Nat.Prime 3361 :=
  checked (a := 22) (fs := [(2, 5), (3, 1), (5, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3371 : Nat.Prime 3371 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (337, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert337, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3433 : Nat.Prime 3433 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3449 : Nat.Prime 3449 :=
  checked (a := 3) (fs := [(2, 3), (431, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert431, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3457 : Nat.Prime 3457 :=
  checked (a := 7) (fs := [(2, 7), (3, 3)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3491 : Nat.Prime 3491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (349, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert349, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3511 : Nat.Prime 3511 :=
  checked (a := 7) (fs := [(2, 1), (3, 3), (5, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3527 : Nat.Prime 3527 :=
  checked (a := 5) (fs := [(2, 1), (41, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3571 : Nat.Prime 3571 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3583 : Nat.Prime 3583 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3643 : Nat.Prime 3643 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (607, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert607, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3691 : Nat.Prime 3691 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3697 : Nat.Prime 3697 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3761 : Nat.Prime 3761 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3793 : Nat.Prime 3793 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3797 : Nat.Prime 3797 :=
  checked (a := 2) (fs := [(2, 2), (13, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3821 : Nat.Prime 3821 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3823 : Nat.Prime 3823 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 2), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3847 : Nat.Prime 3847 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (641, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert641, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3881 : Nat.Prime 3881 :=
  checked (a := 13) (fs := [(2, 3), (5, 1), (97, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3911 : Nat.Prime 3911 :=
  checked (a := 13) (fs := [(2, 1), (5, 1), (17, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3917 : Nat.Prime 3917 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3931 : Nat.Prime 3931 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3947 : Nat.Prime 3947 :=
  checked (a := 2) (fs := [(2, 1), (1973, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1973, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3989 : Nat.Prime 3989 :=
  checked (a := 2) (fs := [(2, 2), (997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert997, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4007 : Nat.Prime 4007 :=
  checked (a := 5) (fs := [(2, 1), (2003, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2003, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4013 : Nat.Prime 4013 :=
  checked (a := 2) (fs := [(2, 2), (17, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4093 : Nat.Prime 4093 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4127 : Nat.Prime 4127 :=
  checked (a := 5) (fs := [(2, 1), (2063, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2063, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4229 : Nat.Prime 4229 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4241 : Nat.Prime 4241 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4447 : Nat.Prime 4447 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4493 : Nat.Prime 4493 :=
  checked (a := 2) (fs := [(2, 2), (1123, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1123, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4507 : Nat.Prime 4507 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (751, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert751, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4567 : Nat.Prime 4567 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (761, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4673 : Nat.Prime 4673 :=
  checked (a := 3) (fs := [(2, 6), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4789 : Nat.Prime 4789 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (7, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4919 : Nat.Prime 4919 :=
  checked (a := 13) (fs := [(2, 1), (2459, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2459, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4933 : Nat.Prime 4933 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (137, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4943 : Nat.Prime 4943 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (353, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert353, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4957 : Nat.Prime 4957 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5011 : Nat.Prime 5011 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (167, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5051 : Nat.Prime 5051 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5081 : Nat.Prime 5081 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5107 : Nat.Prime 5107 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (23, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5197 : Nat.Prime 5197 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert433, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5209 : Nat.Prime 5209 :=
  checked (a := 17) (fs := [(2, 3), (3, 1), (7, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5281 : Nat.Prime 5281 :=
  checked (a := 7) (fs := [(2, 5), (3, 1), (5, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5309 : Nat.Prime 5309 :=
  checked (a := 2) (fs := [(2, 2), (1327, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1327, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert5333 : Nat.Prime 5333 :=
  checked (a := 2) (fs := [(2, 2), (31, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5413 : Nat.Prime 5413 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (11, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5501 : Nat.Prime 5501 :=
  checked (a := 2) (fs := [(2, 2), (5, 3), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5581 : Nat.Prime 5581 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (5, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5653 : Nat.Prime 5653 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5657 : Nat.Prime 5657 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5701 : Nat.Prime 5701 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 2), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5867 : Nat.Prime 5867 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (419, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert419, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5903 : Nat.Prime 5903 :=
  checked (a := 5) (fs := [(2, 1), (13, 1), (227, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert227, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6089 : Nat.Prime 6089 :=
  checked (a := 3) (fs := [(2, 3), (761, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6113 : Nat.Prime 6113 :=
  checked (a := 3) (fs := [(2, 5), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6133 : Nat.Prime 6133 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (7, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6257 : Nat.Prime 6257 :=
  checked (a := 3) (fs := [(2, 4), (17, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6269 : Nat.Prime 6269 :=
  checked (a := 2) (fs := [(2, 2), (1567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1567, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6329 : Nat.Prime 6329 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6449 : Nat.Prime 6449 :=
  checked (a := 3) (fs := [(2, 4), (13, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6491 : Nat.Prime 6491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (11, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6521 : Nat.Prime 6521 :=
  checked (a := 6) (fs := [(2, 3), (5, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6547 : Nat.Prime 6547 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (1091, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1091, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6553 : Nat.Prime 6553 :=
  checked (a := 10) (fs := [(2, 3), (3, 2), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6563 : Nat.Prime 6563 :=
  checked (a := 5) (fs := [(2, 1), (17, 1), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6679 : Nat.Prime 6679 :=
  checked (a := 7) (fs := [(2, 1), (3, 2), (7, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6701 : Nat.Prime 6701 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6871 : Nat.Prime 6871 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6907 : Nat.Prime 6907 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (1151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6911 : Nat.Prime 6911 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert691, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6983 : Nat.Prime 6983 :=
  checked (a := 5) (fs := [(2, 1), (3491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3491, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6991 : Nat.Prime 6991 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7069 : Nat.Prime 7069 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7103 : Nat.Prime 7103 :=
  checked (a := 5) (fs := [(2, 1), (53, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert7121 : Nat.Prime 7121 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert7243 : Nat.Prime 7243 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7639 : Nat.Prime 7639 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (19, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7643 : Nat.Prime 7643 :=
  checked (a := 2) (fs := [(2, 1), (3821, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3821, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert7951 : Nat.Prime 7951 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 2), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8059 : Nat.Prime 8059 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8179 : Nat.Prime 8179 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (29, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8237 : Nat.Prime 8237 :=
  checked (a := 2) (fs := [(2, 2), (29, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8369 : Nat.Prime 8369 :=
  checked (a := 3) (fs := [(2, 4), (523, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert523, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert8419 : Nat.Prime 8419 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (23, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8443 : Nat.Prime 8443 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (7, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8599 : Nat.Prime 8599 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1433, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8623 : Nat.Prime 8623 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (479, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert479, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9067 : Nat.Prime 9067 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1511, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1511, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9319 : Nat.Prime 9319 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1553, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1553, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9419 : Nat.Prime 9419 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9461 : Nat.Prime 9461 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (11, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9479 : Nat.Prime 9479 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert677, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9491 : Nat.Prime 9491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (13, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9613 : Nat.Prime 9613 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9629 : Nat.Prime 9629 :=
  checked (a := 2) (fs := [(2, 2), (29, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert9859 : Nat.Prime 9859 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (31, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9887 : Nat.Prime 9887 :=
  checked (a := 5) (fs := [(2, 1), (4943, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4943, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert10009 : Nat.Prime 10009 :=
  checked (a := 11) (fs := [(2, 3), (3, 2), (139, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert139, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10099 : Nat.Prime 10099 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (11, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert10163 : Nat.Prime 10163 :=
  checked (a := 2) (fs := [(2, 1), (5081, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5081, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert10247 : Nat.Prime 10247 :=
  checked (a := 5) (fs := [(2, 1), (47, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10253 : Nat.Prime 10253 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10303 : Nat.Prime 10303 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert10391 : Nat.Prime 10391 :=
  checked (a := 19) (fs := [(2, 1), (5, 1), (1039, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1039, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10891 : Nat.Prime 10891 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (11, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11057 : Nat.Prime 11057 :=
  checked (a := 3) (fs := [(2, 4), (691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert691, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert11131 : Nat.Prime 11131 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert11149 : Nat.Prime 11149 :=
  checked (a := 10) (fs := [(2, 2), (3, 1), (929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert929, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11399 : Nat.Prime 11399 :=
  checked (a := 11) (fs := [(2, 1), (41, 1), (139, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert139, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11471 : Nat.Prime 11471 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (31, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11551 : Nat.Prime 11551 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert11657 : Nat.Prime 11657 :=
  checked (a := 3) (fs := [(2, 3), (31, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11681 : Nat.Prime 11681 :=
  checked (a := 3) (fs := [(2, 5), (5, 1), (73, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11903 : Nat.Prime 11903 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (541, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert541, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12071 : Nat.Prime 12071 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (17, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12157 : Nat.Prime 12157 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1013, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12211 : Nat.Prime 12211 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert12241 : Nat.Prime 12241 :=
  checked (a := 7) (fs := [(2, 4), (3, 2), (5, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12301 : Nat.Prime 12301 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 2), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12409 : Nat.Prime 12409 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (11, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12437 : Nat.Prime 12437 :=
  checked (a := 2) (fs := [(2, 2), (3109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3109, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert12451 : Nat.Prime 12451 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12659 : Nat.Prime 12659 :=
  checked (a := 2) (fs := [(2, 1), (6329, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert6329, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert12841 : Nat.Prime 12841 :=
  checked (a := 21) (fs := [(2, 3), (3, 1), (5, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12899 : Nat.Prime 12899 :=
  checked (a := 2) (fs := [(2, 1), (6449, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert6449, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert13001 : Nat.Prime 13001 :=
  checked (a := 3) (fs := [(2, 3), (5, 3), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert13063 : Nat.Prime 13063 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (311, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert311, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13367 : Nat.Prime 13367 :=
  checked (a := 5) (fs := [(2, 1), (41, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert13421 : Nat.Prime 13421 :=
  checked (a := 10) (fs := [(2, 2), (5, 1), (11, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13451 : Nat.Prime 13451 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert269, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert13649 : Nat.Prime 13649 :=
  checked (a := 3) (fs := [(2, 4), (853, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert853, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert13883 : Nat.Prime 13883 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (631, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert631, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14173 : Nat.Prime 14173 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1181, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14431 : Nat.Prime 14431 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert14489 : Nat.Prime 14489 :=
  checked (a := 3) (fs := [(2, 3), (1811, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1811, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert14621 : Nat.Prime 14621 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (17, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert14683 : Nat.Prime 14683 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (2447, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2447, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14771 : Nat.Prime 14771 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (7, 1), (211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert14783 : Nat.Prime 14783 :=
  checked (a := 5) (fs := [(2, 1), (19, 1), (389, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert389, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14951 : Nat.Prime 14951 :=
  checked (a := 19) (fs := [(2, 1), (5, 2), (13, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert15173 : Nat.Prime 15173 :=
  checked (a := 2) (fs := [(2, 2), (3793, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3793, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert15263 : Nat.Prime 15263 :=
  checked (a := 5) (fs := [(2, 1), (13, 1), (587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert587, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert15649 : Nat.Prime 15649 :=
  checked (a := 11) (fs := [(2, 5), (3, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert16073 : Nat.Prime 16073 :=
  checked (a := 3) (fs := [(2, 3), (7, 2), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert16253 : Nat.Prime 16253 :=
  checked (a := 2) (fs := [(2, 2), (17, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert16319 : Nat.Prime 16319 :=
  checked (a := 7) (fs := [(2, 1), (41, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert16333 : Nat.Prime 16333 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1361, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1361, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert16451 : Nat.Prime 16451 :=
  checked (a := 7) (fs := [(2, 1), (5, 2), (7, 1), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert16693 : Nat.Prime 16693 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert17239 : Nat.Prime 17239 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (13, 2), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert17519 : Nat.Prime 17519 :=
  checked (a := 13) (fs := [(2, 1), (19, 1), (461, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert461, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert17729 : Nat.Prime 17729 :=
  checked (a := 3) (fs := [(2, 6), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert17911 : Nat.Prime 17911 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert17971 : Nat.Prime 17971 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert18047 : Nat.Prime 18047 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (1289, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1289, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert18269 : Nat.Prime 18269 :=
  checked (a := 2) (fs := [(2, 2), (4567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4567, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert18461 : Nat.Prime 18461 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (13, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert18803 : Nat.Prime 18803 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (17, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert18959 : Nat.Prime 18959 :=
  checked (a := 13) (fs := [(2, 1), (9479, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9479, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert19219 : Nat.Prime 19219 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (3203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3203, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert19471 : Nat.Prime 19471 :=
  checked (a := 11) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert19543 : Nat.Prime 19543 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (3257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3257, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert19559 : Nat.Prime 19559 :=
  checked (a := 13) (fs := [(2, 1), (7, 1), (11, 1), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert19661 : Nat.Prime 19661 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert983, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert19727 : Nat.Prime 19727 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (1409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1409, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert19963 : Nat.Prime 19963 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (1109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert20071 : Nat.Prime 20071 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert223, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert20327 : Nat.Prime 20327 :=
  checked (a := 5) (fs := [(2, 1), (10163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert10163, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert20341 : Nat.Prime 20341 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert20593 : Nat.Prime 20593 :=
  checked (a := 5) (fs := [(2, 4), (3, 2), (11, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert20693 : Nat.Prime 20693 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (739, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert739, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert21067 : Nat.Prime 21067 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (3511, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3511, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert21101 : Nat.Prime 21101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert21193 : Nat.Prime 21193 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert883, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert21277 : Nat.Prime 21277 :=
  checked (a := 6) (fs := [(2, 2), (3, 3), (197, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert197, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert21851 : Nat.Prime 21851 :=
  checked (a := 6) (fs := [(2, 1), (5, 2), (19, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert22037 : Nat.Prime 22037 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (787, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert787, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22051 : Nat.Prime 22051 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 2), (7, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert22147 : Nat.Prime 22147 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (3691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3691, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22259 : Nat.Prime 22259 :=
  checked (a := 2) (fs := [(2, 1), (31, 1), (359, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert359, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22307 : Nat.Prime 22307 :=
  checked (a := 2) (fs := [(2, 1), (19, 1), (587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert587, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22469 : Nat.Prime 22469 :=
  checked (a := 2) (fs := [(2, 2), (41, 1), (137, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert22639 : Nat.Prime 22639 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (7, 3), (11, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert22807 : Nat.Prime 22807 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (7, 1), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert22943 : Nat.Prime 22943 :=
  checked (a := 5) (fs := [(2, 1), (11471, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11471, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert23011 : Nat.Prime 23011 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (59, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert23053 : Nat.Prime 23053 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (17, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert23057 : Nat.Prime 23057 :=
  checked (a := 5) (fs := [(2, 4), (11, 1), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert23173 : Nat.Prime 23173 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (1931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1931, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert23269 : Nat.Prime 23269 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (7, 1), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert23327 : Nat.Prime 23327 :=
  checked (a := 5) (fs := [(2, 1), (107, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert23993 : Nat.Prime 23993 :=
  checked (a := 3) (fs := [(2, 3), (2999, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2999, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert24379 : Nat.Prime 24379 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert25447 : Nat.Prime 25447 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (4241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert4241, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26119 : Nat.Prime 26119 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (1451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1451, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26141 : Nat.Prime 26141 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (1307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1307, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26189 : Nat.Prime 26189 :=
  checked (a := 2) (fs := [(2, 2), (6547, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert6547, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert26203 : Nat.Prime 26203 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (397, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert397, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert26407 : Nat.Prime 26407 :=
  checked (a := 5) (fs := [(2, 1), (3, 4), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26759 : Nat.Prime 26759 :=
  checked (a := 13) (fs := [(2, 1), (17, 1), (787, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert787, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26959 : Nat.Prime 26959 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (4493, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert4493, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert27541 : Nat.Prime 27541 :=
  checked (a := 19) (fs := [(2, 2), (3, 4), (5, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert27647 : Nat.Prime 27647 :=
  checked (a := 5) (fs := [(2, 1), (23, 1), (601, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert601, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert27767 : Nat.Prime 27767 :=
  checked (a := 5) (fs := [(2, 1), (13883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13883, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert28277 : Nat.Prime 28277 :=
  checked (a := 2) (fs := [(2, 2), (7069, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7069, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert28463 : Nat.Prime 28463 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (19, 1), (107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert28477 : Nat.Prime 28477 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (7, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert28843 : Nat.Prime 28843 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert29567 : Nat.Prime 29567 :=
  checked (a := 5) (fs := [(2, 1), (14783, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert14783, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert30089 : Nat.Prime 30089 :=
  checked (a := 3) (fs := [(2, 3), (3761, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3761, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert30643 : Nat.Prime 30643 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5107, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert31177 : Nat.Prime 31177 :=
  checked (a := 7) (fs := [(2, 3), (3, 2), (433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert433, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert31337 : Nat.Prime 31337 :=
  checked (a := 3) (fs := [(2, 3), (3917, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3917, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert31699 : Nat.Prime 31699 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert587, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert31729 : Nat.Prime 31729 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (661, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert661, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert32057 : Nat.Prime 32057 :=
  checked (a := 3) (fs := [(2, 3), (4007, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4007, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert32257 : Nat.Prime 32257 :=
  checked (a := 15) (fs := [(2, 9), (3, 2), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert32411 : Nat.Prime 32411 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (7, 1), (463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert463, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert32507 : Nat.Prime 32507 :=
  checked (a := 2) (fs := [(2, 1), (16253, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert16253, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert32783 : Nat.Prime 32783 :=
  checked (a := 7) (fs := [(2, 1), (37, 1), (443, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert443, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert32831 : Nat.Prime 32831 :=
  checked (a := 13) (fs := [(2, 1), (5, 1), (7, 2), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert32869 : Nat.Prime 32869 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (11, 1), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert33037 : Nat.Prime 33037 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (2753, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2753, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert33757 : Nat.Prime 33757 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (29, 1), (97, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert33931 : Nat.Prime 33931 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (13, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert33961 : Nat.Prime 33961 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert283, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert34439 : Nat.Prime 34439 :=
  checked (a := 11) (fs := [(2, 1), (67, 1), (257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert35023 : Nat.Prime 35023 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (13, 1), (449, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert449, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert36107 : Nat.Prime 36107 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (2579, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2579, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert37199 : Nat.Prime 37199 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (2657, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2657, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert38453 : Nat.Prime 38453 :=
  checked (a := 2) (fs := [(2, 2), (9613, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9613, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert38693 : Nat.Prime 38693 :=
  checked (a := 2) (fs := [(2, 2), (17, 1), (569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert569, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert39161 : Nat.Prime 39161 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (11, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert39563 : Nat.Prime 39563 :=
  checked (a := 2) (fs := [(2, 1), (131, 1), (151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert39581 : Nat.Prime 39581 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (1979, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1979, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert39667 : Nat.Prime 39667 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (601, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert601, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert40111 : Nat.Prime 40111 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert40283 : Nat.Prime 40283 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (1831, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1831, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert41039 : Nat.Prime 41039 :=
  checked (a := 11) (fs := [(2, 1), (17, 2), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert41203 : Nat.Prime 41203 :=
  checked (a := 3) (fs := [(2, 1), (3, 3), (7, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert41969 : Nat.Prime 41969 :=
  checked (a := 3) (fs := [(2, 4), (43, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert42101 : Nat.Prime 42101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (421, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert421, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert42719 : Nat.Prime 42719 :=
  checked (a := 19) (fs := [(2, 1), (13, 1), (31, 1), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert43933 : Nat.Prime 43933 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (523, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert523, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert44519 : Nat.Prime 44519 :=
  checked (a := 13) (fs := [(2, 1), (22259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert22259, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert44843 : Nat.Prime 44843 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (3203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3203, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert45887 : Nat.Prime 45887 :=
  checked (a := 5) (fs := [(2, 1), (22943, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert22943, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert46747 : Nat.Prime 46747 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (7, 2), (53, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert46771 : Nat.Prime 46771 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (1559, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1559, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert49727 : Nat.Prime 49727 :=
  checked (a := 5) (fs := [(2, 1), (23, 2), (47, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert50341 : Nat.Prime 50341 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert839, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert50923 : Nat.Prime 50923 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (23, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert51551 : Nat.Prime 51551 :=
  checked (a := 11) (fs := [(2, 1), (5, 2), (1031, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1031, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert52253 : Nat.Prime 52253 :=
  checked (a := 2) (fs := [(2, 2), (13063, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13063, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert52433 : Nat.Prime 52433 :=
  checked (a := 3) (fs := [(2, 4), (29, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert54121 : Nat.Prime 54121 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (11, 1), (41, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert54829 : Nat.Prime 54829 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (1523, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1523, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert56509 : Nat.Prime 56509 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (17, 1), (277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert56893 : Nat.Prime 56893 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (431, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert431, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert56911 : Nat.Prime 56911 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert57559 : Nat.Prime 57559 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (53, 1), (181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert58031 : Nat.Prime 58031 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (829, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert829, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert58417 : Nat.Prime 58417 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (1217, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1217, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert60133 : Nat.Prime 60133 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (5011, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5011, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert60259 : Nat.Prime 60259 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 2), (83, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert60343 : Nat.Prime 60343 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (89, 1), (113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert61519 : Nat.Prime 61519 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (10253, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert10253, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert63113 : Nat.Prime 63113 :=
  checked (a := 3) (fs := [(2, 3), (7, 3), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert63391 : Nat.Prime 63391 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (2113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert63487 : Nat.Prime 63487 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (3527, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3527, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert65563 : Nat.Prime 65563 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 2), (223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert223, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert65951 : Nat.Prime 65951 :=
  checked (a := 13) (fs := [(2, 1), (5, 2), (1319, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1319, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert66343 : Nat.Prime 66343 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (11057, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11057, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert66403 : Nat.Prime 66403 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert66467 : Nat.Prime 66467 :=
  checked (a := 2) (fs := [(2, 1), (167, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert68711 : Nat.Prime 68711 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (6871, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert6871, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert68863 : Nat.Prime 68863 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (23, 1), (499, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert499, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert69833 : Nat.Prime 69833 :=
  checked (a := 5) (fs := [(2, 3), (7, 1), (29, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert71881 : Nat.Prime 71881 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (5, 1), (599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert72889 : Nat.Prime 72889 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (3037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3037, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert74707 : Nat.Prime 74707 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (12451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert12451, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert75217 : Nat.Prime 75217 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (1567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1567, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert76001 : Nat.Prime 76001 :=
  checked (a := 3) (fs := [(2, 5), (5, 3), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert76507 : Nat.Prime 76507 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (41, 1), (311, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert311, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert76781 : Nat.Prime 76781 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (11, 1), (349, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert349, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert77351 : Nat.Prime 77351 :=
  checked (a := 14) (fs := [(2, 1), (5, 2), (7, 1), (13, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert78317 : Nat.Prime 78317 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (2797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2797, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert81197 : Nat.Prime 81197 :=
  checked (a := 2) (fs := [(2, 2), (53, 1), (383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert383, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert81967 : Nat.Prime 81967 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (19, 1), (719, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert719, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert85109 : Nat.Prime 85109 :=
  checked (a := 2) (fs := [(2, 2), (21277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert21277, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert85199 : Nat.Prime 85199 :=
  checked (a := 7) (fs := [(2, 1), (41, 1), (1039, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert1039, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert85439 : Nat.Prime 85439 :=
  checked (a := 7) (fs := [(2, 1), (42719, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert42719, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert87511 : Nat.Prime 87511 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (2917, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2917, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert90217 : Nat.Prime 90217 :=
  checked (a := 22) (fs := [(2, 3), (3, 2), (7, 1), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert90437 : Nat.Prime 90437 :=
  checked (a := 2) (fs := [(2, 2), (23, 1), (983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert983, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert90847 : Nat.Prime 90847 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (7, 2), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert91229 : Nat.Prime 91229 :=
  checked (a := 2) (fs := [(2, 2), (22807, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert22807, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert92627 : Nat.Prime 92627 :=
  checked (a := 2) (fs := [(2, 1), (29, 1), (1597, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert1597, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert93257 : Nat.Prime 93257 :=
  checked (a := 3) (fs := [(2, 3), (11657, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11657, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert93553 : Nat.Prime 93553 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (1949, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1949, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert100057 : Nat.Prime 100057 :=
  checked (a := 10) (fs := [(2, 3), (3, 1), (11, 1), (379, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert102611 : Nat.Prime 102611 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (31, 1), (331, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert331, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert103919 : Nat.Prime 103919 :=
  checked (a := 7) (fs := [(2, 1), (223, 1), (233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert223, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert104009 : Nat.Prime 104009 :=
  checked (a := 3) (fs := [(2, 3), (13001, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13001, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert104917 : Nat.Prime 104917 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (1249, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1249, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert106591 : Nat.Prime 106591 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert108107 : Nat.Prime 108107 :=
  checked (a := 2) (fs := [(2, 1), (191, 1), (283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_cons.mpr ⟨cert283, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert109583 : Nat.Prime 109583 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (17, 1), (293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert111043 : Nat.Prime 111043 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (31, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert112507 : Nat.Prime 112507 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (1103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert1103, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert112663 : Nat.Prime 112663 :=
  checked (a := 10) (fs := [(2, 1), (3, 2), (11, 1), (569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert569, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert116929 : Nat.Prime 116929 :=
  checked (a := 19) (fs := [(2, 6), (3, 2), (7, 1), (29, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert117259 : Nat.Prime 117259 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (19543, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19543, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert118061 : Nat.Prime 118061 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (5903, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert5903, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert120349 : Nat.Prime 120349 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (3343, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3343, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert120917 : Nat.Prime 120917 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (37, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert124231 : Nat.Prime 124231 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (41, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert124561 : Nat.Prime 124561 :=
  checked (a := 13) (fs := [(2, 4), (3, 2), (5, 1), (173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert127301 : Nat.Prime 127301 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (19, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert128663 : Nat.Prime 128663 :=
  checked (a := 5) (fs := [(2, 1), (23, 1), (2797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert2797, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert133843 : Nat.Prime 133843 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (22307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert22307, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert135281 : Nat.Prime 135281 :=
  checked (a := 6) (fs := [(2, 4), (5, 1), (19, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert136601 : Nat.Prime 136601 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (683, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert683, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert141649 : Nat.Prime 141649 :=
  checked (a := 11) (fs := [(2, 4), (3, 1), (13, 1), (227, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert227, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert141671 : Nat.Prime 141671 :=
  checked (a := 17) (fs := [(2, 1), (5, 1), (31, 1), (457, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert457, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert141833 : Nat.Prime 141833 :=
  checked (a := 3) (fs := [(2, 3), (17729, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17729, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert144839 : Nat.Prime 144839 :=
  checked (a := 7) (fs := [(2, 1), (139, 1), (521, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert139, List.forall_mem_cons.mpr ⟨cert521, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert146801 : Nat.Prime 146801 :=
  checked (a := 3) (fs := [(2, 4), (5, 2), (367, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert367, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert147029 : Nat.Prime 147029 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (59, 1), (89, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert148573 : Nat.Prime 148573 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (4127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert4127, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert160553 : Nat.Prime 160553 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (47, 1), (61, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert164503 : Nat.Prime 164503 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13, 1), (19, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert165247 : Nat.Prime 165247 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (27541, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert27541, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert166931 : Nat.Prime 166931 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (16693, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert16693, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert172127 : Nat.Prime 172127 :=
  checked (a := 5) (fs := [(2, 1), (89, 1), (967, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert967, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert172433 : Nat.Prime 172433 :=
  checked (a := 3) (fs := [(2, 4), (13, 1), (829, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert829, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert174859 : Nat.Prime 174859 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (151, 1), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert179483 : Nat.Prime 179483 :=
  checked (a := 2) (fs := [(2, 1), (43, 1), (2087, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert2087, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert186247 : Nat.Prime 186247 :=
  checked (a := 5) (fs := [(2, 1), (3, 3), (3449, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3449, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert188827 : Nat.Prime 188827 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (2861, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert2861, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert192343 : Nat.Prime 192343 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (32057, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert32057, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert192877 : Nat.Prime 192877 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (16073, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert16073, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert193201 : Nat.Prime 193201 :=
  checked (a := 11) (fs := [(2, 4), (3, 1), (5, 2), (7, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert196681 : Nat.Prime 196681 :=
  checked (a := 19) (fs := [(2, 3), (3, 1), (5, 1), (11, 1), (149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert201661 : Nat.Prime 201661 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (3361, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3361, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert205223 : Nat.Prime 205223 :=
  checked (a := 5) (fs := [(2, 1), (102611, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert102611, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert206281 : Nat.Prime 206281 :=
  checked (a := 7) (fs := [(2, 3), (3, 3), (5, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert229237 : Nat.Prime 229237 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (7, 1), (2729, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2729, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert235723 : Nat.Prime 235723 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (2311, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert2311, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert238531 : Nat.Prime 238531 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7951, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7951, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert240853 : Nat.Prime 240853 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (20071, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert20071, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert241037 : Nat.Prime 241037 :=
  checked (a := 2) (fs := [(2, 2), (60259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert60259, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert256337 : Nat.Prime 256337 :=
  checked (a := 3) (fs := [(2, 4), (37, 1), (433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert433, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert264071 : Nat.Prime 264071 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (26407, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert26407, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert265427 : Nat.Prime 265427 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (18959, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert18959, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert271729 : Nat.Prime 271729 :=
  checked (a := 11) (fs := [(2, 4), (3, 3), (17, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert272971 : Nat.Prime 272971 :=
  checked (a := 2) (fs := [(2, 1), (3, 4), (5, 1), (337, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert337, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert273181 : Nat.Prime 273181 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (29, 1), (157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert273827 : Nat.Prime 273827 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (19559, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19559, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert274069 : Nat.Prime 274069 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (23, 1), (331, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert331, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert274259 : Nat.Prime 274259 :=
  checked (a := 2) (fs := [(2, 1), (241, 1), (569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert241, List.forall_mem_cons.mpr ⟨cert569, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert279203 : Nat.Prime 279203 :=
  checked (a := 2) (fs := [(2, 1), (7, 3), (11, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert280673 : Nat.Prime 280673 :=
  checked (a := 3) (fs := [(2, 5), (7, 2), (179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert281641 : Nat.Prime 281641 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (5, 1), (2347, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2347, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert285611 : Nat.Prime 285611 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (13, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert293603 : Nat.Prime 293603 :=
  checked (a := 2) (fs := [(2, 1), (146801, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert146801, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert311713 : Nat.Prime 311713 :=
  checked (a := 7) (fs := [(2, 5), (3, 1), (17, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert314599 : Nat.Prime 314599 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (52433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert52433, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert318949 : Nat.Prime 318949 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (3797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3797, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert322571 : Nat.Prime 322571 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (32257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert32257, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert323699 : Nat.Prime 323699 :=
  checked (a := 2) (fs := [(2, 1), (29, 1), (5581, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert5581, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert324697 : Nat.Prime 324697 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (83, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert337837 : Nat.Prime 337837 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (47, 1), (599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert354257 : Nat.Prime 354257 :=
  checked (a := 5) (fs := [(2, 4), (7, 1), (3163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3163, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert356113 : Nat.Prime 356113 :=
  checked (a := 5) (fs := [(2, 4), (3, 2), (2473, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2473, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert361069 : Nat.Prime 361069 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (30089, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert30089, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert369181 : Nat.Prime 369181 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1), (7, 1), (293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert372271 : Nat.Prime 372271 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (12409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert12409, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert372751 : Nat.Prime 372751 :=
  checked (a := 11) (fs := [(2, 1), (3, 1), (5, 3), (7, 1), (71, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert384509 : Nat.Prime 384509 :=
  checked (a := 2) (fs := [(2, 2), (97, 1), (991, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert991, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert392053 : Nat.Prime 392053 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (37, 1), (883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert883, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert399071 : Nat.Prime 399071 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (5701, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert5701, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert408209 : Nat.Prime 408209 :=
  checked (a := 3) (fs := [(2, 4), (31, 1), (823, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert823, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert415687 : Nat.Prime 415687 :=
  checked (a := 10) (fs := [(2, 1), (3, 1), (29, 1), (2389, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert2389, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert417311 : Nat.Prime 417311 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (29, 1), (1439, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert1439, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert431287 : Nat.Prime 431287 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (71881, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71881, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert441971 : Nat.Prime 441971 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (193, 1), (229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_cons.mpr ⟨cert229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert448531 : Nat.Prime 448531 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (14951, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert14951, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert457307 : Nat.Prime 457307 :=
  checked (a := 2) (fs := [(2, 1), (137, 1), (1669, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert1669, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert464803 : Nat.Prime 464803 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (13, 1), (59, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert473867 : Nat.Prime 473867 :=
  checked (a := 5) (fs := [(2, 1), (31, 1), (7643, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert7643, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert493523 : Nat.Prime 493523 :=
  checked (a := 5) (fs := [(2, 1), (29, 1), (67, 1), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert497069 : Nat.Prime 497069 :=
  checked (a := 2) (fs := [(2, 2), (11, 2), (13, 1), (79, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert540149 : Nat.Prime 540149 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (101, 1), (191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert541301 : Nat.Prime 541301 :=
  checked (a := 3) (fs := [(2, 2), (5, 2), (5413, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert5413, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert548519 : Nat.Prime 548519 :=
  checked (a := 11) (fs := [(2, 1), (274259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert274259, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert549551 : Nat.Prime 549551 :=
  checked (a := 7) (fs := [(2, 1), (5, 2), (29, 1), (379, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert554383 : Nat.Prime 554383 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (19, 1), (1621, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert1621, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert560767 : Nat.Prime 560767 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (19, 1), (4919, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert4919, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert568133 : Nat.Prime 568133 :=
  checked (a := 2) (fs := [(2, 2), (173, 1), (821, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert821, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert568241 : Nat.Prime 568241 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (7103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7103, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert571223 : Nat.Prime 571223 :=
  checked (a := 5) (fs := [(2, 1), (285611, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert285611, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert574789 : Nat.Prime 574789 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (2521, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert2521, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert583603 : Nat.Prime 583603 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (23, 1), (4229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert4229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert586129 : Nat.Prime 586129 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (12211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert12211, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert589877 : Nat.Prime 589877 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (21067, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert21067, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert591193 : Nat.Prime 591193 :=
  checked (a := 13) (fs := [(2, 3), (3, 3), (7, 1), (17, 1), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert594667 : Nat.Prime 594667 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (33037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert33037, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert595981 : Nat.Prime 595981 :=
  checked (a := 14) (fs := [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert607627 : Nat.Prime 607627 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (33757, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert33757, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert622301 : Nat.Prime 622301 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (7, 2), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert645901 : Nat.Prime 645901 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 2), (2153, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2153, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert649577 : Nat.Prime 649577 :=
  checked (a := 3) (fs := [(2, 3), (81197, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert81197, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert668303 : Nat.Prime 668303 :=
  checked (a := 5) (fs := [(2, 1), (389, 1), (859, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert389, List.forall_mem_cons.mpr ⟨cert859, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert675979 : Nat.Prime 675979 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (112663, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert112663, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert701227 : Nat.Prime 701227 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (163, 1), (239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert703301 : Nat.Prime 703301 :=
  checked (a := 3) (fs := [(2, 2), (5, 2), (13, 1), (541, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert541, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert759637 : Nat.Prime 759637 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (21101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert21101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert769019 : Nat.Prime 769019 :=
  checked (a := 2) (fs := [(2, 1), (384509, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert384509, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert779657 : Nat.Prime 779657 :=
  checked (a := 3) (fs := [(2, 3), (41, 1), (2377, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert2377, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert787883 : Nat.Prime 787883 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (23173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23173, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert793333 : Nat.Prime 793333 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (22037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert22037, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert798143 : Nat.Prime 798143 :=
  checked (a := 5) (fs := [(2, 1), (399071, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert399071, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert825763 : Nat.Prime 825763 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (19661, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19661, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert842021 : Nat.Prime 842021 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (42101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert42101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert883241 : Nat.Prime 883241 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (71, 1), (311, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert311, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert889597 : Nat.Prime 889597 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (8237, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert8237, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert891439 : Nat.Prime 891439 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (148573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert148573, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert899893 : Nat.Prime 899893 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (7, 1), (3571, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3571, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert908471 : Nat.Prime 908471 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (90847, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert90847, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert917687 : Nat.Prime 917687 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (59, 1), (101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert922513 : Nat.Prime 922513 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (19219, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19219, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert949307 : Nat.Prime 949307 :=
  checked (a := 2) (fs := [(2, 1), (47, 1), (10099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert10099, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1032763 : Nat.Prime 1032763 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (172127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert172127, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1068497 : Nat.Prime 1068497 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (13, 1), (467, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert467, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1074929 : Nat.Prime 1074929 :=
  checked (a := 6) (fs := [(2, 4), (23, 2), (127, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1083211 : Nat.Prime 1083211 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (36107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert36107, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1086179 : Nat.Prime 1086179 :=
  checked (a := 6) (fs := [(2, 1), (31, 1), (17519, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert17519, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1099103 : Nat.Prime 1099103 :=
  checked (a := 5) (fs := [(2, 1), (549551, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert549551, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1155211 : Nat.Prime 1155211 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (5501, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert5501, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1167233 : Nat.Prime 1167233 :=
  checked (a := 3) (fs := [(2, 7), (11, 1), (829, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert829, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1190807 : Nat.Prime 1190807 :=
  checked (a := 5) (fs := [(2, 1), (19, 1), (31337, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert31337, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1194103 : Nat.Prime 1194103 :=
  checked (a := 6) (fs := [(2, 1), (3, 8), (7, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1217933 : Nat.Prime 1217933 :=
  checked (a := 2) (fs := [(2, 2), (43, 1), (73, 1), (97, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1248041 : Nat.Prime 1248041 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (41, 1), (761, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert761, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1298789 : Nat.Prime 1298789 :=
  checked (a := 2) (fs := [(2, 2), (324697, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert324697, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1306169 : Nat.Prime 1306169 :=
  checked (a := 3) (fs := [(2, 3), (43, 1), (3797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert3797, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1332517 : Nat.Prime 1332517 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (111043, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert111043, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1385603 : Nat.Prime 1385603 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (83, 1), (491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert491, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1419263 : Nat.Prime 1419263 :=
  checked (a := 5) (fs := [(2, 1), (13, 3), (17, 1), (19, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1420921 : Nat.Prime 1420921 :=
  checked (a := 7) (fs := [(2, 3), (3, 2), (5, 1), (3947, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3947, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1480571 : Nat.Prime 1480571 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (7, 1), (13, 1), (1627, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert1627, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1518623 : Nat.Prime 1518623 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (67, 1), (1619, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert1619, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1549921 : Nat.Prime 1549921 :=
  checked (a := 17) (fs := [(2, 5), (3, 1), (5, 1), (3229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1566793 : Nat.Prime 1566793 :=
  checked (a := 5) (fs := [(2, 3), (3, 2), (47, 1), (463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert463, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1568213 : Nat.Prime 1568213 :=
  checked (a := 2) (fs := [(2, 2), (392053, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert392053, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1575767 : Nat.Prime 1575767 :=
  checked (a := 5) (fs := [(2, 1), (787883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert787883, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1591511 : Nat.Prime 1591511 :=
  checked (a := 22) (fs := [(2, 1), (5, 1), (167, 1), (953, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_cons.mpr ⟨cert953, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1601441 : Nat.Prime 1601441 :=
  checked (a := 3) (fs := [(2, 5), (5, 1), (10009, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert10009, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1675607 : Nat.Prime 1675607 :=
  checked (a := 5) (fs := [(2, 1), (307, 1), (2729, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert307, List.forall_mem_cons.mpr ⟨cert2729, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1692839 : Nat.Prime 1692839 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (120917, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert120917, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1776097 : Nat.Prime 1776097 :=
  checked (a := 5) (fs := [(2, 5), (3, 2), (7, 1), (881, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert881, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1781743 : Nat.Prime 1781743 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (149, 1), (1993, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_cons.mpr ⟨cert1993, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1783723 : Nat.Prime 1783723 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (271, 1), (1097, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_cons.mpr ⟨cert1097, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1787923 : Nat.Prime 1787923 :=
  checked (a := 7) (fs := [(2, 1), (3, 2), (71, 1), (1399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert1399, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1803077 : Nat.Prime 1803077 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (43, 1), (953, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert953, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1851973 : Nat.Prime 1851973 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (157, 1), (983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_cons.mpr ⟨cert983, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1893391 : Nat.Prime 1893391 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (63113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert63113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1951529 : Nat.Prime 1951529 :=
  checked (a := 3) (fs := [(2, 3), (19, 1), (37, 1), (347, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert347, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1954613 : Nat.Prime 1954613 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (31, 1), (1433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert1433, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1958837 : Nat.Prime 1958837 :=
  checked (a := 2) (fs := [(2, 2), (11, 1), (44519, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert44519, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2091797 : Nat.Prime 2091797 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (74707, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert74707, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2112569 : Nat.Prime 2112569 :=
  checked (a := 3) (fs := [(2, 3), (264071, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert264071, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2149859 : Nat.Prime 2149859 :=
  checked (a := 2) (fs := [(2, 1), (1074929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1074929, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2169499 : Nat.Prime 2169499 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (23, 1), (79, 1), (199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2286671 : Nat.Prime 2286671 :=
  checked (a := 21) (fs := [(2, 1), (5, 1), (17, 1), (13451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert13451, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2293121 : Nat.Prime 2293121 :=
  checked (a := 3) (fs := [(2, 7), (5, 1), (3583, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3583, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2307059 : Nat.Prime 2307059 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (89, 1), (997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert997, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2395117 : Nat.Prime 2395117 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (67, 1), (331, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert331, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2409377 : Nat.Prime 2409377 :=
  checked (a := 3) (fs := [(2, 5), (17, 1), (43, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2410273 : Nat.Prime 2410273 :=
  checked (a := 10) (fs := [(2, 5), (3, 2), (8369, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert8369, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2526077 : Nat.Prime 2526077 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (90217, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert90217, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2547949 : Nat.Prime 2547949 :=
  checked (a := 11) (fs := [(2, 2), (3, 1), (13, 1), (16333, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert16333, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2554843 : Nat.Prime 2554843 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (29, 1), (14683, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert14683, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2566931 : Nat.Prime 2566931 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (107, 1), (2399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert2399, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2634967 : Nat.Prime 2634967 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (17, 1), (79, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2664967 : Nat.Prime 2664967 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (541, 1), (821, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert541, List.forall_mem_cons.mpr ⟨cert821, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2703401 : Nat.Prime 2703401 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (7, 1), (1931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1931, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2717291 : Nat.Prime 2717291 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (271729, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert271729, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2817557 : Nat.Prime 2817557 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (47, 1), (2141, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert2141, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2880443 : Nat.Prime 2880443 :=
  checked (a := 2) (fs := [(2, 1), (47, 1), (30643, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert30643, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2937677 : Nat.Prime 2937677 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (104917, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert104917, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert2962207 : Nat.Prime 2962207 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (13, 1), (12659, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert12659, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3037247 : Nat.Prime 3037247 :=
  checked (a := 5) (fs := [(2, 1), (1518623, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1518623, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3111973 : Nat.Prime 3111973 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (13649, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert13649, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3131087 : Nat.Prime 3131087 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (19, 1), (79, 1), (149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3189491 : Nat.Prime 3189491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (318949, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert318949, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3190183 : Nat.Prime 3190183 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (137, 1), (3881, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert3881, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3196163 : Nat.Prime 3196163 :=
  checked (a := 2) (fs := [(2, 1), (31, 1), (51551, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert51551, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3202883 : Nat.Prime 3202883 :=
  checked (a := 2) (fs := [(2, 1), (1601441, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1601441, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert3249641 : Nat.Prime 3249641 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (137, 1), (593, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert593, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3316451 : Nat.Prime 3316451 :=
  checked (a := 6) (fs := [(2, 1), (5, 2), (19, 1), (3491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert3491, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3318389 : Nat.Prime 3318389 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (47, 1), (929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert929, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3326299 : Nat.Prime 3326299 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (554383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert554383, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3427339 : Nat.Prime 3427339 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (571223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert571223, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3454993 : Nat.Prime 3454993 :=
  checked (a := 5) (fs := [(2, 4), (3, 2), (23993, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23993, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3571987 : Nat.Prime 3571987 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (11, 1), (54121, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert54121, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3612277 : Nat.Prime 3612277 :=
  checked (a := 2) (fs := [(2, 2), (3, 4), (11149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11149, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3662719 : Nat.Prime 3662719 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (149, 1), (241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_cons.mpr ⟨cert241, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3789119 : Nat.Prime 3789119 :=
  checked (a := 11) (fs := [(2, 1), (67, 1), (28277, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert28277, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3922577 : Nat.Prime 3922577 :=
  checked (a := 3) (fs := [(2, 4), (7, 1), (35023, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert35023, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4214627 : Nat.Prime 4214627 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (173, 1), (937, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert937, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4293559 : Nat.Prime 4293559 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (238531, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert238531, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4354711 : Nat.Prime 4354711 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (379, 1), (383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_cons.mpr ⟨cert383, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert4441721 : Nat.Prime 4441721 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (111043, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert111043, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4547467 : Nat.Prime 4547467 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1), (193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert4725293 : Nat.Prime 4725293 :=
  checked (a := 2) (fs := [(2, 2), (11, 2), (13, 1), (751, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert751, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert4800683 : Nat.Prime 4800683 :=
  checked (a := 2) (fs := [(2, 1), (193, 1), (12437, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_cons.mpr ⟨cert12437, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5257531 : Nat.Prime 5257531 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (58417, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert58417, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5668489 : Nat.Prime 5668489 :=
  checked (a := 13) (fs := [(2, 3), (3, 3), (7, 1), (23, 1), (163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert5675723 : Nat.Prime 5675723 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (17, 1), (12841, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert12841, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5911931 : Nat.Prime 5911931 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (591193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert591193, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5964017 : Nat.Prime 5964017 :=
  checked (a := 3) (fs := [(2, 4), (372751, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert372751, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6210097 : Nat.Prime 6210097 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (67, 1), (1931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert1931, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6210821 : Nat.Prime 6210821 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (7, 1), (11, 1), (37, 1), (109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert6636779 : Nat.Prime 6636779 :=
  checked (a := 2) (fs := [(2, 1), (3318389, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3318389, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6665947 : Nat.Prime 6665947 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (7, 1), (43, 1), (3691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert3691, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert6910291 : Nat.Prime 6910291 :=
  checked (a := 11) (fs := [(2, 1), (3, 2), (5, 1), (76781, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert76781, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6921179 : Nat.Prime 6921179 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (314599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert314599, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6942491 : Nat.Prime 6942491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (173, 1), (4013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert4013, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7043783 : Nat.Prime 7043783 :=
  checked (a := 5) (fs := [(2, 1), (1231, 1), (2861, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1231, List.forall_mem_cons.mpr ⟨cert2861, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert7311701 : Nat.Prime 7311701 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (11, 1), (17, 2), (23, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert7330121 : Nat.Prime 7330121 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (7, 1), (47, 1), (557, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert557, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert7409543 : Nat.Prime 7409543 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (23, 1), (23011, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert23011, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7425463 : Nat.Prime 7425463 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (112507, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert112507, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7459261 : Nat.Prime 7459261 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (5, 1), (17, 1), (71, 1), (103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert7578239 : Nat.Prime 7578239 :=
  checked (a := 7) (fs := [(2, 1), (3789119, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3789119, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert8171131 : Nat.Prime 8171131 :=
  checked (a := 10) (fs := [(2, 1), (3, 1), (5, 1), (11, 2), (2251, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert2251, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert8313619 : Nat.Prime 8313619 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1385603, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1385603, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8456033 : Nat.Prime 8456033 :=
  checked (a := 3) (fs := [(2, 5), (13, 1), (20327, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert20327, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8528209 : Nat.Prime 8528209 :=
  checked (a := 11) (fs := [(2, 4), (3, 1), (13, 1), (79, 1), (173, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert8751101 : Nat.Prime 8751101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (87511, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert87511, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8776121 : Nat.Prime 8776121 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (151, 1), (1453, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert1453, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8871587 : Nat.Prime 8871587 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (311, 1), (839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert311, List.forall_mem_cons.mpr ⟨cert839, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9246403 : Nat.Prime 9246403 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (11, 1), (17, 1), (41, 1), (67, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert9450587 : Nat.Prime 9450587 :=
  checked (a := 2) (fs := [(2, 1), (4725293, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4725293, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert9601367 : Nat.Prime 9601367 :=
  checked (a := 5) (fs := [(2, 1), (4800683, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4800683, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert9748927 : Nat.Prime 9748927 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (11, 1), (53, 1), (929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert929, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert10014517 : Nat.Prime 10014517 :=
  checked (a := 2) (fs := [(2, 2), (3, 5), (10303, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert10303, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10818463 : Nat.Prime 10818463 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1803077, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1803077, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11332877 : Nat.Prime 11332877 :=
  checked (a := 2) (fs := [(2, 2), (1181, 1), (2399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1181, List.forall_mem_cons.mpr ⟨cert2399, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11362753 : Nat.Prime 11362753 :=
  checked (a := 7) (fs := [(2, 6), (3, 2), (19727, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19727, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11486459 : Nat.Prime 11486459 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (337837, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert337837, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11727679 : Nat.Prime 11727679 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1954613, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1954613, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert11869421 : Nat.Prime 11869421 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (127, 1), (4673, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_cons.mpr ⟨cert4673, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11880997 : Nat.Prime 11880997 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (37, 1), (26759, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert26759, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12361021 : Nat.Prime 12361021 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (1549, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert1549, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert12690589 : Nat.Prime 12690589 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (173, 1), (6113, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert6113, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert12760733 : Nat.Prime 12760733 :=
  checked (a := 2) (fs := [(2, 2), (3190183, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3190183, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert13111583 : Nat.Prime 13111583 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (595981, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert595981, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert13154767 : Nat.Prime 13154767 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (1451, 1), (1511, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1451, List.forall_mem_cons.mpr ⟨cert1511, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13325171 : Nat.Prime 13325171 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (1332517, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1332517, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14276567 : Nat.Prime 14276567 :=
  checked (a := 5) (fs := [(2, 1), (17, 1), (599, 1), (701, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_cons.mpr ⟨cert701, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert14430001 : Nat.Prime 14430001 :=
  checked (a := 17) (fs := [(2, 4), (3, 1), (5, 4), (13, 1), (37, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert14466281 : Nat.Prime 14466281 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (503, 1), (719, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert503, List.forall_mem_cons.mpr ⟨cert719, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert15151439 : Nat.Prime 15151439 :=
  checked (a := 7) (fs := [(2, 1), (881, 1), (8599, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert881, List.forall_mem_cons.mpr ⟨cert8599, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert15648179 : Nat.Prime 15648179 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (13, 1), (127, 1), (677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_cons.mpr ⟨cert677, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert16671299 : Nat.Prime 16671299 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (1190807, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1190807, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert17051063 : Nat.Prime 17051063 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (1217933, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1217933, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert17907289 : Nat.Prime 17907289 :=
  checked (a := 37) (fs := [(2, 3), (3, 1), (7, 1), (106591, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert106591, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert17975033 : Nat.Prime 17975033 :=
  checked (a := 3) (fs := [(2, 3), (43, 1), (52253, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert52253, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert19898707 : Nat.Prime 19898707 :=
  checked (a := 17) (fs := [(2, 1), (3, 1), (3316451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3316451, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert20763541 : Nat.Prime 20763541 :=
  checked (a := 6) (fs := [(2, 2), (3, 4), (5, 1), (7, 1), (1831, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1831, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert22150861 : Nat.Prime 22150861 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (369181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert369181, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert22734737 : Nat.Prime 22734737 :=
  checked (a := 3) (fs := [(2, 4), (1420921, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1420921, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert23951171 : Nat.Prime 23951171 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (2395117, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2395117, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert26975537 : Nat.Prime 26975537 :=
  checked (a := 3) (fs := [(2, 4), (7, 1), (240853, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert240853, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert27644711 : Nat.Prime 27644711 :=
  checked (a := 29) (fs := [(2, 1), (5, 1), (101, 2), (271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert28455221 : Nat.Prime 28455221 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (37, 1), (38453, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert38453, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert29246797 : Nat.Prime 29246797 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (241, 1), (3371, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert241, List.forall_mem_cons.mpr ⟨cert3371, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert29701853 : Nat.Prime 29701853 :=
  checked (a := 2) (fs := [(2, 2), (7425463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7425463, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert29946229 : Nat.Prime 29946229 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (97, 1), (1979, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert1979, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert31787317 : Nat.Prime 31787317 :=
  checked (a := 5) (fs := [(2, 2), (3, 6), (11, 1), (991, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert991, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert32714977 : Nat.Prime 32714977 :=
  checked (a := 5) (fs := [(2, 5), (3, 1), (7, 1), (89, 1), (547, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert547, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert34057949 : Nat.Prime 34057949 :=
  checked (a := 2) (fs := [(2, 2), (29, 1), (293603, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert293603, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert34060183 : Nat.Prime 34060183 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (283, 1), (1543, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert283, List.forall_mem_cons.mpr ⟨cert1543, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert39043453 : Nat.Prime 39043453 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (464803, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert464803, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert39216791 : Nat.Prime 39216791 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (17, 1), (197, 1), (1171, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert197, List.forall_mem_cons.mpr ⟨cert1171, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert39838709 : Nat.Prime 39838709 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (13, 2), (8419, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert8419, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert39975553 : Nat.Prime 39975553 :=
  checked (a := 5) (fs := [(2, 7), (3, 3), (43, 1), (269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert269, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert41513089 : Nat.Prime 41513089 :=
  checked (a := 11) (fs := [(2, 7), (3, 1), (108107, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert108107, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert44267023 : Nat.Prime 44267023 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (37, 1), (66467, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert66467, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert44447353 : Nat.Prime 44447353 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (1851973, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1851973, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert46349827 : Nat.Prime 46349827 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (37, 1), (281, 1), (743, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert281, List.forall_mem_cons.mpr ⟨cert743, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert48421621 : Nat.Prime 48421621 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (5, 1), (13, 1), (20693, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert20693, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert53831303 : Nat.Prime 53831303 :=
  checked (a := 7) (fs := [(2, 1), (7, 2), (103, 1), (5333, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_cons.mpr ⟨cert5333, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert53978381 : Nat.Prime 53978381 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (53, 1), (50923, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert50923, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert54381599 : Nat.Prime 54381599 :=
  checked (a := 17) (fs := [(2, 1), (59, 1), (71, 1), (6491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert6491, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert54515303 : Nat.Prime 54515303 :=
  checked (a := 5) (fs := [(2, 1), (29, 2), (32411, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert32411, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert56474443 : Nat.Prime 56474443 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (17, 1), (61519, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert61519, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert56910443 : Nat.Prime 56910443 :=
  checked (a := 2) (fs := [(2, 1), (28455221, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert28455221, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert57332413 : Nat.Prime 57332413 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (131, 1), (12157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert12157, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert60517357 : Nat.Prime 60517357 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (19, 1), (265427, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert265427, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert60985499 : Nat.Prime 60985499 :=
  checked (a := 2) (fs := [(2, 1), (7, 2), (622301, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert622301, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert62290633 : Nat.Prime 62290633 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (257, 1), (10099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_cons.mpr ⟨cert10099, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert65805307 : Nat.Prime 65805307 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (1566793, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1566793, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert68176519 : Nat.Prime 68176519 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11362753, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11362753, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert68204249 : Nat.Prime 68204249 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (1217933, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1217933, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert70716901 : Nat.Prime 70716901 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 2), (235723, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert235723, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert71306441 : Nat.Prime 71306441 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (23, 1), (179, 1), (433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert179, List.forall_mem_cons.mpr ⟨cert433, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert71688157 : Nat.Prime 71688157 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (151, 1), (39563, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert39563, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert74663587 : Nat.Prime 74663587 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (181, 1), (7639, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_cons.mpr ⟨cert7639, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert80083541 : Nat.Prime 80083541 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (31, 1), (37, 1), (3491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert3491, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert81839803 : Nat.Prime 81839803 :=
  checked (a := 11) (fs := [(2, 1), (3, 1), (11, 2), (17, 1), (19, 1), (349, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert349, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert87740407 : Nat.Prime 87740407 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (13, 2), (28843, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert28843, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert89511133 : Nat.Prime 89511133 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7459261, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7459261, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert96703501 : Nat.Prime 96703501 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 3), (23, 1), (2803, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert2803, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert98462141 : Nat.Prime 98462141 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (7, 1), (703301, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert703301, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert99652909 : Nat.Prime 99652909 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (167, 1), (49727, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_cons.mpr ⟨cert49727, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert99841169 : Nat.Prime 99841169 :=
  checked (a := 6) (fs := [(2, 4), (7, 1), (891439, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert891439, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert104135953 : Nat.Prime 104135953 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (2169499, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2169499, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert108184631 : Nat.Prime 108184631 :=
  checked (a := 14) (fs := [(2, 1), (5, 1), (10818463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert10818463, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert114212537 : Nat.Prime 114212537 :=
  checked (a := 3) (fs := [(2, 3), (14276567, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert14276567, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert117203659 : Nat.Prime 117203659 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (13, 1), (136601, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert136601, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert119090063 : Nat.Prime 119090063 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (13, 1), (19, 1), (34439, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert34439, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert119926691 : Nat.Prime 119926691 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (13, 1), (922513, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert922513, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert120167549 : Nat.Prime 120167549 :=
  checked (a := 2) (fs := [(2, 2), (23, 1), (1306169, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert1306169, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert136043737 : Nat.Prime 136043737 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (5668489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5668489, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert140356751 : Nat.Prime 140356751 :=
  checked (a := 13) (fs := [(2, 1), (5, 3), (509, 1), (1103, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert509, List.forall_mem_cons.mpr ⟨cert1103, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert163055731 : Nat.Prime 163055731 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (233, 1), (23327, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert233, List.forall_mem_cons.mpr ⟨cert23327, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert165922591 : Nat.Prime 165922591 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (163, 1), (33931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_cons.mpr ⟨cert33931, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert167483843 : Nat.Prime 167483843 :=
  checked (a := 2) (fs := [(2, 1), (47, 1), (1781743, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert1781743, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert171881807 : Nat.Prime 171881807 :=
  checked (a := 5) (fs := [(2, 1), (23, 1), (379, 1), (9859, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_cons.mpr ⟨cert9859, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert171910267 : Nat.Prime 171910267 :=
  checked (a := 11) (fs := [(2, 1), (3, 1), (11, 2), (107, 1), (2213, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert2213, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert175522421 : Nat.Prime 175522421 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (8776121, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert8776121, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert179301931 : Nat.Prime 179301931 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (5, 1), (151, 1), (39581, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert39581, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert180696949 : Nat.Prime 180696949 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1321, 1), (11399, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1321, List.forall_mem_cons.mpr ⟨cert11399, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert186871907 : Nat.Prime 186871907 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (31, 1), (47, 1), (4933, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert4933, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert191559769 : Nat.Prime 191559769 :=
  checked (a := 17) (fs := [(2, 3), (3, 1), (463, 1), (17239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert463, List.forall_mem_cons.mpr ⟨cert17239, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert195986347 : Nat.Prime 195986347 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (43, 1), (759637, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert759637, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert204612757 : Nat.Prime 204612757 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (17051063, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17051063, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert212918089 : Nat.Prime 212918089 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (8871587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert8871587, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert215804297 : Nat.Prime 215804297 :=
  checked (a := 3) (fs := [(2, 3), (26975537, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert26975537, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert236785807 : Nat.Prime 236785807 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13154767, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13154767, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert263221229 : Nat.Prime 263221229 :=
  checked (a := 2) (fs := [(2, 2), (65805307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert65805307, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert272725903 : Nat.Prime 272725903 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (15151439, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert15151439, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert281282557 : Nat.Prime 281282557 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1063, 1), (22051, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1063, List.forall_mem_cons.mpr ⟨cert22051, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert297409361 : Nat.Prime 297409361 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (277, 1), (13421, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert277, List.forall_mem_cons.mpr ⟨cert13421, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert302462981 : Nat.Prime 302462981 :=
  checked (a := 10) (fs := [(2, 2), (5, 1), (17, 1), (889597, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert889597, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert327359213 : Nat.Prime 327359213 :=
  checked (a := 2) (fs := [(2, 2), (81839803, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert81839803, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert331736533 : Nat.Prime 331736533 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (27644711, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert27644711, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert351421897 : Nat.Prime 351421897 :=
  checked (a := 10) (fs := [(2, 3), (3, 1), (7, 1), (2091797, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2091797, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert352139569 : Nat.Prime 352139569 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (11, 1), (23, 1), (107, 1), (271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert359780077 : Nat.Prime 359780077 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (23, 1), (144839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert144839, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert360326933 : Nat.Prime 360326933 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (157, 1), (81967, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_cons.mpr ⟨cert81967, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert369742643 : Nat.Prime 369742643 :=
  checked (a := 2) (fs := [(2, 1), (31, 1), (1637, 1), (3643, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert1637, List.forall_mem_cons.mpr ⟨cert3643, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert421260487 : Nat.Prime 421260487 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (41, 1), (181, 1), (9461, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert181, List.forall_mem_cons.mpr ⟨cert9461, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert427865239 : Nat.Prime 427865239 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (1997, 1), (11903, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1997, List.forall_mem_cons.mpr ⟨cert11903, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert431827049 : Nat.Prime 431827049 :=
  checked (a := 3) (fs := [(2, 3), (53978381, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert53978381, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert472016989 : Nat.Prime 472016989 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (13111583, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13111583, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert474151219 : Nat.Prime 474151219 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (29, 1), (283, 1), (9629, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert283, List.forall_mem_cons.mpr ⟨cert9629, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert480810433 : Nat.Prime 480810433 :=
  checked (a := 5) (fs := [(2, 6), (3, 1), (79, 1), (31699, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert31699, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert508594213 : Nat.Prime 508594213 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (7, 1), (73, 1), (27647, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert27647, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert520123213 : Nat.Prime 520123213 :=
  checked (a := 5) (fs := [(2, 2), (3, 2), (7, 1), (41, 1), (50341, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert50341, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert543276403 : Nat.Prime 543276403 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (37, 1), (701, 1), (3491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert701, List.forall_mem_cons.mpr ⟨cert3491, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert560615723 : Nat.Prime 560615723 :=
  checked (a := 2) (fs := [(2, 1), (8623, 1), (32507, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert8623, List.forall_mem_cons.mpr ⟨cert32507, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert561058529 : Nat.Prime 561058529 :=
  checked (a := 3) (fs := [(2, 5), (37, 1), (473867, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert473867, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert565168421 : Nat.Prime 565168421 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (23, 1), (47, 1), (26141, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert26141, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert600269353 : Nat.Prime 600269353 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (37, 1), (675979, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert675979, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert613838293 : Nat.Prime 613838293 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (2341, 1), (21851, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2341, List.forall_mem_cons.mpr ⟨cert21851, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert655778239 : Nat.Prime 655778239 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (239, 1), (457307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_cons.mpr ⟨cert457307, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert718162673 : Nat.Prime 718162673 :=
  checked (a := 3) (fs := [(2, 4), (23, 1), (1951529, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert1951529, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert756821677 : Nat.Prime 756821677 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (199, 1), (24379, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_cons.mpr ⟨cert24379, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert789663709 : Nat.Prime 789663709 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (7311701, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7311701, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert851672357 : Nat.Prime 851672357 :=
  checked (a := 2) (fs := [(2, 2), (212918089, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert212918089, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert855898037 : Nat.Prime 855898037 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (3793, 1), (8059, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3793, List.forall_mem_cons.mpr ⟨cert8059, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert895111331 : Nat.Prime 895111331 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (89511133, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert89511133, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert940828249 : Nat.Prime 940828249 :=
  checked (a := 17) (fs := [(2, 3), (3, 2), (23, 1), (568133, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert568133, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert989307017 : Nat.Prime 989307017 :=
  checked (a := 3) (fs := [(2, 3), (1453, 1), (85109, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1453, List.forall_mem_cons.mpr ⟨cert85109, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1069034947 : Nat.Prime 1069034947 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (29, 1), (127, 1), (6911, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_cons.mpr ⟨cert6911, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1079340313 : Nat.Prime 1079340313 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (617, 1), (72889, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert617, List.forall_mem_cons.mpr ⟨cert72889, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1111227941 : Nat.Prime 1111227941 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (199, 1), (279203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert199, List.forall_mem_cons.mpr ⟨cert279203, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1264478321 : Nat.Prime 1264478321 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (7, 2), (322571, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert322571, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1436325347 : Nat.Prime 1436325347 :=
  checked (a := 2) (fs := [(2, 1), (718162673, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert718162673, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert1550143961 : Nat.Prime 1550143961 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (29, 1), (101, 2), (131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1649910203 : Nat.Prime 1649910203 :=
  checked (a := 2) (fs := [(2, 1), (661, 1), (1248041, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert661, List.forall_mem_cons.mpr ⟨cert1248041, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1681847191 : Nat.Prime 1681847191 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (673, 1), (27767, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert673, List.forall_mem_cons.mpr ⟨cert27767, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1841514887 : Nat.Prime 1841514887 :=
  checked (a := 5) (fs := [(2, 1), (31, 1), (29701853, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert29701853, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1862911441 : Nat.Prime 1862911441 :=
  checked (a := 7) (fs := [(2, 4), (3, 3), (5, 1), (13, 1), (66343, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert66343, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1912342391 : Nat.Prime 1912342391 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (7, 1), (97, 1), (281641, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert281641, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1935627979 : Nat.Prime 1935627979 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (47, 1), (1097, 1), (6257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert1097, List.forall_mem_cons.mpr ⟨cert6257, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2034376853 : Nat.Prime 2034376853 :=
  checked (a := 2) (fs := [(2, 2), (508594213, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert508594213, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert2063522999 : Nat.Prime 2063522999 :=
  checked (a := 13) (fs := [(2, 1), (31, 1), (811, 1), (41039, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert811, List.forall_mem_cons.mpr ⟨cert41039, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2141425747 : Nat.Prime 2141425747 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (71, 1), (1675607, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert1675607, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2190745061 : Nat.Prime 2190745061 :=
  checked (a := 10) (fs := [(2, 2), (5, 1), (7, 1), (15648179, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert15648179, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2215277593 : Nat.Prime 2215277593 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (11, 1), (191, 1), (43933, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_cons.mpr ⟨cert43933, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2368991137 : Nat.Prime 2368991137 :=
  checked (a := 5) (fs := [(2, 5), (3, 1), (19, 1), (1298789, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert1298789, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2875957309 : Nat.Prime 2875957309 :=
  checked (a := 6) (fs := [(2, 2), (3, 2), (7, 1), (2861, 1), (3989, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2861, List.forall_mem_cons.mpr ⟨cert3989, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3238020943 : Nat.Prime 3238020943 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (41513089, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert41513089, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3351204803 : Nat.Prime 3351204803 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (3697, 1), (41203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert3697, List.forall_mem_cons.mpr ⟨cert41203, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3577628323 : Nat.Prime 3577628323 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (6983, 1), (28463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert6983, List.forall_mem_cons.mpr ⟨cert28463, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3591483409 : Nat.Prime 3591483409 :=
  checked (a := 7) (fs := [(2, 4), (3, 3), (8313619, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert8313619, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3763312997 : Nat.Prime 3763312997 :=
  checked (a := 2) (fs := [(2, 2), (940828249, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert940828249, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert4031833699 : Nat.Prime 4031833699 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (74663587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert74663587, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4703672329 : Nat.Prime 4703672329 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (195986347, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert195986347, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4763648947 : Nat.Prime 4763648947 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (67, 1), (1692839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert1692839, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert4821847021 : Nat.Prime 4821847021 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (5, 1), (17, 1), (1575767, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert1575767, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert4865343667 : Nat.Prime 4865343667 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (3931, 1), (206281, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3931, List.forall_mem_cons.mpr ⟨cert206281, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5045541577 : Nat.Prime 5045541577 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (1093, 1), (192343, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1093, List.forall_mem_cons.mpr ⟨cert192343, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5174118403 : Nat.Prime 5174118403 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (17, 1), (263, 1), (192877, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert263, List.forall_mem_cons.mpr ⟨cert192877, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert5235760757 : Nat.Prime 5235760757 :=
  checked (a := 2) (fs := [(2, 2), (23, 1), (56910443, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert56910443, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert5524544681 : Nat.Prime 5524544681 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (1481, 1), (93257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1481, List.forall_mem_cons.mpr ⟨cert93257, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5547707593 : Nat.Prime 5547707593 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (7, 1), (137, 1), (241037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert241037, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert5685506963 : Nat.Prime 5685506963 :=
  checked (a := 2) (fs := [(2, 1), (17, 1), (10247, 1), (16319, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert10247, List.forall_mem_cons.mpr ⟨cert16319, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert6089734789 : Nat.Prime 6089734789 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (67, 1), (1291, 1), (5867, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert1291, List.forall_mem_cons.mpr ⟨cert5867, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert6669851999 : Nat.Prime 6669851999 :=
  checked (a := 13) (fs := [(2, 1), (19, 1), (175522421, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert175522421, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert6740167793 : Nat.Prime 6740167793 :=
  checked (a := 3) (fs := [(2, 4), (421260487, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert421260487, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert6847184297 : Nat.Prime 6847184297 :=
  checked (a := 3) (fs := [(2, 3), (855898037, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert855898037, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert7106973469 : Nat.Prime 7106973469 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (37, 1), (2286671, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert2286671, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert8292351077 : Nat.Prime 8292351077 :=
  checked (a := 2) (fs := [(2, 2), (31, 1), (89, 1), (263, 1), (2857, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert263, List.forall_mem_cons.mpr ⟨cert2857, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert8453888357 : Nat.Prime 8453888357 :=
  checked (a := 2) (fs := [(2, 2), (31, 1), (68176519, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert68176519, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert8697064223 : Nat.Prime 8697064223 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (56474443, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert56474443, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert9714062893 : Nat.Prime 9714062893 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (1831, 1), (23269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert1831, List.forall_mem_cons.mpr ⟨cert23269, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert9816439849 : Nat.Prime 9816439849 :=
  checked (a := 7) (fs := [(2, 3), (3, 1), (257, 1), (1591511, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_cons.mpr ⟨cert1591511, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert10232390393 : Nat.Prime 10232390393 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (29, 1), (383, 1), (16451, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert383, List.forall_mem_cons.mpr ⟨cert16451, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert10760364817 : Nat.Prime 10760364817 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (1249, 1), (179483, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1249, List.forall_mem_cons.mpr ⟨cert179483, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert10833863039 : Nat.Prime 10833863039 :=
  checked (a := 19) (fs := [(2, 1), (619, 1), (8751101, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert619, List.forall_mem_cons.mpr ⟨cert8751101, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert10928320757 : Nat.Prime 10928320757 :=
  checked (a := 2) (fs := [(2, 2), (31, 1), (3823, 1), (23053, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert3823, List.forall_mem_cons.mpr ⟨cert23053, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11122651571 : Nat.Prime 11122651571 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (73, 1), (1399, 1), (10891, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert1399, List.forall_mem_cons.mpr ⟨cert10891, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert11738757169 : Nat.Prime 11738757169 :=
  checked (a := 7) (fs := [(2, 4), (3, 4), (71, 1), (193, 1), (661, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_cons.mpr ⟨cert661, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert12608241421 : Nat.Prime 12608241421 :=
  checked (a := 7) (fs := [(2, 2), (3, 1), (5, 1), (17, 1), (12361021, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert12361021, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert14211680291 : Nat.Prime 14211680291 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (331, 1), (4293559, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert331, List.forall_mem_cons.mpr ⟨cert4293559, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert14518223089 : Nat.Prime 14518223089 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (302462981, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert302462981, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert14812442899 : Nat.Prime 14812442899 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (2953, 1), (76001, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert2953, List.forall_mem_cons.mpr ⟨cert76001, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert14941661983 : Nat.Prime 14941661983 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1), (191559769, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert191559769, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert15136624739 : Nat.Prime 15136624739 :=
  checked (a := 2) (fs := [(2, 1), (211, 1), (421, 1), (85199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert211, List.forall_mem_cons.mpr ⟨cert421, List.forall_mem_cons.mpr ⟨cert85199, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert15823920031 : Nat.Prime 15823920031 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (5, 1), (1223, 1), (431287, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1223, List.forall_mem_cons.mpr ⟨cert431287, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert16573634053 : Nat.Prime 16573634053 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (2273, 1), (607627, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2273, List.forall_mem_cons.mpr ⟨cert607627, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert18007815733 : Nat.Prime 18007815733 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (3019, 1), (497069, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3019, List.forall_mem_cons.mpr ⟨cert497069, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert19641161831 : Nat.Prime 19641161831 :=
  checked (a := 13) (fs := [(2, 1), (5, 1), (2069, 1), (949307, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2069, List.forall_mem_cons.mpr ⟨cert949307, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert21320920421 : Nat.Prime 21320920421 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (23, 1), (46349827, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert46349827, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert25648433983 : Nat.Prime 25648433983 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (19, 1), (29, 1), (401, 1), (6449, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert401, List.forall_mem_cons.mpr ⟨cert6449, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert26990412013 : Nat.Prime 26990412013 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (31, 1), (41, 1), (589877, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert589877, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert27443474551 : Nat.Prime 27443474551 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (5, 2), (60985499, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert60985499, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert29142188683 : Nat.Prime 29142188683 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (29, 1), (167483843, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert167483843, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert31414564543 : Nat.Prime 31414564543 :=
  checked (a := 13) (fs := [(2, 1), (3, 1), (5235760757, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5235760757, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert33544411469 : Nat.Prime 33544411469 :=
  checked (a := 2) (fs := [(2, 2), (9319, 1), (899893, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9319, List.forall_mem_cons.mpr ⟨cert899893, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert38417238593 : Nat.Prime 38417238593 :=
  checked (a := 3) (fs := [(2, 6), (600269353, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert600269353, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert38812936049 : Nat.Prime 38812936049 :=
  checked (a := 3) (fs := [(2, 4), (26189, 1), (92627, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert26189, List.forall_mem_cons.mpr ⟨cert92627, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert39799746011 : Nat.Prime 39799746011 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (17, 1), (12451, 1), (18803, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert12451, List.forall_mem_cons.mpr ⟨cert18803, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert43174863871 : Nat.Prime 43174863871 :=
  checked (a := 15) (fs := [(2, 1), (3, 1), (5, 1), (89, 1), (1321, 1), (12241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert1321, List.forall_mem_cons.mpr ⟨cert12241, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert45409874221 : Nat.Prime 45409874221 :=
  checked (a := 7) (fs := [(2, 2), (3, 2), (5, 1), (19, 1), (2549, 1), (5209, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert2549, List.forall_mem_cons.mpr ⟨cert5209, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert49720902163 : Nat.Prime 49720902163 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (83, 1), (99841169, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert99841169, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert59093617013 : Nat.Prime 59093617013 :=
  checked (a := 2) (fs := [(2, 2), (41, 1), (360326933, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert360326933, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert61433034281 : Nat.Prime 61433034281 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (859, 1), (1787923, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert859, List.forall_mem_cons.mpr ⟨cert1787923, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert62089420837 : Nat.Prime 62089420837 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5174118403, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5174118403, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert63962761267 : Nat.Prime 63962761267 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (101, 1), (11727679, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert11727679, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert64965187321 : Nat.Prime 64965187321 :=
  checked (a := 21) (fs := [(2, 3), (3, 1), (5, 1), (11, 1), (347, 1), (141833, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert347, List.forall_mem_cons.mpr ⟨cert141833, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert69468870017 : Nat.Prime 69468870017 :=
  checked (a := 5) (fs := [(2, 7), (7, 1), (13, 1), (5964017, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert5964017, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert72546944233 : Nat.Prime 72546944233 :=
  checked (a := 10) (fs := [(2, 3), (3, 1), (7, 1), (431827049, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert431827049, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert76997394263 : Nat.Prime 76997394263 :=
  checked (a := 5) (fs := [(2, 1), (17, 1), (23, 1), (98462141, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert98462141, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert77993242099 : Nat.Prime 77993242099 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (23, 1), (565168421, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert565168421, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert78048416539 : Nat.Prime 78048416539 :=
  checked (a := 3) (fs := [(2, 1), (3, 4), (5281, 1), (91229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5281, List.forall_mem_cons.mpr ⟨cert91229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert79599492023 : Nat.Prime 79599492023 :=
  checked (a := 5) (fs := [(2, 1), (39799746011, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert39799746011, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert87426566057 : Nat.Prime 87426566057 :=
  checked (a := 3) (fs := [(2, 3), (10928320757, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert10928320757, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert88763321489 : Nat.Prime 88763321489 :=
  checked (a := 3) (fs := [(2, 4), (5547707593, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5547707593, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert100928812441 : Nat.Prime 100928812441 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (19, 1), (44267023, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert44267023, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert113693442329 : Nat.Prime 113693442329 :=
  checked (a := 3) (fs := [(2, 3), (14211680291, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert14211680291, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert136229622677 : Nat.Prime 136229622677 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (4865343667, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert4865343667, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert141366794903 : Nat.Prime 141366794903 :=
  checked (a := 5) (fs := [(2, 1), (3191, 1), (22150861, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3191, List.forall_mem_cons.mpr ⟨cert22150861, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert149162706499 : Nat.Prime 149162706499 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (13, 1), (1912342391, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert1912342391, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert151897323463 : Nat.Prime 151897323463 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (47, 1), (71, 1), (1237, 1), (6133, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert1237, List.forall_mem_cons.mpr ⟨cert6133, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert157468740661 : Nat.Prime 157468740661 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (1759, 1), (2153, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1759, List.forall_mem_cons.mpr ⟨cert2153, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert177749314789 : Nat.Prime 177749314789 :=
  checked (a := 11) (fs := [(2, 2), (3, 1), (14812442899, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert14812442899, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert188594815219 : Nat.Prime 188594815219 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (79, 1), (131, 1), (3037247, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert3037247, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert191888283869 : Nat.Prime 191888283869 :=
  checked (a := 2) (fs := [(2, 2), (47, 1), (383, 1), (2664967, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert383, List.forall_mem_cons.mpr ⟨cert2664967, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert195009534703 : Nat.Prime 195009534703 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (10833863039, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert10833863039, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert205415528911 : Nat.Prime 205415528911 :=
  checked (a := 12) (fs := [(2, 1), (3, 1), (5, 1), (6847184297, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert6847184297, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert219468524021 : Nat.Prime 219468524021 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (23, 1), (8443, 1), (56509, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert8443, List.forall_mem_cons.mpr ⟨cert56509, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert237587069233 : Nat.Prime 237587069233 :=
  checked (a := 5) (fs := [(2, 4), (3, 2), (1649910203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1649910203, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert262279698173 : Nat.Prime 262279698173 :=
  checked (a := 2) (fs := [(2, 2), (116929, 1), (560767, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert116929, List.forall_mem_cons.mpr ⟨cert560767, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert290384195729 : Nat.Prime 290384195729 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (1649910203, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1649910203, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert317064010259 : Nat.Prime 317064010259 :=
  checked (a := 2) (fs := [(2, 1), (193, 1), (379, 1), (653, 1), (3319, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert193, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_cons.mpr ⟨cert653, List.forall_mem_cons.mpr ⟨cert3319, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert392042662261 : Nat.Prime 392042662261 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (12071, 1), (541301, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert12071, List.forall_mem_cons.mpr ⟨cert541301, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert408688868051 : Nat.Prime 408688868051 :=
  checked (a := 2) (fs := [(2, 1), (5, 2), (17, 1), (480810433, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert480810433, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert426483411413 : Nat.Prime 426483411413 :=
  checked (a := 2) (fs := [(2, 2), (479, 1), (1787, 1), (124561, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert479, List.forall_mem_cons.mpr ⟨cert1787, List.forall_mem_cons.mpr ⟨cert124561, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert447488119501 : Nat.Prime 447488119501 :=
  checked (a := 6) (fs := [(2, 2), (3, 1), (5, 3), (37, 1), (127, 1), (63487, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_cons.mpr ⟨cert63487, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert575664851609 : Nat.Prime 575664851609 :=
  checked (a := 15) (fs := [(2, 3), (7, 1), (11, 1), (293, 1), (3189491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert293, List.forall_mem_cons.mpr ⟨cert3189491, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert720585456691 : Nat.Prime 720585456691 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (857, 1), (2547949, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert857, List.forall_mem_cons.mpr ⟨cert2547949, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert732688642403 : Nat.Prime 732688642403 :=
  checked (a := 2) (fs := [(2, 1), (17, 2), (2311, 1), (548519, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert2311, List.forall_mem_cons.mpr ⟨cert548519, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert737196411373 : Nat.Prime 737196411373 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (61433034281, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert61433034281, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert786839094529 : Nat.Prime 786839094529 :=
  checked (a := 7) (fs := [(2, 8), (3, 1), (71, 1), (14430001, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert14430001, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert829339124573 : Nat.Prime 829339124573 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (131, 1), (2887, 1), (78317, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert2887, List.forall_mem_cons.mpr ⟨cert78317, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert890188722257 : Nat.Prime 890188722257 :=
  checked (a := 3) (fs := [(2, 4), (133843, 1), (415687, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert133843, List.forall_mem_cons.mpr ⟨cert415687, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert952192397839 : Nat.Prime 952192397839 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (3313, 1), (4354711, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert3313, List.forall_mem_cons.mpr ⟨cert4354711, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert998122333363 : Nat.Prime 998122333363 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 2), (11, 1), (15173, 1), (20341, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert15173, List.forall_mem_cons.mpr ⟨cert20341, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert1023201700379 : Nat.Prime 1023201700379 :=
  checked (a := 2) (fs := [(2, 1), (11, 1), (13, 1), (3577628323, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert3577628323, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1056579894157 : Nat.Prime 1056579894157 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (89, 1), (989307017, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert989307017, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1226066604179 : Nat.Prime 1226066604179 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (263, 1), (179301931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert263, List.forall_mem_cons.mpr ⟨cert179301931, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert1263248578393 : Nat.Prime 1263248578393 :=
  checked (a := 11) (fs := [(2, 3), (3, 1), (173, 1), (8179, 1), (37199, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert8179, List.forall_mem_cons.mpr ⟨cert37199, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1342464358519 : Nat.Prime 1342464358519 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (107, 1), (11551, 1), (60343, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert11551, List.forall_mem_cons.mpr ⟨cert60343, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert1726994554841 : Nat.Prime 1726994554841 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (43174863871, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43174863871, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert1839099906283 : Nat.Prime 1839099906283 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (829, 1), (369742643, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert829, List.forall_mem_cons.mpr ⟨cert369742643, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2360517283627 : Nat.Prime 2360517283627 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (43, 1), (509, 1), (17975033, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert509, List.forall_mem_cons.mpr ⟨cert17975033, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert2430749662409 : Nat.Prime 2430749662409 :=
  checked (a := 3) (fs := [(2, 3), (163, 1), (599, 1), (3111973, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_cons.mpr ⟨cert599, List.forall_mem_cons.mpr ⟨cert3111973, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert2854054381151 : Nat.Prime 2854054381151 :=
  checked (a := 17) (fs := [(2, 1), (5, 2), (7, 1), (57559, 1), (141671, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert57559, List.forall_mem_cons.mpr ⟨cert141671, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3002248341811 : Nat.Prime 3002248341811 :=
  checked (a := 12) (fs := [(2, 1), (3, 3), (5, 1), (29, 1), (4957, 1), (77351, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert4957, List.forall_mem_cons.mpr ⟨cert77351, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert3477980326627 : Nat.Prime 3477980326627 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13, 1), (379, 1), (39216791, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert379, List.forall_mem_cons.mpr ⟨cert39216791, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert3654397673219 : Nat.Prime 3654397673219 :=
  checked (a := 2) (fs := [(2, 1), (67, 1), (229, 1), (119090063, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert229, List.forall_mem_cons.mpr ⟨cert119090063, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert3678199812557 : Nat.Prime 3678199812557 :=
  checked (a := 2) (fs := [(2, 2), (151, 1), (6089734789, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert6089734789, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert3824037999493 : Nat.Prime 3824037999493 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (421, 1), (39838709, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert421, List.forall_mem_cons.mpr ⟨cert39838709, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert4027393075579 : Nat.Prime 4027393075579 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (47, 1), (17971, 1), (46747, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert17971, List.forall_mem_cons.mpr ⟨cert46747, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert4655663673643 : Nat.Prime 4655663673643 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (461, 1), (561058529, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert461, List.forall_mem_cons.mpr ⟨cert561058529, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert5052994313573 : Nat.Prime 5052994313573 :=
  checked (a := 2) (fs := [(2, 2), (1263248578393, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1263248578393, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert5180983664551 : Nat.Prime 5180983664551 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (59, 1), (2903, 1), (201661, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert2903, List.forall_mem_cons.mpr ⟨cert201661, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert6026676780367 : Nat.Prime 6026676780367 :=
  checked (a := 5) (fs := [(2, 1), (3, 2), (11, 1), (43, 1), (59, 1), (61, 1), (196681, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert196681, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert6849229654541 : Nat.Prime 6849229654541 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (7, 1), (13, 1), (3763312997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert3763312997, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert7081551850897 : Nat.Prime 7081551850897 :=
  checked (a := 11) (fs := [(2, 4), (3, 2), (31729, 1), (1549921, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31729, List.forall_mem_cons.mpr ⟨cert1549921, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert7682900479339 : Nat.Prime 7682900479339 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (17, 1), (10760364817, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert10760364817, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert8331342170119 : Nat.Prime 8331342170119 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (11, 1), (23, 1), (61, 1), (4507, 1), (19963, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert4507, List.forall_mem_cons.mpr ⟨cert19963, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert8372536745621 : Nat.Prime 8372536745621 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (89, 1), (4703672329, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert4703672329, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert8526927904177 : Nat.Prime 8526927904177 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (11, 1), (167, 1), (96703501, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert167, List.forall_mem_cons.mpr ⟨cert96703501, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert10229528493817 : Nat.Prime 10229528493817 :=
  checked (a := 10) (fs := [(2, 3), (3, 1), (229, 1), (14621, 1), (127301, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert229, List.forall_mem_cons.mpr ⟨cert14621, List.forall_mem_cons.mpr ⟨cert127301, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert10564143916229 : Nat.Prime 10564143916229 :=
  checked (a := 10) (fs := [(2, 2), (7, 1), (443, 1), (851672357, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert443, List.forall_mem_cons.mpr ⟨cert851672357, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert11034599437699 : Nat.Prime 11034599437699 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (1839099906283, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1839099906283, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert12082179226867 : Nat.Prime 12082179226867 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (151, 1), (3527, 1), (540149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert3527, List.forall_mem_cons.mpr ⟨cert540149, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert12506278656191 : Nat.Prime 12506278656191 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (11, 1), (113693442329, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert113693442329, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert13698459309083 : Nat.Prime 13698459309083 :=
  checked (a := 2) (fs := [(2, 1), (6849229654541, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert6849229654541, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert15542950993699 : Nat.Prime 15542950993699 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (101, 1), (25648433983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert25648433983, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert19337074495411 : Nat.Prime 19337074495411 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (2141425747, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert2141425747, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert20610046338097 : Nat.Prime 20610046338097 :=
  checked (a := 10) (fs := [(2, 4), (3, 1), (37, 1), (53, 1), (6679, 1), (32783, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert6679, List.forall_mem_cons.mpr ⟨cert32783, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert21244655552723 : Nat.Prime 21244655552723 :=
  checked (a := 2) (fs := [(2, 1), (7, 1), (103, 1), (104009, 1), (141649, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_cons.mpr ⟨cert104009, List.forall_mem_cons.mpr ⟨cert141649, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert22723793757319 : Nat.Prime 22723793757319 :=
  checked (a := 7) (fs := [(2, 1), (3, 1), (19, 1), (107, 1), (1862911441, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert1862911441, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert24404320789627 : Nat.Prime 24404320789627 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (12301, 1), (17911, 1), (18461, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert12301, List.forall_mem_cons.mpr ⟨cert17911, List.forall_mem_cons.mpr ⟨cert18461, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert25012557312383 : Nat.Prime 25012557312383 :=
  checked (a := 5) (fs := [(2, 1), (12506278656191, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert12506278656191, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert33103798313107 : Nat.Prime 33103798313107 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (19, 1), (290384195729, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert290384195729, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert36246537680629 : Nat.Prime 36246537680629 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (31, 1), (61, 1), (107, 1), (347, 1), (3911, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert107, List.forall_mem_cons.mpr ⟨cert347, List.forall_mem_cons.mpr ⟨cert3911, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert40918113975269 : Nat.Prime 40918113975269 :=
  checked (a := 2) (fs := [(2, 2), (10229528493817, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert10229528493817, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert46628852981143 : Nat.Prime 46628852981143 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (43, 1), (18047, 1), (10014517, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert18047, List.forall_mem_cons.mpr ⟨cert10014517, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert63733966658209 : Nat.Prime 63733966658209 :=
  checked (a := 29) (fs := [(2, 5), (3, 2), (7, 1), (11, 1), (337, 1), (8528209, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert337, List.forall_mem_cons.mpr ⟨cert8528209, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert66347677023571 : Nat.Prime 66347677023571 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (737196411373, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert737196411373, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert75925430192473 : Nat.Prime 75925430192473 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (7, 1), (19, 1), (41, 1), (71, 1), (8171131, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert8171131, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert99311394939373 : Nat.Prime 99311394939373 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (7, 2), (11, 1), (307, 1), (16671299, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert307, List.forall_mem_cons.mpr ⟨cert16671299, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert106952985145997 : Nat.Prime 106952985145997 :=
  checked (a := 3) (fs := [(2, 2), (11, 1), (2430749662409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert2430749662409, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert108739613041889 : Nat.Prime 108739613041889 :=
  checked (a := 3) (fs := [(2, 5), (574789, 1), (5911931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert574789, List.forall_mem_cons.mpr ⟨cert5911931, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert122585954625461 : Nat.Prime 122585954625461 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (17, 1), (408209, 1), (883241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert408209, List.forall_mem_cons.mpr ⟨cert883241, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert139119213065081 : Nat.Prime 139119213065081 :=
  checked (a := 6) (fs := [(2, 3), (5, 1), (3477980326627, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3477980326627, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert139886558943449 : Nat.Prime 139886558943449 :=
  checked (a := 3) (fs := [(2, 3), (1367, 1), (5309, 1), (2409377, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1367, List.forall_mem_cons.mpr ⟨cert5309, List.forall_mem_cons.mpr ⟨cert2409377, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert155345942459083 : Nat.Prime 155345942459083 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (3881, 1), (56893, 1), (117259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3881, List.forall_mem_cons.mpr ⟨cert56893, List.forall_mem_cons.mpr ⟨cert117259, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert191201899974649 : Nat.Prime 191201899974649 :=
  checked (a := 13) (fs := [(2, 3), (3, 1), (17, 1), (668303, 1), (701227, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert668303, List.forall_mem_cons.mpr ⟨cert701227, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert297934184818181 : Nat.Prime 297934184818181 :=
  checked (a := 2) (fs := [(2, 2), (5, 1), (191, 1), (77993242099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_cons.mpr ⟨cert77993242099, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert306203682118223 : Nat.Prime 306203682118223 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (59, 1), (172433, 1), (2149859, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert172433, List.forall_mem_cons.mpr ⟨cert2149859, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert308521180033051 : Nat.Prime 308521180033051 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 2), (29, 1), (1301, 1), (54515303, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert1301, List.forall_mem_cons.mpr ⟨cert54515303, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert326218839125671 : Nat.Prime 326218839125671 :=
  checked (a := 6) (fs := [(2, 1), (3, 2), (5, 1), (583603, 1), (6210821, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert583603, List.forall_mem_cons.mpr ⟨cert6210821, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert335797245747211 : Nat.Prime 335797245747211 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (53, 1), (1123, 1), (14466281, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert1123, List.forall_mem_cons.mpr ⟨cert14466281, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

theorem cert419659676830393 : Nat.Prime 419659676830393 :=
  checked (a := 10) (fs := [(2, 3), (3, 1), (41, 1), (426483411413, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert426483411413, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert420719958643241 : Nat.Prime 420719958643241 :=
  checked (a := 3) (fs := [(2, 3), (5, 1), (63391, 1), (165922591, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert63391, List.forall_mem_cons.mpr ⟨cert165922591, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert470630252419549 : Nat.Prime 470630252419549 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (257, 1), (11738757169, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_cons.mpr ⟨cert11738757169, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert555741712812467 : Nat.Prime 555741712812467 :=
  checked (a := 2) (fs := [(2, 1), (32869, 1), (8453888357, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert32869, List.forall_mem_cons.mpr ⟨cert8453888357, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert573605699923951 : Nat.Prime 573605699923951 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 2), (3824037999493, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert3824037999493, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert689393641932913 : Nat.Prime 689393641932913 :=
  checked (a := 5) (fs := [(2, 4), (3, 1), (7, 1), (1155211, 1), (1776097, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert1155211, List.forall_mem_cons.mpr ⟨cert1776097, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert893802554454547 : Nat.Prime 893802554454547 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (11, 1), (19, 1), (237587069233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert237587069233, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

theorem cert978656517377023 : Nat.Prime 978656517377023 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (68711, 1), (215804297, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert68711, List.forall_mem_cons.mpr ⟨cert215804297, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1165524457902613 : Nat.Prime 1165524457902613 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (479, 1), (577, 1), (351421897, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert479, List.forall_mem_cons.mpr ⟨cert577, List.forall_mem_cons.mpr ⟨cert351421897, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1258979030491243 : Nat.Prime 1258979030491243 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (188827, 1), (1111227941, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert188827, List.forall_mem_cons.mpr ⟨cert1111227941, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1663760829885571 : Nat.Prime 1663760829885571 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 1), (13, 1), (47, 1), (2371, 1), (12760733, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert2371, List.forall_mem_cons.mpr ⟨cert12760733, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1720817099771897 : Nat.Prime 1720817099771897 :=
  checked (a := 3) (fs := [(2, 3), (7, 1), (109, 1), (100057, 1), (2817557, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert109, List.forall_mem_cons.mpr ⟨cert100057, List.forall_mem_cons.mpr ⟨cert2817557, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1888468545736867 : Nat.Prime 1888468545736867 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (1511, 1), (6553, 1), (31787317, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1511, List.forall_mem_cons.mpr ⟨cert6553, List.forall_mem_cons.mpr ⟨cert31787317, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2360804573178881 : Nat.Prime 2360804573178881 :=
  checked (a := 3) (fs := [(2, 10), (5, 1), (719, 1), (1451, 1), (441971, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert719, List.forall_mem_cons.mpr ⟨cert1451, List.forall_mem_cons.mpr ⟨cert441971, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2681407663363643 : Nat.Prime 2681407663363643 :=
  checked (a := 5) (fs := [(2, 1), (59, 1), (22723793757319, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert22723793757319, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2935969552131089 : Nat.Prime 2935969552131089 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (23, 1), (59, 1), (4789, 1), (2566931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert4789, List.forall_mem_cons.mpr ⟨cert2566931, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2955677077035401 : Nat.Prime 2955677077035401 :=
  checked (a := 3) (fs := [(2, 3), (5, 2), (37, 1), (103, 1), (6521, 1), (594667, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert103, List.forall_mem_cons.mpr ⟨cert6521, List.forall_mem_cons.mpr ⟨cert594667, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3036860336975383 : Nat.Prime 3036860336975383 :=
  checked (a := 3) (fs := [(2, 1), (3, 6), (38693, 1), (53831303, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert38693, List.forall_mem_cons.mpr ⟨cert53831303, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3057785131438931 : Nat.Prime 3057785131438931 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (1381, 1), (1831, 1), (2011, 1), (60133, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1381, List.forall_mem_cons.mpr ⟨cert1831, List.forall_mem_cons.mpr ⟨cert2011, List.forall_mem_cons.mpr ⟨cert60133, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3776937091473731 : Nat.Prime 3776937091473731 :=
  checked (a := 6) (fs := [(2, 1), (5, 1), (17, 1), (3331, 1), (6669851999, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert3331, List.forall_mem_cons.mpr ⟨cert6669851999, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4022111495045489 : Nat.Prime 4022111495045489 :=
  checked (a := 3) (fs := [(2, 4), (13, 1), (19337074495411, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert19337074495411, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4646206169384149 : Nat.Prime 4646206169384149 :=
  checked (a := 2) (fs := [(2, 2), (3, 2), (19, 1), (2293121, 1), (2962207, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert2293121, List.forall_mem_cons.mpr ⟨cert2962207, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5162451299315699 : Nat.Prime 5162451299315699 :=
  checked (a := 2) (fs := [(2, 1), (7330121, 1), (352139569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7330121, List.forall_mem_cons.mpr ⟨cert352139569, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5376645278815117 : Nat.Prime 5376645278815117 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (40283, 1), (11122651571, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert40283, List.forall_mem_cons.mpr ⟨cert11122651571, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5900467568132353 : Nat.Prime 5900467568132353 :=
  checked (a := 10) (fs := [(2, 8), (3, 1), (7682900479339, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7682900479339, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert8044222990090979 : Nat.Prime 8044222990090979 :=
  checked (a := 2) (fs := [(2, 1), (4022111495045489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert4022111495045489, List.forall_mem_nil _⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert8807908656393293 : Nat.Prime 8807908656393293 :=
  checked (a := 2) (fs := [(2, 2), (263, 1), (8372536745621, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert263, List.forall_mem_cons.mpr ⟨cert8372536745621, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert11330811274421203 : Nat.Prime 11330811274421203 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (1888468545736867, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1888468545736867, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert14164827439073287 : Nat.Prime 14164827439073287 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (2360804573178881, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2360804573178881, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert15487353897947147 : Nat.Prime 15487353897947147 :=
  checked (a := 2) (fs := [(2, 1), (457, 1), (103919, 1), (163055731, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert457, List.forall_mem_cons.mpr ⟨cert103919, List.forall_mem_cons.mpr ⟨cert163055731, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert24132668970272953 : Nat.Prime 24132668970272953 :=
  checked (a := 5) (fs := [(2, 3), (3, 1), (5657, 1), (177749314789, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5657, List.forall_mem_cons.mpr ⟨cert177749314789, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert26423725969179887 : Nat.Prime 26423725969179887 :=
  checked (a := 5) (fs := [(2, 1), (61, 1), (26119, 1), (8292351077, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert26119, List.forall_mem_cons.mpr ⟨cert8292351077, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert28275695447973091 : Nat.Prime 28275695447973091 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (46771, 1), (1550143961, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert46771, List.forall_mem_cons.mpr ⟨cert1550143961, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert33992433823263611 : Nat.Prime 33992433823263611 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (6269, 1), (22639, 1), (23951171, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert6269, List.forall_mem_cons.mpr ⟨cert22639, List.forall_mem_cons.mpr ⟨cert23951171, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert35077753745585533 : Nat.Prime 35077753745585533 :=
  checked (a := 2) (fs := [(2, 2), (3, 3), (191, 1), (273827, 1), (6210097, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert191, List.forall_mem_cons.mpr ⟨cert273827, List.forall_mem_cons.mpr ⟨cert6210097, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert46462061693841491 : Nat.Prime 46462061693841491 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (4646206169384149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert4646206169384149, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert50217403867388573 : Nat.Prime 50217403867388573 :=
  checked (a := 2) (fs := [(2, 2), (41, 1), (306203682118223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert306203682118223, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert59708715021937169 : Nat.Prime 59708715021937169 :=
  checked (a := 3) (fs := [(2, 4), (11, 1), (113, 1), (3002248341811, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_cons.mpr ⟨cert3002248341811, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert72398006910819011 : Nat.Prime 72398006910819011 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (2309, 1), (272971, 1), (11486459, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert2309, List.forall_mem_cons.mpr ⟨cert272971, List.forall_mem_cons.mpr ⟨cert11486459, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert72827773844969041 : Nat.Prime 72827773844969041 :=
  checked (a := 13) (fs := [(2, 4), (3, 1), (5, 1), (1609, 1), (188594815219, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1609, List.forall_mem_cons.mpr ⟨cert188594815219, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert79271177907539663 : Nat.Prime 79271177907539663 :=
  checked (a := 5) (fs := [(2, 1), (11, 1), (131, 1), (443, 1), (62089420837, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert443, List.forall_mem_cons.mpr ⟨cert62089420837, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert79656312169786871 : Nat.Prime 79656312169786871 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (67, 1), (14771, 1), (32831, 1), (35023, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert14771, List.forall_mem_cons.mpr ⟨cert32831, List.forall_mem_cons.mpr ⟨cert35023, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert101977301469790939 : Nat.Prime 101977301469790939 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (2087, 1), (1099103, 1), (7409543, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2087, List.forall_mem_cons.mpr ⟨cert1099103, List.forall_mem_cons.mpr ⟨cert7409543, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert133278149085825929 : Nat.Prime 133278149085825929 :=
  checked (a := 7) (fs := [(2, 3), (47, 1), (101, 1), (1109, 1), (1201, 1), (2634967, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert1109, List.forall_mem_cons.mpr ⟨cert1201, List.forall_mem_cons.mpr ⟨cert2634967, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert139386185081524487 : Nat.Prime 139386185081524487 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (337, 1), (15263, 1), (1935627979, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert337, List.forall_mem_cons.mpr ⟨cert15263, List.forall_mem_cons.mpr ⟨cert1935627979, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert217194020732457059 : Nat.Prime 217194020732457059 :=
  checked (a := 2) (fs := [(2, 1), (327359213, 1), (331736533, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert327359213, List.forall_mem_cons.mpr ⟨cert331736533, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert237813533722618991 : Nat.Prime 237813533722618991 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (29, 1), (257, 1), (1086179, 1), (2937677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_cons.mpr ⟨cert1086179, List.forall_mem_cons.mpr ⟨cert2937677, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert305931904409372851 : Nat.Prime 305931904409372851 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (5, 2), (7, 1), (356113, 1), (272725903, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert356113, List.forall_mem_cons.mpr ⟨cert272725903, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert418158555244573477 : Nat.Prime 418158555244573477 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (151, 1), (3181, 1), (72546944233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert3181, List.forall_mem_cons.mpr ⟨cert72546944233, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert535718033844229637 : Nat.Prime 535718033844229637 :=
  checked (a := 2) (fs := [(2, 2), (31, 1), (79, 1), (1409, 1), (38812936049, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert1409, List.forall_mem_cons.mpr ⟨cert38812936049, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert651582062197371203 : Nat.Prime 651582062197371203 :=
  checked (a := 2) (fs := [(2, 1), (23, 1), (14164827439073287, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert14164827439073287, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert713440601167857011 : Nat.Prime 713440601167857011 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (7, 1), (17, 1), (166931, 1), (3591483409, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert166931, List.forall_mem_cons.mpr ⟨cert3591483409, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert917795713228118581 : Nat.Prime 917795713228118581 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (54381599, 1), (281282557, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert54381599, List.forall_mem_cons.mpr ⟨cert281282557, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1252672465686584099 : Nat.Prime 1252672465686584099 :=
  checked (a := 2) (fs := [(2, 1), (13, 1), (17, 2), (186247, 1), (895111331, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert186247, List.forall_mem_cons.mpr ⟨cert895111331, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1254475665733720483 : Nat.Prime 1254475665733720483 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13, 1), (37, 1), (743, 1), (195009534703, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert743, List.forall_mem_cons.mpr ⟨cert195009534703, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1954746186592113617 : Nat.Prime 1954746186592113617 :=
  checked (a := 3) (fs := [(2, 4), (13, 1), (135281, 1), (69468870017, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert135281, List.forall_mem_cons.mpr ⟨cert69468870017, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2140321803503571101 : Nat.Prime 2140321803503571101 :=
  checked (a := 2) (fs := [(2, 2), (5, 2), (7, 1), (367, 1), (8331342170119, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert367, List.forall_mem_cons.mpr ⟨cert8331342170119, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2753387139684355777 : Nat.Prime 2753387139684355777 :=
  checked (a := 5) (fs := [(2, 6), (3, 2), (7, 1), (311713, 1), (2190745061, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert311713, List.forall_mem_cons.mpr ⟨cert2190745061, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3653871718014489319 : Nat.Prime 3653871718014489319 :=
  checked (a := 15) (fs := [(2, 1), (3, 1), (47, 1), (11131, 1), (11681, 1), (99652909, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert11131, List.forall_mem_cons.mpr ⟨cert11681, List.forall_mem_cons.mpr ⟨cert99652909, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3763426997201161601 : Nat.Prime 3763426997201161601 :=
  checked (a := 7) (fs := [(2, 7), (5, 2), (163, 1), (3257, 1), (2215277593, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_cons.mpr ⟨cert3257, List.forall_mem_cons.mpr ⟨cert2215277593, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4130080709526533677 : Nat.Prime 4130080709526533677 :=
  checked (a := 13) (fs := [(2, 2), (3, 1), (1568213, 1), (219468524021, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1568213, List.forall_mem_cons.mpr ⟨cert219468524021, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5864238559776340873 : Nat.Prime 5864238559776340873 :=
  checked (a := 5) (fs := [(2, 3), (3, 2), (3847, 1), (1783723, 1), (11869421, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3847, List.forall_mem_cons.mpr ⟨cert1783723, List.forall_mem_cons.mpr ⟨cert11869421, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6420965410510713473 : Nat.Prime 6420965410510713473 :=
  checked (a := 3) (fs := [(2, 7), (491, 1), (1151, 1), (88763321489, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert491, List.forall_mem_cons.mpr ⟨cert1151, List.forall_mem_cons.mpr ⟨cert88763321489, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert8260161419053067347 : Nat.Prime 8260161419053067347 :=
  checked (a := 2) (fs := [(2, 1), (3, 2), (929, 1), (4214627, 1), (117203659, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert929, List.forall_mem_cons.mpr ⟨cert4214627, List.forall_mem_cons.mpr ⟨cert117203659, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert11290280991603484807 : Nat.Prime 11290280991603484807 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (13, 1), (29, 1), (1663760829885571, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert1663760829885571, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert17592715679329022629 : Nat.Prime 17592715679329022629 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (11, 1), (133278149085825929, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert133278149085825929, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert19262896231532140571 : Nat.Prime 19262896231532140571 :=
  checked (a := 2) (fs := [(2, 1), (5, 1), (4093, 1), (470630252419549, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert4093, List.forall_mem_cons.mpr ⟨cert470630252419549, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert24780484257159202063 : Nat.Prime 24780484257159202063 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (4130080709526533677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert4130080709526533677, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert33870842974810454533 : Nat.Prime 33870842974810454533 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (1399, 1), (26203, 1), (76997394263, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1399, List.forall_mem_cons.mpr ⟨cert26203, List.forall_mem_cons.mpr ⟨cert76997394263, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert48164581621601514623 : Nat.Prime 48164581621601514623 :=
  checked (a := 5) (fs := [(2, 1), (7, 1), (229, 1), (11880997, 1), (1264478321, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert229, List.forall_mem_cons.mpr ⟨cert11880997, List.forall_mem_cons.mpr ⟨cert1264478321, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert52778147037987067919 : Nat.Prime 52778147037987067919 :=
  checked (a := 53) (fs := [(2, 1), (13, 1), (2593, 1), (76507, 1), (10232390393, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert2593, List.forall_mem_cons.mpr ⟨cert76507, List.forall_mem_cons.mpr ⟨cert10232390393, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert57788688694596421721 : Nat.Prime 57788688694596421721 :=
  checked (a := 7) (fs := [(2, 3), (5, 1), (17, 1), (131, 1), (1194103, 1), (543276403, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert1194103, List.forall_mem_cons.mpr ⟨cert543276403, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert74341452771477606269 : Nat.Prime 74341452771477606269 :=
  checked (a := 2) (fs := [(2, 2), (26959, 1), (689393641932913, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert26959, List.forall_mem_cons.mpr ⟨cert689393641932913, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert101612528924431363637 : Nat.Prime 101612528924431363637 :=
  checked (a := 2) (fs := [(2, 2), (7, 1), (83, 1), (659, 1), (66347677023571, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert659, List.forall_mem_cons.mpr ⟨cert66347677023571, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert158334441113961203803 : Nat.Prime 158334441113961203803 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (90437, 1), (2554843, 1), (114212537, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert90437, List.forall_mem_cons.mpr ⟨cert2554843, List.forall_mem_cons.mpr ⟨cert114212537, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert173366066083789265251 : Nat.Prime 173366066083789265251 :=
  checked (a := 15) (fs := [(2, 1), (3, 1), (5, 3), (57332413, 1), (4031833699, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert57332413, List.forall_mem_cons.mpr ⟨cert4031833699, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert223024358314432818811 : Nat.Prime 223024358314432818811 :=
  checked (a := 10) (fs := [(2, 1), (3, 2), (5, 1), (23, 1), (601, 1), (947, 1), (56911, 1), (3326299, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert601, List.forall_mem_cons.mpr ⟨cert947, List.forall_mem_cons.mpr ⟨cert56911, List.forall_mem_cons.mpr ⟨cert3326299, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert304837586773294090939 : Nat.Prime 304837586773294090939 :=
  checked (a := 10) (fs := [(2, 1), (3, 1), (1667, 1), (793333, 1), (38417238593, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1667, List.forall_mem_cons.mpr ⟨cert793333, List.forall_mem_cons.mpr ⟨cert38417238593, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert427502991007695250327 : Nat.Prime 427502991007695250327 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1), (19, 1), (535718033844229637, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert535718033844229637, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert475003323341883611441 : Nat.Prime 475003323341883611441 :=
  checked (a := 3) (fs := [(2, 4), (5, 1), (11, 1), (80083541, 1), (6740167793, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert80083541, List.forall_mem_cons.mpr ⟨cert6740167793, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert520098198251367795757 : Nat.Prime 520098198251367795757 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (839, 1), (58031, 1), (890188722257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert839, List.forall_mem_cons.mpr ⟨cert58031, List.forall_mem_cons.mpr ⟨cert890188722257, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert669073074943298456437 : Nat.Prime 669073074943298456437 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (173, 1), (547, 1), (3427339, 1), (171910267, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert173, List.forall_mem_cons.mpr ⟨cert547, List.forall_mem_cons.mpr ⟨cert3427339, List.forall_mem_cons.mpr ⟨cert171910267, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert914512760319882272881 : Nat.Prime 914512760319882272881 :=
  checked (a := 14) (fs := [(2, 4), (3, 1), (5, 1), (113, 1), (7243, 1), (4655663673643, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_cons.mpr ⟨cert7243, List.forall_mem_cons.mpr ⟨cert4655663673643, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1425009970025650834411 : Nat.Prime 1425009970025650834411 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (3653871718014489319, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert3653871718014489319, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1560294594754103387281 : Nat.Prime 1560294594754103387281 :=
  checked (a := 29) (fs := [(2, 4), (3, 1), (5, 1), (53, 1), (1051, 1), (645901, 1), (180696949, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert1051, List.forall_mem_cons.mpr ⟨cert645901, List.forall_mem_cons.mpr ⟨cert180696949, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2007219224829895369327 : Nat.Prime 2007219224829895369327 :=
  checked (a := 3) (fs := [(2, 1), (3, 2), (11, 1), (17, 2), (35077753745585533, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert35077753745585533, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2743538280959646818881 : Nat.Prime 2743538280959646818881 :=
  checked (a := 37) (fs := [(2, 6), (3, 1), (5, 1), (104135953, 1), (27443474551, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert104135953, List.forall_mem_cons.mpr ⟨cert27443474551, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4275029910076952503271 : Nat.Prime 4275029910076952503271 :=
  checked (a := 7) (fs := [(2, 1), (5, 1), (427502991007695250327, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert427502991007695250327, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4680883784262310161847 : Nat.Prime 4680883784262310161847 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (1741, 1), (3221, 1), (139119213065081, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1741, List.forall_mem_cons.mpr ⟨cert3221, List.forall_mem_cons.mpr ⟨cert139119213065081, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6021657674489686108037 : Nat.Prime 6021657674489686108037 :=
  checked (a := 2) (fs := [(2, 2), (1171, 1), (2609, 1), (6910291, 1), (71306441, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1171, List.forall_mem_cons.mpr ⟨cert2609, List.forall_mem_cons.mpr ⟨cert6910291, List.forall_mem_cons.mpr ⟨cert71306441, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert8230614842878940456671 : Nat.Prime 8230614842878940456671 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (160553, 1), (155345942459083, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert160553, List.forall_mem_cons.mpr ⟨cert155345942459083, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert9032486511734529162149 : Nat.Prime 9032486511734529162149 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (31, 2), (683, 1), (1061, 1), (165247, 1), (1032763, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert683, List.forall_mem_cons.mpr ⟨cert1061, List.forall_mem_cons.mpr ⟨cert165247, List.forall_mem_cons.mpr ⟨cert1032763, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert9618817297673143132423 : Nat.Prime 9618817297673143132423 :=
  checked (a := 5) (fs := [(2, 1), (3, 1), (31, 1), (6991, 1), (274069, 1), (26990412013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert6991, List.forall_mem_cons.mpr ⟨cert274069, List.forall_mem_cons.mpr ⟨cert26990412013, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert12825089730230857509847 : Nat.Prime 12825089730230857509847 :=
  checked (a := 6) (fs := [(2, 1), (3, 1), (13, 1), (47, 2), (449, 1), (1801, 1), (118061, 1), (779657, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert449, List.forall_mem_cons.mpr ⟨cert1801, List.forall_mem_cons.mpr ⟨cert118061, List.forall_mem_cons.mpr ⟨cert779657, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert14042651352786930485621 : Nat.Prime 14042651352786930485621 :=
  checked (a := 3) (fs := [(2, 2), (5, 1), (31, 1), (311, 1), (72827773844969041, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert311, List.forall_mem_cons.mpr ⟨cert72827773844969041, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert18064973023469058324289 : Nat.Prime 18064973023469058324289 :=
  checked (a := 13) (fs := [(2, 6), (3, 1), (7, 1), (427865239, 1), (31414564543, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert427865239, List.forall_mem_cons.mpr ⟨cert31414564543, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert24691844528636821370041 : Nat.Prime 24691844528636821370041 :=
  checked (a := 19) (fs := [(2, 3), (3, 1), (5, 1), (43, 1), (1619, 1), (2955677077035401, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert1619, List.forall_mem_cons.mpr ⟨cert2955677077035401, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert38475269190692572529693 : Nat.Prime 38475269190692572529693 :=
  checked (a := 2) (fs := [(2, 2), (9618817297673143132423, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert9618817297673143132423, List.forall_mem_nil _⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert42127954058360791456889 : Nat.Prime 42127954058360791456889 :=
  checked (a := 3) (fs := [(2, 3), (13, 1), (19, 1), (140356751, 1), (151897323463, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert140356751, List.forall_mem_cons.mpr ⟨cert151897323463, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert54194919070407174972883 : Nat.Prime 54194919070407174972883 :=
  checked (a := 2) (fs := [(2, 1), (3, 3), (12608241421, 1), (79599492023, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert12608241421, List.forall_mem_cons.mpr ⟨cert79599492023, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert74075533585910464110259 : Nat.Prime 74075533585910464110259 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (7, 1), (17, 1), (61, 1), (323699, 1), (568241, 1), (9246403, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert323699, List.forall_mem_cons.mpr ⟨cert568241, List.forall_mem_cons.mpr ⟨cert9246403, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert115425807572077717589107 : Nat.Prime 115425807572077717589107 :=
  checked (a := 2) (fs := [(2, 1), (3, 1), (43, 1), (59, 1), (151, 1), (50217403867388573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert151, List.forall_mem_cons.mpr ⟨cert50217403867388573, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert126383862175082374370737 : Nat.Prime 126383862175082374370737 :=
  checked (a := 7) (fs := [(2, 4), (3, 1), (37, 1), (409, 1), (977, 1), (9067, 1), (19641161831, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert409, List.forall_mem_cons.mpr ⟨cert977, List.forall_mem_cons.mpr ⟨cert9067, List.forall_mem_cons.mpr ⟨cert19641161831, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert162584757211221524918681 : Nat.Prime 162584757211221524918681 :=
  checked (a := 6) (fs := [(2, 3), (5, 1), (1231, 1), (32714977, 1), (100928812441, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1231, List.forall_mem_cons.mpr ⟨cert32714977, List.forall_mem_cons.mpr ⟨cert100928812441, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert222226600757731392330799 : Nat.Prime 222226600757731392330799 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (29567, 1), (1252672465686584099, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29567, List.forall_mem_cons.mpr ⟨cert1252672465686584099, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert346277422716233152767397 : Nat.Prime 346277422716233152767397 :=
  checked (a := 5) (fs := [(2, 2), (3, 1), (1303, 1), (65951, 1), (335797245747211, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1303, List.forall_mem_cons.mpr ⟨cert65951, List.forall_mem_cons.mpr ⟨cert335797245747211, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert379151586525247123112257 : Nat.Prime 379151586525247123112257 :=
  checked (a := 10) (fs := [(2, 6), (3, 1), (41, 1), (48164581621601514623, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert48164581621601514623, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert487754271633664574756047 : Nat.Prime 487754271633664574756047 :=
  checked (a := 5) (fs := [(2, 1), (3, 3), (9032486511734529162149, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert9032486511734529162149, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert666679802686067936591873 : Nat.Prime 666679802686067936591873 :=
  checked (a := 3) (fs := [(2, 41), (17, 1), (6563, 1), (2717291, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert6563, List.forall_mem_cons.mpr ⟨cert2717291, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1038832268208077449199617 : Nat.Prime 1038832268208077449199617 :=
  checked (a := 5) (fs := [(2, 41), (3, 1), (157468740661, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert157468740661, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1137454759575741369336803 : Nat.Prime 1137454759575741369336803 :=
  checked (a := 2) (fs := [(2, 1), (7643, 1), (7043783, 1), (10564143916229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7643, List.forall_mem_cons.mpr ⟨cert7043783, List.forall_mem_cons.mpr ⟨cert10564143916229, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1463262815277252341661697 : Nat.Prime 1463262815277252341661697 :=
  checked (a := 5) (fs := [(2, 42), (3, 1), (23, 1), (4821847021, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert4821847021, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2000039408082393065586689 : Nat.Prime 2000039408082393065586689 :=
  checked (a := 3) (fs := [(2, 42), (7, 1), (64965187321, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert64965187321, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3116496804819945417342977 : Nat.Prime 3116496804819945417342977 :=
  checked (a := 3) (fs := [(2, 42), (7, 1), (5653, 1), (17907289, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert5653, List.forall_mem_cons.mpr ⟨cert17907289, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3412364278804618665787393 : Nat.Prime 3412364278804618665787393 :=
  checked (a := 5) (fs := [(2, 42), (3, 1), (7, 1), (9419, 1), (3922577, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert9419, List.forall_mem_cons.mpr ⟨cert3922577, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4389788445902125769162753 : Nat.Prime 4389788445902125769162753 :=
  checked (a := 3) (fs := [(2, 42), (998122333363, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert998122333363, List.forall_mem_nil _⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6000118224409906917670913 : Nat.Prime 6000118224409906917670913 :=
  checked (a := 3) (fs := [(2, 43), (443, 1), (3433, 1), (448531, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert443, List.forall_mem_cons.mpr ⟨cert3433, List.forall_mem_cons.mpr ⟨cert448531, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert9349490414868854577561601 : Nat.Prime 9349490414868854577561601 :=
  checked (a := 14) (fs := [(2, 43), (3, 1), (5, 2), (131, 1), (108184631, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert108184631, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert10237092836682136834539521 : Nat.Prime 10237092836682136834539521 :=
  checked (a := 3) (fs := [(2, 43), (5, 1), (13, 1), (149, 1), (120167549, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert149, List.forall_mem_cons.mpr ⟨cert120167549, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert13169365338607976842264577 : Nat.Prime 13169365338607976842264577 :=
  checked (a := 5) (fs := [(2, 43), (23, 1), (174859, 1), (372271, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert174859, List.forall_mem_cons.mpr ⟨cert372271, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert18000354673493603543678977 : Nat.Prime 18000354673493603543678977 :=
  checked (a := 5) (fs := [(2, 43), (3, 2), (83, 1), (2347, 1), (1167233, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert2347, List.forall_mem_cons.mpr ⟨cert1167233, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert28048471246374578430148609 : Nat.Prime 28048471246374578430148609 :=
  checked (a := 7) (fs := [(2, 44), (3, 1), (11, 1), (1087, 1), (44447353, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert1087, List.forall_mem_cons.mpr ⟨cert44447353, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert30711278516265248270319617 : Nat.Prime 30711278516265248270319617 :=
  checked (a := 3) (fs := [(2, 44), (23, 1), (71, 1), (1069034947, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert1069034947, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert39508096018717845131100161 : Nat.Prime 39508096018717845131100161 :=
  checked (a := 6) (fs := [(2, 44), (5, 1), (79, 1), (5685506963, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert5685506963, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert54001064022090495654100993 : Nat.Prime 54001064022090495654100993 :=
  checked (a := 7) (fs := [(2, 44), (3, 1), (1023201700379, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1023201700379, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert84145413739141327476490241 : Nat.Prime 84145413739141327476490241 :=
  checked (a := 3) (fs := [(2, 45), (5, 1), (31, 1), (1607, 1), (9601367, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert1607, List.forall_mem_cons.mpr ⟨cert9601367, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert92133835553176199136018433 : Nat.Prime 92133835553176199136018433 :=
  checked (a := 5) (fs := [(2, 45), (3, 2), (59, 1), (65563, 1), (75217, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert59, List.forall_mem_cons.mpr ⟨cert65563, List.forall_mem_cons.mpr ⟨cert75217, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert118524288058809955486007297 : Nat.Prime 118524288058809955486007297 :=
  checked (a := 3) (fs := [(2, 45), (19, 1), (193201, 1), (917687, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert193201, List.forall_mem_cons.mpr ⟨cert917687, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert162003192066394632264613889 : Nat.Prime 162003192066394632264613889 :=
  checked (a := 3) (fs := [(2, 45), (1601, 1), (2875957309, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1601, List.forall_mem_cons.mpr ⟨cert2875957309, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert252436241225094175544836097 : Nat.Prime 252436241225094175544836097 :=
  checked (a := 3) (fs := [(2, 45), (1958837, 1), (3662719, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1958837, List.forall_mem_cons.mpr ⟨cert3662719, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert276401506664032197035425793 : Nat.Prime 276401506664032197035425793 :=
  checked (a := 3) (fs := [(2, 45), (109583, 1), (71688157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert109583, List.forall_mem_cons.mpr ⟨cert71688157, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert355572864182305656596856833 : Nat.Prime 355572864182305656596856833 :=
  checked (a := 3) (fs := [(2, 46), (7, 1), (83, 1), (8697064223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert8697064223, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert486009576205481899397742593 : Nat.Prime 486009576205481899397742593 :=
  checked (a := 3) (fs := [(2, 46), (3347, 1), (2063522999, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3347, List.forall_mem_cons.mpr ⟨cert2063522999, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert757308723677569510820282369 : Nat.Prime 757308723677569510820282369 :=
  checked (a := 6) (fs := [(2, 46), (23, 1), (41, 1), (19471, 1), (586129, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert19471, List.forall_mem_cons.mpr ⟨cert586129, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert829204519992835462920142849 : Nat.Prime 829204519992835462920142849 :=
  checked (a := 7) (fs := [(2, 46), (3, 4), (68863, 1), (2112569, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert68863, List.forall_mem_cons.mpr ⟨cert2112569, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1066718592549028032115900417 : Nat.Prime 1066718592549028032115900417 :=
  checked (a := 5) (fs := [(2, 46), (3, 1), (5052994313573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5052994313573, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1458028728627915803494187009 : Nat.Prime 1458028728627915803494187009 :=
  checked (a := 3) (fs := [(2, 47), (11, 1), (29, 1), (41, 1), (131, 1), (419, 1), (14431, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert131, List.forall_mem_cons.mpr ⟨cert419, List.forall_mem_cons.mpr ⟨cert14431, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2271926171056845011713785857 : Nat.Prime 2271926171056845011713785857 :=
  checked (a := 3) (fs := [(2, 47), (347, 1), (6701, 1), (6942491, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert347, List.forall_mem_cons.mpr ⟨cert6701, List.forall_mem_cons.mpr ⟨cert6942491, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2487613559987583956759347201 : Nat.Prime 2487613559987583956759347201 :=
  checked (a := 19) (fs := [(2, 47), (3, 1), (5, 2), (83, 1), (227, 1), (1811, 1), (6907, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert83, List.forall_mem_cons.mpr ⟨cert227, List.forall_mem_cons.mpr ⟨cert1811, List.forall_mem_cons.mpr ⟨cert6907, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3200155777649687739882274817 : Nat.Prime 3200155777649687739882274817 :=
  checked (a := 3) (fs := [(2, 47), (67, 1), (719, 1), (472016989, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert67, List.forall_mem_cons.mpr ⟨cert719, List.forall_mem_cons.mpr ⟨cert472016989, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4374086185885436260342824961 : Nat.Prime 4374086185885436260342824961 :=
  checked (a := 17) (fs := [(2, 47), (3, 2), (5, 1), (7, 1), (2897, 1), (34057949, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert2897, List.forall_mem_cons.mpr ⟨cert34057949, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6815778513226689292995133441 : Nat.Prime 6815778513226689292995133441 :=
  checked (a := 29) (fs := [(2, 48), (3, 4), (5, 1), (79, 1), (756821677, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert756821677, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert7462840679975277506741665793 : Nat.Prime 7462840679975277506741665793 :=
  checked (a := 3) (fs := [(2, 48), (7, 2), (19, 1), (124231, 1), (229237, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert124231, List.forall_mem_cons.mpr ⟨cert229237, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert9600467332966373930714529793 : Nat.Prime 9600467332966373930714529793 :=
  checked (a := 5) (fs := [(2, 48), (3, 1), (29, 1), (392042662261, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert392042662261, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert13122258557670523267352363009 : Nat.Prime 13122258557670523267352363009 :=
  checked (a := 3) (fs := [(2, 48), (79, 1), (649577, 1), (908471, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert649577, List.forall_mem_cons.mpr ⟨cert908471, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert20447335539683727053682638849 : Nat.Prime 20447335539683727053682638849 :=
  checked (a := 3) (fs := [(2, 49), (69833, 1), (520123213, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert69833, List.forall_mem_cons.mpr ⟨cert520123213, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert22388522039961579842267250689 : Nat.Prime 22388522039961579842267250689 :=
  checked (a := 3) (fs := [(2, 49), (673, 1), (59093617013, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert673, List.forall_mem_cons.mpr ⟨cert59093617013, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert28801401998899403267120300033 : Nat.Prime 28801401998899403267120300033 :=
  checked (a := 3) (fs := [(2, 49), (71, 1), (720585456691, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert720585456691, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert39366775673054072523540398081 : Nat.Prime 39366775673054072523540398081 :=
  checked (a := 6) (fs := [(2, 49), (5, 1), (1637, 1), (66403, 1), (128663, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1637, List.forall_mem_cons.mpr ⟨cert66403, List.forall_mem_cons.mpr ⟨cert128663, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert61342006619105224356576362497 : Nat.Prime 61342006619105224356576362497 :=
  checked (a := 10) (fs := [(2, 49), (3, 1), (2017, 1), (18007815733, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2017, List.forall_mem_cons.mpr ⟨cert18007815733, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert67165566119888117226522279937 : Nat.Prime 67165566119888117226522279937 :=
  checked (a := 10) (fs := [(2, 49), (3, 1), (37, 1), (137, 1), (22147, 1), (354257, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert37, List.forall_mem_cons.mpr ⟨cert137, List.forall_mem_cons.mpr ⟨cert22147, List.forall_mem_cons.mpr ⟨cert354257, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert86404205996699898651221164033 : Nat.Prime 86404205996699898651221164033 :=
  checked (a := 7) (fs := [(2, 50), (3, 2), (8526927904177, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert8526927904177, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert118100327019249474813401497601 : Nat.Prime 118100327019249474813401497601 :=
  checked (a := 3) (fs := [(2, 50), (5, 2), (17, 2), (14518223089, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert14518223089, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert184026019857320739619309879297 : Nat.Prime 184026019857320739619309879297 :=
  checked (a := 5) (fs := [(2, 50), (3, 2), (79, 1), (113, 1), (2034376853, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert113, List.forall_mem_cons.mpr ⟨cert2034376853, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert201496698359717831925141864449 : Nat.Prime 201496698359717831925141864449 :=
  checked (a := 3) (fs := [(2, 50), (2293, 1), (78048416539, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert2293, List.forall_mem_cons.mpr ⟨cert78048416539, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert259212617990119962151986659329 : Nat.Prime 259212617990119962151986659329 :=
  checked (a := 11) (fs := [(2, 50), (3, 2), (7, 1), (3654397673219, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert3654397673219, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert354300981057751802139925020673 : Nat.Prime 354300981057751802139925020673 :=
  checked (a := 11) (fs := [(2, 51), (3, 1), (7, 1), (53, 1), (141366794903, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert141366794903, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert552078059571985862755973332993 : Nat.Prime 552078059571985862755973332993 :=
  checked (a := 5) (fs := [(2, 51), (3, 1), (13, 1), (431, 1), (733, 1), (19898707, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert431, List.forall_mem_cons.mpr ⟨cert733, List.forall_mem_cons.mpr ⟨cert19898707, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert604490095079168132474214547457 : Nat.Prime 604490095079168132474214547457 :=
  checked (a := 3) (fs := [(2, 51), (11, 1), (24404320789627, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert24404320789627, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert777637853970529897341893214209 : Nat.Prime 777637853970529897341893214209 :=
  checked (a := 3) (fs := [(2, 51), (11, 2), (2854054381151, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert2854054381151, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1062902943173327464013812989953 : Nat.Prime 1062902943173327464013812989953 :=
  checked (a := 3) (fs := [(2, 51), (61, 1), (1831, 1), (20593, 1), (205223, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert1831, List.forall_mem_cons.mpr ⟨cert20593, List.forall_mem_cons.mpr ⟨cert205223, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1656234178716248070443885395969 : Nat.Prime 1656234178716248070443885395969 :=
  checked (a := 7) (fs := [(2, 52), (3, 1), (122585954625461, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert122585954625461, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1813470285237556188818358403073 : Nat.Prime 1813470285237556188818358403073 :=
  checked (a := 3) (fs := [(2, 52), (25447, 1), (15823920031, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert25447, List.forall_mem_cons.mpr ⟨cert15823920031, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2332913561911654994220276514817 : Nat.Prime 2332913561911654994220276514817 :=
  checked (a := 3) (fs := [(2, 52), (7, 1), (101, 1), (732688642403, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert101, List.forall_mem_cons.mpr ⟨cert732688642403, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3188708829520151277027465363457 : Nat.Prime 3188708829520151277027465363457 :=
  checked (a := 10) (fs := [(2, 52), (3, 2), (13, 1), (1893391, 1), (3196163, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert1893391, List.forall_mem_cons.mpr ⟨cert3196163, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert4968702536149203578493647978497 : Nat.Prime 4968702536149203578493647978497 :=
  checked (a := 10) (fs := [(2, 52), (3, 1), (7, 1), (61, 1), (257, 1), (3351204803, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert257, List.forall_mem_cons.mpr ⟨cert3351204803, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5440410855713654854773469347841 : Nat.Prime 5440410855713654854773469347841 :=
  checked (a := 14) (fs := [(2, 53), (3, 1), (5, 1), (127, 1), (317064010259, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert127, List.forall_mem_cons.mpr ⟨cert317064010259, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6998740685735158637444806475777 : Nat.Prime 6998740685735158637444806475777 :=
  checked (a := 3) (fs := [(2, 53), (1543, 1), (7121, 1), (70716901, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1543, List.forall_mem_cons.mpr ⟨cert7121, List.forall_mem_cons.mpr ⟨cert70716901, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert9566126488562106652145641062401 : Nat.Prime 9566126488562106652145641062401 :=
  checked (a := 3) (fs := [(2, 53), (5, 2), (11, 1), (22469, 1), (171881807, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert22469, List.forall_mem_cons.mpr ⟨cert171881807, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert14906107608449668880510652252161 : Nat.Prime 14906107608449668880510652252161 :=
  checked (a := 6) (fs := [(2, 53), (5, 1), (11, 1), (71, 1), (44843, 1), (9450587, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert44843, List.forall_mem_cons.mpr ⟨cert9450587, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert16321232567141829255448863178753 : Nat.Prime 16321232567141829255448863178753 :=
  checked (a := 5) (fs := [(2, 53), (3, 1), (7, 1), (853, 1), (41969, 1), (2410273, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert853, List.forall_mem_cons.mpr ⟨cert41969, List.forall_mem_cons.mpr ⟨cert2410273, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert20996222057205629034721750024193 : Nat.Prime 20996222057205629034721750024193 :=
  checked (a := 3) (fs := [(2, 54), (1165524457902613, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1165524457902613, List.forall_mem_nil _⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert28698379465687499899539294257153 : Nat.Prime 28698379465687499899539294257153 :=
  checked (a := 3) (fs := [(2, 54), (1663, 1), (3221, 1), (297409361, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert1663, List.forall_mem_cons.mpr ⟨cert3221, List.forall_mem_cons.mpr ⟨cert297409361, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert44718322825351087304559801925633 : Nat.Prime 44718322825351087304559801925633 :=
  checked (a := 15) (fs := [(2, 54), (3, 1), (11, 1), (79, 1), (952192397839, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert952192397839, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert48963697701427208141404245065729 : Nat.Prime 48963697701427208141404245065729 :=
  checked (a := 3) (fs := [(2, 54), (11, 1), (41, 1), (6026676780367, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert6026676780367, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert62988666171617859881684762099713 : Nat.Prime 62988666171617859881684762099713 :=
  checked (a := 5) (fs := [(2, 54), (3, 1), (14173, 1), (14489, 1), (5675723, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert14173, List.forall_mem_cons.mpr ⟨cert14489, List.forall_mem_cons.mpr ⟨cert5675723, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert86095138397065111786401757659137 : Nat.Prime 86095138397065111786401757659137 :=
  checked (a := 3) (fs := [(2, 55), (73, 1), (5197, 1), (23057, 1), (273181, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert73, List.forall_mem_cons.mpr ⟨cert5197, List.forall_mem_cons.mpr ⟨cert23057, List.forall_mem_cons.mpr ⟨cert273181, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert134154968476055765915072223772673 : Nat.Prime 134154968476055765915072223772673 :=
  checked (a := 3) (fs := [(2, 55), (7, 1), (13, 1), (40918113975269, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_cons.mpr ⟨cert40918113975269, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert146891093104287154844555146166273 : Nat.Prime 146891093104287154844555146166273 :=
  checked (a := 3) (fs := [(2, 55), (163, 1), (25012557312383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert163, List.forall_mem_cons.mpr ⟨cert25012557312383, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert188965998514854570436972307808257 : Nat.Prime 188965998514854570436972307808257 :=
  checked (a := 3) (fs := [(2, 55), (17, 1), (308521180033051, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert308521180033051, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert258285415191197136799056221175809 : Nat.Prime 258285415191197136799056221175809 :=
  checked (a := 3) (fs := [(2, 55), (7, 1), (19, 1), (53, 1), (33961, 1), (29946229, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert33961, List.forall_mem_cons.mpr ⟨cert29946229, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert402464905428170648423339434967041 : Nat.Prime 402464905428170648423339434967041 :=
  checked (a := 14) (fs := [(2, 56), (3, 2), (5, 1), (23, 1), (39667, 1), (136043737, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert39667, List.forall_mem_cons.mpr ⟨cert136043737, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert440673279312871516568033729445889 : Nat.Prime 440673279312871516568033729445889 :=
  checked (a := 7) (fs := [(2, 56), (3, 1), (1419263, 1), (1436325347, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert1419263, List.forall_mem_cons.mpr ⟨cert1436325347, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert566897995544573403057315024732161 : Nat.Prime 566897995544573403057315024732161 :=
  checked (a := 3) (fs := [(2, 56), (5, 1), (1307, 1), (2539, 1), (474151219, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert1307, List.forall_mem_cons.mpr ⟨cert2539, List.forall_mem_cons.mpr ⟨cert474151219, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert774856245573597427206270830510081 : Nat.Prime 774856245573597427206270830510081 :=
  checked (a := 3) (fs := [(2, 56), (5, 1), (157, 1), (13698459309083, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert157, List.forall_mem_cons.mpr ⟨cert13698459309083, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1207394716284516701071224808144897 : Nat.Prime 1207394716284516701071224808144897 :=
  checked (a := 5) (fs := [(2, 56), (3, 1), (271, 1), (20610046338097, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert271, List.forall_mem_cons.mpr ⟨cert20610046338097, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1322019837938631627353888177258497 : Nat.Prime 1322019837938631627353888177258497 :=
  checked (a := 13) (fs := [(2, 57), (3, 1), (3057785131438931, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert3057785131438931, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1700693986633760633482200351768577 : Nat.Prime 1700693986633760633482200351768577 :=
  checked (a := 5) (fs := [(2, 57), (3, 1), (825763, 1), (4763648947, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert825763, List.forall_mem_cons.mpr ⟨cert4763648947, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2324568736720809359268599480451073 : Nat.Prime 2324568736720809359268599480451073 :=
  checked (a := 5) (fs := [(2, 57), (3, 1), (5376645278815117, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5376645278815117, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3622184148853550607616832689930241 : Nat.Prime 3622184148853550607616832689930241 :=
  checked (a := 3) (fs := [(2, 57), (5, 1), (47, 1), (106952985145997, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert47, List.forall_mem_cons.mpr ⟨cert106952985145997, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3966059513815898629056554504028161 : Nat.Prime 3966059513815898629056554504028161 :=
  checked (a := 3) (fs := [(2, 57), (5, 1), (31, 1), (4547467, 1), (39043453, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert4547467, List.forall_mem_cons.mpr ⟨cert39043453, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert5102081959901284782750362572423169 : Nat.Prime 5102081959901284782750362572423169 :=
  checked (a := 3) (fs := [(2, 57), (23, 1), (45887, 1), (33544411469, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert23, List.forall_mem_cons.mpr ⟨cert45887, List.forall_mem_cons.mpr ⟨cert33544411469, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert6973706210162432833607004944596993 : Nat.Prime 6973706210162432833607004944596993 :=
  checked (a := 5) (fs := [(2, 58), (3, 1), (34060183, 1), (236785807, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert34060183, List.forall_mem_cons.mpr ⟨cert236785807, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert10866552446560670413709759855198209 : Nat.Prime 10866552446560670413709759855198209 :=
  checked (a := 7) (fs := [(2, 58), (3, 2), (5051, 1), (829339124573, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5051, List.forall_mem_cons.mpr ⟨cert829339124573, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert11898178541447707848730273808121857 : Nat.Prime 11898178541447707848730273808121857 :=
  checked (a := 3) (fs := [(2, 58), (11, 1), (18269, 1), (205415528911, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert18269, List.forall_mem_cons.mpr ⟨cert205415528911, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert15306245879703875533183734868082689 : Nat.Prime 15306245879703875533183734868082689 :=
  checked (a := 23) (fs := [(2, 58), (3, 2), (5900467568132353, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5900467568132353, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert20921118630487302247815904806043649 : Nat.Prime 20921118630487302247815904806043649 :=
  checked (a := 3) (fs := [(2, 59), (7, 1), (53, 1), (6547, 1), (14941661983, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert53, List.forall_mem_cons.mpr ⟨cert6547, List.forall_mem_cons.mpr ⟨cert14941661983, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert32599657339682046117004793922715649 : Nat.Prime 32599657339682046117004793922715649 :=
  checked (a := 3) (fs := [(2, 59), (373, 1), (3131087, 1), (48421621, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert373, List.forall_mem_cons.mpr ⟨cert3131087, List.forall_mem_cons.mpr ⟨cert48421621, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert35694535624343139398861509768511489 : Nat.Prime 35694535624343139398861509768511489 :=
  checked (a := 3) (fs := [(2, 59), (11, 2), (8456033, 1), (60517357, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert8456033, List.forall_mem_cons.mpr ⟨cert60517357, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert45918737639111687416160572615426049 : Nat.Prime 45918737639111687416160572615426049 :=
  checked (a := 3) (fs := [(2, 59), (79656312169786871, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert79656312169786871, List.forall_mem_nil _⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert62763355891461920578505769700294657 : Nat.Prime 62763355891461920578505769700294657 :=
  checked (a := 5) (fs := [(2, 59), (3, 1), (97, 1), (251, 1), (417311, 1), (3571987, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert97, List.forall_mem_cons.mpr ⟨cert251, List.forall_mem_cons.mpr ⟨cert417311, List.forall_mem_cons.mpr ⟨cert3571987, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert97798972019046330312444898808168449 : Nat.Prime 97798972019046330312444898808168449 :=
  checked (a := 7) (fs := [(2, 60), (3, 1), (28275695447973091, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert28275695447973091, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert107083606873029445290239887566438401 : Nat.Prime 107083606873029445290239887566438401 :=
  checked (a := 3) (fs := [(2, 60), (5, 2), (61, 1), (227, 1), (809, 1), (15649, 1), (21193, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert61, List.forall_mem_cons.mpr ⟨cert227, List.forall_mem_cons.mpr ⟨cert809, List.forall_mem_cons.mpr ⟨cert15649, List.forall_mem_cons.mpr ⟨cert21193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert137756212917335175811249921620705281 : Nat.Prime 137756212917335175811249921620705281 :=
  checked (a := 3) (fs := [(2, 60), (5, 1), (43, 1), (555741712812467, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert555741712812467, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert188290067674385839557718870063054849 : Nat.Prime 188290067674385839557718870063054849 :=
  checked (a := 7) (fs := [(2, 60), (3, 2), (239, 1), (75925430192473, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_cons.mpr ⟨cert75925430192473, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert293396916057139156958031359810469889 : Nat.Prime 293396916057139156958031359810469889 :=
  checked (a := 7) (fs := [(2, 60), (3, 2), (2880443, 1), (9816439849, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert2880443, List.forall_mem_cons.mpr ⟨cert9816439849, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert321250820619088347399934708767784961 : Nat.Prime 321250820619088347399934708767784961 :=
  checked (a := 6) (fs := [(2, 60), (5, 1), (31, 1), (41, 1), (3454993, 1), (12690589, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert3454993, List.forall_mem_cons.mpr ⟨cert12690589, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert413268638752005577009374462956535809 : Nat.Prime 413268638752005577009374462956535809 :=
  checked (a := 6) (fs := [(2, 61), (7, 1), (29, 1), (43, 1), (79, 1), (39161, 1), (6636779, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert39161, List.forall_mem_cons.mpr ⟨cert6636779, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert564870203023157699681832833464139777 : Nat.Prime 564870203023157699681832833464139777 :=
  checked (a := 3) (fs := [(2, 61), (12899, 1), (3612277, 1), (5257531, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert12899, List.forall_mem_cons.mpr ⟨cert3612277, List.forall_mem_cons.mpr ⟨cert5257531, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert880190748171417564260735952586014721 : Nat.Prime 880190748171417564260735952586014721 :=
  checked (a := 19) (fs := [(2, 61), (3, 3), (5, 1), (29, 1), (3079, 1), (9887, 1), (3202883, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert29, List.forall_mem_cons.mpr ⟨cert3079, List.forall_mem_cons.mpr ⟨cert9887, List.forall_mem_cons.mpr ⟨cert3202883, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert963752461857265458404467289375113217 : Nat.Prime 963752461857265458404467289375113217 :=
  checked (a := 3) (fs := [(2, 61), (7, 1), (59708715021937169, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert59708715021937169, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1239805916256016897048820052255571969 : Nat.Prime 1239805916256016897048820052255571969 :=
  checked (a := 7) (fs := [(2, 61), (3, 1), (41, 1), (6665947, 1), (655778239, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert41, List.forall_mem_cons.mpr ⟨cert6665947, List.forall_mem_cons.mpr ⟨cert655778239, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert1694610609069473207420119933436035073 : Nat.Prime 1694610609069473207420119933436035073 :=
  checked (a := 3) (fs := [(2, 62), (11, 2), (3036860336975383, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert11, List.forall_mem_cons.mpr ⟨cert3036860336975383, List.forall_mem_nil _⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2640572244514253243878687059830898689 : Nat.Prime 2640572244514253243878687059830898689 :=
  checked (a := 3) (fs := [(2, 62), (89, 1), (6089, 1), (1056579894157, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert89, List.forall_mem_cons.mpr ⟨cert6089, List.forall_mem_cons.mpr ⟨cert1056579894157, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert2891257385571796469752965245886791681 : Nat.Prime 2891257385571796469752965245886791681 :=
  checked (a := 3) (fs := [(2, 62), (5, 1), (147029, 1), (798143, 1), (1068497, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert147029, List.forall_mem_cons.mpr ⟨cert798143, List.forall_mem_cons.mpr ⟨cert1068497, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert3719417748768050960930092234768908289 : Nat.Prime 3719417748768050960930092234768908289 :=
  checked (a := 13) (fs := [(2, 62), (3, 3), (71, 1), (420719958643241, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert71, List.forall_mem_cons.mpr ⟨cert420719958643241, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

set_option maxRecDepth 10000 in
theorem cert8673772156715390077953368409631621121 : Nat.Prime 8673772156715390077953368409631621121 :=
  checked (a := 3) (fs := [(2, 63), (5, 1), (7, 1), (877, 1), (2703401, 1), (11332877, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert877, List.forall_mem_cons.mpr ⟨cert2703401, List.forall_mem_cons.mpr ⟨cert11332877, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by rfl)


end PrimePathCheck
namespace UpwardFiniteUpper
open OMA.S_oeis_a229610 OMA.R_oeis_a229610_R1 PrimePathCheck

private theorem step_mono : Monotone step := by
  intro p q hpq
  exact step_upper (step_mem q).1 (by linarith [(step_mem q).2])

private theorem after (p : ℕ) : ∀ k : ℕ, p ≤ step^[k] p := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := (step_mem (step^[k] p)).2; omega)

private theorem avoid_one {p q : ℕ} (hn : q ≠ p) (hg : q < step p) :
    ∀ k : ℕ, q ≠ step^[k] p := by
  intro k
  cases k with
  | zero => exact hn
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact ne_of_lt (hg.trans_le (after _ _))

private theorem step2 : step 2 = 7 := by
  have lo := (step_mem 2).2
  have hi := step_upper (p := 2) (by decide : Nat.Prime 7) (by decide)
  omega

private theorem step3 : step 3 = 11 := by
  have lo := (step_mem 3).2
  have hi := step_upper (p := 3) (by decide : Nat.Prime 11) (by decide)
  have hn : step 3 ≠ 10 := by
    intro h
    exact (by decide : ¬Nat.Prime 10) (h ▸ (step_mem 3).1)
  omega

private noncomputable def newStart (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s}

private theorem newStart_eq {l : List ℕ} {a : ℕ} (ha : a.Prime)
    (fresh : ∀ s ∈ l, ∀ k : ℕ, a ≠ step^[k] s)
    (old : ∀ p : ℕ, p.Prime → p < a → ∃ s ∈ l, ∃ k : ℕ, p = step^[k] s) :
    newStart l = a := by
  have ha' : a ∈ {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s} := ⟨ha, fresh⟩
  apply le_antisymm (csInf_le' ha')
  apply le_csInf ⟨a, ha'⟩
  intro p hp
  by_contra! h
  obtain ⟨s,hs,k,hk⟩ := old p hp.1 h
  exact hp.2 s hs k hk

private theorem first : newStart [] = 2 := by
  apply newStart_eq Nat.prime_two (by simp)
  intro p hp hl
  have := hp.two_le
  omega

private theorem second : newStart [2] = 3 := by
  apply newStart_eq Nat.prime_three
  · intro s hs
    have he : s = 2 := by simpa using hs
    subst s
    exact avoid_one (by decide) (by rw [step2]; decide)
  · intro p hp hl
    have h : p = 2 := by have := hp.two_le; omega
    exact ⟨2,by simp,0,h⟩

private theorem third : newStart [2,3] = 5 := by
  apply newStart_eq (by decide)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact avoid_one (by decide) (by rw [step2]; decide)
    · exact avoid_one (by decide) (by rw [step3]; decide)
  · intro p hp hl
    have choices : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨3,by simp,0,rfl⟩

private theorem fourth : newStart [2,3,5] = 13 := by
  apply newStart_eq (by decide)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · intro k
      cases k with
      | zero => decide
      | succ k =>
        rw [Function.iterate_succ_apply,step2]
        exact avoid_one (by decide) (by have := (step_mem 7).2; omega) k
    · intro k
      cases k with
      | zero => decide
      | succ k =>
        rw [Function.iterate_succ_apply,step3]
        exact avoid_one (by decide) (by have := (step_mem 11).2; omega) k
    · exact avoid_one (by decide) (by have := (step_mem 5).2; omega)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨3,by simp,0,rfl⟩
    · exact ⟨5,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by simpa using step2.symm⟩
    · exact ⟨3,by simp,1,by simpa using step3.symm⟩

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [newStart (starts r)] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [starts_succ 0, show starts 0 = [] from rfl, first]
  rfl
private theorem starts_two : starts 2 = [2,3] := by
  rw [starts_succ 1, starts_one, second]
  rfl
private theorem starts_three : starts 3 = [2,3,5] := by
  rw [starts_succ 2, starts_two, third]
  rfl
private theorem starts_four : starts 4 = [2,3,5,13] := by
  rw [starts_succ 3, starts_three, fourth]
  rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one] <;> rfl
private theorem start1 : start 1 = 3 := by unfold start; rw [starts_two] <;> rfl
private theorem start2 : start 2 = 5 := by unfold start; rw [starts_three] <;> rfl
private theorem start3 : start 3 = 13 := by unfold start; rw [starts_four] <;> rfl


private theorem path_step {p q r k : ℕ} (prev : T r k ≤ p) (hp : q.Prime) (h : 3*p < q) :
    T r (k+1) ≤ q := by
  rw [succ_eq]
  exact step_upper hp (by omega)

private theorem row0 : (T 0 75 : ℝ)/3^76 < (0.928656:ℝ)*(1-(3:ℝ)/100000000) := by
  have h0 : T 0 0 ≤ 2 := by change start 0 ≤ 2; rw [start0]
  have h1 := path_step h0 cert7 (by decide)
  have h2 := path_step h1 cert23 (by decide)
  have h3 := path_step h2 cert71 (by decide)
  have h4 := path_step h3 cert223 (by decide)
  have h5 := path_step h4 cert673 (by decide)
  have h6 := path_step h5 cert2027 (by decide)
  have h7 := path_step h6 cert6089 (by decide)
  have h8 := path_step h7 cert18269 (by decide)
  have h9 := path_step h8 cert54829 (by decide)
  have h10 := path_step h9 cert164503 (by decide)
  have h11 := path_step h10 cert493523 (by decide)
  have h12 := path_step h11 cert1480571 (by decide)
  have h13 := path_step h12 cert4441721 (by decide)
  have h14 := path_step h13 cert13325171 (by decide)
  have h15 := path_step h14 cert39975553 (by decide)
  have h16 := path_step h15 cert119926691 (by decide)
  have h17 := path_step h16 cert359780077 (by decide)
  have h18 := path_step h17 cert1079340313 (by decide)
  have h19 := path_step h18 cert3238020943 (by decide)
  have h20 := path_step h19 cert9714062893 (by decide)
  have h21 := path_step h20 cert29142188683 (by decide)
  have h22 := path_step h21 cert87426566057 (by decide)
  have h23 := path_step h22 cert262279698173 (by decide)
  have h24 := path_step h23 cert786839094529 (by decide)
  have h25 := path_step h24 cert2360517283627 (by decide)
  have h26 := path_step h25 cert7081551850897 (by decide)
  have h27 := path_step h26 cert21244655552723 (by decide)
  have h28 := path_step h27 cert63733966658209 (by decide)
  have h29 := path_step h28 cert191201899974649 (by decide)
  have h30 := path_step h29 cert573605699923951 (by decide)
  have h31 := path_step h30 cert1720817099771897 (by decide)
  have h32 := path_step h31 cert5162451299315699 (by decide)
  have h33 := path_step h32 cert15487353897947147 (by decide)
  have h34 := path_step h33 cert46462061693841491 (by decide)
  have h35 := path_step h34 cert139386185081524487 (by decide)
  have h36 := path_step h35 cert418158555244573477 (by decide)
  have h37 := path_step h36 cert1254475665733720483 (by decide)
  have h38 := path_step h37 cert3763426997201161601 (by decide)
  have h39 := path_step h38 cert11290280991603484807 (by decide)
  have h40 := path_step h39 cert33870842974810454533 (by decide)
  have h41 := path_step h40 cert101612528924431363637 (by decide)
  have h42 := path_step h41 cert304837586773294090939 (by decide)
  have h43 := path_step h42 cert914512760319882272881 (by decide)
  have h44 := path_step h43 cert2743538280959646818881 (by decide)
  have h45 := path_step h44 cert8230614842878940456671 (by decide)
  have h46 := path_step h45 cert24691844528636821370041 (by decide)
  have h47 := path_step h46 cert74075533585910464110259 (by decide)
  have h48 := path_step h47 cert222226600757731392330799 (by decide)
  have h49 := path_step h48 cert666679802686067936591873 (by decide)
  have h50 := path_step h49 cert2000039408082393065586689 (by decide)
  have h51 := path_step h50 cert6000118224409906917670913 (by decide)
  have h52 := path_step h51 cert18000354673493603543678977 (by decide)
  have h53 := path_step h52 cert54001064022090495654100993 (by decide)
  have h54 := path_step h53 cert162003192066394632264613889 (by decide)
  have h55 := path_step h54 cert486009576205481899397742593 (by decide)
  have h56 := path_step h55 cert1458028728627915803494187009 (by decide)
  have h57 := path_step h56 cert4374086185885436260342824961 (by decide)
  have h58 := path_step h57 cert13122258557670523267352363009 (by decide)
  have h59 := path_step h58 cert39366775673054072523540398081 (by decide)
  have h60 := path_step h59 cert118100327019249474813401497601 (by decide)
  have h61 := path_step h60 cert354300981057751802139925020673 (by decide)
  have h62 := path_step h61 cert1062902943173327464013812989953 (by decide)
  have h63 := path_step h62 cert3188708829520151277027465363457 (by decide)
  have h64 := path_step h63 cert9566126488562106652145641062401 (by decide)
  have h65 := path_step h64 cert28698379465687499899539294257153 (by decide)
  have h66 := path_step h65 cert86095138397065111786401757659137 (by decide)
  have h67 := path_step h66 cert258285415191197136799056221175809 (by decide)
  have h68 := path_step h67 cert774856245573597427206270830510081 (by decide)
  have h69 := path_step h68 cert2324568736720809359268599480451073 (by decide)
  have h70 := path_step h69 cert6973706210162432833607004944596993 (by decide)
  have h71 := path_step h70 cert20921118630487302247815904806043649 (by decide)
  have h72 := path_step h71 cert62763355891461920578505769700294657 (by decide)
  have h73 := path_step h72 cert188290067674385839557718870063054849 (by decide)
  have h74 := path_step h73 cert564870203023157699681832833464139777 (by decide)
  have h75 := path_step h74 cert1694610609069473207420119933436035073 (by decide)
  have hr : (T 0 75 : ℝ) ≤ 1694610609069473207420119933436035073 := by exact_mod_cast h75
  calc (T 0 75 : ℝ)/3^76 ≤ (1694610609069473207420119933436035073:ℝ)/3^76 :=
         div_le_div_of_nonneg_right hr (by positivity)
       _ < _ := by norm_num

private theorem row1 : (T 1 75 : ℝ)/3^76 < (1.447048:ℝ)*(1-(3:ℝ)/100000000) := by
  have h0 : T 1 0 ≤ 3 := by change start 1 ≤ 3; rw [start1]
  have h1 := path_step h0 cert11 (by decide)
  have h2 := path_step h1 cert37 (by decide)
  have h3 := path_step h2 cert113 (by decide)
  have h4 := path_step h3 cert347 (by decide)
  have h5 := path_step h4 cert1049 (by decide)
  have h6 := path_step h5 cert3163 (by decide)
  have h7 := path_step h6 cert9491 (by decide)
  have h8 := path_step h7 cert28477 (by decide)
  have h9 := path_step h8 cert85439 (by decide)
  have h10 := path_step h9 cert256337 (by decide)
  have h11 := path_step h10 cert769019 (by decide)
  have h12 := path_step h11 cert2307059 (by decide)
  have h13 := path_step h12 cert6921179 (by decide)
  have h14 := path_step h13 cert20763541 (by decide)
  have h15 := path_step h14 cert62290633 (by decide)
  have h16 := path_step h15 cert186871907 (by decide)
  have h17 := path_step h16 cert560615723 (by decide)
  have h18 := path_step h17 cert1681847191 (by decide)
  have h19 := path_step h18 cert5045541577 (by decide)
  have h20 := path_step h19 cert15136624739 (by decide)
  have h21 := path_step h20 cert45409874221 (by decide)
  have h22 := path_step h21 cert136229622677 (by decide)
  have h23 := path_step h22 cert408688868051 (by decide)
  have h24 := path_step h23 cert1226066604179 (by decide)
  have h25 := path_step h24 cert3678199812557 (by decide)
  have h26 := path_step h25 cert11034599437699 (by decide)
  have h27 := path_step h26 cert33103798313107 (by decide)
  have h28 := path_step h27 cert99311394939373 (by decide)
  have h29 := path_step h28 cert297934184818181 (by decide)
  have h30 := path_step h29 cert893802554454547 (by decide)
  have h31 := path_step h30 cert2681407663363643 (by decide)
  have h32 := path_step h31 cert8044222990090979 (by decide)
  have h33 := path_step h32 cert24132668970272953 (by decide)
  have h34 := path_step h33 cert72398006910819011 (by decide)
  have h35 := path_step h34 cert217194020732457059 (by decide)
  have h36 := path_step h35 cert651582062197371203 (by decide)
  have h37 := path_step h36 cert1954746186592113617 (by decide)
  have h38 := path_step h37 cert5864238559776340873 (by decide)
  have h39 := path_step h38 cert17592715679329022629 (by decide)
  have h40 := path_step h39 cert52778147037987067919 (by decide)
  have h41 := path_step h40 cert158334441113961203803 (by decide)
  have h42 := path_step h41 cert475003323341883611441 (by decide)
  have h43 := path_step h42 cert1425009970025650834411 (by decide)
  have h44 := path_step h43 cert4275029910076952503271 (by decide)
  have h45 := path_step h44 cert12825089730230857509847 (by decide)
  have h46 := path_step h45 cert38475269190692572529693 (by decide)
  have h47 := path_step h46 cert115425807572077717589107 (by decide)
  have h48 := path_step h47 cert346277422716233152767397 (by decide)
  have h49 := path_step h48 cert1038832268208077449199617 (by decide)
  have h50 := path_step h49 cert3116496804819945417342977 (by decide)
  have h51 := path_step h50 cert9349490414868854577561601 (by decide)
  have h52 := path_step h51 cert28048471246374578430148609 (by decide)
  have h53 := path_step h52 cert84145413739141327476490241 (by decide)
  have h54 := path_step h53 cert252436241225094175544836097 (by decide)
  have h55 := path_step h54 cert757308723677569510820282369 (by decide)
  have h56 := path_step h55 cert2271926171056845011713785857 (by decide)
  have h57 := path_step h56 cert6815778513226689292995133441 (by decide)
  have h58 := path_step h57 cert20447335539683727053682638849 (by decide)
  have h59 := path_step h58 cert61342006619105224356576362497 (by decide)
  have h60 := path_step h59 cert184026019857320739619309879297 (by decide)
  have h61 := path_step h60 cert552078059571985862755973332993 (by decide)
  have h62 := path_step h61 cert1656234178716248070443885395969 (by decide)
  have h63 := path_step h62 cert4968702536149203578493647978497 (by decide)
  have h64 := path_step h63 cert14906107608449668880510652252161 (by decide)
  have h65 := path_step h64 cert44718322825351087304559801925633 (by decide)
  have h66 := path_step h65 cert134154968476055765915072223772673 (by decide)
  have h67 := path_step h66 cert402464905428170648423339434967041 (by decide)
  have h68 := path_step h67 cert1207394716284516701071224808144897 (by decide)
  have h69 := path_step h68 cert3622184148853550607616832689930241 (by decide)
  have h70 := path_step h69 cert10866552446560670413709759855198209 (by decide)
  have h71 := path_step h70 cert32599657339682046117004793922715649 (by decide)
  have h72 := path_step h71 cert97798972019046330312444898808168449 (by decide)
  have h73 := path_step h72 cert293396916057139156958031359810469889 (by decide)
  have h74 := path_step h73 cert880190748171417564260735952586014721 (by decide)
  have h75 := path_step h74 cert2640572244514253243878687059830898689 (by decide)
  have hr : (T 1 75 : ℝ) ≤ 2640572244514253243878687059830898689 := by exact_mod_cast h75
  calc (T 1 75 : ℝ)/3^76 ≤ (2640572244514253243878687059830898689:ℝ)/3^76 :=
         div_le_div_of_nonneg_right hr (by positivity)
       _ < _ := by norm_num

private theorem row2 : (T 2 75 : ℝ)/3^76 < (2.038261:ℝ)*(1-(3:ℝ)/100000000) := by
  have h0 : T 2 0 ≤ 5 := by change start 2 ≤ 5; rw [start2]
  have h1 := path_step h0 cert17 (by decide)
  have h2 := path_step h1 cert53 (by decide)
  have h3 := path_step h2 cert163 (by decide)
  have h4 := path_step h3 cert491 (by decide)
  have h5 := path_step h4 cert1481 (by decide)
  have h6 := path_step h5 cert4447 (by decide)
  have h7 := path_step h6 cert13367 (by decide)
  have h8 := path_step h7 cert40111 (by decide)
  have h9 := path_step h8 cert120349 (by decide)
  have h10 := path_step h9 cert361069 (by decide)
  have h11 := path_step h10 cert1083211 (by decide)
  have h12 := path_step h11 cert3249641 (by decide)
  have h13 := path_step h12 cert9748927 (by decide)
  have h14 := path_step h13 cert29246797 (by decide)
  have h15 := path_step h14 cert87740407 (by decide)
  have h16 := path_step h15 cert263221229 (by decide)
  have h17 := path_step h16 cert789663709 (by decide)
  have h18 := path_step h17 cert2368991137 (by decide)
  have h19 := path_step h18 cert7106973469 (by decide)
  have h20 := path_step h19 cert21320920421 (by decide)
  have h21 := path_step h20 cert63962761267 (by decide)
  have h22 := path_step h21 cert191888283869 (by decide)
  have h23 := path_step h22 cert575664851609 (by decide)
  have h24 := path_step h23 cert1726994554841 (by decide)
  have h25 := path_step h24 cert5180983664551 (by decide)
  have h26 := path_step h25 cert15542950993699 (by decide)
  have h27 := path_step h26 cert46628852981143 (by decide)
  have h28 := path_step h27 cert139886558943449 (by decide)
  have h29 := path_step h28 cert419659676830393 (by decide)
  have h30 := path_step h29 cert1258979030491243 (by decide)
  have h31 := path_step h30 cert3776937091473731 (by decide)
  have h32 := path_step h31 cert11330811274421203 (by decide)
  have h33 := path_step h32 cert33992433823263611 (by decide)
  have h34 := path_step h33 cert101977301469790939 (by decide)
  have h35 := path_step h34 cert305931904409372851 (by decide)
  have h36 := path_step h35 cert917795713228118581 (by decide)
  have h37 := path_step h36 cert2753387139684355777 (by decide)
  have h38 := path_step h37 cert8260161419053067347 (by decide)
  have h39 := path_step h38 cert24780484257159202063 (by decide)
  have h40 := path_step h39 cert74341452771477606269 (by decide)
  have h41 := path_step h40 cert223024358314432818811 (by decide)
  have h42 := path_step h41 cert669073074943298456437 (by decide)
  have h43 := path_step h42 cert2007219224829895369327 (by decide)
  have h44 := path_step h43 cert6021657674489686108037 (by decide)
  have h45 := path_step h44 cert18064973023469058324289 (by decide)
  have h46 := path_step h45 cert54194919070407174972883 (by decide)
  have h47 := path_step h46 cert162584757211221524918681 (by decide)
  have h48 := path_step h47 cert487754271633664574756047 (by decide)
  have h49 := path_step h48 cert1463262815277252341661697 (by decide)
  have h50 := path_step h49 cert4389788445902125769162753 (by decide)
  have h51 := path_step h50 cert13169365338607976842264577 (by decide)
  have h52 := path_step h51 cert39508096018717845131100161 (by decide)
  have h53 := path_step h52 cert118524288058809955486007297 (by decide)
  have h54 := path_step h53 cert355572864182305656596856833 (by decide)
  have h55 := path_step h54 cert1066718592549028032115900417 (by decide)
  have h56 := path_step h55 cert3200155777649687739882274817 (by decide)
  have h57 := path_step h56 cert9600467332966373930714529793 (by decide)
  have h58 := path_step h57 cert28801401998899403267120300033 (by decide)
  have h59 := path_step h58 cert86404205996699898651221164033 (by decide)
  have h60 := path_step h59 cert259212617990119962151986659329 (by decide)
  have h61 := path_step h60 cert777637853970529897341893214209 (by decide)
  have h62 := path_step h61 cert2332913561911654994220276514817 (by decide)
  have h63 := path_step h62 cert6998740685735158637444806475777 (by decide)
  have h64 := path_step h63 cert20996222057205629034721750024193 (by decide)
  have h65 := path_step h64 cert62988666171617859881684762099713 (by decide)
  have h66 := path_step h65 cert188965998514854570436972307808257 (by decide)
  have h67 := path_step h66 cert566897995544573403057315024732161 (by decide)
  have h68 := path_step h67 cert1700693986633760633482200351768577 (by decide)
  have h69 := path_step h68 cert5102081959901284782750362572423169 (by decide)
  have h70 := path_step h69 cert15306245879703875533183734868082689 (by decide)
  have h71 := path_step h70 cert45918737639111687416160572615426049 (by decide)
  have h72 := path_step h71 cert137756212917335175811249921620705281 (by decide)
  have h73 := path_step h72 cert413268638752005577009374462956535809 (by decide)
  have h74 := path_step h73 cert1239805916256016897048820052255571969 (by decide)
  have h75 := path_step h74 cert3719417748768050960930092234768908289 (by decide)
  have hr : (T 2 75 : ℝ) ≤ 3719417748768050960930092234768908289 := by exact_mod_cast h75
  calc (T 2 75 : ℝ)/3^76 ≤ (3719417748768050960930092234768908289:ℝ)/3^76 :=
         div_le_div_of_nonneg_right hr (by positivity)
       _ < _ := by norm_num

private theorem row3 : (T 3 75 : ℝ)/3^76 < (4.753272:ℝ)*(1-(3:ℝ)/100000000) := by
  have h0 : T 3 0 ≤ 13 := by change start 3 ≤ 13; rw [start3]
  have h1 := path_step h0 cert41 (by decide)
  have h2 := path_step h1 cert127 (by decide)
  have h3 := path_step h2 cert383 (by decide)
  have h4 := path_step h3 cert1151 (by decide)
  have h5 := path_step h4 cert3457 (by decide)
  have h6 := path_step h5 cert10391 (by decide)
  have h7 := path_step h6 cert31177 (by decide)
  have h8 := path_step h7 cert93553 (by decide)
  have h9 := path_step h8 cert280673 (by decide)
  have h10 := path_step h9 cert842021 (by decide)
  have h11 := path_step h10 cert2526077 (by decide)
  have h12 := path_step h11 cert7578239 (by decide)
  have h13 := path_step h12 cert22734737 (by decide)
  have h14 := path_step h13 cert68204249 (by decide)
  have h15 := path_step h14 cert204612757 (by decide)
  have h16 := path_step h15 cert613838293 (by decide)
  have h17 := path_step h16 cert1841514887 (by decide)
  have h18 := path_step h17 cert5524544681 (by decide)
  have h19 := path_step h18 cert16573634053 (by decide)
  have h20 := path_step h19 cert49720902163 (by decide)
  have h21 := path_step h20 cert149162706499 (by decide)
  have h22 := path_step h21 cert447488119501 (by decide)
  have h23 := path_step h22 cert1342464358519 (by decide)
  have h24 := path_step h23 cert4027393075579 (by decide)
  have h25 := path_step h24 cert12082179226867 (by decide)
  have h26 := path_step h25 cert36246537680629 (by decide)
  have h27 := path_step h26 cert108739613041889 (by decide)
  have h28 := path_step h27 cert326218839125671 (by decide)
  have h29 := path_step h28 cert978656517377023 (by decide)
  have h30 := path_step h29 cert2935969552131089 (by decide)
  have h31 := path_step h30 cert8807908656393293 (by decide)
  have h32 := path_step h31 cert26423725969179887 (by decide)
  have h33 := path_step h32 cert79271177907539663 (by decide)
  have h34 := path_step h33 cert237813533722618991 (by decide)
  have h35 := path_step h34 cert713440601167857011 (by decide)
  have h36 := path_step h35 cert2140321803503571101 (by decide)
  have h37 := path_step h36 cert6420965410510713473 (by decide)
  have h38 := path_step h37 cert19262896231532140571 (by decide)
  have h39 := path_step h38 cert57788688694596421721 (by decide)
  have h40 := path_step h39 cert173366066083789265251 (by decide)
  have h41 := path_step h40 cert520098198251367795757 (by decide)
  have h42 := path_step h41 cert1560294594754103387281 (by decide)
  have h43 := path_step h42 cert4680883784262310161847 (by decide)
  have h44 := path_step h43 cert14042651352786930485621 (by decide)
  have h45 := path_step h44 cert42127954058360791456889 (by decide)
  have h46 := path_step h45 cert126383862175082374370737 (by decide)
  have h47 := path_step h46 cert379151586525247123112257 (by decide)
  have h48 := path_step h47 cert1137454759575741369336803 (by decide)
  have h49 := path_step h48 cert3412364278804618665787393 (by decide)
  have h50 := path_step h49 cert10237092836682136834539521 (by decide)
  have h51 := path_step h50 cert30711278516265248270319617 (by decide)
  have h52 := path_step h51 cert92133835553176199136018433 (by decide)
  have h53 := path_step h52 cert276401506664032197035425793 (by decide)
  have h54 := path_step h53 cert829204519992835462920142849 (by decide)
  have h55 := path_step h54 cert2487613559987583956759347201 (by decide)
  have h56 := path_step h55 cert7462840679975277506741665793 (by decide)
  have h57 := path_step h56 cert22388522039961579842267250689 (by decide)
  have h58 := path_step h57 cert67165566119888117226522279937 (by decide)
  have h59 := path_step h58 cert201496698359717831925141864449 (by decide)
  have h60 := path_step h59 cert604490095079168132474214547457 (by decide)
  have h61 := path_step h60 cert1813470285237556188818358403073 (by decide)
  have h62 := path_step h61 cert5440410855713654854773469347841 (by decide)
  have h63 := path_step h62 cert16321232567141829255448863178753 (by decide)
  have h64 := path_step h63 cert48963697701427208141404245065729 (by decide)
  have h65 := path_step h64 cert146891093104287154844555146166273 (by decide)
  have h66 := path_step h65 cert440673279312871516568033729445889 (by decide)
  have h67 := path_step h66 cert1322019837938631627353888177258497 (by decide)
  have h68 := path_step h67 cert3966059513815898629056554504028161 (by decide)
  have h69 := path_step h68 cert11898178541447707848730273808121857 (by decide)
  have h70 := path_step h69 cert35694535624343139398861509768511489 (by decide)
  have h71 := path_step h70 cert107083606873029445290239887566438401 (by decide)
  have h72 := path_step h71 cert321250820619088347399934708767784961 (by decide)
  have h73 := path_step h72 cert963752461857265458404467289375113217 (by decide)
  have h74 := path_step h73 cert2891257385571796469752965245886791681 (by decide)
  have h75 := path_step h74 cert8673772156715390077953368409631621121 (by decide)
  have hr : (T 3 75 : ℝ) ≤ 8673772156715390077953368409631621121 := by exact_mod_cast h75
  calc (T 3 75 : ℝ)/3^76 ≤ (8673772156715390077953368409631621121:ℝ)/3^76 :=
         div_le_div_of_nonneg_right hr (by positivity)
       _ < _ := by norm_num

theorem finite_upper : H2 := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3

end UpwardFiniteUpper

theorem OMA.solution : OMA.R_oeis_a229610_R1.H2 := UpwardFiniteUpper.finite_upper
#print axioms OMA.solution
