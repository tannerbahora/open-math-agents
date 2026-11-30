import Mathlib

/-!
# OEIS A229609: prime array where each prime p is followed by the greatest prime < 3p

Source: https://oeis.org/A229609
Credit: Sudharsan Rajendiran

A229609 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 3p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/3^k` exists, and that for rows 1 to 4 the limits are
`0.431270...`, `0.636059...`, `3.229697...`, `5.015914...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.431270 ≤ c < 0.431271`). The entry also conjectures that row 1 is A126031 (true
by definition) and that column 1 is A164952 (whose name, read literally, does not match its data
for the primes 5 and 7); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/3^k` (with `k ≥ 1`) is `T r (k-1) / 3^k`, i.e. we take the limit
of `T r k / 3^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229609

/-- The greatest prime `< 3p` (the greatest prime `≤ 3p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (3 * p - 1)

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
    (∃ c : ℝ, RowLimit 0 c ∧ (0.431270 : ℝ) ≤ c ∧ c < 0.431271) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (0.636059 : ℝ) ≤ c ∧ c < 0.636060) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (3.229697 : ℝ) ≤ c ∧ c < 3.229698) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (5.015914 : ℝ) ≤ c ∧ c < 5.015915) := by
  sorry

end OMA.S_oeis_a229609


/-! A real monotone convergence argument proves existence for every row. For
the four decimal intervals the lower endpoints require control at every
iteration, whereas one finite value below each upper endpoint is sufficient.
The prime iteration and proposed intervals are from Clark Kimberling's
OEIS A229609 (September 2013). -/

namespace OMA.R_oeis_a229609_R1

open OMA.S_oeis_a229609 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4, ∀ k : ℕ,
  (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤
    (T i.val k : ℝ) / 3^(k+1)
def H2 : Prop := ∀ i : Fin 4, ∃ k : ℕ,
  (T i.val k : ℝ) / 3^(k+1) <
    (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i

theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 3^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 3 * T r k := by
    change step^[k+1] (start r) ≤ 3 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 3 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 3^(k+1+1) ≤ (T r k : ℝ) / 3^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (3 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (3:ℝ)^(k+1) by positivity)]

theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 3^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 3^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229609.main := by
  intro hlo hup
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.431271, 0.636060, 3.229698, 5.015915] : Fin 4 → ℝ) i := by
    obtain ⟨k, hk⟩ := hup i
    exact ⟨_, row_limit i.val, le_ciInf (hlo i), (ciInf_le (ratio_bddBelow i.val) k).trans_lt hk⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229609_R1

#print axioms OMA.R_oeis_a229609_R1.main


/-! The interval inputs are Theorem 1 and Table 2 (log x₀ = 75) of Cully-Hugill and Lee,
arXiv:2103.05986v3, and Theorem 4 of Axler, “New estimates for some functions
defined over primes”, Integers 18 (2018), A52. The cumulative tail after index 75 costs less than
three parts in one hundred million of the value at that index. -/

namespace OMA.R_oeis_a229609_R1_H1_R1

open OMA.S_oeis_a229609 OMA.R_oeis_a229609_R1

def H1 : Prop := ∀ i : Fin 4,
  (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i ≤
    ((T i.val 75 : ℝ) / 3^76) * (1 - (3:ℝ)/100000000)

def H2 : Prop := ∀ x : ℝ, Real.exp 75 < x → ∃ p : ℕ,
  p.Prime ∧ x*(1-1/174043000000) < p ∧ (p:ℝ) ≤ x

def H3 : Prop := ∀ x : ℝ, 6034256 ≤ x → ∃ p : ℕ,
  p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*(1+0.087/(Real.log x)^3)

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

theorem local_gaps : H2 → H3 → ∀ k n : ℕ, 75 ≤ k → (2:ℝ)/5 ≤ (n:ℝ)/3^(k+1) →
  (3*(n:ℝ)) * (1 - (if k < 2500 then (1:ℝ)/170000000000 else 1/(10*(k:ℝ)^3))) ≤
    (step n : ℝ) := by
  intro hmedium hlarge k n hk hfloor
  have hpow : (0:ℝ) < 3^(k+1) := by positivity
  have hsize := (le_div_iff₀ hpow).mp hfloor
  rw [pow_succ] at hsize
  have hkpow : (3:ℝ)^k ≤ n := by nlinarith [show 0 ≤ (3:ℝ)^k by positivity]
  have hone : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have hk15 : (3:ℝ)^15 ≤ (3:ℝ)^k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hnum : (6034256:ℝ) ≤ n := (by norm_num : (6034256:ℝ) ≤ 3^15).trans (hk15.trans hkpow)
  have hpos : (0:ℝ) < n := by linarith
  have hnn : 2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have he : Real.exp (k:ℝ) ≤ (3:ℝ)^k := by
    calc Real.exp (k:ℝ) = (Real.exp 1)^k := by simpa using Real.exp_nat_mul 1 k
         _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have greatest {p : ℕ} (hpp : p.Prime) (hp : (p:ℝ) ≤ 3*n) : (p:ℝ) ≤ step n := by
    have hnle : p ≤ 3*n := by exact_mod_cast hp
    have hne : p ≠ 3*n := by
      rintro rfl
      have hd : 3 ∣ 3*n := dvd_mul_right 3 n
      rcases (Nat.dvd_prime hpp).mp hd with h | h <;> omega
    have hg : p ≤ step n := Nat.le_findGreatest (by omega : p ≤ 3*n-1) hpp
    exact_mod_cast hg
  by_cases hband : k < 2500
  · rw [if_pos hband]
    have h75 : Real.exp 75 ≤ Real.exp (k:ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hk)
    have threshold : Real.exp 75 < 3*(n:ℝ) := lt_of_le_of_lt (h75.trans (he.trans hkpow)) (by linarith)
    obtain ⟨p, hpp, hpl, hpu⟩ := hmedium _ threshold
    exact (show 3*(n:ℝ)*(1-1/170000000000) ≤ 3*(n:ℝ)*(1-1/174043000000) by
      apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)).trans (hpl.le.trans (greatest hpp hpu))
  · rw [if_neg hband]
    let d : ℝ := 1/(10*(k:ℝ)^3)
    let x : ℝ := 3*(n:ℝ)*(1-d)
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkp : (0:ℝ) < k := by linarith
    have hdk : 0 < d := by dsimp only [d]; positivity
    have hdsmall : d ≤ 1/10 := by
      dsimp only [d]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [one_le_pow₀ (n := 3) hkr]
    have hnx : (n:ℝ) ≤ x := by
      dsimp only [x]
      nlinarith [mul_le_mul_of_nonneg_left hdsmall hpos.le]
    have xp : 0 < x := hpos.trans_le hnx
    have hklog : (k:ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le xp).mpr (he.trans (hkpow.trans hnx))
    have hlog : 0.087/(Real.log x)^3 ≤ d := by
      calc 0.087/(Real.log x)^3 ≤ 0.087/(k:ℝ)^3 :=
             div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hkp.le hklog 3)
           _ ≤ (1/10)/(k:ℝ)^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
           _ = d := by dsimp only [d]; ring
    obtain ⟨p,hpp,hpl,hpu⟩ := hlarge x (hnum.trans hnx)
    have hshrunk : x*(1+d) ≤ 3*(n:ℝ) := by
      dsimp only [x]
      nlinarith [mul_nonneg (show 0 ≤ 3*(n:ℝ) by positivity) (sq_nonneg d)]
    have hbound : (p:ℝ) ≤ 3*(n:ℝ) :=
      hpu.trans ((mul_le_mul_of_nonneg_left (by linarith : 1+0.087/(Real.log x)^3 ≤ 1+d) xp.le).trans hshrunk)
    exact hpl.le.trans (greatest hpp hbound)


theorem main : H1 → H2 → H3 → OMA.R_oeis_a229609_R1.H1 := by
  intro hfinite hmedium hlarge i
  have hgap := local_gaps hmedium hlarge
  let a (k : ℕ) : ℝ := (T i.val k : ℝ)/3^(k+1)
  let L := (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i
  let d (k : ℕ) : ℝ := if k < 2500 then 1/170000000000 else 1/(10*(k:ℝ)^3)
  have hi : L ≤ a 75 * (1 - (3:ℝ)/100000000) := hfinite i
  have hL : (2:ℝ)/5 ≤ L := by fin_cases i <;> norm_num [L]
  have a75 : 0 ≤ a 75 := by dsimp only [a]; positivity
  obtain ⟨B, hb, hmax, hinc⟩ := budget_exists
  have bound (k : ℕ) (hk : 75 ≤ k) : L ≤ a 75 * (1 - B k) :=
    hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmax k hk]) a75)
  have induction_bound (k : ℕ) (hk : 75 ≤ k) : a 75 * (1 - B k) ≤ a k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hfloor := hL.trans ((bound k hk).trans ih)
      have hg : (3 * (T i.val k : ℝ)) * (1 - d k) ≤ (step (T i.val k) : ℝ) :=
        hgap k (T i.val k) hk hfloor
      have hs : T i.val (k+1) = step (T i.val k) :=
        Function.iterate_succ_apply' step k (start i.val)
      have hn : a k * (1 - d k) ≤ a (k+1) := by
        dsimp only [a]
        rw [hs, pow_succ (3:ℝ) (k+1)]
        calc (T i.val k : ℝ) / 3^(k+1) * (1 - d k) =
              (3*(T i.val k : ℝ)*(1-d k))/(3^(k+1)*3) := by
                field_simp
                <;> ring
             _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have ha : a k ≤ a 75 := ratio_antitone i.val hk
      have hmul := mul_le_mul_of_nonneg_right ha hd
      have hb' : B k + d k ≤ B (k+1) := hinc k hk
      have hmul' := mul_le_mul_of_nonneg_left hb' a75
      nlinarith only [ih, hn, hmul, hmul']
  intro k
  change L ≤ a k
  by_cases hk : 75 ≤ k
  · exact (bound k hk).trans (induction_bound k hk)
  · have hsmall : a 75 ≤ a k := ratio_antitone i.val (by omega)
    exact hi.trans ((by linarith : a 75 * (1 - (3:ℝ)/100000000) ≤ a 75).trans hsmall)

end OMA.R_oeis_a229609_R1_H1_R1
#print axioms OMA.R_oeis_a229609_R1_H1_R1.main
