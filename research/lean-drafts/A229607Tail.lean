import Mathlib

/-!
# OEIS A229607: prime array where each prime p is followed by the greatest prime < 2p

Source: https://oeis.org/A229607
Credit: Sudharsan Rajendiran

A229607 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 2p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/2^k` exists, and that for rows 1 to 4 the limits are
`0.303976...`, `4.249137...`, `6.857407...`, `12.235210...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.303976 ≤ c < 0.303977`). The entry also conjectures that row 1 is A006992 (true by
definition) and that column 1 is A104272 (false, as noted in the entry by Pontus von Brömssen:
column 1 is A164368); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/2^k` (with `k ≥ 1`) is `T r (k-1) / 2^k`, i.e. we take the limit
of `T r k / 2^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229607

/-- The greatest prime `< 2p` (the greatest prime `≤ 2p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * p - 1)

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

/-- `c` is the limit of `r(k)/2^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 2 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.303976 : ℝ) ≤ c ∧ c < 0.303977) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (4.249137 : ℝ) ≤ c ∧ c < 4.249138) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (6.857407 : ℝ) ≤ c ∧ c < 6.857408) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (12.235210 : ℝ) ≤ c ∧ c < 12.235211) := by
  sorry

end OMA.S_oeis_a229607


/-! Kimberling's A229607. Every normalized row converges by monotonicity.
The numerical part uses two finite witnesses and a uniform prime-gap
estimate. The latter follows from Cully-Hugill and Lee, Table 2 at
log x₀ = 300 (arXiv:2103.05986v3), and Axler, Integers 18 (2018),
Theorem 4, quartic estimate. -/

namespace OMA.R_oeis_a229607_R1
open OMA.S_oeis_a229607 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4,
  (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤
    ((T i.val 450 : ℝ)/2^451)*(1-(201:ℝ)/10000000000)

def H2 : Prop := ∀ i : Fin 4, (T i.val 36 : ℝ) / 2^37 <
  (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i

def H3 : Prop := ∀ k n : ℕ, 450 ≤ k → (3:ℝ)/10 ≤ (n:ℝ)/2^(k+1) →
  (2*(n:ℝ)) * (1 - (if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4)) ≤
    (step n : ℝ)

theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 2^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 2 * T r k := by
    change step^[k+1] (start r) ≤ 2 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 2 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 2^(k+1+1) ≤ (T r k : ℝ) / 2^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (2:ℝ)^(k+1) by positivity)]

theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 2^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 2^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

theorem budget_exists :
    ∃ B : ℕ → ℝ, B 450 = 0 ∧
      (∀ k : ℕ, 450 ≤ k → B k ≤ (201:ℝ)/10000000000) ∧
      ∀ k : ℕ, 450 ≤ k →
        B k + (if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4) ≤ B (k+1) := by
  let B (k : ℕ) : ℝ := if k < 3750 then ((k:ℝ)-450)/230000000000
    else 3300/230000000000 + 300/3749^3 - 300/((k:ℝ)-1)^3
  refine ⟨B, by norm_num [B], ?_, ?_⟩
  · intro k _
    by_cases h : k < 3750
    · have hr : (k:ℝ) < 3750 := by exact_mod_cast h
      simp only [B, if_pos h]
      linarith
    · have hm : 0 < (k:ℝ)-1 := by
        apply sub_pos.mpr
        exact_mod_cast (show 1 < k by omega)
      have hn : 0 ≤ 300/((k:ℝ)-1)^3 := by positivity
      calc B k ≤ 3300/230000000000 + 300/3749^3 := by
             dsimp only [B]
             rw [if_neg h]
             linarith
           _ ≤ _ := by norm_num
  · intro k _
    by_cases hn : k + 1 < 3750
    · have hk : k < 3750 := by omega
      simp only [B, if_pos hk, if_pos hn, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk : k < 3750
      · have he : k = 3749 := by omega
        subst k
        norm_num [B]
      · have hr : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hkpos : (0:ℝ) < k := by linarith
        have hmpos : (0:ℝ) < (k:ℝ)-1 := by linarith
        have heq : (300/((k:ℝ)-1)^3 - 300/(k:ℝ)^3) - 900/(k:ℝ)^4 =
            300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) := by
          field_simp [hkpos.ne', hmpos.ne'] <;> ring
        have hpos : 0 ≤ 300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) :=
          div_nonneg (by nlinarith [sq_nonneg ((k:ℝ)-1)]) (by positivity)
        simp only [B, if_neg hk, if_neg hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith

theorem lower_uniform (hfinite : H1) (hgap : H3) (i : Fin 4) : ∀ k : ℕ,
    (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ (T i.val k : ℝ)/2^(k+1) := by
  let a (k : ℕ) : ℝ := (T i.val k : ℝ)/2^(k+1)
  let L := (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i
  let d (k : ℕ) : ℝ := if k < 3750 then 1/230000000000 else 900/(k:ℝ)^4
  have hi : L ≤ a 450 * (1 - (201:ℝ)/10000000000) := hfinite i
  have hL : (3:ℝ)/10 ≤ L := by fin_cases i <;> norm_num [L]
  have a450 : 0 ≤ a 450 := by dsimp only [a]; positivity
  obtain ⟨B, hb, hmax, hinc⟩ := budget_exists
  have bound (k : ℕ) (hk : 450 ≤ k) : L ≤ a 450 * (1 - B k) :=
    hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmax k hk]) a450)
  have induction_bound (k : ℕ) (hk : 450 ≤ k) : a 450 * (1 - B k) ≤ a k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hfloor := hL.trans ((bound k hk).trans ih)
      have hg : (2 * (T i.val k : ℝ)) * (1 - d k) ≤ (step (T i.val k) : ℝ) :=
        hgap k (T i.val k) hk hfloor
      have hs : T i.val (k+1) = step (T i.val k) :=
        Function.iterate_succ_apply' step k (start i.val)
      have hn : a k * (1 - d k) ≤ a (k+1) := by
        dsimp only [a]
        rw [hs, pow_succ (2:ℝ) (k+1)]
        calc (T i.val k : ℝ) / 2^(k+1) * (1 - d k) =
              (2*(T i.val k : ℝ)*(1-d k))/(2^(k+1)*2) := by
                field_simp
                <;> ring
             _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have ha : a k ≤ a 450 := ratio_antitone i.val hk
      have hmul := mul_le_mul_of_nonneg_right ha hd
      have hb' : B k + d k ≤ B (k+1) := hinc k hk
      have hmul' := mul_le_mul_of_nonneg_left hb' a450
      nlinarith only [ih, hn, hmul, hmul']
  intro k
  change L ≤ a k
  by_cases hk : 450 ≤ k
  · exact (bound k hk).trans (induction_bound k hk)
  · have hsmall : a 450 ≤ a k := ratio_antitone i.val (by omega)
    exact hi.trans ((by linarith : a 450 * (1 - (201:ℝ)/10000000000) ≤ a 450).trans hsmall)


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a229607.main := by
  intro hfinite hupper hgap
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i := by
    exact ⟨_, row_limit i.val, le_ciInf (lower_uniform hfinite hgap i),
      (ciInf_le (ratio_bddBelow i.val) 36).trans_lt (hupper i)⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229607_R1
#print axioms OMA.R_oeis_a229607_R1.main
