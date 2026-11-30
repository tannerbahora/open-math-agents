import Mathlib

/-!
# OEIS A346979: count of the prime decimal descendants of n

Source: https://oeis.org/A346979
Credit: Sudharsan Rajendiran

A346979(n) is the number of prime decimal descendants of `n`: the prime decimal children of `n`
(primes obtained by appending one decimal digit to `n`), their prime decimal children, and so on.
Ya-Ping Lu conjectured (Aug 2021):
1. `a(n) ≤ 83` for all `n`;
2. `lim_{n->oo} n0/n = 1`, where `n0` is the number of `k ≤ n` with `a(k) = 0`.

Conventions: `m` is a prime decimal descendant of `n` when, for some `j ≥ 1`, deleting the last `j`
digits of `m` gives `n` (that is, `m / 10^j = n`) and every intermediate number `m / 10^i` with
`i < j` is prime. For `n = 0` these are exactly the right-truncatable primes, giving `a(0) = 83`.
We count with `Set.encard` (a value in `ℕ∞`), so conjecture 1 also asserts that each set of
descendants is finite. The offset is 0.
-/

namespace OMA.S_oeis_a346979

/-- `m` is a prime decimal descendant of `n`. -/
def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

/-- A346979(n): the number of prime decimal descendants of `n` (as an element of `ℕ∞`). -/
noncomputable def a (n : ℕ) : ℕ∞ :=
  {m : ℕ | IsDesc n m}.encard

def originalTarget : Prop :=
    (∀ n : ℕ, a n ≤ 83) ∧
    Filter.Tendsto
      (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1)

end OMA.S_oeis_a346979

/- Decimal descendants beyond zero separate into a depth bound and a finite
count at each positive prefix. The zero root is the classical finite
right-truncatable-prime tree. -/
namespace OMA.R_oeis_a346979_R1

open OMA.S_oeis_a346979

/-- Chains descending from a positive root stop within 83 digits. -/
def H1 : Prop := ∀ n m j : ℕ, 0 < n → 1 ≤ j → m/10^j = n →
  (∀ i < j, (m/10^i).Prime) → j ≤ 83

/-- Count only the finite window of the first 83 levels of each positive root. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  Set.ncard {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 83 ∧ m/10^j = n ∧
    ∀ i < j, (m/10^i).Prime} ≤ 83

/-- The right-truncatable primes, whose root is zero. -/
def H3 : Prop := a 0 ≤ 83

/-- Roots with no prime descendants have natural density one. -/
def H4 : Prop := Filter.Tendsto
  (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / N)
  Filter.atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → OMA.S_oeis_a346979.originalTarget := by
  intro depth count root density
  refine ⟨?_, density⟩
  intro n
  by_cases hn : n = 0
  · simpa only [hn, H3] using root
  have positive : 0 < n := Nat.pos_of_ne_zero hn
  let short := {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 83 ∧ m/10^j = n ∧ ∀ i < j, (m/10^i).Prime}
  have eq : {m | IsDesc n m} = short := by
    ext m
    constructor
    · rintro ⟨j,hj,hr,hp⟩
      exact ⟨j,hj,depth n m j positive hj hr hp,hr,hp⟩
    · rintro ⟨j,hj,_,hr,hp⟩
      exact ⟨j,hj,hr,hp⟩
  have finite : short.Finite := by
    apply (Set.finite_Iio ((n+1)*10^83)).subset
    rintro m ⟨j,_,hj,hr,_⟩
    have less : m/10^j < n+1 := by omega
    have bound := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^j)).mp less
    exact bound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
  change ({m | IsDesc n m} : Set ℕ).encard ≤ 83
  rw [eq, ← finite.cast_ncard_eq]
  exact_mod_cast count n positive

end OMA.R_oeis_a346979_R1

#print axioms OMA.R_oeis_a346979_R1.main
