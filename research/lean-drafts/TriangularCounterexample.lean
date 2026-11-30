import Mathlib

/-!
# A082235: Triangular numbers obtained as a concatenation of successive terms of A081847.

Source: https://oeis.org/A082235
(the underlying sequence is https://oeis.org/A081847)

A081847 (Amarnath Murthy, Apr 10 2003): a(1) = 1, a(n) = smallest positive number such that
the concatenation of a(n-1) and a(n) is a triangular number not obtained earlier.
Data 1, 5, 5, 28, 50, 50, 403, 651, 511, 566, ...

A082235 (Amarnath Murthy, Apr 10 2003) lists those concatenations: 15, 55, 528, 2850, 5050, ...

Conjecture (from the COMMENTS section of A082235, Amarnath Murthy):
Every triangular number other than 3, 6 and 10 is a member. (This is a re-arrangement of
triangular numbers barring 3,6 and 10).

Formalization notes.
* Offset 1 for A081847: `a 1 = 1`, and for `n >= 2` the term `a n` is computed from the state
  after `n - 2` steps. The state carries the previous term together with the finite set of
  triangular numbers already obtained as concatenations, so not obtained earlier means not
  equal to any concatenation of a(i-1), a(i) for 2 <= i < n.
* Concatenation `concat x y = x * 10 ^ (number of decimal digits of y) + y`, i.e. decimal
  digits of x followed by those of y; all terms a(n) are positive, so this is the usual
  concatenation of decimal strings.
* The least such m is taken with `sInf` (which would be 0 for an empty set; the set is in fact
  always nonempty, since there are infinitely many triangular numbers with any given prefix).
* A082235 is formalized as the set of its terms, `concat (a (n-1)) (a n)` for `n >= 2`.
* Triangular numbers are k(k+1)/2 for k >= 0. The conjecture literally also covers 0 and 1,
  but these can never be a concatenation of two positive numbers (any such concatenation is
  at least 11), so 0 and 1 are clearly not intended; they are excluded (hypothesis 1 < t) to
  state the strongest nontrivial reading. 3, 6 and 10 are excluded as in the conjecture.
-/

namespace OMA.S_oeis_a082235

/-- Decimal concatenation of `x` and `y`: the digits of `x` followed by the decimal digits of
`y` (written without leading zeros). For `y > 0` this is the usual concatenation. -/
def concat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- `t` is a triangular number `k(k+1)/2` (here `k = 0` and `k = 1` give `0` and `1`). -/
def IsTriangular (t : ℕ) : Prop := ∃ k : ℕ, t = k * (k + 1) / 2

/-- One step of the construction of A081847. The state is the pair (previous term `p`, finite
set `S` of triangular numbers obtained so far as concatenations). The new term is the least
`m > 0` such that `concat p m` is triangular and not in `S`; then `concat p m` is added. -/
noncomputable def next (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let m := sInf {m : ℕ | 0 < m ∧ IsTriangular (concat st.1 m) ∧ concat st.1 m ∉ st.2}
  (m, insert (concat st.1 m) st.2)

/-- The state after `n` steps, starting from `a(1) = 1` and no triangular number obtained. -/
noncomputable def state (n : ℕ) : ℕ × Finset ℕ := next^[n] (1, ∅)

/-- A081847(n) for `n ≥ 1` (offset 1): `a 1 = 1`, `a 2 = 5`, `a 3 = 5`, `a 4 = 28`, ... -/
noncomputable def a (n : ℕ) : ℕ := (state (n - 1)).1

/-- The terms of A082235: the triangular numbers `concat (a (n-1)) (a n)` for `n ≥ 2`
(15, 55, 528, 2850, 5050, ...). -/
def A082235Set : Set ℕ := {t | ∃ n ≥ 2, t = concat (a (n - 1)) (a n)}

/-- The conjecture: every triangular number other than 3, 6 and 10 (and other than the
trivial values 0 and 1, see the formalization notes) is a term of A082235. -/
def projectTarget : Prop := ∀ t : ℕ, IsTriangular t → 1 < t → t ≠ 3 → t ≠ 6 → t ≠ 10 →
    t ∈ A082235Set

end OMA.S_oeis_a082235


/-! The triangular number 300 cannot split into two positive decimal numerals. -/

namespace A082235Disproof
open OMA.S_oeis_a082235

theorem exists_ok (p : ℕ) (S : Finset ℕ) :
    {m : ℕ | 0 < m ∧ IsTriangular (concat p m) ∧ concat p m ∉ S}.Nonempty := by
  set B := S.sup id + p + 1 with hB
  set N := 10 ^ B with hN
  have hBN : B < N := Nat.lt_pow_self (by norm_num)
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  set A := (10 * p + 1) * N with hA
  have hex : ∃ j : ℕ, 2 * A ≤ j * (j + 1) := ⟨2 * A, by nlinarith⟩
  classical
  set j := Nat.find hex with hj
  have hjA : 2 * A ≤ j * (j + 1) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0] at hjA
    have : 1 ≤ A := by rw [hA]; nlinarith
    omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ 2 * A ≤ i * (i + 1) := Nat.find_min hex (by omega)
  have hmin' : i * (i + 1) < 2 * A := by omega
  have hi9 : i < 9 * N := by
    by_contra hc
    push Not at hc
    have : 9 * N * (9 * N + 1) ≤ i * (i + 1) := Nat.mul_le_mul hc (by omega)
    have hpN : p + 1 ≤ N := by omega
    nlinarith
  set T := j * (j + 1) / 2 with hT
  have hT2 : j * (j + 1) = 2 * T := by
    have := Nat.even_mul_succ_self j
    rw [hT, Nat.mul_div_cancel' (even_iff_two_dvd.mp this)]
  have hTlo : A ≤ T := by omega
  have hThi : T < A + 9 * N := by
    rw [hi] at hT2
    have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    omega
  set m := T - 10 * p * N with hm
  have hAe : A = 10 * p * N + N := by rw [hA]; ring
  have hmlo : N ≤ m := by omega
  have hmhi : m < 10 * N := by omega
  have hm0 : m ≠ 0 := by omega
  have hlen : (Nat.digits 10 m).length = B + 1 := by
    rw [Nat.length_digits 10 m (by norm_num) hm0]
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact hmlo
    · rw [pow_succ]; omega
  have hcat : concat p m = T := by
    unfold concat
    rw [hlen, pow_succ, ← hN]
    have : p * (N * 10) = 10 * p * N := by ring
    rw [this]; omega
  refine ⟨m, by omega, ?_, ?_⟩
  · rw [hcat]; exact ⟨j, rfl⟩
  · rw [hcat]
    intro hs
    have s_le : id T ≤ S.sup id := Finset.le_sup hs
    simp at s_le
    omega

theorem term_positive (n : ℕ) : 0 < (state n).1 := by
  cases n with
  | zero => decide
  | succ n =>
    unfold state
    rw [Function.iterate_succ_apply']
    exact (Nat.sInf_mem (exists_ok _ _)).1

theorem concat_ne_300 {p m : ℕ} (hp : 0 < p) (hm : 0 < m) : concat p m ≠ 300 := by
  let L := (Nat.digits 10 m).length
  have small : m < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have positive : L ≠ 0 := by simp [L, Nat.digits_ne_nil_iff_ne_zero, hm.ne']
  intro h
  change p * 10 ^ L + m = 300 at h
  have pow_le := Nat.le_mul_of_pos_left (10 ^ L) hp
  have digits_lt : L < 3 := by
    by_contra! ge
    have large := Nat.pow_le_pow_right (by decide : 0 < 10) ge
    norm_num at large
    omega
  interval_cases L <;> norm_num at * <;> omega

end A082235Disproof

open OMA.S_oeis_a082235 A082235Disproof in
theorem OMA.disproof : ¬ (OMA.S_oeis_a082235.projectTarget) := by
  intro all
  obtain ⟨n, _, hn⟩ := all 300 ⟨24, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  exact concat_ne_300 (term_positive _) (term_positive _) hn.symm

#print axioms OMA.disproof
