import OMAStatements.S_oeis_a235146
import Mathlib

namespace Record235146

open OMA.S_oeis_a235146

private def factorImage (p : ℕ) : ℕ := if p = 2 then 2 else revbits p

private theorem factorization_formula {n : ℕ} (hn : n ≠ 0) :
    A235027 n = n.factorization.prod (fun p e => factorImage p ^ e) := by
  rw [A235027, if_neg hn]
  rfl

theorem transform_zero : A235027 0 = 0 := by simp [A235027]

theorem transform_one : A235027 1 = 1 := by simp [A235027]

theorem transform_mul (a b : ℕ) : A235027 (a*b) = A235027 a * A235027 b := by
  by_cases ha : a = 0
  · simp [ha, transform_zero]
  by_cases hb : b = 0
  · simp [hb, transform_zero]
  rw [factorization_formula (mul_ne_zero ha hb), factorization_formula ha,
    factorization_formula hb, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem transform_prime {p : ℕ} (hp : p.Prime) :
    A235027 p = if p = 2 then 2 else revbits p := by
  rw [factorization_formula hp.ne_zero, hp.factorization]
  simp [Finsupp.prod_single_index, factorImage]

theorem iter_mul (t a b : ℕ) :
    A235027^[t] (a * b) = A235027^[t] a * A235027^[t] b := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, transform_mul]

private theorem iter_zero (t : ℕ) : A235027^[t] 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, transform_zero]

private theorem iter_one (t : ℕ) : A235027^[t] 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, transform_one]

/-- Equality of two iterates on the primes below a threshold extends to every
natural number below the same threshold. No lower bound for the preperiod of
any composite is needed. -/
theorem lift_factor_returns {t u n : ℕ}
    (factor_returns : ∀ p ∈ n.primeFactorsList, A235027^[t] p = A235027^[u] p) :
    A235027^[t] n = A235027^[u] n := by
  by_cases hzero : n = 0
  · simp [hzero, iter_zero]
  have list_returns : ∀ l : List ℕ,
      (∀ p ∈ l, A235027^[t] p = A235027^[u] p) →
      A235027^[t] l.prod = A235027^[u] l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [iter_one]
    | cons p ps ih =>
      intro hp
      rw [List.prod_cons, iter_mul, iter_mul,
        hp p (List.mem_cons_self), ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
  have out := list_returns n.primeFactorsList factor_returns
  simpa only [Nat.prod_primeFactorsList hzero] using out

theorem lift_prime_returns {B t u : ℕ}
    (prime_returns : ∀ p : ℕ, p.Prime → p < B → A235027^[t] p = A235027^[u] p)
    {n : ℕ} (hn : n < B) : A235027^[t] n = A235027^[u] n :=
  lift_factor_returns fun p hp => prime_returns p
    (Nat.prime_of_mem_primeFactorsList hp) (lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList hp) hn)

theorem digits_rev {p : ℕ} (hp : Odd p) :
    Nat.digits 2 (revbits p) = (Nat.digits 2 p).reverse := by
  apply Nat.digits_ofDigits 2 (by decide : 1 < 2)
  · intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp hd)
  · intro h
    have hodd := Nat.odd_iff.mp hp
    have hpos : 0 < p := by omega
    simp [Nat.digits_def' (by decide : 1 < 2) hpos, hodd]

theorem rev_involutive {p : ℕ} (hp : Odd p) : revbits (revbits p) = p := by
  change Nat.ofDigits 2 (Nat.digits 2 (revbits p)).reverse = p
  rw [digits_rev hp, List.reverse_reverse, Nat.ofDigits_digits]

theorem rev_odd {p : ℕ} (hp : p ≠ 0) : Odd (revbits p) := by
  let L := Nat.digits 2 p
  have hn : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp
  have last : L.getLast hn = 1 := by
    have hnz : L.getLast hn ≠ 0 := Nat.getLast_digit_ne_zero 2 hp
    have hlt : L.getLast hn < 2 :=
      Nat.digits_lt_base (by decide) (List.getLast_mem hn)
    omega
  have repr := List.dropLast_concat_getLast hn
  rw [last] at repr
  change Odd (Nat.ofDigits 2 L.reverse)
  rw [← repr, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons, Nat.odd_iff]
  omega

theorem rev_lt_two_mul {p : ℕ} (hp : p ≠ 0) : revbits p < 2 * p := by
  have bound := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 p).reverse)
    (by decide : 1 < 2) (fun d hd => Nat.digits_lt_base (by decide : 1 < 2)
      (List.mem_reverse.mp hd))
  rw [List.length_reverse] at bound
  exact bound.trans_le (Nat.base_pow_length_digits_le 2 p (by decide) hp)

theorem prime_image_period_two {p : ℕ} (hp : p.Prime) (himage : (A235027 p).Prime) :
    A235027^[2] p = p := by
  change A235027 (A235027 p) = p
  by_cases htwo : p = 2
  · subst p
    have h : A235027 2 = 2 := by simpa using transform_prime Nat.prime_two
    rw [h, h]
  have hodd := hp.eq_two_or_odd'.resolve_left htwo
  have h : A235027 p = revbits p := by simpa only [if_neg htwo] using transform_prime hp
  rw [h] at himage ⊢
  have hne : revbits p ≠ 2 := by
    intro he
    have twice := rev_involutive hodd
    rw [he, show revbits 2 = 1 by decide] at twice
    exact hp.ne_one twice.symm
  rw [transform_prime himage, if_neg hne, rev_involutive hodd]

/-- A bad prime at positive depth has a composite image and at least one
prime divisor of that image bad at the previous depth. This makes reverse
enumeration possible without explicitly computing all iterates below B. -/
theorem descend_bad {p d : ℕ} (hp : p.Prime)
    (bad : A235027^[d+3] p ≠ A235027^[d+1] p) :
    ¬ (A235027 p).Prime ∧ ∃ q : ℕ, q.Prime ∧ q ∣ A235027 p ∧
       A235027^[d+2] q ≠ A235027^[d] q := by
  constructor
  · intro hprime
    apply bad
    change A235027^[(d+1)+2] p = A235027^[d+1] p
    rw [Function.iterate_add_apply, prime_image_period_two hp hprime]
  · by_contra! all_good
    apply bad
    have eqn : A235027^[d+2] (A235027 p) = A235027^[d] (A235027 p) :=
      lift_factor_returns fun q hq =>
        all_good q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
    exact eqn

/-- Any positive return, even one with a period other than two, places an
iterate in precisely the set whose infimum defines the published preperiod. -/
theorem preperiod_le_of_return {n t m : ℕ} (hm : 1 ≤ m)
    (ht : A235027^[t + m] n = A235027^[t] n) : A235145 n ≤ t := by
  unfold A235145
  apply csInf_le'
  exact ⟨m, hm, ht⟩

/-- The transition into a fixed point at time nine rules out every possible
positive period beginning at time eight or earlier. -/
theorem preperiod_nine {n : ℕ}
    (fixed : A235027^[10] n = A235027^[9] n)
    (changed : A235027^[8] n ≠ A235027^[9] n) : A235145 n = 9 := by
  apply le_antisymm (preperiod_le_of_return (t := 9) (m := 1) (by decide) fixed)
  unfold A235145
  apply le_csInf
  · exact ⟨9, 1, by decide, fixed⟩
  intro j hj
  by_contra! small
  obtain ⟨m, hm, hjm⟩ := hj
  have periodic : Function.IsPeriodicPt A235027 m (A235027^[j] n) := by
    change A235027^[m] (A235027^[j] n) = A235027^[j] n
    rw [← Function.iterate_add_apply, Nat.add_comm m j]
    exact hjm
  have at8 : Function.IsPeriodicPt A235027 m (A235027^[8] n) := by
    have h := periodic.apply_iterate (8-j)
    rw [← Function.iterate_add_apply, show 8-j+j = 8 by omega] at h
    exact h
  have at9 : Function.IsPeriodicPt A235027 m (A235027^[9] n) := by
    rw [show A235027^[9] n = A235027 (A235027^[8] n) from
      Function.iterate_succ_apply' A235027 8 n]
    exact at8.apply
  apply changed
  apply at8.eq_of_apply_eq_same at9 (by omega)
  change A235027 (A235027^[8] n) = A235027 (A235027^[9] n)
  exact (Function.iterate_succ_apply' A235027 8 n).symm.trans
    (fixed.symm.trans (Function.iterate_succ_apply' A235027 9 n))

/-- The only global numerical hypothesis left is a uniform bound for prime
inputs smaller than the proposed counterexample. -/
theorem least_from_prime_certificate {B : ℕ}
    (prime_returns : ∀ p : ℕ, p.Prime → p < B → A235027^[10] p = A235027^[8] p)
    (fixed : A235027^[10] B = A235027^[9] B)
    (changed : A235027^[8] B ≠ A235027^[9] B) :
    IsLeast {k : ℕ | A235145 k = 9} B := by
  refine ⟨preperiod_nine fixed changed, ?_⟩
  intro k hk
  change A235145 k = 9 at hk
  by_contra! small
  have early := preperiod_le_of_return (t := 8) (m := 2) (by decide)
    (lift_prime_returns prime_returns small)
  omega

end Record235146
