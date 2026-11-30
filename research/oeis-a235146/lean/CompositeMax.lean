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


namespace Record235146

open OMA.S_oeis_a235146
open scoped ArithmeticFunction.Omega

private theorem prime_image_gt_one {p : ℕ} (hp : p.Prime) : 1 < A235027 p := by
  by_cases ht : p = 2
  · subst p
    rw [transform_prime Nat.prime_two] <;> decide
  rw [transform_prime hp, if_neg ht]
  have twice := rev_involutive (hp.eq_two_or_odd'.resolve_left ht)
  by_contra! small
  have cases' : revbits p = 0 ∨ revbits p = 1 := by omega
  rcases cases' with hz | ho
  · rw [hz, show revbits 0 = 0 by decide] at twice
    exact hp.ne_zero twice.symm
  · rw [ho, show revbits 1 = 1 by decide] at twice
    exact hp.ne_one twice.symm

private theorem two_zero : A235027^[2] 0 = 0 := by
  change A235027 (A235027 0) = 0
  rw [transform_zero, transform_zero]

private theorem two_one : A235027^[2] 1 = 1 := by
  change A235027 (A235027 1) = 1
  rw [transform_one, transform_one]

/-- Factor count never decreases. At the first step where it stays constant,
every prime factor is carried to another prime and returns after two steps. -/
theorem factor_count_profile (n : ℕ) :
    (n ≠ 0 → A235027 n ≠ 0) ∧ Ω n ≤ Ω (A235027 n) ∧
    (Ω n = Ω (A235027 n) → A235027^[2] n = n) := by
  induction n using Nat.recOnMul with
  | zero => simp [transform_zero, two_zero]
  | one => simp [transform_one, two_one]
  | prime p hp =>
    have h := prime_image_gt_one hp
    have hg := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr h
    rw [ArithmeticFunction.cardFactors_apply_prime hp]
    exact ⟨fun _ => by omega, by omega, fun eq =>
      prime_image_period_two hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp eq.symm)⟩
  | mul a b ia ib =>
    by_cases ha : a = 0
    · subst a
      simp [transform_zero, two_zero]
    by_cases hb : b = 0
    · subst b
      simp [transform_zero, two_zero]
    obtain ⟨na, ma, sa⟩ := ia
    obtain ⟨nb, mb, sb⟩ := ib
    have fa := na ha
    have fb := nb hb
    refine ⟨fun _ => by rw [transform_mul]; exact mul_ne_zero fa fb, ?_, ?_⟩
    · rw [transform_mul, ArithmeticFunction.cardFactors_mul ha hb,
        ArithmeticFunction.cardFactors_mul fa fb]
      omega
    · intro eq
      rw [transform_mul, ArithmeticFunction.cardFactors_mul ha hb,
        ArithmeticFunction.cardFactors_mul fa fb] at eq
      rw [iter_mul, sa (by omega), sb (by omega)]

private theorem count_le_iter (n t : ℕ) : Ω n ≤ Ω (A235027^[t] n) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (factor_count_profile _).2.1

/-- An arbitrary positive period implies period two (a fixed point qualifies). -/
theorem periodic_iff_two (n : ℕ) :
    (∃ m : ℕ, 1 ≤ m ∧ A235027^[m] n = n) ↔ A235027^[2] n = n := by
  constructor
  · rintro ⟨m, hm, hret⟩
    cases m with
    | zero => omega
    | succ m =>
      have upper := count_le_iter (A235027 n) m
      change Ω (A235027 n) ≤ Ω (A235027^[m+1] n) at upper
      rw [hret] at upper
      exact (factor_count_profile n).2.2 (le_antisymm (factor_count_profile n).2.1 upper)
  · exact fun h => ⟨2, by decide, h⟩

private theorem count_eq_of_two {n : ℕ} (h : A235027^[2] n = n) :
    Ω n = Ω (A235027 n) := by
  have upper := (factor_count_profile (A235027 n)).2.1
  change Ω (A235027 n) ≤ Ω (A235027^[2] n) at upper
  rw [h] at upper
  exact le_antisymm (factor_count_profile n).2.1 upper

theorem two_periodic_mul_iff {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A235027^[2] (a*b) = a*b ↔ A235027^[2] a = a ∧ A235027^[2] b = b := by
  constructor
  · intro h
    have eq := count_eq_of_two h
    obtain ⟨na, ma, sa⟩ := factor_count_profile a
    obtain ⟨nb, mb, sb⟩ := factor_count_profile b
    rw [transform_mul, ArithmeticFunction.cardFactors_mul ha hb,
      ArithmeticFunction.cardFactors_mul (na ha) (nb hb)] at eq
    exact ⟨sa (by omega), sb (by omega)⟩
  · rintro ⟨pa, pb⟩
    rw [iter_mul, pa, pb]

theorem shift_two_return {n a b : ℕ} (h : A235027^[a+2] n = A235027^[a] n) (hab : a ≤ b) :
    A235027^[b+2] n = A235027^[b] n := by
  have hh := congrArg (A235027^[b-a]) h
  simpa only [← Function.iterate_add_apply, show b-a+(a+2)=b+2 by omega,
    show b-a+a=b by omega] using hh

private theorem bad_child_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (dvd : q ∣ A235027 p)
    (comp : ¬ (A235027 p).Prime) : q < p := by
  have bound : A235027 p < 2*p := by
    by_cases ht : p = 2
    · subst p
      rw [transform_prime Nat.prime_two] <;> decide
    · rw [transform_prime hp, if_neg ht]
      exact rev_lt_two_mul hp.ne_zero
  obtain ⟨c, hc⟩ := dvd
  have val := prime_image_gt_one hp
  have ctwo : 2 ≤ c := by
    by_contra! hsmall
    have hor : c = 0 ∨ c = 1 := by omega
    rcases hor with hzero | hone
    · rw [hzero, mul_zero] at hc
      omega
    · rw [hone, mul_one] at hc
      exact comp (hc.symm ▸ hq)
  have lower : q * 2 ≤ A235027 p := by
    rw [hc]
    exact Nat.mul_le_mul_left q ctwo
  omega

/-- All primes have entered a cycle by time p. At an unstable prime the
next troublesome prime divides a composite below 2p and is strictly smaller. -/
theorem prime_stable_by_self (p : ℕ) (hp : p.Prime) :
    A235027^[p+2] p = A235027^[p] p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra bad
    have pos := hp.pos
    have shifted : A235027^[(p-1)+3] p ≠ A235027^[(p-1)+1] p := by
      simpa only [show p-1+3=p+2 by omega, show p-1+1=p by omega] using bad
    obtain ⟨composite, q, hq, hd, child⟩ := descend_bad hp shifted
    have hlt := bad_child_lt hp hq hd composite
    exact child (shift_two_return (ih q hlt hq) (by omega))

theorem all_stable_by_self (n : ℕ) : A235027^[n+2] n = A235027^[n] n :=
  lift_factor_returns fun q hq => shift_two_return
    (prime_stable_by_self q (Nat.prime_of_mem_primeFactorsList hq))
    (Nat.le_of_mem_primeFactorsList hq)

private theorem arbitrary_return_iff {n t : ℕ} :
    (∃ m : ℕ, 1 ≤ m ∧ A235027^[t+m] n = A235027^[t] n) ↔
    A235027^[t+2] n = A235027^[t] n := by
  constructor
  · rintro ⟨m, hm, hret⟩
    have per := (periodic_iff_two (A235027^[t] n)).mp ⟨m, hm, by
      rw [← Function.iterate_add_apply, Nat.add_comm m t]
      exact hret⟩
    rwa [← Function.iterate_add_apply, Nat.add_comm 2 t] at per
  · exact fun h => ⟨2, by decide, h⟩

theorem preperiod_le_iff_two_return {n t : ℕ} :
    A235145 n ≤ t ↔ A235027^[t+2] n = A235027^[t] n := by
  constructor
  · intro ht
    let S := {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ A235027^[j+m] n = A235027^[j] n}
    have nonempty : S.Nonempty := ⟨n, 2, by decide, all_stable_by_self n⟩
    have first : A235145 n ∈ S := Nat.sInf_mem nonempty
    exact shift_two_return (arbitrary_return_iff.mp first) ht
  · exact fun h => preperiod_le_of_return (t := t) (m := 2) (by decide) h

private theorem iterate_ne_zero {n : ℕ} (hn : n ≠ 0) (t : ℕ) : A235027^[t] n ≠ 0 := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (factor_count_profile _).1 ih

/-- The catalogue preperiod of a product of positive integers is the
maximum of the preperiods of its factors. -/
theorem preperiod_mul_eq_max {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A235145 (a*b) = max (A235145 a) (A235145 b) := by
  have iff (t : ℕ) :
      A235145 (a*b) ≤ t ↔ A235145 a ≤ t ∧ A235145 b ≤ t := by
    simp only [preperiod_le_iff_two_return, show t+2=2+t by omega,
      Function.iterate_add_apply, iter_mul t]
    exact two_periodic_mul_iff (iterate_ne_zero ha t) (iterate_ne_zero hb t)
  apply le_antisymm
  · exact (iff _).mpr ⟨le_max_left _ _, le_max_right _ _⟩
  · exact max_le ((iff _).mp le_rfl).1 ((iff _).mp le_rfl).2

private theorem preperiod_zero : A235145 0 = 0 := by
  exact Nat.le_zero.mp (preperiod_le_of_return (t := 0) (m := 1) (by decide) transform_zero)

private theorem preperiod_one : A235145 1 = 0 := by
  exact Nat.le_zero.mp (preperiod_le_of_return (t := 0) (m := 1) (by decide) transform_one)

theorem positive_preperiod_attained_by_prime (k : ℕ) (hk : 0 < A235145 k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ A235145 p = A235145 k := by
  induction k using Nat.recOnMul with
  | zero => simp [preperiod_zero] at hk
  | one => simp [preperiod_one] at hk
  | prime p hp => exact ⟨p, hp, dvd_rfl, rfl⟩
  | mul a b ia ib =>
    by_cases ha : a = 0
    · simp [ha, preperiod_zero] at hk
    by_cases hb : b = 0
    · simp [hb, preperiod_zero] at hk
    have eq := preperiod_mul_eq_max ha hb
    rcases le_total (A235145 a) (A235145 b) with hab | hba
    · rw [max_eq_right hab] at eq
      obtain ⟨p, hp, hd, hpe⟩ := ib (by omega)
      exact ⟨p, hp, dvd_mul_of_dvd_right hd a, hpe.trans eq.symm⟩
    · rw [max_eq_left hba] at eq
      obtain ⟨p, hp, hd, hpe⟩ := ia (by omega)
      exact ⟨p, hp, dvd_mul_of_dvd_left hd b, hpe.trans eq.symm⟩

/-- The first two conjuncts of the catalogue conjecture hold for every
positive record, irrespective of the failed inequality in its last conjunct. -/
theorem record_prime_with_composite_reversal {n k : ℕ} (hn : 1 ≤ n)
    (record : IsLeast {x : ℕ | A235145 x = n} k) :
    k.Prime ∧ ¬ (revbits k).Prime := by
  have ek : A235145 k = n := record.1
  have pos : 0 < A235145 k := by omega
  have kne : k ≠ 0 := by
    rintro rfl
    rw [preperiod_zero] at pos
    omega
  obtain ⟨p, hp, hd, hpe⟩ := positive_preperiod_attained_by_prime k pos
  have same : p = k :=
    le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero kne) hd) (record.2 (hpe.trans ek))
  subst p
  refine ⟨hp, ?_⟩
  intro revprime
  have image_prime : (A235027 k).Prime := by
    rw [transform_prime hp]
    split <;> first | exact Nat.prime_two | exact revprime
  have early := preperiod_le_of_return (t := 0) (m := 2) (by decide)
    (prime_image_period_two hp image_prime)
  omega

end Record235146

#print axioms Record235146.preperiod_mul_eq_max
#print axioms Record235146.record_prime_with_composite_reversal
