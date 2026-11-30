import OMAStatements.S_oeis_a235146
import Mathlib

/-! An explicit counterexample at index nine. The recursive search covers all smaller primes. -/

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

/-- Reversing the coefficients of a base-two expansion multiplies its
residue modulo three by a unit. This identity holds for arbitrary lists. -/
theorem ofDigits_reverse_mod_three (ds : List ℕ) :
    ((Nat.ofDigits 2 ds.reverse : ℕ) : ZMod 3) * 2 =
      (2 : ZMod 3)^ds.length * ((Nat.ofDigits 2 ds : ℕ) : ZMod 3) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [add_mul, ih]
    have hfour : (4 : ZMod 3) = 1 := by decide
    linear_combination ((2 : ZMod 3)^ds.length * ((Nat.ofDigits 2 ds : ℕ) : ZMod 3)) * hfour.symm

theorem three_dvd_revbits_iff (n : ℕ) : 3 ∣ revbits n ↔ 3 ∣ n := by
  have h := ofDigits_reverse_mod_three (Nat.digits 2 n)
  rw [Nat.ofDigits_digits] at h
  change (revbits n : ZMod 3) * 2 = (2 : ZMod 3)^(Nat.digits 2 n).length * (n : ZMod 3) at h
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hz
    rw [hz, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ htwo)
  · intro hz
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right htwo

/-- For an odd prime with composite reversal, neither 2 nor 3 divides
the reversal. The oddness premise on its reversal is supplied by rev_odd. -/
theorem composite_revbits_excludes_two_three {p : ℕ} (hp : p.Prime)
    (hodd : Odd (revbits p)) (hcomp : ¬(revbits p).Prime) :
    (¬ 2 ∣ revbits p) ∧ ¬ 3 ∣ revbits p := by
  constructor
  · intro h
    have := Nat.odd_iff.mp hodd
    have := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ((three_dvd_revbits_iff p).mp h)
    subst p
    exact hcomp (by decide)

/-- Every nonunit factor of a number coprime to six is at least five and
is coprime to three. This applies to both members of a proper factor pair. -/
theorem factor_at_least_five {N r : ℕ} (h₂ : ¬ 2 ∣ N) (h₃ : ¬ 3 ∣ N)
    (hfactor : r ∣ N) (hr : 1 < r) : 5 ≤ r ∧ r.Coprime 3 := by
  have h₂r : ¬ 2 ∣ r := fun h => h₂ (dvd_trans h hfactor)
  have h₃r : ¬ 3 ∣ r := fun h => h₃ (dvd_trans h hfactor)
  constructor
  · by_contra! small
    interval_cases r <;> norm_num at *
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr h₃r).symm

theorem rev_prime_factor_at_least_five {p q : ℕ} (hp : p.Prime)
    (hodd : Odd (revbits p)) (hcomp : ¬(revbits p).Prime)
    (hq : q.Prime) (hdvd : q ∣ revbits p) : 5 ≤ q ∧ q.Coprime 3 := by
  obtain ⟨h₂, h₃⟩ := composite_revbits_excludes_two_three hp hodd hcomp
  exact factor_at_least_five h₂ h₃ hdvd hq.one_lt

/-- If a reversed composite is split off at one of its prime divisors,
the complementary quotient is again at least five and coprime to three. -/
theorem rev_prime_quotient_at_least_five {p q : ℕ} (hp : p.Prime)
    (hodd : Odd (revbits p)) (hcomp : ¬(revbits p).Prime)
    (hq : q.Prime) (hdvd : q ∣ revbits p) :
    5 ≤ revbits p / q ∧ (revbits p / q).Coprime 3 := by
  obtain ⟨h₂, h₃⟩ := composite_revbits_excludes_two_three hp hodd hcomp
  have hmul : revbits p / q * q = revbits p := Nat.div_mul_cancel hdvd
  have hlarge : 1 < revbits p / q := by
    by_contra! hsmall
    have alternatives (x : ℕ) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega
    rcases alternatives _ hsmall with h | h
    · rw [h, zero_mul] at hmul
      exact h₂ (hmul ▸ dvd_zero _)
    · rw [h, one_mul] at hmul
      exact hcomp (hmul ▸ hq)
  exact factor_at_least_five h₂ h₃ ⟨q, hmul.symm⟩ hlarge

end Record235146

namespace A235146Certificate

/-- The all-ones upper endpoint of the binary width of a positive `n`. -/
def mask (n : ℕ) : ℕ := 2 ^ (n.log2 + 1) - 1

/-- Read `width` low binary digits of `n`, appending them to `acc`. -/
def reverseAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | width + 1, n, acc => reverseAux width (n / 2) (2 * acc + n % 2)

def reverseBits (n : ℕ) : ℕ := reverseAux (n.log2 + 1) n 0

/-- Trial division through the square root. Its correctness is `primeTest_iff`. -/
def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d hd hs => (h d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · exact Or.inr (h d (by omega) (by omega))

/-- Odd primes through `bound` whose reversal is composite. -/
def unstableSeeds (bound : ℕ) : List ℕ :=
  (List.range (bound + 1)).filter fun p =>
    decide (2 < p) && primeTest p && !(primeTest (reverseBits p))

/-- Enumerate proper cofactors of a possible descendant and retain prime predecessors. -/
def predecessors (bound child : ℕ) : List ℕ :=
  let cofs := (List.range (mask bound / child + 1)).filter fun c =>
    decide (5 ≤ c ∧ c % 2 = 1 ∧ c % 3 ≠ 0)
  (cofs.map fun c => reverseBits (child * c)).filter fun p => decide (p ≤ bound) && primeTest p

/-- All primes through `bound` of preperiod at least the given positive depth.
Duplicates at intermediate stages do not affect membership. -/
def frontier : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, bound => unstableSeeds bound
  | depth + 2, bound =>
    (frontier (depth + 1) (mask bound / 5)).flatMap (predecessors bound)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem frontier_nine_below : frontier 9 133819378 = [] := by decide +kernel

end A235146Certificate

namespace A235146Certificate

theorem reverseAux_digits (n acc : ℕ) :
    reverseAux (Nat.digits 2 n).length n acc =
      Nat.ofDigits 2 (Nat.digits 2 n).reverse + 2 ^ (Nat.digits 2 n).length * acc := by
  induction n using Nat.strong_induction_on generalizing acc with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp [reverseAux, Nat.ofDigits]
    · have hd := Nat.digits_eq_cons_digits_div (b := 2) (by decide) hz
      rw [hd, List.length_cons, reverseAux,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)) _,
        Nat.ofDigits_reverse_cons, pow_succ]
      ring

theorem reverseBits_eq (n : ℕ) : reverseBits n = Nat.ofDigits 2 (Nat.digits 2 n).reverse := by
  by_cases hz : n = 0
  · subst n
    decide +kernel
  · have hlen : (Nat.digits 2 n).length = n.log2 + 1 := by
      rw [Nat.length_digits 2 n (by decide) hz, Nat.log2_eq_log_two]
    rw [reverseBits, ← hlen, reverseAux_digits]
    simp

theorem mem_unstableSeeds_of {bound p : ℕ} (hle : p ≤ bound) (hgt : 2 < p)
    (hp : p.Prime) (hu : ¬ (reverseBits p).Prime) : p ∈ unstableSeeds bound := by
  have hfail : primeTest (reverseBits p) = false := by
    cases h : primeTest (reverseBits p) with
    | false => rfl
    | true => exact (hu ((primeTest_iff _).1 h)).elim
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega), by simp [hgt, (primeTest_iff p).2 hp, hfail]⟩

theorem mem_predecessors_of {bound child c p : ℕ} (hc : c ≤ mask bound / child)
    (h5 : 5 ≤ c) (ho : c % 2 = 1) (h3 : c % 3 ≠ 0) (hr : reverseBits (child * c) = p)
    (hle : p ≤ bound) (hp : p.Prime) : p ∈ predecessors bound child := by
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨c,
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [h5, ho, h3]⟩, hr⟩
  · simp [hle, (primeTest_iff p).2 hp]

theorem mem_frontier_succ_of {d bound child p : ℕ}
    (hchild : child ∈ frontier (d + 1) (mask bound / 5))
    (hparent : p ∈ predecessors bound child) : p ∈ frontier (d + 2) bound :=
  List.mem_flatMap.mpr ⟨child, hchild, hparent⟩

end A235146Certificate

namespace Record235146

open OMA.S_oeis_a235146 A235146Certificate

theorem reversed_le_mask {p b : ℕ} (hp : p ≠ 0) (hb : p ≤ b) :
    revbits p ≤ mask b := by
  have bound := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 p).reverse)
    (by decide : 1 < 2) (fun d hd => Nat.digits_lt_base (by decide : 1 < 2)
      (List.mem_reverse.mp hd))
  change revbits p < 2 ^ (Nat.digits 2 p).reverse.length at bound
  rw [List.length_reverse, Nat.length_digits 2 p (by decide) hp, ← Nat.log2_eq_log_two] at bound
  have hlog : p.log2 ≤ b.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) hb)
  have hpow : 2^(p.log2 + 1) ≤ 2^(b.log2 + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold mask
  omega

private theorem not_two_of_composite_image {p : ℕ} (hp : p.Prime)
    (hc : ¬ (A235027 p).Prime) : p ≠ 2 := by
  rintro rfl
  apply hc
  simpa [transform_prime Nat.prime_two] using Nat.prime_two

theorem in_frontier_of_bad (d : ℕ) : ∀ {bound p : ℕ}, p.Prime → p ≤ bound →
    A235027^[d+2] p ≠ A235027^[d] p → p ∈ A235146Certificate.frontier (d+1) bound := by
  induction d with
  | zero =>
    intro bound p hp hle bad
    have hc : ¬ (A235027 p).Prime := fun h => bad (prime_image_period_two hp h)
    have hn := not_two_of_composite_image hp hc
    have hgt := hp.two_le
    apply mem_unstableSeeds_of hle (by omega) hp
    rw [reverseBits_eq]
    simpa only [transform_prime hp, if_neg hn, OMA.S_oeis_a235146.revbits] using hc
  | succ d ih =>
    intro bound p hp hle bad
    obtain ⟨hc, q, hq, hdvd, hbad⟩ := descend_bad hp bad
    have hn := not_two_of_composite_image hp hc
    have oddp := hp.eq_two_or_odd'.resolve_left hn
    rw [transform_prime hp, if_neg hn] at hc hdvd
    let c := revbits p / q
    have hm : c*q = revbits p := Nat.div_mul_cancel hdvd
    have hfactor : c ∣ revbits p := ⟨q, hm.symm⟩
    have hodd := rev_odd hp.ne_zero
    have h5 : 5 ≤ c := (rev_prime_quotient_at_least_five hp hodd hc hq hdvd).1
    obtain ⟨h2, h3⟩ := composite_revbits_excludes_two_three hp hodd hc
    have hmax := reversed_le_mask hp.ne_zero hle
    have hprod : 5*q ≤ mask bound := (Nat.mul_le_mul_right q h5).trans (hm.trans_le hmax)
    have hchild : q ≤ mask bound / 5 := by omega
    have hcof : c ≤ mask bound / q := (Nat.le_div_iff_mul_le hq.pos).2 (hm.trans_le hmax)
    have hc2 : ¬ 2 ∣ c := fun h => h2 (dvd_trans h hfactor)
    have hc3 : ¬ 3 ∣ c := fun h => h3 (dvd_trans h hfactor)
    have hcOdd : c % 2 = 1 := by omega
    have h3mod : c % 3 ≠ 0 := fun h => hc3 (Nat.dvd_of_mod_eq_zero h)
    have hr : reverseBits (q*c) = p := by
      rw [Nat.mul_comm q c, hm, reverseBits_eq]
      exact rev_involutive oddp
    exact mem_frontier_succ_of (ih hq hchild hbad)
      (mem_predecessors_of hcof h5 hcOdd h3mod hr hle hp)

theorem all_small_prime_returns (p : ℕ) (hp : p.Prime) (hlt : p < 133819379) :
    A235027^[10] p = A235027^[8] p := by
  by_contra bad
  have hm := in_frontier_of_bad 8 (bound := 133819378) hp (by omega) bad
  change p ∈ A235146Certificate.frontier 9 133819378 at hm
  simpa only [frontier_nine_below, List.not_mem_nil] using hm

end Record235146

namespace Record235146

open OMA.S_oeis_a235146

/-- Check trial divisors in a block of length `2^t`. Balancing the recursion
keeps the kernel stack logarithmic in the number of divisors tested. -/
private def noDivisorBlock (n a : ℕ) : ℕ → Bool
  | 0 => n % a != 0
  | t + 1 => noDivisorBlock n a t && noDivisorBlock n (a + 2^t) t

private theorem noDivisorBlock_sound (n : ℕ) : ∀ t a m : ℕ,
    noDivisorBlock n a t = true → a ≤ m → m < a + 2^t → ¬ m ∣ n := by
  intro t
  induction t with
  | zero =>
    intro a m h lo hi hd
    simp only [pow_zero] at hi
    have heq : m = a := by omega
    subst m
    simpa [noDivisorBlock, Nat.mod_eq_zero_of_dvd hd] using h
  | succ t ih =>
    intro a m h lo hi
    simp only [noDivisorBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hm : m < a + 2^t
    · exact ih a m h.1 lo hm
    · exact ih (a + 2^t) m h.2 (by omega) (by omega)

private theorem prime_of_block {p t : ℕ} (hp : 2 ≤ p) (hr : p < (2 + 2^t) * (2 + 2^t))
    (hc : noDivisorBlock p 2 t = true) : p.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨hp, fun m hlo hhi =>
    noDivisorBlock_sound p t 2 m hc hlo (lt_of_le_of_lt hhi (Nat.sqrt_lt.mpr hr))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem witness_prime : Nat.Prime 133819379 := by
  apply prime_of_block (t := 14) <;> decide

/-- Each image of a prime factor is computed from its binary digits. -/
private theorem image_5 : A235027 5 = 5 := by
  calc
    A235027 5 = (if (5 : ℕ) = 2 then 2 else revbits 5) :=
      transform_prime (by norm_num : Nat.Prime 5)
    _ = 5 := by decide

private theorem image_7 : A235027 7 = 7 := by
  calc
    A235027 7 = (if (7 : ℕ) = 2 then 2 else revbits 7) :=
      transform_prime (by norm_num : Nat.Prime 7)
    _ = 7 := by decide

private theorem image_11 : A235027 11 = 13 := by
  calc
    A235027 11 = (if (11 : ℕ) = 2 then 2 else revbits 11) :=
      transform_prime (by norm_num : Nat.Prime 11)
    _ = 13 := by decide

private theorem image_13 : A235027 13 = 11 := by
  calc
    A235027 13 = (if (13 : ℕ) = 2 then 2 else revbits 13) :=
      transform_prime (by norm_num : Nat.Prime 13)
    _ = 11 := by decide

private theorem image_19 : A235027 19 = 25 := by
  calc
    A235027 19 = (if (19 : ℕ) = 2 then 2 else revbits 19) :=
      transform_prime (by norm_num : Nat.Prime 19)
    _ = 25 := by decide

private theorem image_89 : A235027 89 = 77 := by
  calc
    A235027 89 = (if (89 : ℕ) = 2 then 2 else revbits 89) :=
      transform_prime (by norm_num : Nat.Prime 89)
    _ = 77 := by decide

private theorem image_379 : A235027 379 = 445 := by
  calc
    A235027 379 = (if (379 : ℕ) = 2 then 2 else revbits 379) :=
      transform_prime (by norm_num : Nat.Prime 379)
    _ = 445 := by decide

private theorem image_4231 : A235027 4231 = 7201 := by
  calc
    A235027 4231 = (if (4231 : ℕ) = 2 then 2 else revbits 4231) :=
      transform_prime (by norm_num : Nat.Prime 4231)
    _ = 7201 := by decide

private theorem image_25253 : A235027 25253 = 21155 := by
  calc
    A235027 25253 = (if (25253 : ℕ) = 2 then 2 else revbits 25253) :=
      transform_prime (by norm_num : Nat.Prime 25253)
    _ = 21155 := by decide

private theorem image_80239 : A235027 80239 = 126265 := by
  calc
    A235027 80239 = (if (80239 : ℕ) = 2 then 2 else revbits 80239) :=
      transform_prime (by norm_num : Nat.Prime 80239)
    _ = 126265 := by decide

private theorem image_671467 : A235027 671467 = 882629 := by
  calc
    A235027 671467 = (if (671467 : ℕ) = 2 then 2 else revbits 671467) :=
      transform_prime (by norm_num : Nat.Prime 671467)
    _ = 882629 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem image_3823411 : A235027 3823411 = 3357335 := by
  calc
    A235027 3823411 = (if (3823411 : ℕ) = 2 then 2 else revbits 3823411) :=
      transform_prime (by apply prime_of_block (t := 11) <;> decide : Nat.Prime 3823411)
    _ = 3357335 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem image_21793843 : A235027 21793843 = 26763877 := by
  calc
    A235027 21793843 = (if (21793843 : ℕ) = 2 then 2 else revbits 21793843) :=
      transform_prime (by apply prime_of_block (t := 13) <;> decide : Nat.Prime 21793843)
    _ = 26763877 := by decide

private theorem image_133819379 : A235027 133819379 = 108969215 := by
  calc
    A235027 133819379 = (if (133819379 : ℕ) = 2 then 2 else revbits 133819379) :=
      transform_prime witness_prime
    _ = 108969215 := by decide

private theorem transition_1 : A235027 108969215 = 133819385 := by
  calc
    A235027 108969215 = A235027 (5 * 21793843) := by rfl
    _ = 133819385 := by
      simp only [transform_mul, image_5, image_21793843] <;> norm_num

private theorem transition_2 : A235027 133819385 = 117506725 := by
  calc
    A235027 133819385 = A235027 (5 * 7 * 3823411) := by rfl
    _ = 117506725 := by
      simp only [transform_mul, image_5, image_7, image_3823411] <;> norm_num

private theorem transition_3 : A235027 117506725 = 154460075 := by
  calc
    A235027 117506725 = A235027 (5 * 5 * 7 * 671467) := by rfl
    _ = 154460075 := by
      simp only [transform_mul, image_5, image_7, image_671467] <;> norm_num

private theorem transition_4 : A235027 154460075 = 287252875 := by
  calc
    A235027 154460075 = A235027 (5 * 5 * 7 * 11 * 80239) := by rfl
    _ = 287252875 := by
      simp only [transform_mul, image_5, image_7, image_11, image_80239] <;> norm_num

private theorem transition_5 : A235027 287252875 = 203616875 := by
  calc
    A235027 287252875 = A235027 (5 * 5 * 5 * 7 * 13 * 25253) := by rfl
    _ = 203616875 := by
      simp only [transform_mul, image_5, image_7, image_13, image_25253] <;> norm_num

private theorem transition_6 : A235027 203616875 = 409556875 := by
  calc
    A235027 203616875 = A235027 (5 * 5 * 5 * 5 * 7 * 11 * 4231) := by rfl
    _ = 409556875 := by
      simp only [transform_mul, image_5, image_7, image_11, image_4231] <;> norm_num

private theorem transition_7 : A235027 409556875 = 535390625 := by
  calc
    A235027 409556875 = A235027 (5 * 5 * 5 * 5 * 7 * 13 * 19 * 379) := by rfl
    _ = 535390625 := by
      simp only [transform_mul, image_5, image_7, image_13, image_19, image_379] <;> norm_num

private theorem transition_8 : A235027 535390625 = 547421875 := by
  calc
    A235027 535390625 = A235027 (5 * 5 * 5 * 5 * 5 * 5 * 5 * 7 * 11 * 89) := by rfl
    _ = 547421875 := by
      simp only [transform_mul, image_5, image_7, image_11, image_89] <;> norm_num

private theorem transition_9 : A235027 547421875 = 547421875 := by
  calc
    A235027 547421875 = A235027 (5 * 5 * 5 * 5 * 5 * 5 * 5 * 7 * 7 * 11 * 13) := by rfl
    _ = 547421875 := by
      simp only [transform_mul, image_5, image_7, image_11, image_13] <;> norm_num

private theorem step_iter {k i a b : ℕ} (prev : A235027^[i] k = a)
    (step : A235027 a = b) : A235027^[i+1] k = b :=
  (Function.iterate_succ_apply' A235027 i k).trans ((congrArg A235027 prev).trans step)

theorem witness_orbit :
    A235027^[8] 133819379 = 535390625 ∧ A235027^[9] 133819379 = 547421875 ∧
    A235027^[10] 133819379 = 547421875 := by
  have h₀ : A235027^[0] 133819379 = 133819379 := rfl
  have h₁ := step_iter h₀ image_133819379
  have h₂ := step_iter h₁ transition_1
  have h₃ := step_iter h₂ transition_2
  have h₄ := step_iter h₃ transition_3
  have h₅ := step_iter h₄ transition_4
  have h₆ := step_iter h₅ transition_5
  have h₇ := step_iter h₆ transition_6
  have h₈ := step_iter h₇ transition_7
  have h₉ := step_iter h₈ transition_8
  have h₁₀ := step_iter h₉ transition_9
  exact ⟨h₈, h₉, h₁₀⟩

theorem witness_A056539 : A056539 133819379 = 108969215 := by decide

/-- The exact catalogue conclusion fails as soon as the finite exclusion of
shorter inputs is discharged. -/
theorem disproof_of_prime_returns
    (uniform : ∀ p : ℕ, p.Prime → p < 133819379 → A235027^[10] p = A235027^[8] p) :
    ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  obtain ⟨h8, h9, h10⟩ := witness_orbit
  have changed : A235027^[8] 133819379 ≠ A235027^[9] 133819379 := by
    rw [h8, h9]
    decide
  have least := least_from_prime_certificate uniform (h10.trans h9.symm) changed
  intro conjecture
  have larger := (conjecture 9 (by decide) 133819379 least).2.2
  rw [witness_A056539] at larger
  omega

end Record235146

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a235146.main) :=
  Record235146.disproof_of_prime_returns Record235146.all_small_prime_returns
