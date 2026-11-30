import OMAStatements.S_oeis_a235146
import Mathlib

namespace Record235146

open OMA.S_oeis_a235146

/-- Reversing the coefficients of a base-two expansion multiplies its
residue modulo three by a unit. This identity holds for arbitrary lists. -/
theorem ofDigits_reverse_mod_three (ds : List ℕ) :
    (Nat.ofDigits 2 ds.reverse : ZMod 3) * 2 =
      (2 : ZMod 3)^ds.length * (Nat.ofDigits 2 ds : ZMod 3) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    push_cast
    rw [add_mul, ih]
    have hfour : (4 : ZMod 3) = 1 := by decide
    linear_combination ((2 : ZMod 3)^ds.length * (Nat.ofDigits 2 ds : ZMod 3)) * hfour.symm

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
    rcases (show revbits p / q = 0 ∨ revbits p / q = 1 by omega) with h | h
    · rw [h, zero_mul] at hmul
      exact h₂ (hmul ▸ dvd_zero _)
    · rw [h, one_mul] at hmul
      exact hcomp (hmul ▸ hq)
  exact factor_at_least_five h₂ h₃ ⟨q, hmul.symm⟩ hlarge

end Record235146
