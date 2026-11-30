import OMAReductions.R_oeis_a239669_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem count_factor {m d : ℕ} (hd : d ∣ m) (large : d < m) : Ω d + 1 ≤ Ω m := by
  obtain ⟨q, rfl⟩ := hd
  have dpos : d ≠ 0 := by rintro rfl; simp at large
  have qlarge : 1 < q := by
    by_contra! bad
    interval_cases q <;> simp at large
  rw [cardFactors_mul dpos (by omega)]
  have := cardFactors_pos_iff_one_lt.mpr qlarge
  omega

theorem OMA.solution : OMA.R_oeis_a239669_R1.H1 := by
  change ∀ p : ℕ, p.Prime → 13 < p → 6 ≤ Ω (p-1) + Ω (p+1)
  intro p hp hlarge
  have not_two : ¬ 2 ∣ p := fun hd =>
    (show 2 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd)
  have not_three : ¬ 3 ∣ p := fun hd =>
    (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  have cases : (12 ∣ p-1 ∧ 2 ∣ p+1) ∨ (4 ∣ p-1 ∧ 6 ∣ p+1) ∨
      (6 ∣ p-1 ∧ 4 ∣ p+1) ∨ (2 ∣ p-1 ∧ 12 ∣ p+1) := by
    have decomp := Nat.mod_add_div p 12
    have bound := Nat.mod_lt p (by decide : 0<12)
    interval_cases (p%12) <;> omega
  have two : Ω 2 = 1 := cardFactors_apply_prime Nat.prime_two
  have four : Ω 4 = 2 := cardFactors_apply_prime_pow (k:=2) Nat.prime_two
  have six : Ω 6 = 2 := by
    rw [show (6:ℕ)=2*3 by decide,cardFactors_mul (by decide) (by decide),two,
      cardFactors_apply_prime Nat.prime_three]
  have twelve : Ω 12 = 3 := by
    rw [show (12:ℕ)=4*3 by decide,cardFactors_mul (by decide) (by decide),four,
      cardFactors_apply_prime Nat.prime_three]
  rcases cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  all_goals
    have left := count_factor ha (by omega)
    have right := count_factor hb (by omega)
    simp only [two, four, six, twelve] at left right
    omega
