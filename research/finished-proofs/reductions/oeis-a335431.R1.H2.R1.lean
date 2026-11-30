import OMAReductions.R_oeis_a335431_R1
import Mathlib

/-! The number of prime factors counts the nonleading zero bits plus one
for a fixed odd input. Exactly two factors give the one-zero case. -/

namespace OMA.R_oeis_a335431_R1_H2_R1

open OMA.S_oeis_a335431 ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Odd semiprimes cannot be fixed points. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Ω n = 2 → A332214 n ≠ n

/-- Odd inputs with at least three prime factors cannot be fixed points. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ Ω n → A332214 n ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a335431_R1.H2 := by
  intro two many n odd large composite _
  have positive := cardFactors_pos_iff_one_lt.mpr large
  have not_one : Ω n ≠ 1 := fun h => composite (cardFactors_eq_one_iff_prime.mp h)
  by_cases twice : Ω n = 2
  · exact two n odd twice
  · exact many n odd (by omega)

end OMA.R_oeis_a335431_R1_H2_R1
