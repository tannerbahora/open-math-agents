import Mathlib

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
