import Mathlib

namespace OMA.S_oeis_a346979

def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

noncomputable def a (n : ℕ) : ℕ∞ := {m : ℕ | IsDesc n m}.encard

end OMA.S_oeis_a346979

open Filter Topology OMA.S_oeis_a346979

namespace PrimeDecimal346979

/-- The first decimal child on any nonempty prime descendant chain. -/
theorem first_child {n m : ℕ} (h : IsDesc n m) : ∃ p : ℕ, p.Prime ∧ p/10 = n := by
  obtain ⟨j, hj, hroot, hprime⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  refine ⟨m / 10^i, hprime i (by omega), ?_⟩
  rwa [Nat.div_div_eq_div_mul, ← pow_succ]

noncomputable def occupied (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (fun n => a n ≠ 0)

/-- Every occupied block of ten consecutive integers contains a prime. -/
theorem occupied_le_primes (N : ℕ) (hN : 1 ≤ N) :
    (occupied N).card ≤ Nat.primeCounting (20*N) := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun p : ℕ => p / 10))
  intro n hn
  have hn' : n ≤ N ∧ a n ≠ 0 := by simpa [occupied, Nat.lt_succ_iff] using hn
  obtain ⟨m, hm⟩ := Set.encard_ne_zero.mp hn'.2
  obtain ⟨p, hp, he⟩ := first_child hm
  refine Finset.mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨?_, hp⟩, he⟩
  omega

theorem count_occupied (N : ℕ) (hn : 1 ≤ N) :
    Set.ncard {k : ℕ | k ≤ N ∧ a k ≠ 0} ≤ Nat.primeCounting (20*N) := by
  have heq : {k : ℕ | k ≤ N ∧ a k ≠ 0} = (occupied N : Set ℕ) := by
    ext k
    simp [occupied, Nat.lt_succ_iff]
  simpa only [heq, Set.ncard_coe_finset] using occupied_le_primes N hn

end PrimeDecimal346979

#print axioms PrimeDecimal346979.count_occupied
