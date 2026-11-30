import Mathlib

namespace OMA.S_oeis_a346979

def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

noncomputable def a (n : ℕ) : ℕ∞ := {m : ℕ | IsDesc n m}.encard

end OMA.S_oeis_a346979

open Filter Topology OMA.S_oeis_a346979

namespace PrimeDecimal346979

/-- A finite set containing every decimal-prime chain starting at zero. Ordering
by decimal length makes the certificate easy to inspect. -/
def truncatable : List ℕ :=
  [2, 3, 5, 7, 23, 29, 31, 37, 53, 59, 71,
   73, 79, 233, 239, 293, 311, 313, 317, 373, 379, 593,
   599, 719, 733, 739, 797, 2333, 2339, 2393, 2399, 2939, 3119,
   3137, 3733, 3739, 3793, 3797, 5939, 7193, 7331, 7333, 7393, 23333,
   23339, 23399, 23993, 29399, 31193, 31379, 37337, 37339, 37397, 59393, 59399,
   71933, 73331, 73939, 233993, 239933, 293999, 373379, 373393, 593933, 593993, 719333,
   739391, 739393, 739397, 739399, 2339933, 2399333, 2939999, 3733799, 5939333, 7393913, 7393931,
   7393933, 23399339, 29399999, 37337999, 59393339, 73939133]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem closed_certificate :
    ((0 :: truncatable).all fun p => (List.range 10).all fun d =>
      decide (10*p+d ∈ truncatable ∨ ¬ (10*p+d).Prime)) = true := by
  decide +kernel

theorem prime_child_closed {p d : ℕ} (hp : p = 0 ∨ p ∈ truncatable)
    (hd : d < 10) (h : (10*p+d).Prime) : 10*p+d ∈ truncatable := by
  have hrow := List.all_eq_true.mp closed_certificate p (by simpa using hp)
  have entry := List.all_eq_true.mp hrow d (List.mem_range.mpr hd)
  exact (of_decide_eq_true entry).resolve_right (not_not.mpr h)

theorem tracked (k m : ℕ) (hroot : m/10^k = 0)
    (hprime : ∀ i < k, (m/10^i).Prime) : m = 0 ∨ m ∈ truncatable := by
  induction k generalizing m with
  | zero => exact Or.inl (by simpa using hroot)
  | succ k ih =>
    have parent : m/10 = 0 ∨ m/10 ∈ truncatable := by
      apply ih (m/10)
      · simpa [Nat.div_div_eq_div_mul, pow_succ'] using hroot
      · intro i hi
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using hprime (i+1) (by omega)
    have hpm : m.Prime := by simpa using hprime 0 (by omega)
    have digits : 10*(m/10)+m%10 = m := by omega
    have child := prime_child_closed parent (Nat.mod_lt m (by decide)) (by rwa [digits])
    exact Or.inr (by simpa only [digits] using child)

theorem root_zero_bound : a 0 ≤ 83 := by
  have sub : {m : ℕ | IsDesc 0 m} ⊆ (truncatable.toFinset : Set ℕ) := by
    intro m hm
    obtain ⟨j, hj, hr, hp⟩ := hm
    have hm' : m.Prime := by simpa using hp 0 (by omega)
    exact List.mem_toFinset.mpr ((tracked j m hr hp).resolve_left hm'.ne_zero)
  have count : truncatable.toFinset.card = 83 := by decide +kernel
  calc
    a 0 ≤ (truncatable.toFinset : Set ℕ).encard := Set.encard_mono sub
    _ = 83 := by rw [Set.encard_coe_eq_coe_finsetCard, count]; rfl

end PrimeDecimal346979

#print axioms PrimeDecimal346979.root_zero_bound
