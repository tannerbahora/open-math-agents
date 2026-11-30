import Mathlib

namespace OMA.S_oeis_a346979

def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

noncomputable def a (n : ℕ) : ℕ∞ := {m : ℕ | IsDesc n m}.encard

end OMA.S_oeis_a346979

open Filter Topology OMA.S_oeis_a346979

namespace DecimalPrimePatterns

def appendThrees (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => 10*appendThrees n k+3

theorem affine (n j : ℕ) : appendThrees n j = 10^j*n+appendThrees 0 j := by
  induction j with
  | zero => simp [appendThrees]
  | succ j ih => simp only [appendThrees, pow_succ, ih]; ring

theorem local_witness (p : ℕ) (hp : p.Prime) :
    ∃ n, 0 < n ∧ n < p ∧ p ∣ 9*n+3 := by
  by_cases h3 : p = 3
  · subst p
    exact ⟨1, by decide, by decide, by decide⟩
  have hp2 := hp.two_le
  have hpmod : p%3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  by_cases h1 : p%3 = 1
  · exact ⟨(p-1)/3, by omega, by omega, ⟨3, by omega⟩⟩
  · exact ⟨(2*p-1)/3, by omega, by omega, ⟨6, by omega⟩⟩

/-- Repeating the digit three gives an admissible sequence of affine forms
of arbitrary length. Every prime modulus has one safe residue for every form. -/
theorem admissible (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, ∀ j, ¬ p ∣ appendThrees n j := by
  obtain ⟨n,hn,hlt,hd⟩ := local_witness p hp
  have fixed : 10*n+3 ≡ n [MOD p] := by
    rw [show 10*n+3 = n+(9*n+3) by omega]
    exact Nat.add_modEq_left_iff.mpr hd
  have iter (j : ℕ) : appendThrees n j ≡ n [MOD p] := by
    induction j with
    | zero => rfl
    | succ j ih => exact (((Nat.ModEq.refl 10).mul ih).add (Nat.ModEq.refl 3)).trans fixed
  refine ⟨n, fun j h => ?_⟩
  exact (Nat.not_dvd_of_pos_of_lt hn hlt)
    (Nat.modEq_zero_iff_dvd.mp ((iter j).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))

theorem truncate (n j i : ℕ) (hi : i ≤ j) :
    appendThrees n j / 10^i = appendThrees n (j-i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have child : appendThrees n (k+1) / 10 = appendThrees n k := by
      change (10*appendThrees n k+3)/10 = _
      omega
    rw [show k+1-(i+1) = k-i by omega, pow_succ', ← Nat.div_div_eq_div_mul, child]
    exact ih k (by omega)

theorem increasing (n : ℕ) : StrictMono (appendThrees n) :=
  strictMono_nat_of_lt_succ (fun k => by change appendThrees n k < 10*appendThrees n k+3; omega)

theorem lower_bound {n : ℕ} (chain : ∀ j : ℕ, 1 ≤ j → j ≤ 84 → (appendThrees n j).Prime) :
    (84 : ℕ∞) ≤ a n := by
  let S := (Finset.Icc 1 84).image (appendThrees n)
  have count : S.card = 84 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (increasing n).injective] <;> decide
  have sub : (S : Set ℕ) ⊆ {m | IsDesc n m} := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    refine ⟨j,lo,?_,?_⟩
    · simpa [appendThrees] using truncate n j j le_rfl
    · intro i h
      rw [truncate n j i h.le]
      exact chain (j-i) (by omega) (by omega)
  have lower := Set.encard_mono sub
  change (84 : ℕ∞) ≤ ({m | IsDesc n m} : Set ℕ).encard
  simpa only [Set.encard_coe_eq_coe_finsetCard, count] using lower

/-- The finite linear-forms prime-tuples assertion suffices here in its
existence form. Dickson's conjecture in particular asserts this property. -/
def DicksonLinear : Prop := ∀ (r : ℕ) (A B : Fin r → ℕ),
  (∀ j, 0 < A j) → (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ j, ¬ p ∣ A j*n+B j) →
  ∃ n : ℕ, 0 < n ∧ ∀ j, (A j*n+B j).Prime

theorem dickson_contradicts_cap (dickson : DicksonLinear) : ¬ ∀ n, a n ≤ 83 := by
  let A := fun j : Fin 84 => 10^((j:ℕ)+1)
  let B := fun j : Fin 84 => appendThrees 0 ((j:ℕ)+1)
  have localAdmissible (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, ∀ j, ¬ p ∣ A j*n+B j := by
    obtain ⟨n,hn⟩ := admissible p hp
    exact ⟨n, fun j => by simpa only [A,B,← affine] using hn ((j:ℕ)+1)⟩
  obtain ⟨n,_,all⟩ := dickson 84 A B (fun j => by dsimp [A]; positivity) localAdmissible
  have chain (j : ℕ) (hj : 1 ≤ j) (hl : j ≤ 84) : (appendThrees n j).Prime := by
    let k : Fin 84 := ⟨j-1, by omega⟩
    have e : (k:ℕ)+1 = j := by dsimp [k]; omega
    simpa only [A,B,← affine,e] using all k
  intro cap
  exact (by decide : ¬ ((84 : ℕ∞) ≤ 83)) ((lower_bound chain).trans (cap n))

end DecimalPrimePatterns

#print axioms DecimalPrimePatterns.dickson_contradicts_cap
