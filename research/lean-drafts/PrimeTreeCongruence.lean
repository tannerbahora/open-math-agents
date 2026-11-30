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

/-- No finite collection of prime divisibility tests forces an obstruction:
there are arbitrarily large positive roots for which *every* length of the
repeated-three chain avoids *every* prime in the chosen finite set. -/
theorem avoid_finite_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ ∀ p ∈ P, ∀ j, ¬ p ∣ appendThrees n j := by
  classical
  let residue (p : ℕ) := if hp : p.Prime then (admissible p hp).choose else 0
  have safe (p : ℕ) (hp : p.Prime) (j : ℕ) : ¬ p ∣ appendThrees (residue p) j := by
    simpa only [residue, dif_pos hp] using (admissible p hp).choose_spec j
  have pairwise : Set.Pairwise (P : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq ne
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr ne
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset residue id P
    (fun p hp => (hP p hp).ne_zero) pairwise
  let M := ∏ p ∈ P, p
  have hM : 0 < M := Finset.prod_pos (fun p hp => (hP p hp).pos)
  let n := x+(B+1)*M
  have large : B < n := by dsimp [n]; nlinarith
  refine ⟨n, large, ?_⟩
  intro p hp j hdiv
  have hm : p ∣ M := Finset.dvd_prod_of_mem id hp
  have ex : n ≡ x [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hm _)
  have e : appendThrees n j ≡ appendThrees (residue p) j [MOD p] := by
    rw [affine n j, affine (residue p) j]
    exact ((Nat.ModEq.refl _).mul (ex.trans (hx p hp))).add (Nat.ModEq.refl _)
  exact safe p (hP p hp) j (Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))

end DecimalPrimePatterns

#print axioms DecimalPrimePatterns.avoid_finite_sieve
