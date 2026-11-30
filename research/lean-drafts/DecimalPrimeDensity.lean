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

noncomputable def emptyRoots (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter (fun n => a n = 0)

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

theorem primes_dilute :
    Tendsto (fun N : ℕ => (Nat.primeCounting (20*N) : ℝ) / N) atTop (𝓝 0) := by
  have grow : Tendsto (fun N : ℕ => 20*N) atTop atTop :=
    tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono (fun n hn => by omega))
  have casts : Tendsto (fun N : ℕ => ((20*N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have small := (Real.tendsto_log_atTop.comp casts).inv_tendsto_atTop
  have upper : Tendsto (fun N : ℕ => 20*(Real.log 4+1)/Real.log ((20*N : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using small.const_mul (20*(Real.log 4+1))
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ upper
  filter_upwards [casts.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)),
    eventually_ge_atTop 1] with N h hn
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hN]
  calc
    (Nat.primeCounting (20*N) : ℝ) ≤
        (Real.log 4+1)*((20*N : ℕ) : ℝ)/Real.log ((20*N : ℕ) : ℝ) := by
      simpa only [Nat.floor_natCast] using h
    _ = _ := by push_cast; ring

theorem density :
    Tendsto (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / N)
      atTop (𝓝 1) := by
  classical
  have negligible : Tendsto (fun N : ℕ => ((occupied N).card : ℝ) / N) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ primes_dilute
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_le_div_of_nonneg_right (by exact_mod_cast occupied_le_primes N hN) (by positivity)
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have full : Tendsto (fun N : ℕ => 1 + (N : ℝ)⁻¹ - ((occupied N).card : ℝ)/N) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).sub negligible
  apply full.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hset : {k : ℕ | k ≤ N ∧ a k = 0} = (emptyRoots N : Set ℕ) := by
    ext k
    simp [emptyRoots, Nat.lt_succ_iff]
  rw [hset, Set.ncard_coe_finset]
  have parts : (emptyRoots N).card + (occupied N).card = N+1 := by
    simpa [emptyRoots, occupied] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range (N+1)) (fun n => a n = 0))
  have parts' : ((emptyRoots N).card : ℝ) + ((occupied N).card : ℝ) = N+1 := by
    exact_mod_cast parts
  field_simp [hpos]
  linarith

end PrimeDecimal346979

#print axioms PrimeDecimal346979.density
