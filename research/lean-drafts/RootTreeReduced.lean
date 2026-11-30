import Mathlib

/-!
# OEIS A346979: count of the prime decimal descendants of n

Source: https://oeis.org/A346979
Credit: Sudharsan Rajendiran

A346979(n) is the number of prime decimal descendants of `n`: the prime decimal children of `n`
(primes obtained by appending one decimal digit to `n`), their prime decimal children, and so on.
Ya-Ping Lu conjectured (Aug 2021):
1. `a(n) ≤ 83` for all `n`;
2. `lim_{n->oo} n0/n = 1`, where `n0` is the number of `k ≤ n` with `a(k) = 0`.

Conventions: `m` is a prime decimal descendant of `n` when, for some `j ≥ 1`, deleting the last `j`
digits of `m` gives `n` (that is, `m / 10^j = n`) and every intermediate number `m / 10^i` with
`i < j` is prime. For `n = 0` these are exactly the right-truncatable primes, giving `a(0) = 83`.
We count with `Set.encard` (a value in `ℕ∞`), so conjecture 1 also asserts that each set of
descendants is finite. The offset is 0.
-/

namespace OMA.S_oeis_a346979

/-- `m` is a prime decimal descendant of `n`. -/
def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

/-- A346979(n): the number of prime decimal descendants of `n` (as an element of `ℕ∞`). -/
noncomputable def a (n : ℕ) : ℕ∞ :=
  {m : ℕ | IsDesc n m}.encard

def originalTarget : Prop :=
    (∀ n : ℕ, a n ≤ 83) ∧
    Filter.Tendsto
      (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1)

end OMA.S_oeis_a346979

/- Decimal descendants beyond zero separate into a depth bound and a finite
count at each positive prefix. The zero root is the classical finite
right-truncatable-prime tree. -/
namespace OMA.R_oeis_a346979_R1

open Filter Topology OMA.S_oeis_a346979

/-- The first decimal child on any nonempty prime descendant chain. -/
private theorem first_child {n m : ℕ} (h : IsDesc n m) : ∃ p : ℕ, p.Prime ∧ p/10 = n := by
  obtain ⟨j, hj, hroot, hprime⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  refine ⟨m / 10^i, hprime i (by omega), ?_⟩
  rwa [Nat.div_div_eq_div_mul, ← pow_succ]

private theorem primes_dilute :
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

private theorem density :
    Tendsto (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / N)
      atTop (𝓝 1) := by
  classical
  let occupied (N : ℕ) := (Finset.range (N+1)).filter (fun n => a n ≠ 0)
  let emptyRoots (N : ℕ) := (Finset.range (N+1)).filter (fun n => a n = 0)
  have occupied_le_primes (N : ℕ) (hN : 1 ≤ N) :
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem root_zero_bound : a 0 ≤ 83 := by
  /- A finite set containing every decimal-prime chain starting at zero. Ordering
  by decimal length makes the certificate easy to inspect. -/
  let truncatable : List ℕ :=
    [2, 3, 5, 7, 23, 29, 31, 37, 53, 59, 71,
     73, 79, 233, 239, 293, 311, 313, 317, 373, 379, 593,
     599, 719, 733, 739, 797, 2333, 2339, 2393, 2399, 2939, 3119,
     3137, 3733, 3739, 3793, 3797, 5939, 7193, 7331, 7333, 7393, 23333,
     23339, 23399, 23993, 29399, 31193, 31379, 37337, 37339, 37397, 59393, 59399,
     71933, 73331, 73939, 233993, 239933, 293999, 373379, 373393, 593933, 593993, 719333,
     739391, 739393, 739397, 739399, 2339933, 2399333, 2939999, 3733799, 5939333, 7393913, 7393931,
     7393933, 23399339, 29399999, 37337999, 59393339, 73939133]

  /- Proper-divisor witnesses for children outside the finite tree. -/
  let factors : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
     59, 61, 67, 79, 83, 101, 103, 107, 127, 131, 137, 139, 149, 157, 163,
     167, 173, 179, 193, 197, 211, 311, 313, 353, 367, 431, 487, 653, 691, 1619,
     1789, 5003, 9521, 11941]

  let covered (x : ℕ) : Bool :=
    decide (x ∈ truncatable ∨ x ≤ 1) ||
      factors.any (fun f => decide (1 < f ∧ f < x ∧ x % f = 0))

  have covered_prime {x : ℕ} (hx : x.Prime) (h : covered x = true) : x ∈ truncatable := by
    simp only [covered, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with (hm | hs) | ⟨f, _, hf, hfx, hd⟩
    · exact hm
    · have := hx.two_le
      omega
    · rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero hd) with e | e <;> omega


  have closed_certificate :
      ((0 :: truncatable).all fun p => (List.range 10).all fun d =>
        covered (10*p+d)) = true := by
    dsimp only [covered, factors, truncatable]
    decide +kernel

  have prime_child_closed {p d : ℕ} (hp : p = 0 ∨ p ∈ truncatable)
      (hd : d < 10) (h : (10*p+d).Prime) : 10*p+d ∈ truncatable := by
    have hrow := List.all_eq_true.mp closed_certificate p (by simpa using hp)
    have entry := List.all_eq_true.mp hrow d (List.mem_range.mpr hd)
    exact covered_prime h entry

  have tracked (k m : ℕ) (hroot : m/10^k = 0)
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

  have sub : {m : ℕ | IsDesc 0 m} ⊆ (truncatable.toFinset : Set ℕ) := by
    intro m hm
    obtain ⟨j, hj, hr, hp⟩ := hm
    have hm' : m.Prime := by simpa using hp 0 (by omega)
    exact List.mem_toFinset.mpr ((tracked j m hr hp).resolve_left hm'.ne_zero)
  have count : truncatable.toFinset.card = 83 := by
    dsimp only [truncatable]
    decide +kernel
  calc
    a 0 ≤ (truncatable.toFinset : Set ℕ).encard := Set.encard_mono sub
    _ = 83 := by rw [Set.encard_coe_eq_coe_finsetCard, count] <;> rfl

private lemma desc_trans {a b c : ℕ} (hab : IsDesc a b) (hbc : IsDesc b c) : IsDesc a c := by
  obtain ⟨i,hi,ha,hpa⟩ := hab
  obtain ⟨j,hj,hb,hpb⟩ := hbc
  refine ⟨j+i, by omega, ?_, ?_⟩
  · rw [pow_add, ← Nat.div_div_eq_div_mul, hb, ha]
  · intro d hd
    by_cases h : d < j
    · exact hpb d h
    · rw [show d = j+(d-j) by omega, pow_add, ← Nat.div_div_eq_div_mul, hb]
      exact hpa (d-j) (by omega)

/-- Chains descending from a positive root stop within 83 digits. -/
def H1 : Prop := ∀ n m j : ℕ, 0 < n → ¬ IsDesc 0 n → 1 ≤ j → m/10^j = n →
  (∀ i < j, (m/10^i).Prime) → j ≤ 83

/-- Count only the finite window of the first 83 levels of each positive root. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ IsDesc 0 n →
  Set.ncard {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 83 ∧ m/10^j = n ∧
    ∀ i < j, (m/10^i).Prime} ≤ 83

theorem main : H1 → H2 → OMA.S_oeis_a346979.originalTarget := by
  intro depth count
  refine ⟨?_, density⟩
  intro n
  by_cases hn : n = 0
  · simpa only [hn] using root_zero_bound
  have positive : 0 < n := Nat.pos_of_ne_zero hn
  by_cases ht : IsDesc 0 n
  · have sub : {m | IsDesc n m} ⊆ {m | IsDesc 0 m} := fun _ hm => desc_trans ht hm
    exact (Set.encard_mono sub).trans root_zero_bound
  let short := {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 83 ∧ m/10^j = n ∧ ∀ i < j, (m/10^i).Prime}
  have eq : {m | IsDesc n m} = short := by
    ext m
    constructor
    · rintro ⟨j,hj,hr,hp⟩
      exact ⟨j,hj,depth n m j positive ht hj hr hp,hr,hp⟩
    · rintro ⟨j,hj,_,hr,hp⟩
      exact ⟨j,hj,hr,hp⟩
  have finite : short.Finite := by
    apply (Set.finite_Iio ((n+1)*10^83)).subset
    rintro m ⟨j,_,hj,hr,_⟩
    have less : m/10^j < n+1 := by omega
    have bound := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^j)).mp less
    exact bound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
  change ({m | IsDesc n m} : Set ℕ).encard ≤ 83
  rw [eq, ← finite.cast_ncard_eq]
  exact_mod_cast count n positive ht

end OMA.R_oeis_a346979_R1

#print axioms OMA.R_oeis_a346979_R1.main
