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

/-- Proper-divisor witnesses for children outside the finite tree. -/
def factors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   59, 61, 67, 79, 83, 101, 103, 107, 127, 131, 137, 139, 149, 157, 163,
   167, 173, 179, 193, 197, 211, 311, 313, 353, 367, 431, 487, 653, 691, 1619,
   1789, 5003, 9521, 11941]

def covered (x : ℕ) : Bool :=
  decide (x ∈ truncatable ∨ x ≤ 1) ||
    factors.any (fun f => decide (1 < f ∧ f < x ∧ x % f = 0))

theorem covered_prime {x : ℕ} (hx : x.Prime) (h : covered x = true) : x ∈ truncatable := by
  simp only [covered, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with (hm | hs) | ⟨f, _, hf, hfx, hd⟩
  · exact hm
  · have := hx.two_le
    omega
  · rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero hd) with e | e <;> omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem closed_certificate :
    ((0 :: truncatable).all fun p => (List.range 10).all fun d =>
      covered (10*p+d)) = true := by
  decide +kernel

theorem prime_child_closed {p d : ℕ} (hp : p = 0 ∨ p ∈ truncatable)
    (hd : d < 10) (h : (10*p+d).Prime) : 10*p+d ∈ truncatable := by
  have hrow := List.all_eq_true.mp closed_certificate p (by simpa using hp)
  have entry := List.all_eq_true.mp hrow d (List.mem_range.mpr hd)
  exact covered_prime h entry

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
    _ = 83 := by rw [Set.encard_coe_eq_coe_finsetCard, count] <;> rfl

end PrimeDecimal346979

namespace DecimalPrimeWindow

def window (n D : ℕ) : Set ℕ :=
  {m | ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ m/10^j = n ∧ ∀ i < j, (m/10^i).Prime}

theorem window_finite (n D : ℕ) : (window n D).Finite := by
  apply (Set.finite_Iio ((n+1)*10^D)).subset
  rintro m ⟨j,_,hj,hr,_⟩
  have less : m/10^j < n+1 := by omega
  have bound := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^j)).mp less
  exact bound.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))

def ancestorAt (m j k : ℕ) : ℕ := m/10^(j-k)

theorem cut (m j k i : ℕ) (hk : k ≤ j) (hi : i ≤ k) :
    ancestorAt m j k / 10^i = ancestorAt m j (k-i) := by
  unfold ancestorAt
  rw [Nat.div_div_eq_div_mul, ← pow_add, show j-k+i = j-(k-i) by omega]

/-- A single chain reaching depth D contributes D different prime vertices
among its first D levels, independently of the magnitude of its root. -/
theorem first_levels {n m j D : ℕ} (hr : m/10^j = n)
    (hp : ∀ i < j, (m/10^i).Prime) (hd : D ≤ j) : D ≤ (window n D).ncard := by
  classical
  have ordered (k l : ℕ) (hlt : k < l) (hl : l ≤ D) : ancestorAt m j k < ancestorAt m j l := by
    have hp' : (ancestorAt m j l).Prime := hp (j-l) (by omega)
    have pbig : 10 ≤ 10^(l-k) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ l-k))
    have e : ancestorAt m j l / 10^(l-k) = ancestorAt m j k := by
      rw [cut m j l (l-k) (by omega) (by omega), show l-(l-k) = k by omega]
    rw [← e]
    exact Nat.div_lt_self hp'.pos (by omega)
  have inj : Set.InjOn (ancestorAt m j) (Finset.Icc 1 D : Set ℕ) := by
    intro k hk l hl e
    have hk' := (Finset.mem_Icc.mp hk).2
    have hl' := (Finset.mem_Icc.mp hl).2
    rcases lt_trichotomy k l with h | h | h
    · exact ((ordered k l h hl').ne e).elim
    · exact h
    · exact ((ordered l k h hk').ne e.symm).elim
  let S := (Finset.Icc 1 D).image (ancestorAt m j)
  have count : S.card = D := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn inj]
    simp
  have sub : (S : Set ℕ) ⊆ window n D := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    refine ⟨k,lo,hi,?_,?_⟩
    · calc
        ancestorAt m j k / 10^k = ancestorAt m j 0 := by simpa using cut m j k k (by omega) le_rfl
        _ = n := by simpa [ancestorAt] using hr
    · intro i h
      change (m/10^(j-k)/10^i).Prime
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hp ((j-k)+i) (by omega)
  simpa only [Set.ncard_coe_finset, count] using Set.ncard_le_ncard sub (window_finite n D)

/-- A cap C on the entire tree is equivalent to the same cap in the
finite window through level C+1. -/
theorem cap_iff_window (n C : ℕ) : a n ≤ C ↔ (window n (C+1)).ncard ≤ C := by
  have sub : window n (C+1) ⊆ {m | IsDesc n m} := by
    rintro m ⟨j,hj,_,hr,hp⟩
    exact ⟨j,hj,hr,hp⟩
  have finite := window_finite n (C+1)
  constructor
  · intro h
    have bound := (Set.encard_mono sub).trans h
    rw [← finite.cast_ncard_eq] at bound
    exact_mod_cast bound
  · intro h
    have eq : {m | IsDesc n m} = window n (C+1) := by
      apply Set.Subset.antisymm _ sub
      rintro m ⟨j,hj,hr,hp⟩
      have d : j ≤ C := by
        by_contra! tooDeep
        have count := first_levels hr hp (D := C+1) (by omega)
        omega
      exact ⟨j,hj,by omega,hr,hp⟩
    change ({m | IsDesc n m} : Set ℕ).encard ≤ C
    rw [eq, ← finite.cast_ncard_eq]
    exact_mod_cast h

end DecimalPrimeWindow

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
  calc
    (84 : ℕ∞) = (S : Set ℕ).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, count] <;> rfl
    _ ≤ a n := Set.encard_mono sub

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

#print axioms PrimeDecimal346979.density
#print axioms PrimeDecimal346979.root_zero_bound
#print axioms DecimalPrimeWindow.cap_iff_window
#print axioms DecimalPrimePatterns.avoid_finite_sieve
#print axioms DecimalPrimePatterns.dickson_contradicts_cap
