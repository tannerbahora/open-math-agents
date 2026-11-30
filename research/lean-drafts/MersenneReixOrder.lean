import Mathlib
/-!
# Conjectured new primality test for Mersenne numbers

Source: https://math.stackexchange.com/questions/1416221/conjectured-new-primality-test-for-mersenne-numbers
Credit: @mgv27

Let $M_q = 2^q - 1$, $S_0 = 3^2 + 1/3^2$, and $S_{i+1} = S_i^2 - 2 \pmod{M_q}$.
Conjecture: $M_q$ is a prime iff $S_{q-1} \equiv S_0 \pmod{M_q}$ (and iff
$\prod_{i=0}^{q-2} S_i \equiv 1$, and iff $S_i \not\equiv S_0$ for $0 < i < q-1$).
The easy part (if $M_q$ is prime then $S_{q-1} \equiv S_0$) has been proven; a proof of the
converse is needed.

Formalization notes:
* `main` states the first (principal) equivalence for odd primes `q`:
  `M_q` prime `↔ S_{q-1} = S_0` in `ZMod M_q`. Only the direction `←` is open.
* The asker's context (Mersenne exponents, "universal seed works for all q prime") is prime
  `q`; `q = 2` is excluded since `9` is not invertible mod `M_2 = 3`. For odd `q`,
  `3 ∤ M_q`, so `1/9` is the genuine inverse in `ZMod M_q`.
* The secondary product and cycle-length conditions are not formalized (the asker remarks
  in comments that the product condition is not relevant).
* Sanity check: for odd primes `q < 37` the condition holds exactly for
  `q = 3, 5, 7, 13, 17, 19, 31`, the Mersenne prime exponents in that range.
-/

namespace OMA.S_mse_1416221

/-- The sequence `S_0 = 9 + 9⁻¹`, `S_{i+1} = S_i ^ 2 - 2` in `ZMod (2 ^ q - 1)`. -/
def S (q : ℕ) : ℕ → ZMod (mersenne q)
  | 0 => 9 + (9 : ZMod (mersenne q))⁻¹
  | i + 1 => S q i ^ 2 - 2

/-- Reix's conjectured test: for an odd prime `q`, `2^q - 1` is prime iff `S_{q-1} = S_0`. -/
end OMA.S_mse_1416221

namespace ReixLocal

private theorem seedCoprime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    Nat.Coprime 9 (mersenne q) := by
  have hc : Nat.Coprime 3 (mersenne q) := by
    apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
    intro hd
    have hz : ((mersenne q : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd
    have he : (2 : ZMod 3) ^ q = 1 := by
      have hm := congrArg (fun n : ℕ => (n : ZMod 3)) (succ_mersenne q)
      push_cast at hm
      simpa [hz] using hm.symm
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    rw [hk, pow_add, pow_one, pow_mul] at he
    norm_num at he
  exact (show (3 ^ 2 : ℕ).Coprime (mersenne q) from hc.pow_left 2)

private theorem imageSequence {q r : ℕ} [Fact r.Prime] (hd : r ∣ mersenne q)
    (hc : Nat.Coprime 9 (mersenne q)) (i : ℕ) :
    ZMod.castHom hd (ZMod r) (OMA.S_mse_1416221.S q i) =
      (9 : ZMod r)^(2^i) + ((9 : ZMod r)^(2^i))⁻¹ := by
  let φ := ZMod.castHom hd (ZMod r)
  have hu : φ (9 : ZMod (mersenne q)) * φ ((9 : ZMod (mersenne q))⁻¹) = 1 := by
    rw [← map_mul, ← (show ((9 : ℕ) : ZMod (mersenne q)) = 9 by norm_num)]
    rw [ZMod.coe_mul_inv_eq_one _ hc, map_one]
  have hcast : φ (9 : ZMod (mersenne q)) = 9 := by norm_num
  rw [hcast] at hu
  have h9 : (9 : ZMod r) ≠ 0 := by intro h; simp [h] at hu
  have hinv : φ ((9 : ZMod (mersenne q))⁻¹) = (9 : ZMod r)⁻¹ := by
    apply mul_left_cancel₀ h9
    simpa [h9] using hu
  change φ _ = _
  induction i with
  | zero => simpa [OMA.S_mse_1416221.S, map_add, hinv, hcast]
  | succ i ih =>
    rw [OMA.S_mse_1416221.S, map_sub, map_pow, ih, pow_succ 2 i, pow_mul]
    norm_num
    field_simp [h9]
    <;> ring

/-- In a prime factor field, two units with the same trace coincide up to inversion. -/
private theorem traceRoots {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a * b = 1 := by
  have h' : (a - b) * (a*b - 1) = 0 := by
    field_simp [ha, hb] at h
    linear_combination h
  simpa [sub_eq_zero] using mul_eq_zero.mp h'

/-- Every local multiplicative order divides one of the two adjacent odd exponents. -/
theorem localPowers {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (9 : ZMod r) ^ (2^(q-1) - 1) = 1 ∨ (9 : ZMod r) ^ (2^(q-1) + 1) = 1 := by
  let E : ℕ := 2^(q-1)
  have hE : 0 < E := pow_pos (by decide) _
  have hc := seedCoprime hq hq2
  have h9 : (9 : ZMod r) ≠ 0 := by
    have hunit := (ZMod.unitOfCoprime 9 (hc.of_dvd_right hd)).isUnit
    simpa using hunit.ne_zero
  have htr := congrArg (ZMod.castHom hd (ZMod r)) h
  rw [imageSequence hd hc, imageSequence hd hc] at htr
  simp only [pow_zero, pow_one] at htr
  rcases traceRoots (pow_ne_zero _ h9) h9 htr with hplus | hminus
  · left
    change (9 : ZMod r)^(E-1) = 1
    have hm : (9 : ZMod r)^(E-1) * 9 = 1 * 9 := by
      rw [← pow_succ, Nat.sub_add_cancel hE, one_mul]
      exact hplus
    exact mul_right_cancel₀ h9 hm
  · right
    simpa [pow_succ] using hminus

private theorem square_of_odd_ninth_power {r L : ℕ} [Fact r.Prime] (hr : r % 4 = 1)
    (hL : Odd L) (h : (9 : ZMod r)^L = 1) : IsSquare (3 : ZMod r) := by
  have ht : ((3 : ZMod r)^L - 1) * (3^L + 1) = 0 := by
    calc
      _ = ((3 : ZMod r)^L)^2 - 1 := by ring
      _ = (9 : ZMod r)^L - 1 := by rw [← pow_mul, Nat.mul_comm L 2, pow_mul]; norm_num
      _ = 0 := by rw [h, sub_self]
  obtain ⟨j, hj⟩ := hL
  have hs : ((3 : ZMod r)^(j+1))^2 = 3^L * 3 := by
    rw [← pow_mul, ← pow_succ, hj]
    congr 1
    omega
  rcases mul_eq_zero.mp ht with hp | hm
  · have he : (3 : ZMod r)^L = 1 := sub_eq_zero.mp hp
    exact ⟨3^(j+1), by simpa [he, pow_two] using hs.symm⟩
  · have he : (3 : ZMod r)^L = -1 := eq_neg_of_add_eq_zero_left hm
    obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := r)).2 (by omega)
    refine ⟨a * 3^(j+1), ?_⟩
    calc
      (3 : ZMod r) = (-1) * ((3^L) * 3) := by rw [he]; ring
      _ = (a * a) * ((3^(j+1))^2) := by rw [← ha, hs]
      _ = _ := by ring

/-- Every prime divisor congruent to five modulo twelve prevents a return to the seed. -/
theorem primeFactorObstruction {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q) (hr : r % 12 = 5) :
    OMA.S_mse_1416221.S q (q - 1) ≠ OMA.S_mse_1416221.S q 0 := by
  intro h
  have hev : Even (2^(q-1) : ℕ) := by
    exact (even_two.pow_of_ne_zero (by omega : q - 1 ≠ 0))
  have hepos : 0 < (2 ^ (q-1) : ℕ) := by positivity
  have h3sq : IsSquare (3 : ZMod r) := by
    rcases localPowers hq hq2 hd h with h1 | h2
    · apply square_of_odd_ninth_power (by omega : r%4=1) _ h1
      obtain ⟨a, ha⟩ := hev
      exact ⟨a-1, by omega⟩
    · apply square_of_odd_ninth_power (by omega : r%4=1) _ h2
      obtain ⟨a, ha⟩ := hev
      exact ⟨a, by omega⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := r) (q := 3)
    (by omega) (by decide)).1 h3sq
  have hr3 : (r : ZMod 3) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff' r 2 3).mpr (by omega)
  rw [hr3] at hsq
  exact (by decide : ¬ IsSquare (2 : ZMod 3)) hsq

end ReixLocal

#print axioms ReixLocal.localPowers
#print axioms ReixLocal.primeFactorObstruction
