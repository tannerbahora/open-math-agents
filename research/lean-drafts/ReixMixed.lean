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

namespace ReixTrace

/-- A return of the doubled trace is equivalent to the vanishing of a product.
    Cancellation uses only the given unit, so the ring may have zero divisors. -/
theorem return_iff_product {R : Type*} [CommRing R] (b : Rˣ) (s : ℕ → R)
    (seed : s 0 = (b : R) + ↑(b⁻¹)) (step : ∀ j, s (j + 1) = s j ^ 2 - 2) (i : ℕ) :
    s i = s 0 ↔
      ((b : R) ^ (2 ^ i - 1) - 1) * ((b : R) ^ (2 ^ i + 1) - 1) = 0 := by
  have doubleTrace (u : Rˣ) : ((u : R) + ↑(u⁻¹)) ^ 2 - 2 =
      ↑(u ^ 2) + (↑((u ^ 2)⁻¹) : R) := by
    rw [← inv_pow]
    simp only [Units.val_pow_eq_pow_val]
    linear_combination 2 * u.mul_inv
  have closed (j : ℕ) : s j = ↑(b ^ (2 ^ j)) + (↑((b ^ (2 ^ j))⁻¹) : R) := by
    induction j with
    | zero => simpa using seed
    | succ j ih =>
      rw [step, ih, pow_succ (2 : ℕ) j, pow_mul]
      exact doubleTrace _
  rw [closed i, seed]
  let k := 2 ^ i - 1
  have hk : 2 ^ i = k + 1 := by
    have hp : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
    dsimp [k]
    omega
  rw [hk]
  simp only [Nat.add_sub_cancel]
  let u := b ^ (k + 1)
  change (u : R) + ↑(u⁻¹) = (b : R) + ↑(b⁻¹) ↔ _
  have lower : (u : R) * ↑(b⁻¹) = (b : R) ^ k := by
    dsimp only [u]
    rw [Units.val_pow_eq_pow_val, pow_succ, Units.mul_inv_cancel_right]
  have upper : (u : R) * b = (b : R) ^ (k + 1 + 1) := by
    rw [pow_succ _ (k + 1)]
    rfl
  have factor : ((u : R) + ↑(u⁻¹) - ((b : R) + ↑(b⁻¹))) * u =
      ((u : R) * ↑(b⁻¹) - 1) * ((u : R) * b - 1) := by
    linear_combination u.inv_mul - (u : R) ^ 2 * b.inv_mul
  constructor
  · intro h
    rw [← lower, ← upper, ← factor, h, sub_self, zero_mul]
  · intro h
    apply sub_eq_zero.mp
    apply u.mul_left_inj.mp
    rwa [zero_mul, factor, lower, upper]

end ReixTrace

namespace ReixLocal

theorem nine_order_dvd_iff (d r : ℕ) :
    orderOf (9 : ZMod d) ∣ r ↔ d ∣ 9 ^ r - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub (by exact Nat.one_le_pow r 9 (by decide)), Nat.cast_pow]
  norm_num [sub_eq_zero]

theorem factor_criterion {M L : ℕ} (hM : Odd M) (hL : Even L) (hpos : 0 < L) :
    M ∣ (9 ^ (L - 1) - 1) * (9 ^ (L + 1) - 1) ↔
      ∀ p e : ℕ, p.Prime → p ^ e ∣ M →
        orderOf (9 : ZMod (p ^ e)) ∣ L - 1 ∨ orderOf (9 : ZMod (p ^ e)) ∣ L + 1 := by
  have hc : Nat.Coprime (L - 1) (L + 1) := by
    rw [show L + 1 = (L - 1) + 2 by omega, Nat.coprime_self_add_right, Nat.coprime_two_right]
    obtain ⟨k, hk⟩ := hL
    exact ⟨k - 1, by omega⟩
  have hg : Nat.gcd (9 ^ (L - 1) - 1) (9 ^ (L + 1) - 1) = 8 := by
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hc.gcd_eq_one]
    decide
  simp only [nine_order_dvd_iff]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  constructor
  · intro h p e hp hpe
    cases e with
    | zero => simp
    | succ e =>
      have hpm : p ∣ M := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hpe
      have hnot : ¬p ∣ 8 := by
        intro h8
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by simpa using h8)
        have heq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
        subst p
        exact (Nat.not_even_iff_odd.mpr hM) (even_iff_two_dvd.mpr hpm)
      have hprod := h p (e+1) hp hpe
      by_cases hleft : p ∣ 9 ^ (L - 1) - 1
      · have hright : ¬p ∣ 9 ^ (L + 1) - 1 := by
          intro hb
          exact hnot (hg ▸ Nat.dvd_gcd hleft hb)
        exact Or.inl (hp.prime.pow_dvd_of_dvd_mul_right _ hright hprod)
      · exact Or.inr (hp.prime.pow_dvd_of_dvd_mul_left _ hleft hprod)
  · intro h p e hp hpe
    rcases h p e hp hpe with ha | hb
    · exact dvd_mul_of_dvd_left ha _
    · exact dvd_mul_of_dvd_right hb _

end ReixLocal

namespace ReixLocal

theorem seed_return_iff (q : ℕ) (hq : q.Prime) (hq2 : 2 < q) :
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0 ↔
    ∀ p e : ℕ, p.Prime → p ^ e ∣ mersenne q →
      orderOf (9 : ZMod (p ^ e)) ∣ 2 ^ (q - 1) - 1 ∨
      orderOf (9 : ZMod (p ^ e)) ∣ 2 ^ (q - 1) + 1 := by
  have hmod := mersenne_mod_three (hq.odd_of_ne_two (by omega)) (by omega)
  have hc : Nat.Coprime 3 (mersenne q) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega)
  have hc9 : Nat.Coprime 9 (mersenne q) := by simpa using hc.pow_left 2
  let b := ZMod.unitOfCoprime 9 hc9
  have hseed : OMA.S_mse_1416221.S q 0 = (b : ZMod (mersenne q)) + ↑(b⁻¹) := rfl
  rw [ReixTrace.return_iff_product b (OMA.S_mse_1416221.S q) hseed (fun _ => rfl)]
  have hEven : Even ((2 : ℕ) ^ (q - 1)) := (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  rw [← factor_criterion (mersenne_odd.mpr (by omega)) hEven (by positivity)]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow _ 9 (by decide)), Nat.cast_sub (Nat.one_le_pow _ 9 (by decide))]
  simp [b]

end ReixLocal

namespace ReixReciprocity
/-- Prime moduli form the exponent-one case of @jacklarmer's prime-power criterion (PR #35535). -/
theorem localPowers {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (9 : ZMod r) ^ (2^(q-1) - 1) = 1 ∨ (9 : ZMod r) ^ (2^(q-1) + 1) = 1 := by
  have o := (ReixLocal.seed_return_iff q hq hq2).mp h r 1 Fact.out (by simpa using hd)
  simpa [orderOf_dvd_iff_pow_eq_one] using o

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
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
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


private theorem twoSquare {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q) : IsSquare (2 : ZMod r) := by
  have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
  have eq := congrArg (fun n : ℕ => (n : ZMod r)) (succ_mersenne q)
  push_cast at eq
  have hpow : (2 : ZMod r)^q = 1 := by simpa [hz] using eq.symm
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨2^(j+1), ?_⟩
  rw [← pow_two, ← pow_mul, show (j+1)*2=q+1 by omega, pow_succ, hpow, one_mul]

private theorem mersenneMod24 {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) : mersenne q % 24 = 7 := by
  have h8 : 8 ∣ 2^q := by
    change 2^3 ∣ 2^q
    exact pow_dvd_pow 2 (by omega)
  have hm := succ_mersenne q
  have h3 := mersenne_mod_three (hq.odd_of_ne_two (by omega)) hq2
  omega

/-- A passing semiprime has one prime factor in each of two specific classes modulo 24. -/
theorem semiprimeResidues {q r s : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hr : r.Prime)
    (hs : s.Prime) (hm : mersenne q = r*s)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (r%24=1 ∧ s%24=7) ∨ (s%24=1 ∧ r%24=7) := by
  have res (p : ℕ) (hp : p.Prime) (hd : p ∣ mersenne q) :
      (p%8=1 ∨ p%8=7) ∧ p%12≠5 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hnot2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := (mersenne_odd.mpr hq.ne_zero)
      omega
    exact ⟨(ZMod.exists_sq_eq_two_iff hnot2).1 (twoSquare hq hq2 hd),
      fun h5 => primeFactorObstruction hq hq2 hd h5 h⟩
  obtain ⟨hr8,hr12⟩ := res r hr (hm ▸ dvd_mul_right r s)
  obtain ⟨hs8,hs12⟩ := res s hs (hm ▸ dvd_mul_left s r)
  have hprod : (r%24 * (s%24))%24 = 7 := by
    rw [← Nat.mul_mod, ← hm]
    exact mersenneMod24 hq hq2
  have table : ∀ a b : Fin 24, (a.val%8=1 ∨ a.val%8=7) → a.val%12≠5 →
      (b.val%8=1 ∨ b.val%8=7) → b.val%12≠5 → (a.val*b.val)%24=7 →
      (a.val=1 ∧ b.val=7) ∨ (b.val=1 ∧ a.val=7) := by decide
  exact table ⟨r%24, Nat.mod_lt _ (by decide)⟩ ⟨s%24, Nat.mod_lt _ (by decide)⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hprod

/-- The exponents in the prime-factor field can be expressed using the complementary factor. -/
theorem cofactorPowers {q p c : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hc : 0 < c) (hm : mersenne q = p*c)
    (h : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0) :
    (9 : ZMod p)^(c-1) = 1 ∨ (9 : ZMod p)^(c+3) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let E : ℕ := 2^(q-1)
  have he : 1 < E := Nat.one_lt_pow (by omega : q-1 ≠ 0) (by decide)
  have hex : E*2 = p*c+1 := by
    calc
      E*2 = 2^q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = p*c+1 := by rw [← succ_mersenne, hm]
  have red : (9 : ZMod p)^(p*c) = 9^c := by rw [pow_mul, ZMod.pow_card]
  rcases localPowers hq hq2 (hm ▸ dvd_mul_right p c) h with h1 | h2
  · change (9 : ZMod p)^(E-1) = 1 at h1
    have hnine : (9 : ZMod p) ≠ 0 := by intro hz; simp [hz, zero_pow (by omega : E-1 ≠ 0)] at h1
    have hpow : (9 : ZMod p)^c = 9 := by
      calc
        (9 : ZMod p)^c = 9^(p*c) := red.symm
        _ = 9^((E-1)*2+1) := by congr 1; omega
        _ = 9 := by rw [pow_succ, pow_mul, h1, one_pow, one_mul]
    left
    apply mul_right_cancel₀ hnine
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hc]
    exact hpow
  · change (9 : ZMod p)^(E+1) = 1 at h2
    right
    calc
      (9 : ZMod p)^(c+3) = 9^(p*c+3) := by rw [pow_add, pow_add, red]
      _ = 9^((E+1)*2) := by congr 1; omega
      _ = 1 := by rw [pow_mul, h2, one_pow]

end ReixReciprocity

#print axioms ReixReciprocity.semiprimeResidues
#print axioms ReixReciprocity.cofactorPowers
