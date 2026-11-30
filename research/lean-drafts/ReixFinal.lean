import Mathlib

namespace OMA.S_mse_1416221

/-- The sequence `S_0 = 9 + 9⁻¹`, `S_{i+1} = S_i ^ 2 - 2` in `ZMod (2 ^ q - 1)`. -/
def S (q : ℕ) : ℕ → ZMod (mersenne q)
  | 0 => 9 + (9 : ZMod (mersenne q))⁻¹
  | i + 1 => S q i ^ 2 - 2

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

namespace ReixLocal

theorem mersenne_fermat_factor {q : ℕ} (hq : 2 < q) :
    9^(2^(q-1)-1) = 3^(mersenne q-1) := by
  have hq1 : q = (q-1)+1 := by omega
  have hm : mersenne q = 2^(q-1)*2-1 := by
    unfold mersenne
    conv_lhs => rw [hq1, pow_succ]
  have hpos : 0 < (2 : ℕ)^(q-1) := pow_pos (by decide) _
  rw [show (9 : ℕ) = 3^2 by decide, ← pow_mul, hm]
  congr 1
  omega

end ReixLocal

namespace ReixLocal

/-- A composite Mersenne number passing the base-3 Fermat test would itself
    be a counterexample to the proposed seed-return test. -/
theorem fermat_pass_implies_seed_return (q : ℕ) (hq : q.Prime) (hq2 : 2 < q)
    (hF : mersenne q ∣ 3 ^ (mersenne q - 1) - 1) :
    OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0 := by
  apply (seed_return_iff q hq hq2).mpr
  intro p e _ hd
  apply Or.inl
  apply (nine_order_dvd_iff _ _).mpr
  rw [mersenne_fermat_factor hq2]
  exact hd.trans hF

end ReixLocal

namespace ReixLocal

theorem order_dvd_factor_minus_one {p e L : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hL : 0 < L) (hm : p^(e+1) ∣ 2*L-1)
    (ha : orderOf (9 : ZMod (p^(e+1))) ∣ L-1 ∨
      orderOf (9 : ZMod (p^(e+1))) ∣ L+1) :
    orderOf (9 : ZMod (p^(e+1))) ∣ p-1 := by
  have hpm : p ∣ 2*L-1 := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hm
  have hpc : Nat.Coprime 9 p := by
    have h3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega)
    simpa using (h3.symm.pow_left 2)
  have hord : Nat.Coprime (orderOf (9 : ZMod (p^(e+1)))) p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    rcases ha with h | h
    · have h2 := dvd_mul_of_dvd_right (hd.trans h) 2
      have h1 := Nat.dvd_sub hpm h2
      rw [show 2*L-1-2*(L-1) = 1 by omega] at h1
      exact hp.not_dvd_one h1
    · have h2 := dvd_mul_of_dvd_right (hd.trans h) 2
      have h3 := Nat.dvd_sub h2 hpm
      rw [show 2*(L+1)-(2*L-1) = 3 by omega] at h3
      have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
  apply (hord.pow_right e).dvd_of_dvd_mul_left
  rw [← Nat.totient_prime_pow_succ hp]
  apply orderOf_dvd_of_pow_eq_one
  have ht := Nat.ModEq.pow_totient (hpc.pow_right (e+1))
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht

end ReixLocal

namespace OMA.R_mse_1416221_R1_H2_R1

/-- Exclude base-3 Fermat pseudoprimes among Mersenne numbers of odd prime exponent. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 2 < q →
  mersenne q ∣ 3 ^ (mersenne q - 1) - 1 → (mersenne q).Prime

/-- Among numbers failing the base-3 Fermat test, supply a prime-power obstruction.
    It suffices to consider those for which the indicated base-9 congruences hold:
    the proof below eliminates any number with a prime power failing one of them. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 2 < q →
  ¬(mersenne q ∣ 3 ^ (mersenne q - 1) - 1) →
  (∀ p e : ℕ, p.Prime → 3 < p → p ^ (e + 1) ∣ mersenne q → p ^ (e + 1) ∣ 9 ^ (p - 1) - 1) →
  ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ mersenne q ∧
    ¬(orderOf (9 : ZMod (p ^ e)) ∣ 2 ^ (q - 1) - 1) ∧
    ¬(orderOf (9 : ZMod (p ^ e)) ∣ 2 ^ (q - 1) + 1)


end OMA.R_mse_1416221_R1_H2_R1

namespace ReixReciprocity
/-- Prime moduli form the exponent-one case of the prime-power criterion in PR #35535. -/
theorem localPowers {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (9 : ZMod r) ^ (2^(q-1) - 1) = 1 ∨ (9 : ZMod r) ^ (2^(q-1) + 1) = 1 := by
  have o := (ReixLocal.seed_return_iff q hq hq2).mp h r 1 Fact.out (by simpa using hd)
  rw [pow_one] at o
  simpa only [orderOf_dvd_iff_pow_eq_one] using o

private theorem notSquareTwoModThree : ¬ IsSquare (2 : ZMod 3) := by decide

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
  exact notSquareTwoModThree hsq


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

/-- In a prime factor field, both original seed exponents become base-three powers of the complementary factor. -/
theorem cofactorIdentities {q p c : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hc : 0 < c) (hm : mersenne q = p*c) :
    (9 : ZMod p)^(2^(q-1)-1) = (3 : ZMod p)^(c-1) ∧
    (9 : ZMod p)^(2^(q-1)+1) = (3 : ZMod p)^(c+3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let E : ℕ := 2^(q-1)
  have he : 1 < E := Nat.one_lt_pow (by omega : q-1 ≠ 0) (by decide)
  have hex : E*2 = p*c+1 := by
    calc
      E*2 = 2^q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = p*c+1 := by rw [← succ_mersenne, hm]
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with hp1 | rfl
    · exact hp.ne_one hp1
    · have hmod := mersenne_mod_three (hq.odd_of_ne_two (by omega)) hq2
      rw [hm, Nat.mul_mod_right] at hmod
      contradiction
  have red : (3 : ZMod p)^(p*c) = 3^c := by rw [pow_mul, ZMod.pow_card]
  have h9 : (9 : ZMod p) = 3^2 := by norm_num
  constructor
  · change (9 : ZMod p)^(E-1) = 3^(c-1)
    apply mul_right_cancel₀ hthree
    calc
      (9 : ZMod p)^(E-1) * 3 = 3^(2*(E-1)+1) := by rw [h9, ← pow_mul, pow_succ]
      _ = 3^(p*c) := by congr 1; omega
      _ = 3^c := red
      _ = 3^(c-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel hc]
  · change (9 : ZMod p)^(E+1) = 3^(c+3)
    calc
      (9 : ZMod p)^(E+1) = 3^(2*(E+1)) := by rw [h9, ← pow_mul]
      _ = 3^(p*c+3) := by congr 1; omega
      _ = 3^(c+3) := by rw [pow_add, pow_add, red]

/-- Every passing candidate satisfies one of two base-three tests for each complementary factor. -/
theorem reciprocal {q p c : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hc : 0 < c) (hm : mersenne q = p*c)
    (h : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0) :
    (3 : ZMod p)^(c-1) = 1 ∨ (3 : ZMod p)^(c+3) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1,h2⟩ := cofactorIdentities hq hq2 hp hc hm
  rcases localPowers (r := p) hq hq2 (hm ▸ dvd_mul_right p c) h with hm1 | hp1
  · exact Or.inl (h1.symm.trans hm1)
  · exact Or.inr (h2.symm.trans hp1)

/-- Every power of two dividing p-1 may be cancelled in the local Fermat exponent. -/
theorem strippedOrder {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hd : p ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0)
    (j : ℕ) (hj : 2^j ∣ p-1) : (9 : ZMod p)^((p-1)/2^j) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlocal := localPowers hq hq2 hd h
  have hgt : 1 < (2 : ℕ)^(q-1) := Nat.one_lt_pow (by omega : q-1 ≠ 0) (by decide)
  have hev : Even (2^(q-1) : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨k,hk⟩ := hev
  have hnine : (9 : ZMod p) ≠ 0 := by
    intro hz
    rcases hlocal with h1 | h2
    · simpa [hz, zero_pow (by omega : 2^(q-1)-1 ≠ 0)] using h1
    · simpa [hz] using h2
  have hodd : ¬ 2 ∣ orderOf (9 : ZMod p) := by
    intro h2
    rcases hlocal with hminus | hplus
    · have := h2.trans (orderOf_dvd_of_pow_eq_one hminus)
      omega
    · have := h2.trans (orderOf_dvd_of_pow_eq_one hplus)
      omega
  have hco : (orderOf (9 : ZMod p)).Coprime (2^j) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right j
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply hco.dvd_mul_left.mp
  rw [Nat.mul_div_cancel' hj]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnine)

end ReixReciprocity

namespace OMA.R_mse_1416221_R1_H2_R1_H2_R1

/-- A passing non-Fermat candidate contains a large prime factor whose group order
    has a second prime factor on the positive-exponent branch. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 2 < q → ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0 →
    ∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ p-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < p

/-- For semiprimes surviving the residue and two-adic tests, at least one of the two
    reciprocal prime-field tests must fail in the non-Fermat branch. -/
def H2 : Prop := ∀ q p r : ℕ, q.Prime → 2 < q → p.Prime → r.Prime → mersenne q = p*r →
    p%24=1 → r%24=7 → ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    (∃ t l : ℕ, t.Prime ∧ t ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ t-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < t) →
    (∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1) →
    ((3 : ZMod p)^(r-1) ≠ 1 ∧ (3 : ZMod p)^(r+3) ≠ 1) ∨
    ((3 : ZMod r)^(p-1) ≠ 1 ∧ (3 : ZMod r)^(p+3) ≠ 1)

/-- The remaining branch contains no semiprimes. Every prime divisor passes the two-adic
    and complementary-factor tests. Prime powers still retain the parent's lifting condition. -/
def H3 : Prop := ∀ q : ℕ, q.Prime → 2 < q →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r) →
    ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    (∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ p-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < p) →
    (∀ p e : ℕ, p.Prime → 3 < p → p^(e+1) ∣ mersenne q → p^(e+1) ∣ 9^(p-1)-1) →
    (∀ p c : ℕ, p.Prime → 0<c → mersenne q=p*c → p%12 ≠ 5 ∧
      ((3 : ZMod p)^(c-1)=1 ∨ (3 : ZMod p)^(c+3)=1) ∧
      ∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1) →
    ∃ p e : ℕ, p.Prime ∧ p^e ∣ mersenne q ∧
      ¬ (orderOf (9 : ZMod (p^e)) ∣ 2^(q-1)-1) ∧
      ¬ (orderOf (9 : ZMod (p^e)) ∣ 2^(q-1)+1)

theorem main : H1 → H2 → H3 → OMA.R_mse_1416221_R1_H2_R1.H2 := by
  intro bound semiprime other q hq hq2 hf hlift
  by_contra noWitness
  have ret : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0 := by
    apply (ReixLocal.seed_return_iff q hq hq2).2
    intro p e hp hd
    by_contra! h
    exact noWitness ⟨p,e,hp,hd,h.1,h.2⟩
  have localCheck (p c : ℕ) (hp : p.Prime) (hc : 0<c) (hm : mersenne q=p*c) :
      p%12 ≠ 5 ∧ ((3 : ZMod p)^(c-1)=1 ∨ (3 : ZMod p)^(c+3)=1) ∧
      ∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ mersenne q := hm ▸ dvd_mul_right p c
    exact ⟨fun h5 => ReixReciprocity.primeFactorObstruction hq hq2 hd h5 ret,
      ReixReciprocity.reciprocal hq hq2 hp hc hm ret,
      ReixReciprocity.strippedOrder hq hq2 hp hd ret⟩
  by_cases hsemi : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r
  · obtain ⟨u,v,hu,hv,hprod⟩ := hsemi
    obtain ⟨p,r,hp,hr,hm,hp24,hr24⟩ :
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r ∧ p%24=1 ∧ r%24=7 := by
      rcases ReixReciprocity.semiprimeResidues hq hq2 hu hv hprod ret with a | a
      · exact ⟨u,v,hu,hv,hprod,a.1,a.2⟩
      · exact ⟨v,u,hv,hu,hprod.trans (Nat.mul_comm _ _),a.1,a.2⟩
    have hcp := localCheck p r hp hr.pos hm
    have hcr := localCheck r p hr hp.pos (hm.trans (Nat.mul_comm _ _))
    rcases semiprime q p r hq hq2 hp hr hm hp24 hr24 hf (bound q hq hq2 hf ret) hcp.2.2 with bad | bad
    · exact hcp.2.1.elim bad.1 bad.2
    · exact hcr.2.1.elim bad.1 bad.2
  · exact noWitness (other q hq hq2 hsemi hf (bound q hq hq2 hf ret) hlift localCheck)

end OMA.R_mse_1416221_R1_H2_R1_H2_R1

namespace ReixPositive

/-- A prime factor of 2^k + 1 sees one more factor of two in its group order than k does. -/
theorem twoPowerLift {l k : ℕ} (hl : l.Prime) (hk : 0 < k) (hd : l ∣ 2^k+1) :
    ∀ a : ℕ, 2^a ∣ k → 2^(a+1) ∣ l-1 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hev : Even (2^k : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk.ne')
  have hl2 : l ≠ 2 := by
    intro h
    subst l
    obtain ⟨t,ht⟩ := hev
    omega
  have h20 : (2 : ZMod l) ≠ 0 := by
    intro hz
    have hx : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using hz)
    exact hl2 ((Nat.dvd_prime Nat.prime_two).mp hx |>.resolve_left hl.ne_one)
  have hneg : (-1 : ZMod l) ≠ 1 := by intro h; exact h20 (by linear_combination -h)
  have hpow : (2 : ZMod l)^k = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  intro a ha
  obtain ⟨t,ht⟩ := ha
  let x : ZMod l := 2^t
  have hx : x^(2^a) = -1 := by
    change ((2 : ZMod l)^t)^(2^a) = -1
    rw [← pow_mul, Nat.mul_comm t _, ← ht]
    exact hpow
  have horder : orderOf x = 2^(a+1) :=
    orderOf_eq_prime_pow (p := 2) (fun h => hneg (hx.symm.trans h)) (by
      rw [pow_succ 2 a, pow_mul, hx]; norm_num)
  rw [← horder]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero t h20))

/-- In a non-Fermat candidate that nevertheless returns to the Reix seed, some prime divisor
    has a second prime divisor of its predecessor on the positive-exponent branch. -/
theorem mustHavePositivePrime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hf : ¬ (mersenne q ∣ 3^(mersenne q-1)-1))
    (ret : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0) :
    ∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ p-1 ∧
      l ∣ 2^(q-1)+1 ∧ l ≠ q ∧ ∀ a : ℕ, 2^a ∣ q-1 → 2^(a+1) ∣ l-1 := by
  have hM : mersenne q = 2 * 2^(q-1)-1 := by
    unfold mersenne
    conv_lhs => rw [show q = q-1+1 by omega, pow_succ]
    omega
  have notMinus : ∃ p e : ℕ, p.Prime ∧ p^(e+1) ∣ mersenne q ∧
      ¬ orderOf (9 : ZMod (p^(e+1))) ∣ 2^(q-1)-1 := by
    by_contra! hall
    apply hf
    rw [← ReixLocal.mersenne_fermat_factor hq2, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    cases e with
    | zero => simp
    | succ e => exact (ReixLocal.nine_order_dvd_iff _ _).mp (hall p e hp hd)
  obtain ⟨p,e,hp,hd,hbad⟩ := notMinus
  have hpm := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (mersenne_odd.mpr hq.ne_zero)) (even_iff_two_dvd.mpr hpm)
  have hpne3 : p ≠ 3 := by
    rintro rfl
    have h3 := mersenne_mod_three (hq.odd_of_ne_two (by omega)) hq2
    have h0 := Nat.mod_eq_zero_of_dvd hpm
    omega
  have hp3 : 3 < p := by have := hp.two_le; omega
  let D := orderOf (9 : ZMod (p^(e+1)))
  have Dne : D ≠ 1 := by
    intro h1
    exact hbad (h1.dvd.trans (one_dvd (2^(q-1)-1)))
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd Dne
  have H := (ReixLocal.seed_return_iff q hq hq2).mp ret p (e+1) hp hd
  have hlDiv : l ∣ 2^(q-1)+1 := hld.trans (H.resolve_left hbad)
  have hpred : l ∣ p-1 := hld.trans (ReixLocal.order_dvd_factor_minus_one hp hp3 (by positivity) (hM ▸ hd) H)
  have hneq : l ≠ q := by
    intro heql
    subst q
    haveI : Fact l.Prime := ⟨hl⟩
    have htwo : (2 : ZMod l) ≠ 0 := by
      intro hz
      have hx : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using hz)
      have hh := Nat.le_of_dvd (by decide : 0 < 2) hx
      omega
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hlDiv
    push_cast at hz
    rw [ZMod.pow_card_sub_one_eq_one htwo] at hz
    exact htwo (by linear_combination hz)
  exact ⟨p,l,hp,hpm,hl,hpred,hlDiv,hneq,twoPowerLift hl (by omega) hlDiv⟩

end ReixPositive

namespace ReixReciprocity

/-- The exponent q equals the multiplicative order of two at every prime factor of M_q. -/
theorem exponentDvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ mersenne q) :
    q ∣ p-1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
  have he := congrArg (fun z : ℕ => (z : ZMod p)) (succ_mersenne q)
  push_cast at he
  have ht : (2 : ZMod p)^q = 1 := by simpa [hz] using he.symm
  have h2 : (2 : ZMod p) ≠ 0 := by intro e; simp [e, zero_pow hq.ne_zero] at ht
  have ho := (Nat.dvd_prime hq).1 (orderOf_dvd_of_pow_eq_one ht)
  rcases ho with h1 | h1
  · have h21 := orderOf_eq_one_iff.mp h1
    have h01 : (1 : ZMod p) = 0 := by linear_combination h21
    exact False.elim (one_ne_zero h01)
  · rw [← h1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)

end ReixReciprocity

namespace ReixPositive

/-- A prime divisor of any mixed-sign exception must be large by an explicit amount
    depending on each power of two dividing the Mersenne exponent minus one. -/
theorem positiveFactorBound {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hf : ¬ (mersenne q ∣ 3^(mersenne q-1)-1))
    (ret : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0) :
    ∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ p-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < p := by
  obtain ⟨p,l,hp,hpm,hl,hlp,hlplus,hneq,hlift⟩ := mustHavePositivePrime hq hq2 hf ret
  have hqd := ReixReciprocity.exponentDvd hp hq hpm
  have hcop : q.Coprime l := hq.coprime_iff_not_dvd.mpr (fun hd => by
    have hql := (Nat.dvd_prime hl).1 hd |>.resolve_left hq.ne_one
    exact hneq hql.symm)
  have hmul : q*l ∣ p-1 := hcop.mul_dvd_of_dvd_of_dvd hqd hlp
  have hp1 := hp.one_lt
  have hl1 := hl.one_lt
  have hp3 : p ≠ 2 := by
    have := Nat.le_of_dvd (by omega : 0 < p-1) hlp
    omega
  have htwo : 2 ∣ p-1 := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp3; omega
  have hl2 : l ≠ 2 := by
    have hh := hlift 0 (by simp)
    norm_num at hh
    omega
  have hc2 : Nat.Coprime 2 (q*l) :=
    Nat.coprime_two_left.mpr ((hq.odd_of_ne_two (by omega)).mul (hl.odd_of_ne_two hl2))
  have hfull : 2*(q*l) ∣ p-1 := hc2.mul_dvd_of_dvd_of_dvd htwo hmul
  refine ⟨p,l,hp,hpm,hl,hlplus,hneq,hfull,?_⟩
  intro a ha
  have hda := hlift a ha
  have hsize := Nat.le_of_dvd (by omega : 0 < l-1) hda
  have hprod := Nat.le_of_dvd (by omega : 0 < p-1) hfull
  have hcmp := Nat.mul_le_mul_left q (show 2^(a+1)+1 ≤ l by omega)
  exact ⟨hda, by omega⟩

end ReixPositive

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H2_R1.H1 := by
  intro q hq hq2 hf ret
  exact ReixPositive.positiveFactorBound hq hq2 hf ret

#print axioms OMA.R_mse_1416221_R1_H2_R1_H2_R1.main
#print axioms OMA.solution
