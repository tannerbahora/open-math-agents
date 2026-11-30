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
  have Dne : D ≠ 1 := fun h => hbad (h ▸ one_dvd _)
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd Dne
  have H := (ReixLocal.seed_return_iff q hq hq2).mp ret p (e+1) hp hd
  have hlDiv : l ∣ 2^(q-1)+1 := hld.trans (H.resolve_left hbad)
  have hpred : l ∣ p-1 := hld.trans (ReixLocal.order_dvd_factor_minus_one hp hp3 (by positivity) (hM ▸ hd) H)
  have hneq : l ≠ q := by
    rintro rfl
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

#print axioms ReixPositive.mustHavePositivePrime
