import OMAReductions.R_mse_1416221_R1_H2_R1_H2_R1

/-! A lower bound for prime factors of a hypothetical mixed-sign Reix return. -/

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
