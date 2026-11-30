import Mathlib

/-!
# OEIS A239669: `Ω(p - 1) + Ω(p + 1)` for the `n`-th prime `p`

Source: https://oeis.org/A239669
Credit: Sudharsan Rajendiran

A239669(n) is the total number of prime factors, counted with multiplicity, of `prime(n) - 1` and
`prime(n) + 1`, i.e. `Ω(prime(n)^2 - 1)`. The entry records the conjecture (from A106639) that `6`
is the least term appearing infinitely often, and the strong conjecture, suggested by numerical
evidence, that every integer `> 6` also appears infinitely often. We state, as one conjunction:
every value `v < 6` is taken only finitely often, and every value `v ≥ 6` is taken infinitely often.
(We do not state the further remark about A155800.)

Conventions: offset 1, `prime(n) = Nat.nth Nat.Prime (n - 1)`; `Ω` is `ArithmeticFunction.cardFactors`.
-/

namespace OMA.S_oeis_a239669

/-- A239669(n) = `Ω(prime(n) - 1) + Ω(prime(n) + 1)` for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ArithmeticFunction.cardFactors (Nat.nth Nat.Prime (n - 1) - 1) +
    ArithmeticFunction.cardFactors (Nat.nth Nat.Prime (n - 1) + 1)

def projectTarget : Prop :=
    (∀ v : ℕ, v < 6 → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v}) ∧
    (∀ v : ℕ, 6 ≤ v → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = v})

end OMA.S_oeis_a239669


/-! The lower half amounts to a uniform bound away from the six small primes.
For the upper half, one admissible prime triple suffices for each value. -/

namespace OMA.R_oeis_a239669_R1

open OMA.S_oeis_a239669 ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Beyond 13 the two even neighbors contribute at least six factors. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 13 < p → 6 ≤ Ω (p-1) + Ω (p+1)

/-- The indicated family of three linear forms simultaneously takes arbitrarily large prime values. -/
def H2 : Prop := ∀ j B : ℕ, ∃ t : ℕ, B < t ∧ t.Prime ∧
  (6*2^j*t+1).Prime ∧ (12*2^j*t+1).Prime

private theorem triple_count {j t : ℕ} (ht : t.Prime) (hq : (6*2^j*t+1).Prime) :
    Ω (12*2^j*t) + Ω (12*2^j*t+2) = 6+j := by
  have twelve : Ω 12=3 := by
    rw [show (12:ℕ)=2^2*3 by decide, cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three]
  have he : 12*2^j*t+2 = 2*(6*2^j*t+1) := by ring
  rw [he, cardFactors_mul (by positivity) ht.ne_zero,
    cardFactors_mul (by decide) (pow_ne_zero _ (by decide)),
    cardFactors_mul (by decide) hq.ne_zero, cardFactors_apply_prime hq,
    cardFactors_apply_prime ht, cardFactors_apply_prime Nat.prime_two,
    cardFactors_apply_prime_pow Nat.prime_two, twelve]
  omega

theorem main : H1 → H2 → OMA.S_oeis_a239669.projectTarget := by
  intro small triples
  constructor
  · intro v hv
    apply (Set.finite_Iic 13).subset
    intro n hn
    obtain ⟨hn, ha⟩ := hn
    change n ≤ 13
    by_contra! large
    have lower := Nat.add_two_le_nth_prime (n-1)
    have h := small _ (Nat.prime_nth_prime (n-1)) (by omega)
    change Ω (Nat.nth Nat.Prime (n-1)-1) + Ω (Nat.nth Nat.Prime (n-1)+1) = v at ha
    omega
  · intro v hv
    intro finite
    obtain ⟨B,hB⟩ := finite.bddAbove
    let j := v-6
    obtain ⟨t,htb,ht,hq,hp⟩ := triples j (Nat.nth Nat.Prime B)
    let p := 12*2^j*t+1
    let m := Nat.count Nat.Prime p
    have hr : Nat.nth Nat.Prime m = p := Nat.nth_count hp
    have mul : t ≤ 12*2^j*t := Nat.le_mul_of_pos_left _ (by positivity)
    have index : B < m := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp (by
      rw [hr]
      dsimp only [p]
      exact htb.trans (Nat.lt_succ_of_le mul))
    have hmember : m+1 ∈ {n : ℕ | 1 ≤ n ∧ a n = v} := by
      refine ⟨by omega, ?_⟩
      simp only [a,Nat.add_sub_cancel,hr,p]
      simpa only [Nat.add_sub_cancel, Nat.add_assoc] using
        (triple_count ht hq).trans (show 6+j=v by dsimp [j]; omega)
    have upper := hB hmember
    change m+1 ≤ B at upper
    omega

end OMA.R_oeis_a239669_R1

#print axioms OMA.R_oeis_a239669_R1.main

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private theorem count_factor {m d : ℕ} (hd : d ∣ m) (large : d < m) : Ω d + 1 ≤ Ω m := by
  obtain ⟨q, rfl⟩ := hd
  have dpos : d ≠ 0 := by rintro rfl; simp at large
  have qlarge : 1 < q := by
    by_contra! bad
    interval_cases q <;> simp at large
  rw [cardFactors_mul dpos (by omega)]
  have := cardFactors_pos_iff_one_lt.mpr qlarge
  omega

theorem OMA.solution : OMA.R_oeis_a239669_R1.H1 := by
  change ∀ p : ℕ, p.Prime → 13 < p → 6 ≤ Ω (p-1) + Ω (p+1)
  intro p hp hlarge
  have not_two : ¬ 2 ∣ p := fun hd =>
    (show 2 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd)
  have not_three : ¬ 3 ∣ p := fun hd =>
    (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  have cases : (12 ∣ p-1 ∧ 2 ∣ p+1) ∨ (4 ∣ p-1 ∧ 6 ∣ p+1) ∨
      (6 ∣ p-1 ∧ 4 ∣ p+1) ∨ (2 ∣ p-1 ∧ 12 ∣ p+1) := by
    have decomp := Nat.mod_add_div p 12
    have bound := Nat.mod_lt p (by decide : 0<12)
    interval_cases (p%12) <;> omega
  have two : Ω 2 = 1 := cardFactors_apply_prime Nat.prime_two
  have four : Ω 4 = 2 := cardFactors_apply_prime_pow (k:=2) Nat.prime_two
  have six : Ω 6 = 2 := by
    rw [show (6:ℕ)=2*3 by decide,cardFactors_mul (by decide) (by decide),two,
      cardFactors_apply_prime Nat.prime_three]
  have twelve : Ω 12 = 3 := by
    rw [show (12:ℕ)=4*3 by decide,cardFactors_mul (by decide) (by decide),four,
      cardFactors_apply_prime Nat.prime_three]
  rcases cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  all_goals
    have left := count_factor ha (by omega)
    have right := count_factor hb (by omega)
    simp only [two, four, six, twelve] at left right
    omega

#print axioms OMA.solution
