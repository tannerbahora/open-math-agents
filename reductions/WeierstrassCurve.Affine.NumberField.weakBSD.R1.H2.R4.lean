import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

/-!
# Dyadic stabilization from finite-valued Cassels–Tate tests

The characters obtained by fixing a torsion partner of a biadditive pairing
take values in a finite subgroup of ℚ/ℤ. It suffices to find one detecting
partner for each nonzero Tate–Shafarevich class killed by two. The
argument constructs a single finite product into which all 2-primary
Tate–Shafarevich classes inject. The arithmetic detection premise is open.
For the classical pairing and its divisible kernel see Milne, Arithmetic
Duality Theorems, I §6. The argument uses only biadditivity.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R4

private theorem detects_layers {A C I : Type*} [AddCommGroup A] [AddCommGroup C]
    (χ : I → A →+ C)
    (h₂ : ∀ x : A, 2 • x = 0 → (∀ i, χ i x = 0) → x = 0) :
    ∀ n : ℕ, ∀ x : A, (2 ^ n : ℕ) • x = 0 → (∀ i, χ i x = 0) → x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx _
    simpa using hx
  | succ n ih =>
    intro x hx hχ
    apply h₂ x _ hχ
    apply ih (2 • x)
    · simpa only [smul_smul, ← pow_succ] using hx
    · intro i
      rw [map_nsmul, hχ, smul_zero]

/-- A finite first layer needs only finitely many evaluation characters. Their
joint values in the finite rational-circle torsion layers detect all 2-power
torsion, including points whose exponents exceed those of the partners. -/
theorem finite_dyadic_of_pairing {A D : Type*} [AddCommGroup A] [AddCommGroup D]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) (B : A →+ D →+ AddCircle (1 : ℚ))
    (hsep : ∀ x : A, x ≠ 0 → 2 • x = 0 →
      ∃ y : D, ∃ m : ℕ, 0 < m ∧ m • y = 0 ∧ B x y ≠ 0) :
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} := by
  classical
  let S := {x : A // (2 : ℕ) • x = 0}
  letI : Fintype S := @Fintype.ofFinite S hfin
  have tests (x : S) : ∃ y : D, ∃ m : ℕ,
      0 < m ∧ m • y = 0 ∧ (x.1 ≠ 0 → B x.1 y ≠ 0) := by
    by_cases hx : x.1 = 0
    · exact ⟨0, 1, by decide, smul_zero _, fun hn => (hn hx).elim⟩
    · obtain ⟨y, m, hm, hy, h⟩ := hsep x.1 hx x.2
      exact ⟨y, m, hm, hy, fun _ => h⟩
  choose y m hm hy hdet using tests
  let χ (s : S) : A →+ AddCircle (1 : ℚ) := B.flip (y s)
  have sep (x : A) (hx : 2 • x = 0) (hz : ∀ s : S, χ s x = 0) : x = 0 := by
    by_contra h
    exact hdet ⟨x, hx⟩ h (hz ⟨x, hx⟩)
  let W (s : S) := {u : AddCircle (1 : ℚ) // m s • u = 0}
  letI (s : S) : Finite (W s) := Set.finite_coe_iff.mp (AddCircle.finite_torsion (1 : ℚ) (hm s))
  let ev (x : {u : A // ∃ n : ℕ, (2 ^ n : ℕ) • u = 0}) (s : S) : W s :=
    ⟨χ s x.1, by
      change m s • B x.1 (y s) = 0
      rw [← map_nsmul, hy s, map_zero]⟩
  apply Finite.of_injective ev
  intro x z hxz
  apply Subtype.ext
  apply sub_eq_zero.mp
  obtain ⟨i, hi⟩ := x.2
  obtain ⟨j, hj⟩ := z.2
  have hix : (2 ^ (i+j) : ℕ) • x.1 = 0 := by
    rw [Nat.add_comm i j, pow_add, mul_smul, hi, smul_zero]
  have hjz : (2 ^ (i+j) : ℕ) • z.1 = 0 := by
    rw [pow_add, mul_smul, hj, smul_zero]
  apply detects_layers χ sep (i+j) (x.1-z.1) (by rw [nsmul_sub, hix, hjz, sub_self])
  intro s
  exact (map_sub (χ s) _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val (congrFun hxz s)))

private theorem stationary_of_finite_dyadic {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} =
      Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  classical
  let S : Set A := {x | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  have hS : S.Finite := Set.finite_coe_iff.mp hfin
  have hkill (x : A) (hx : x ∈ S) : ∃ n : ℕ, (2 ^ n : ℕ) • x = 0 := hx
  choose! m hm using hkill
  obtain ⟨N, hN⟩ := (hS.image m).bddAbove
  have layer (n : ℕ) (hn : N ≤ n) : {x : A | (2 ^ n : ℕ) • x = 0} = S := by
    ext x
    constructor
    · intro hx
      exact ⟨n, hx⟩
    · intro hx
      have hmn : m x ≤ n := (hN ⟨x, hx, rfl⟩).trans hn
      change (2 ^ n : ℕ) • x = 0
      conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_add, mul_smul]
      rw [hm x hx, smul_zero]
  refine ⟨N, fun n hn => ?_⟩
  change Nat.card {x : A | (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
    Nat.card {x : A | (2 ^ (n+1) : ℕ) • x = 0} = Nat.card {x : A | (2 ^ n : ℕ) • x = 0}
  rw [layer n hn, layer (n+1) (hn.trans n.le_succ)]
  letI : Finite S := hfin
  letI : Nonempty S := ⟨⟨0, 0, by simp⟩⟩
  exact ⟨Nat.card_pos.ne', rfl⟩

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ B : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, x ≠ 0 → (2 : ℕ) • x = 0 →
        ∃ y : E.tateShafarevich, ∃ m : ℕ, 0 < m ∧ m • y = 0 ∧ B x y ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H2 := by
  intro hfin hp K _ _ _ E _
  obtain ⟨B, hB⟩ := hp K E
  exact stationary_of_finite_dyadic (finite_dyadic_of_pairing (hfin K E) B hB)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R4
