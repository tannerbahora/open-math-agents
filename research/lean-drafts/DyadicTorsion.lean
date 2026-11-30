import Mathlib

namespace DyadicCharacterCheck

private theorem detects_layers {A : Type*} [AddCommGroup A] {I : Type*}
    {d : I → ℕ} (χ : ∀ i, A →+ ZMod (2 ^ d i))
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

/-- Choosing a test for each nonzero element of the finite first layer gives
an injection from the full dyadic subgroup into one finite product. -/
theorem finite_dyadic_of_characters {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0})
    (hsep : ∀ x : A, x ≠ 0 → 2 • x = 0 → ∃ n : ℕ, ∃ χ : A →+ ZMod (2 ^ n), χ x ≠ 0) :
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0} := by
  classical
  let S := {x : A // (2 : ℕ) • x = 0}
  letI : Fintype S := @Fintype.ofFinite S hfin
  have tests (x : S) : ∃ n : ℕ, ∃ χ : A →+ ZMod (2 ^ n), x.1 ≠ 0 → χ x.1 ≠ 0 := by
    by_cases h : x.1 = 0
    · exact ⟨0, 0, fun hn => (hn h).elim⟩
    · obtain ⟨n, χ, hχ⟩ := hsep x.1 h x.2
      exact ⟨n, χ, fun _ => hχ⟩
  choose d χ hχ using tests
  have sep (x : A) (hx : 2 • x = 0) (hz : ∀ s : S, χ s x = 0) : x = 0 := by
    by_contra h
    exact hχ ⟨x, hx⟩ h (hz ⟨x, hx⟩)
  letI (s : S) : NeZero (2 ^ d s : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let ev (x : {u : A // ∃ n : ℕ, (2 ^ n : ℕ) • u = 0}) (s : S) := χ s x.1
  apply Finite.of_injective ev
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  obtain ⟨m, hm⟩ := x.2
  obtain ⟨n, hn⟩ := y.2
  have hmx : (2 ^ (m+n) : ℕ) • x.1 = 0 := by
    rw [Nat.add_comm m n, pow_add, mul_smul, hm, smul_zero]
  have hny : (2 ^ (m+n) : ℕ) • y.1 = 0 := by
    rw [pow_add, mul_smul, hn, smul_zero]
  apply detects_layers χ sep (m+n) (x.1-y.1) (by rw [nsmul_sub, hmx, hny, sub_self])
  intro s
  exact (map_sub (χ s) _ _).trans (sub_eq_zero.mpr (congrFun hxy s))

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

theorem stationary_by_characters {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0})
    (hsep : ∀ x : A, x ≠ 0 → 2 • x = 0 → ∃ n : ℕ, ∃ χ : A →+ ZMod (2 ^ n), χ x ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n+1) : ℕ) • x = 0} = Nat.card {x : A // (2 ^ n : ℕ) • x = 0} :=
  stationary_of_finite_dyadic (finite_dyadic_of_characters hfin hsep)

#print axioms stationary_by_characters
end DyadicCharacterCheck
