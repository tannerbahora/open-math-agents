import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-! A local q-coordinate formulation of rapid decay at rational cusps.
The first input is regularity in the cusp parameter after removing the
weight-two factor. The second input is vanishing of the scaled radial limit. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2

open Asymptotics Filter Topology

private theorem exp_neg_div_bound (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → Real.exp (-(c / y)) ≤ C * y ^ n := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨(n.factorial : ℝ) / c ^ n, div_nonneg hf.le (pow_nonneg hc.le _), ?_⟩
  intro y hy
  have hp := Real.pow_div_factorial_le_exp (x := c/y) (div_nonneg hc.le hy.le) n
  rw [div_pow] at hp
  have hb := (div_le_iff₀ (pow_pos hy n)).mp ((div_le_iff₀ hf).mp hp)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 = c ^ n / c ^ n := (div_self (pow_ne_zero n hc.ne')).symm
    _ ≤ (Real.exp (c / y) * (n.factorial : ℝ) * y ^ n) / c ^ n :=
      div_le_div_of_nonneg_right hb (pow_nonneg hc.le _)
    _ = ((n.factorial : ℝ) / c ^ n * y ^ n) * Real.exp (c / y) := by ring

private theorem cusp_parameter_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ (Real.exp (-(c / y)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, _, hA⟩ := exp_neg_div_bound c hc 1
  have hy : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun y : ℝ ↦ A * y) (𝓝[>] 0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ ↦ A) (𝓝[>] 0) (𝓝 A) := tendsto_const_nhds
    simpa using hconst.mul hy
  have hq : Tendsto (fun y : ℝ ↦ Real.exp (-(c / y))) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun y ↦ (Real.exp_pos _).le) _ hlin
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hA y hy
  simpa only [Complex.ofReal_zero, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp hq

/-- A holomorphic cusp germ with zero constant term produces rapid decay on the
vertical line. The factor of degree two is the weight-two automorphy factor. -/
private theorem rapid_of_cusp_germ {F : ℝ → ℂ} {g : ℂ → ℂ} {c : ℝ}
    (hc : 0 < c) (hg : AnalyticAt ℂ g 0)
    (heq : ∀ᶠ y : ℝ in 𝓝[>] 0, (y : ℂ)^2 * F y = g (Real.exp (-(c / y)) : ℂ))
    (hzero : Tendsto (fun y : ℝ ↦ (y : ℂ)^2 * F y) (𝓝[>] 0) (𝓝 0))
    (N : ℕ) : F =O[𝓝[>] 0] fun y : ℝ ↦ y ^ (N : ℝ) := by
  have hq := cusp_parameter_tendsto hc
  have hlim : Tendsto (fun y : ℝ ↦ g (Real.exp (-(c / y)) : ℂ)) (𝓝[>] 0) (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.comp hq
  have h0 : g 0 = 0 := tendsto_nhds_unique (hlim.congr' (heq.mono fun _ h ↦ h.symm)) hzero
  obtain ⟨K, hK, hbound⟩ := isBigO_iff'.mp hg.differentiableAt.isBigO_sub
  obtain ⟨C, _, hflat⟩ := exp_neg_div_bound c hc (N + 2)
  refine isBigO_iff.mpr ⟨K * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, heq, hq.eventually hbound] with y hy he hb
  change 0 < y at hy
  have hnorm : ‖g (Real.exp (-(c / y)) : ℂ)‖ ≤ K * Real.exp (-(c / y)) := by
    simpa only [h0, sub_zero, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using hb
  rw [← he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] at hnorm
  have h := hnorm.trans (mul_le_mul_of_nonneg_left (hflat y hy) hK.le)
  have hmul : ‖F y‖ * y^2 ≤ (K*C*y^N) * y^2 := by
    simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using h
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy.le N)] using
    (mul_le_mul_iff_of_pos_right (pow_pos hy 2)).mp hmul

/-- Holomorphic extension to a cusp parameter for the scaled Fourier series. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ), 0 ≤ r → r < 1 →
    ∃ c : ℝ, 0 < c ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ y : ℝ in 𝓝[>] 0, (y : ℂ)^2 * (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y))) =
        g (Real.exp (-(c / y)) : ℂ)

/-- The weight-two scaled radial limit is zero at every rational cusp. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℚ), 0 ≤ r → r < 1 →
    Tendsto (fun y : ℝ ↦ (y : ℂ)^2 * (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * y))))
      (𝓝[>] 0) (𝓝 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro hreg hvan E _ r hr hr' N
  obtain ⟨c, hc, g, hg, heq⟩ := hreg E r hr hr'
  exact rapid_of_cusp_germ hc hg heq (hvan E r hr hr') N

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2

