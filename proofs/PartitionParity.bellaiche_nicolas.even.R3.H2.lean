import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2 := by
  unfold OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2
  have iterated : (fun x : ℝ => Real.log (Real.log x)) =o[atTop] Real.log := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto
        Real.tendsto_log_atTop)
  have growth := iterated.isBigO.trans
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).isBigO
  have product := (isBigO_refl (fun x : ℝ => Real.sqrt x) atTop).mul growth
  refine product.congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change Real.sqrt x * x ^ (1 / 8 : ℝ) = x ^ (5 / 8 : ℝ)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  norm_num
