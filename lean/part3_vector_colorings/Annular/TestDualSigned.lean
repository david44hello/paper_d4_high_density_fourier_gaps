-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.TestDual
public import Annular.Gaussian

/-!
# The signed kernel and the Gaussian bound

The reciprocal minorant agrees with the Gaussian on the nonzero reference
modes. Its residual therefore contributes only on the competitor side.
-/

@[expose] public section
noncomputable section

namespace Annular

open Filter FourierGaps FourierTransform MeasureTheory
open scoped SchwartzMap

/-- Dropping the nonnegative spectral residual preserves the constants
and the zero-defect rigidity criterion. -/
theorem signed_bound {θ : ℝ} (hs : SignedKernel θ) : SignedBound θ := by
  obtain ⟨c, C, hc, hC, h⟩ := hs
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h] with T hT
  obtain ⟨f, k, hf, hle, hcontact, hbound⟩ := hT
  rintro a ha rfl X P hd
  obtain ⟨hb, hrigid⟩ := hbound X P hd
  obtain ⟨hk, he⟩ := discrepancy_eq_energyDifference hf P hd
  obtain ⟨hg, hδ⟩ := gaussian_formula a ha X P hd
  have href : (∫ x, radialTest k x ∂away (Gaussian.latticeMeasure dualD4)) =
      ∫ x, radialTest (gaussian (scale a)) x ∂away (Gaussian.latticeMeasure dualD4) := by
    let := Vertical.countable_dual
    apply integral_congr_ae
    unfold EventuallyEq away Gaussian.latticeMeasure
    rw [ae_restrict_iff' (measurableSet_singleton _).compl, Measure.ae_sum_iff]
    intro v
    rw [ae_dirac_eq, eventually_pure]
    exact hcontact v.val v.property
  refine ⟨hb.trans ?_, hrigid⟩
  rw [← he, hδ]
  unfold discrepancy
  rw [← Gaussian.latticeMeasure.eq_def dualD4, href]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (integral_mono hk hg fun x => hle _ (sq_nonneg ‖x‖)) le_rfl) (by norm_num)

end Annular
