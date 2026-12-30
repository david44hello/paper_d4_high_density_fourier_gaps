-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Charts

/-!
# Pressure on Schwartz functions

The first derivative is evaluated on the lattice vector itself. Nine powers
of decay therefore give a summable majorant with eight powers of decay.
The origin contributes zero, so pressure is also the sum over nonzero labels.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality
open scoped SchwartzMap

private theorem norm_dilationTerm_le {f : 𝓢(V, ℂ)} {C : ℝ} (v : V)
    (h : (1 + ‖v‖) ^ 9 * ‖iteratedFDeriv ℝ 1 f v‖ ≤ C) :
    ‖dilationTerm f v‖ ≤ C * ((1 + ‖v‖) ^ 8)⁻¹ := by
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  rw [norm_iteratedFDeriv_one, pow_succ, mul_assoc, mul_comm (1 + ‖v‖)] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact (Complex.abs_re_le_norm _).trans (((fderiv ℝ f v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))

/-- The checkerboard pressure series converges absolutely for every Schwartz test. -/
theorem summable_dilationTerm (f : 𝓢(V, ℂ)) :
    Summable (fun v : D4 => dilationTerm f v.val) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (9, 1)) le_rfl le_rfl f
  exact Summable.of_norm_bounded (SumSchwartz.summable_weight_D4.mul_left _)
    fun v => norm_dilationTerm_le v.val (h v.val)

/-- A bounded Schwartz family has a common summable majorant for the pressure series. -/
theorem SchwartzBound.dilationTerm_majorant {f : ℝ → 𝓢(V, ℂ)} (hf : SchwartzBound f) :
    ∃ b : D4 → ℝ, Summable b ∧ ∀ T : ℝ, 1 ≤ T → ∀ v : D4,
      ‖dilationTerm (f T) v.val‖ ≤ b v := by
  obtain ⟨C, hC⟩ := hf 9 1
  exact ⟨_, SumSchwartz.summable_weight_D4.mul_left C,
    fun T hT v => norm_dilationTerm_le v.val (hC T hT v.val)⟩

/-- A single positive constant bounds the pressure for all parameters at least one. -/
theorem SchwartzBound.pressure_bound {f : ℝ → 𝓢(V, ℂ)} (hf : SchwartzBound f) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, 1 ≤ T → |pressure (f T)| ≤ M := by
  obtain ⟨b, hb, h⟩ := hf.dilationTerm_majorant
  refine ⟨max (∑' v, b v) 1, lt_max_of_lt_right zero_lt_one, fun T hT => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((summable_dilationTerm (f T)).hasSum.norm_le_of_bounded hb.hasSum (h T hT)).trans
    (le_max_left _ _)

theorem dilationTerm_add (f g : 𝓢(V, ℂ)) (v : V) :
    dilationTerm (f + g) v = dilationTerm f v + dilationTerm g v := by
  change (fderiv ℝ (⇑f + ⇑g) v v).re = _
  rw [fderiv_add f.differentiableAt g.differentiableAt]
  rfl

theorem dilationTerm_smul (c : ℝ) (f : 𝓢(V, ℂ)) (v : V) :
    dilationTerm (c • f) v = c * dilationTerm f v := by
  change (fderiv ℝ (c • ⇑f) v v).re = _
  rw [fderiv_const_smul f.differentiableAt c]
  exact Complex.smul_re c (fderiv ℝ f v v)

theorem pressure_add (f g : 𝓢(V, ℂ)) :
    pressure (f + g) = pressure f + pressure g := by
  simp only [pressure, dilationTerm_add]
  exact (summable_dilationTerm f).tsum_add (summable_dilationTerm g)

theorem pressure_smul (c : ℝ) (f : 𝓢(V, ℂ)) :
    pressure (c • f) = c * pressure f := by
  simp only [pressure, dilationTerm_smul, tsum_mul_left]

@[simp] theorem dilationTerm_zero (f : 𝓢(V, ℂ)) : dilationTerm f 0 = 0 := by
  simp [dilationTerm]

/-- Omitting the zero vector preserves the sum, including its convergence. -/
theorem hasSum_dilationTerm_D4Nonzero (f : 𝓢(V, ℂ)) :
    HasSum (fun v : D4Nonzero => dilationTerm f v.val) (pressure f) := by
  have hsub : D4Nonzero ⊆ D4 := fun _ hv => hv.1
  refine ((Set.inclusion_injective hsub).hasSum_iff
    (f := fun v : D4 => dilationTerm f v.val) ?_).mpr (summable_dilationTerm f).hasSum
  intro v hv
  have hz : v.val = 0 := by
    by_contra h
    exact hv ⟨⟨v.val, v.property, h⟩, rfl⟩
  rw [hz, dilationTerm_zero]

theorem summable_dilationTerm_D4Nonzero (f : 𝓢(V, ℂ)) :
    Summable (fun v : D4Nonzero => dilationTerm f v.val) :=
  (hasSum_dilationTerm_D4Nonzero f).summable

theorem tsum_dilationTerm_D4Nonzero_eq_zero {f : 𝓢(V, ℂ)} (hf : pressure f = 0) :
    (∑' v : D4Nonzero, dilationTerm f v.val) = 0 :=
  (hasSum_dilationTerm_D4Nonzero f).tsum_eq.trans hf

end Annular
