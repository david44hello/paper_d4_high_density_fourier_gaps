-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Probes
public import Annular.GapDensityBounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of spatially averaged probes

The Schwartz sum has a uniform bound over all translations of a
translation-bounded configuration. This gives an integrable majorant
both in the spatial variable and jointly with a finite law of translations.
-/

@[expose] public section
noncomputable section
namespace Annular

open FourierGaps MeasureTheory FourierTransform
open scoped SchwartzMap

variable (p : Probe) {X : Config}

namespace ProbeMean

theorem value_translate (X : Config) (t y : V) :
    p.value (X.translate t) y = p.value X (t + y) := by
  simp only [Probe.value, Config.translate, add_assoc]

theorem measurable_value (X : Config) : Measurable (p.value X) := by
  let := X.countable
  unfold Probe.value
  exact (Measurable.tsum (fun i : X.Site =>
    (𝓕 p.test).continuous.measurable.comp (measurable_const.add measurable_id))).sub
      measurable_const

/-- The same bound works at every center, with all site multiplicities retained. -/
theorem value_bound (hX : X.TranslationBounded) :
    ∃ B : ℝ, ∀ y, ‖p.value X y‖ ≤ B := by
  obtain ⟨B, _, h⟩ := (rapid_schwartz (𝓕 p.test)).translated_sum_bound hX
  refine ⟨B + ‖(1 / 2 : ℂ) * p.test 0‖, fun y => (norm_sub_le _ _).trans ?_⟩
  exact add_le_add_left ((norm_tsum_le_tsum_norm (h y).1).trans (h y).2) _

theorem weight_integrable : Integrable (fun y : V => (1 + ‖y‖)⁻¹ ^ 8) volume := by
  have h : Integrable (fun y : V => (1 + ‖y‖) ^ (-(8 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace_fin])
  refine h.congr (.of_forall fun y => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), inv_pow]
  norm_cast

/-- Domination by the weight times a constant for any measurable choice of center. -/
theorem integrable_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hX : X.TranslationBounded) {w : α → ℝ} (hw : Integrable w μ)
    {u : α → V} (hu : Measurable u) :
    Integrable (fun a => w a * ‖p.value X (u a)‖ ^ 2) μ := by
  obtain ⟨B, hB⟩ := value_bound p hX
  refine (hw.norm.mul_const (B ^ 2)).mono' ?_ (.of_forall fun a => ?_)
  · exact hw.aestronglyMeasurable.mul
      (((measurable_value p X).comp hu).norm.pow_const 2).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hB (u a)) 2) (norm_nonneg _)

theorem integrable_product (hX : X.TranslationBounded) (μ : Measure V) [IsFiniteMeasure μ] :
    Integrable (fun z : V × V => (1 + ‖z.2‖)⁻¹ ^ 8 * ‖p.value (X.translate z.1) z.2‖ ^ 2)
      (μ.prod volume) := by
  simp_rw [value_translate]
  exact integrable_weighted p hX (weight_integrable.comp_snd μ)
    (measurable_fst.add measurable_snd)

end ProbeMean

/-- The defining integral of the averaged probe exists for every
translation-bounded configuration, without a density assumption. -/
theorem Probe.integrable_weighted_value (hX : X.TranslationBounded) :
    Integrable (fun y : V => (1 + ‖y‖)⁻¹ ^ 8 * ‖p.value X y‖ ^ 2) volume :=
  ProbeMean.integrable_weighted p hX ProbeMean.weight_integrable measurable_id

end Annular
