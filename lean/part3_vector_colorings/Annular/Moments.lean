-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.FiniteDefect
public import Annular.Atlas

/-!
# Moments of the retained squared-length errors

The scalar law keeps the original site normalization. Metric control bounds both
the displacement and the squared-length error on the retained set. In particular
the moments compared using the displacement and reflection estimates are finite.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps D4GaussianOptimality MeasureTheory
open scoped ENNReal

theorem measurable_squaredError (v : V) : Measurable (squaredError v) := by
  unfold squaredError
  fun_prop

/-- Both metric inequalities keep the perturbed squared length in the range
used for the radial Taylor estimate. -/
theorem abs_squaredError_le_of_metric {v u : V}
    (hl : ‖v‖ ≤ 1.1 * ‖v + u‖) (hu : ‖v + u‖ ≤ 1.1 * ‖v‖) :
    |squaredError v u| ≤ 3 / 4 * ‖v‖ ^ 2 := by
  unfold squaredError
  apply abs_le.mpr
  constructor
  · linarith only [pow_le_pow_left₀ (norm_nonneg v) hl 2, sq_nonneg ‖v + u‖]
  · linarith only [pow_le_pow_left₀ (norm_nonneg (v + u)) hu 2, sq_nonneg ‖v‖]

/-- Factoring the difference of squares leaves one factor controlled by the
reverse triangle inequality. -/
theorem abs_squaredError_le_mul_norm {v u : V} (hu : ‖v + u‖ ≤ 1.1 * ‖v‖) :
    |squaredError v u| ≤ 3 * ‖v‖ * ‖u‖ := by
  rw [squaredError, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v + u‖ + ‖v‖)]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · linarith only [hu, norm_nonneg v]
  · simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (v + u) v

namespace Coordinates

variable {X : Config} {P : Presentation X} {θ A A' z₀ : ℝ} {k N : ℕ}
  {μ : D4Nonzero → Measure V}

theorem scalarLaw_mass (h : Coordinates P θ A k μ z₀) (v : D4Nonzero) :
    scalarLaw μ v Set.univ ≤ 1 := by
  rw [scalarLaw, Measure.map_apply (measurable_squaredError v.val) MeasurableSet.univ,
    Set.preimage_univ]
  exact h.mass v

theorem scalarLaw_metric (h : Coordinates P θ A k μ z₀) (v : D4Nonzero) :
    ∀ᵐ z ∂scalarLaw μ v, |z| ≤ 3 / 4 * ‖v.val‖ ^ 2 := by
  rw [scalarLaw, ae_map_iff (measurable_squaredError v.val).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  filter_upwards [h.metric v] with u hu
  exact abs_squaredError_le_of_metric hu.1 hu.2

/-- Every scalar moment exists because the retained measure has bounded mass
and its errors lie almost everywhere in a bounded interval. -/
theorem scalarLaw_integrable_pow (h : Coordinates P θ A k μ z₀) (v : D4Nonzero) (n : ℕ) :
    Integrable (fun z => z ^ n) (scalarLaw μ v) := by
  let : IsFiniteMeasure (scalarLaw μ v) := ⟨(h.scalarLaw_mass v).trans_lt (by simp)⟩
  refine Integrable.of_bound (by fun_prop) ((3 / 4 * ‖v.val‖ ^ 2) ^ n) ?_
  filter_upwards [h.scalarLaw_metric v] with z hz
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg z) hz n

theorem integrable_displacement_sq (h : Coordinates P θ A k μ z₀) (v : D4Nonzero) :
    Integrable (fun u => ‖u‖ ^ 2) (μ v) := by
  let : IsFiniteMeasure (μ v) := ⟨(h.mass v).trans_lt (by simp)⟩
  refine Integrable.of_bound (by fun_prop) ((3 * ‖v.val‖) ^ 2) ?_
  filter_upwards [h.metric v] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖u‖ = ‖v.val + u - v.val‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖v.val + u‖ + ‖v.val‖ := norm_sub_le _ _
    _ ≤ 3 * ‖v.val‖ := by linarith only [hu.2, norm_nonneg v.val]

/-- The second moment costs two extra powers of the reference length. -/
theorem scalarLaw_square_le_displacement (h : Coordinates P θ A k μ z₀) (v : D4Nonzero) :
    (∫ z, z ^ 2 ∂scalarLaw μ v) ≤ (3 * ‖v.val‖) ^ 2 * ∫ u, ‖u‖ ^ 2 ∂μ v := by
  have hi : Integrable (fun u => squaredError v.val u ^ 2) (μ v) :=
    (h.scalarLaw_integrable_pow v 2).comp_measurable (measurable_squaredError v.val)
  rw [scalarLaw, integral_map (measurable_squaredError v.val).aemeasurable (by fun_prop),
    ← integral_const_mul]
  refine integral_mono_ae hi ((h.integrable_displacement_sq v).const_mul _) ?_
  filter_upwards [h.metric v] with u hu
  rw [← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 3 * ‖v.val‖ * ‖u‖)]
  exact abs_squaredError_le_mul_norm hu.2

/-- The displacement estimate gives the second moment at any common exponent
and constant large enough for both moment bounds. -/
theorem scalarLaw_square (h : Coordinates P θ A k μ z₀) (hA : 0 < A)
    (hN : 2 * k + 2 ≤ N) (hA' : 9 * A ≤ A') (v : D4Nonzero) :
    (∫ z, z ^ 2 ∂scalarLaw μ v) ≤ A' * (1 + ‖v.val‖) ^ N * P.strain θ := by
  have hw : ‖v.val‖ ^ 2 * (1 + ‖v.val‖) ^ k ≤ (1 + ‖v.val‖) ^ N := by
    calc
      _ ≤ (1 + ‖v.val‖) ^ 2 * (1 + ‖v.val‖) ^ k :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (by positivity)
      _ = (1 + ‖v.val‖) ^ (2 + k) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)
  calc
    _ ≤ (3 * ‖v.val‖) ^ 2 * ∫ u, ‖u‖ ^ 2 ∂μ v := h.scalarLaw_square_le_displacement v
    _ ≤ (3 * ‖v.val‖) ^ 2 * (A * (1 + ‖v.val‖) ^ k * P.strain θ) :=
      mul_le_mul_of_nonneg_left (h.displacement v) (sq_nonneg _)
    _ = 9 * A * (‖v.val‖ ^ 2 * (1 + ‖v.val‖) ^ k) * P.strain θ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hA' hw (by positivity) (by linarith only [hA, hA'])) (P.strain_nonneg θ)

/-- The nonnegative correction in the reflection estimate is charged to the
strain, while the residual is charged to the bad mass. -/
theorem scalarLaw_first (h : Coordinates P θ A k μ z₀) (hA : 0 < A)
    (hN : 2 * k + 2 ≤ N) (hA' : 9 * A ≤ A') (v : D4Nonzero) :
    |(∫ z, z ∂scalarLaw μ v) - ‖v.val‖ ^ 2 / 2 * z₀| ≤
      A' * (1 + ‖v.val‖) ^ N * (P.strain θ + P.badMass θ) := by
  have hw : (1 + ‖v.val‖ ^ 2 / 2) ^ k ≤ (1 + ‖v.val‖) ^ N := by
    calc
      _ ≤ ((1 + ‖v.val‖) ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg v.val]) _
      _ = (1 + ‖v.val‖) ^ (2 * k) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)
  obtain ⟨p, hp, hstrain, hbad⟩ := h.reflection v
  rw [scalarLaw, integral_map (measurable_squaredError v.val).aemeasurable (by fun_prop)]
  calc
    _ ≤ A * (1 + ‖v.val‖ ^ 2 / 2) ^ k * (P.strain θ + P.badMass θ) := by
      rw [mul_add]
      obtain ⟨hl, hu⟩ := abs_le.mp hbad
      exact abs_le.mpr ⟨by linarith only [hl, hstrain], by linarith only [hu, hp, hstrain]⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hA, hA'] : A ≤ A') hw (by positivity)
        (by linarith only [hA, hA'])) (add_nonneg (P.strain_nonneg θ) (P.badMass_nonneg θ))

end Coordinates
end Annular
