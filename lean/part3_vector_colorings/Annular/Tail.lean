-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Atlas
public import Annular.Discarded

/-!
# Conversion of the discarded-row estimates
Version 1.00. The power eight counts both possible endpoints. Twelve powers
of decay suffice for a uniform summable bound.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps D4GaussianOptimality MeasureTheory Real
open scoped SchwartzMap ENNReal

theorem Missed.ball {μ : Measure V} {b A : ℝ} (h : Missed b A μ) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (R : ℝ) (hr : 1 ≤ R) :
    μ (Metric.ball 0 R) ≤ ENNReal.ofReal ((A + A ^ 2) * b * (1 + R)^8) := by
  obtain ⟨z, _, hz, hm⟩ := h R hr
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  have hR : 1 ≤ 1 + R := by linarith
  have ht : (1 + R)^4 ≤ (1 + R)^8 := pow_le_pow_right₀ hR (by decide)
  have he := mul_le_mul_of_nonneg_left ht (mul_nonneg hA hb)
  have he' := mul_le_mul_of_nonneg_left hz (mul_nonneg hA (by positivity : 0 ≤ (1+R)^4))
  linarith only [he, he']

theorem omitted_bound (A : ℝ) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : ℝ) (μ : Measure V), 0 ≤ b → Missed b A μ →
      ∀ (f : 𝓢(V, ℂ)) (M : ℝ) (N : ℕ), 0 ≤ M → 12 ≤ N →
        (∀ x, (1 + ‖x‖)^N * ‖f x‖ ≤ M) →
        |∫ x, (f x).re ∂μ| ≤ L * M * b := by
  obtain ⟨C, hC, hc⟩ := discarded_integral_bound
  refine ⟨C * (A + A ^ 2), by positivity, fun b μ hb hm f M N hM hN h => ?_⟩
  have h' (x : V) : (1 + ‖x‖)^12 * ‖(f x).re‖ ≤ M := by
    refine le_trans ?_ (h x)
    rw [Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_right₀ (by simp) hN) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (by positivity)
  have he := (hc μ _ M (by positivity) hM (hm.ball hb hA) (fun x => (f x).re)
    (Complex.continuous_re.comp f.continuous) h').2
  exact he.trans_eq (by ring)

theorem shell_change_eq (f : 𝓢(V, ℂ)) (hr : Radial f) (v : D4Nonzero) (x : V) :
    shellChange f v.val (squaredError v.val x) = (f (v.val + x)).re - (f v.val).re := by
  have hv := norm_pos_iff.mpr v.property.2
  have ht : 1 + squaredError v.val x / ‖v.val‖ ^ 2 = (‖v.val + x‖ / ‖v.val‖)^2 := by
    unfold squaredError
    field_simp
    ring
  unfold shellChange
  rw [ht, Real.sqrt_sq (by positivity), hr _ (v.val + x)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv.ne']

theorem shell_change_integral (f : 𝓢(V, ℂ)) (hr : Radial f)
    (μ : D4Nonzero → Measure V) (v : D4Nonzero) :
    (∫ z, shellChange f v.val z ∂scalarLaw μ v) =
    ∫ u, (f (v.val + u)).re - (f v.val).re ∂μ v := by
  have hc : Continuous (shellChange f v.val) := by
    unfold shellChange
    fun_prop
  unfold scalarLaw
  rw [integral_map (by unfold squaredError; fun_prop) hc.aestronglyMeasurable]
  simp_rw [shell_change_eq f hr]

/-- Uniformly in the configuration and in all radial test functions. -/
theorem chart_tail (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Config} {P : Presentation X} {θ : ℝ}
      {μ : D4Nonzero → Measure V} {left right : Measure V},
      MatchingRows P θ A μ left right → ∀ {A' : ℝ} {N : ℕ}, B ≤ A' → 12 ≤ N →
      ∀ (f : 𝓢(V, ℂ)) (M : ℝ), Radial f → 0 ≤ M →
        (∀ x, (1 + ‖x‖)^N * ‖f x‖ ≤ M) →
        |energyDifference P f - ∑' v : D4Nonzero, ∫ z, shellChange f v.val z ∂scalarLaw μ v| ≤
          A' * M * P.badMass θ := by
  obtain ⟨L, hL, hl⟩ := omitted_bound A hA
  refine ⟨L + L, by positivity, ?_⟩
  intro X P θ μ left right hm A' N hA' hN f M hr hM hf
  have hb := bad_nonneg P θ
  have h₁ := hl _ _ hb hm.physical f M N hM hN hf
  have h₂ := hl _ _ hb hm.reference f M N hM hN hf
  simp_rw [hm.matching f hr, shell_change_integral f hr]
  rw [show ∀ x y z : ℝ, x + y - z - x = y - z from fun x y z => by ring]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hM) hb

end Annular
