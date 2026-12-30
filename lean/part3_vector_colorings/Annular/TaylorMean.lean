-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Taylor

/-!
# Taylor expansion averaged over a retained chart

The second moment controls the integrated remainder. In the linear term,
the leading part of the first moment cancels the squared length in the
denominator of the Taylor coefficient. Both errors retain eight powers
of decay after absorbing the polynomial growth of the chart bounds.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory
open scoped SchwartzMap ENNReal

namespace ChartData

variable {X : Config} {P : Presentation X} {θ A : ℝ} {N : ℕ}
  {ν : D4Nonzero → Measure ℝ} {z₀ : ℝ}

/-- Each chart has finite mass and is concentrated on a compact interval.
In particular its first and second moments are genuine integrals. -/
theorem integrable_of_continuous (h : ChartData P θ A N ν z₀) (v : D4Nonzero)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g (ν v) := by
  let : IsFiniteMeasure (ν v) := ⟨(h.mass v).trans_lt ENNReal.one_lt_top⟩
  let R := 3 / 4 * ‖v.val‖ ^ 2
  have hm : ∀ᵐ z ∂ν v, z ∈ Set.Icc (-R) R := (h.metric v).mono fun _ hz => abs_le.mp hz
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hg.continuousOn.integrableOn_Icc

/-- Shell changes are integrable before any use of Taylor's inequality. -/
theorem integrable_shellChange (h : ChartData P θ A N ν z₀) (v : D4Nonzero)
    (g : 𝓢(V, ℂ)) : Integrable (shellChange g v.val) (ν v) := by
  apply h.integrable_of_continuous v
  unfold shellChange
  fun_prop

/-- Integrate a pointwise quadratic remainder against the chart measure. -/
private lemma integral_remainder (h : ChartData P θ A N ν z₀) (v : D4Nonzero)
    (g : 𝓢(V, ℂ)) {L K : ℝ}
    (hr : ∀ z : ℝ, |z| ≤ 3 / 4 * ‖v.val‖ ^ 2 → |shellChange g v.val z - L * z| ≤ K * z ^ 2) :
    |(∫ z, shellChange g v.val z ∂ν v) - L * (∫ z, z ∂ν v)| ≤ K * (∫ z, z ^ 2 ∂ν v) := by
  have hz : Integrable (fun z : ℝ => z) (ν v) := h.integrable_of_continuous v continuous_id
  have hsq : Integrable (fun z : ℝ => z ^ 2) (ν v) :=
    h.integrable_of_continuous v (continuous_id.pow 2)
  have hs := h.integrable_shellChange v g
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hs (hz.const_mul L)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hs.sub (hz.const_mul L)).abs (hsq.const_mul K) ((h.metric v).mono hr))

end ChartData

private lemma label_norm_ge_one (v : D4Nonzero) : 1 ≤ ‖v.val‖ := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property.1
  have hmpos : 0 < (m : ℝ) := by
    linarith only [hm, pow_pos (norm_pos_iff.mpr v.property.2) 2]
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hmpos.ne')
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hmone
  nlinarith only [hm, hmreal, norm_nonneg v.val]

/-- For each nonzero label the mean shell change equals the common root
error times one quarter of the dilation derivative, up to a summable
error uniform in the presentation, the chart data and the family parameter. -/
theorem SchwartzBound.integral_shellChange_taylor {f : ℝ → 𝓢(V, ℂ)}
    (hf : SchwartzBound f) (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ (X : Config) (P : Presentation X)
      (θ : ℝ) (ν : D4Nonzero → Measure ℝ) (z₀ : ℝ), ChartData P θ A N ν z₀ →
      ∀ v : D4Nonzero,
        |(∫ z, shellChange (f T) v.val z ∂ν v) - z₀ / 4 * dilationTerm (f T) v.val| ≤
          C * ((1 + ‖v.val‖) ^ 8)⁻¹ * (P.strain θ + P.badMass θ) := by
  obtain ⟨B, hB, hTaylor⟩ := hf.shellChange_taylor (N + 8)
  obtain ⟨D, hD, hdecay⟩ := hf.dilationTerm_decay (N + 8)
  refine ⟨(B + D) * A, by positivity, fun T hT X P θ ν z₀ h v => ?_⟩
  have hv := label_norm_ge_one v
  have hvpos : 0 < ‖v.val‖ := zero_lt_one.trans_le hv
  let q := ((1 + ‖v.val‖) ^ (N + 8))⁻¹
  let L := dilationTerm (f T) v.val / (2 * ‖v.val‖ ^ 2)
  let M := A * (1 + ‖v.val‖) ^ N * (P.strain θ + P.badMass θ)
  have hq : 0 < q := by unfold q; positivity
  have hrem : |(∫ z, shellChange (f T) v.val z ∂ν v) - L * (∫ z, z ∂ν v)| ≤ B * q * M := by
    refine (h.integral_remainder v (f T) (hTaylor T hT v.val hv)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hq.le)
    exact (h.square v).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (bad_nonneg P θ)) (by positivity))
  have hL : |L| ≤ D * q := by
    unfold L
    rw [abs_div, abs_of_nonneg (show 0 ≤ 2 * ‖v.val‖ ^ 2 by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ hv))).trans (hdecay T hT v.val)
  have hroot : L * (‖v.val‖ ^ 2 / 2 * z₀) = z₀ / 4 * dilationTerm (f T) v.val := by
    unfold L
    field_simp
    ring
  have hlin : |L * (∫ z, z ∂ν v) - z₀ / 4 * dilationTerm (f T) v.val| ≤ D * q * M := by
    rw [← hroot, ← mul_sub, abs_mul]
    exact mul_le_mul hL (h.first v) (abs_nonneg _) (mul_nonneg hD.le hq.le)
  have hw : q * (1 + ‖v.val‖) ^ N = ((1 + ‖v.val‖) ^ 8)⁻¹ := by
    unfold q
    rw [pow_add, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  calc
    _ ≤ B * q * M + D * q * M := (abs_sub_le _ _ _).trans (add_le_add hrem hlin)
    _ = _ := by
      rw [← hw]
      unfold M
      ring

end Annular
