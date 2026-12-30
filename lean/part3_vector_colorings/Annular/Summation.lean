-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Corrected
public import Annular.TaylorMean

/-!
# Summing the retained-chart errors
Version 1.00. Subtract the common linear term before summing. Its coefficient
vanishes exactly, and the remaining majorant is independent of the period.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality FourierGaps MeasureTheory Real
open scoped SchwartzMap

private def majorant (v : D4Nonzero) := ((1 + ‖v.val‖) ^ 8)⁻¹

private lemma summable_majorant : Summable majorant :=
  SumSchwartz.summable_weight (S := D4Nonzero) (fun _ hv => SumSchwartz.D4_subset hv.1)

private theorem cancel_sum {f : 𝓢(V, ℂ)} (hp : pressure f = 0)
    {z C : ℝ} {a : D4Nonzero → ℝ}
    (ha : ∀ v, |a v - z * dilationTerm f v.val| ≤ C * majorant v) :
    Summable a ∧ |∑' v, a v| ≤ C * ∑' v, majorant v := by
  let e (v : D4Nonzero) := a v - z * dilationTerm f v.val
  have hb : ∀ v, ‖e v‖ ≤ C * majorant v := fun v => by
    rw [Real.norm_eq_abs]
    exact ha v
  have hc := summable_majorant.mul_left C
  have hsum : Summable e := Summable.of_norm_bounded hc hb
  have hd := (hasSum_dilationTerm_D4Nonzero f).mul_left z
  rw [hp, mul_zero] at hd
  have he : HasSum a (∑' v, e v) := by
    simpa only [e, add_zero, sub_add_cancel] using hsum.hasSum.add hd
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum hb hc)

theorem zero_pressure_bound {θ : ℝ} (hc : ChartBounds θ) : ZeroPressureBound θ := by
  intro f hf
  obtain ⟨A, N, hA, hc⟩ := hc
  obtain ⟨C, hC, ht⟩ := hf.integral_shellChange_taylor N hA
  obtain ⟨M, hm⟩ := hf N 0
  simp only [norm_iteratedFDeriv_zero] at hm
  let B := ∑' v, majorant v
  have hB : 0 ≤ B := tsum_nonneg fun v => by unfold majorant; positivity
  let M' := max M 1
  have hM : 0 < M' := lt_max_of_lt_right one_pos
  refine ⟨A * M' + C * B, by positivity, ?_⟩
  intro T hT hr hp X P hd
  obtain ⟨ν, z₀, h⟩ := hc X P hd
  have hx := h.tail (f T) M' hr hM.le (fun x => (hm T hT x).trans (le_max_left _ _))
  let a (v : D4Nonzero) := ∫ z, shellChange (f T) v.val z ∂ν v
  have he (v : D4Nonzero) : |a v - z₀ / 4 * dilationTerm (f T) v.val| ≤
      C * (P.strain θ + P.badMass θ) * majorant v := by
    rw [mul_right_comm]
    exact ht T hT X P θ ν z₀ h v
  obtain ⟨_, he'⟩ := cancel_sum hp he
  have hs := mul_nonneg (mul_nonneg hA.le hM.le) (strain_nonneg P θ)
  change |energyDifference P (f T) - ∑' v, a v| ≤ A * M' * P.badMass θ at hx
  change |∑' v, a v| ≤ C * (P.strain θ + P.badMass θ) * B at he'
  have htriangle := abs_add_le (energyDifference P (f T) - ∑' v, a v) (∑' v, a v)
  rw [sub_add_cancel] at htriangle
  linarith only [htriangle, hs, hx, he']

end Annular
