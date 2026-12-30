-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap ContDiff

private theorem band_hessian (f : E4 → ℂ) (x : E4) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro u
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro v
  have h (a b : E4) :=
    ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f x) ![a, b]
  simp only [iteratedFDeriv_two_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [mul_assoc]
  exact h u v

private theorem band_diff_fderiv {f : E4 → ℂ} (hf : Differentiable ℝ f)
    (t : ℝ) (n : ℕ) (r x : E4) :
    fderiv ℝ (fun y : E4 => t ^ n • (f (t • (y-r)) - f (t • y))) x =
      t ^ (n+1) • (fderiv ℝ f (t • (x-r)) - fderiv ℝ f (t • x)) := by
  let L : E4 →L[ℝ] E4 := t • ContinuousLinearMap.id ℝ E4
  let M : ℂ →L[ℝ] ℂ := t ^ n • ContinuousLinearMap.id ℝ ℂ
  let A := fderiv ℝ f (L (x-r))
  let B := fderiv ℝ f (L x)
  have hsub : HasFDerivAt (fun y : E4 => y-r)
      (ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).sub_const r
  have hL : HasFDerivAt (fun y : E4 => L (y-r)) L x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      L.hasFDerivAt.comp x hsub
  have hd : HasFDerivAt (fun y : E4 => f (L (y-r)) - f (L y))
      (A.comp L - B.comp L) x :=
    ((hf (L (x-r))).hasFDerivAt.comp x hL).sub
      ((hf (L x)).hasFDerivAt.comp x L.hasFDerivAt)
  have h : HasFDerivAt
      (fun y : E4 => t ^ n • (f (t • (y-r)) - f (t • y)))
      (M.comp (A.comp L - B.comp L)) x :=
    M.hasFDerivAt.comp x hd
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change t ^ n • (A (t • v) - B (t • v)) =
    t ^ (n+1) • (A v - B v)
  rw [map_smul, map_smul, ← smul_sub, smul_smul, pow_succ]

set_option maxHeartbeats 600000 in
private theorem band_decay_mvt {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E4 → F} (hg : Differentiable ℝ g)
    {C S : ℝ} (hc : 0 < C) (hs : 1 ≤ S)
    (hd : ∀ y : E4, ‖fderiv ℝ g y‖ ≤ C * decay 1 y 12)
    {r : E4} (hr : ‖r‖ ≤ 2) (x : E4) (n : ℕ) :
    ‖S⁻¹ ^ n • (g (S⁻¹ • (x-r)) - g (S⁻¹ • x))‖ ≤
      10^9*C / S^(n+1) * decay S x 12 := by
  have hS : 0 < S := zero_lt_one.trans_le hs
  let a : E4 := S⁻¹ • x
  let b : E4 := S⁻¹ • (x-r)
  have hnorm (u : E4) : ‖S⁻¹ • u‖ = ‖u‖ / S := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ S⁻¹ by positivity),
      div_eq_mul_inv, mul_comm]
  have hab : ‖b-a‖ ≤ 2 / S := by
    unfold b a
    rw [norm_sub_rev, ← smul_sub, sub_sub_cancel, hnorm]
    exact div_le_div_of_nonneg_right hr hS.le
  have ha : a ∈ Metric.closedBall a (2 / S) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have hb : b ∈ Metric.closedBall a (2 / S) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hab
  -- Compare the weights throughout the ball containing the segment.
  have hweight (y : E4) (hy : y ∈ Metric.closedBall a (2 / S)) :
      decay 1 y 12 ≤ 3^12 * decay S x 12 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have htri := norm_sub_norm_le a y
    have hna : ‖a‖ = ‖x‖ / S := hnorm x
    rw [norm_sub_rev a y, hna] at htri
    have hrad : (2 : ℝ) / S ≤ 2 := div_le_self (by norm_num) hs
    have hcmp : 1 + ‖x‖ / S ≤ 3 * (1 + ‖y‖) := by
      linarith only [htri, hy, hrad, norm_nonneg y]
    have hp := pow_le_pow_left₀ (by positivity) hcmp 12
    rw [mul_pow] at hp
    unfold decay
    rw [div_one, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hp
  have hbound (y : E4) (hy : y ∈ Metric.closedBall a (2 / S)) :
      ‖fderiv ℝ g y‖ ≤ C * (3^12 * decay S x 12) :=
    (hd y).trans (mul_le_mul_of_nonneg_left (hweight y hy) hc.le)
  have hx : 0 ≤ decay S x 12 := by
    unfold decay
    positivity
  have hB : 0 ≤ C * (3^12 * decay S x 12) := by positivity
  -- Apply the mean value inequality between the two scaled endpoints.
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fderiv ℝ g)
    (s := Metric.closedBall a (2 / S))
    (fun y _ => (hg y).hasFDerivAt.hasFDerivWithinAt)
    hbound (convex_closedBall a (2 / S)) ha hb
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hab hB)
  have hn : 0 ≤ S⁻¹ ^ n := by positivity
  calc
    ‖S⁻¹ ^ n • (g b - g a)‖ = S⁻¹ ^ n * ‖g b - g a‖ := by
      rw [norm_smul, Real.norm_of_nonneg hn]
    _ ≤ S⁻¹ ^ n * (C * (3^12 * decay S x 12) * (2 / S)) :=
      mul_le_mul_of_nonneg_left hm' hn
    _ = (2 * 3^12) * C / S^(n+1) * decay S x 12 := by
      rw [pow_succ S n, ← div_div, inv_pow]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ 10^9*C / S^(n+1) * decay S x 12 := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hc.le)
          (by positivity)) hx

set_option maxHeartbeats 600000 in
theorem band_decay {ψ : Probe4} {C S : ℝ} (hc : 0 < C) (hs : 1 ≤ S)
    (hd : ScaledDecay ψ C) {r : E4} (hr : ‖r‖ ≤ 2) :
    ∀ x : E4,
      ‖scaledDiff ψ S r x‖ ≤ 10^9*C / S^5 * decay S x 12 ∧
      ‖fderiv ℝ (scaledDiff ψ S r) x‖ ≤ 10^9*C / S^6 * decay S x 12 := by
  let f : Probe4 := 𝓕 ψ
  have hf : ContDiff ℝ 2 (f : E4 → ℂ) := f.smooth 2
  have hdf : Differentiable ℝ (f : E4 → ℂ) :=
    hf.differentiable (by decide)
  have hddf : Differentiable ℝ (fderiv ℝ f) := by
    intro y
    have hy : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
      hf.contDiffAt.fderiv_right (m := 1) le_rfl
    exact hy.differentiableAt one_ne_zero
  have h₁ (y : E4) : ‖fderiv ℝ f y‖ ≤ C * decay 1 y 12 := by
    have h := hd y 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h
    exact h
  have h₂ (y : E4) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C * decay 1 y 12 :=
    (band_hessian f y).trans (hd y 2 le_rfl)
  have he : scaledDiff ψ S r = fun y : E4 =>
      S⁻¹ ^ 4 • (f (S⁻¹ • (y-r)) - f (S⁻¹ • y)) := by
    funext y
    simp [scaledDiff, f, Complex.real_smul, inv_pow]
  intro x
  rw [he, band_diff_fderiv hdf S⁻¹ 4 r x]
  exact ⟨band_decay_mvt hdf hc hs h₁ hr x 4,
    band_decay_mvt hddf hc hs h₂ hr x 5⟩

end BallRigidity

end

end
