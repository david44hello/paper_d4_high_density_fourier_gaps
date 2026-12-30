-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Compactly supported positive definite functions

The autocorrelation of a nonnegative continuous function of small support gives
a nonnegative positive definite bump. Its finite tests are integrals of squares.
-/

@[expose] public section
noncomputable section

namespace Annular.GramInterpolation

open MeasureTheory
open scoped Classical

/-- Real positive definite functions are even by the two-point test. -/
theorem kernel_even {k : V → ℝ} (hk : PositiveKernel k) (x : V) : k (-x) = k x := by
  simpa using (hk (Fin 2) ![x, 0]).isHermitian.apply 0 1

/-- The quadratic form at coefficients one and minus one bounds the kernel above. -/
theorem kernel_le_origin {k : V → ℝ} (hk : PositiveKernel k) (x : V) : k x ≤ k 0 := by
  have h := (hk (Fin 2) ![x, 0]).dotProduct_mulVec_nonneg ![1, -1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, kernel_even hk] at h
  linarith

theorem kernel_div {k : V → ℝ} (hk : PositiveKernel k) {d : ℝ} (hd : 0 ≤ d) :
    PositiveKernel (fun x => k x / d) := by
  intro ι _ p
  have he : (Matrix.of fun i j => k (p i - p j) / d) =
      d⁻¹ • (Matrix.of fun i j => k (p i - p j)) := by
    ext i j
    simp [div_eq_inv_mul]
  rw [he]
  exact (hk ι p).smul (inv_nonneg.mpr hd)

/-- Autocorrelation with respect to Lebesgue measure. -/
def correlation (f : V → ℝ) (x : V) : ℝ := ∫ y, f y * f (y - x)

theorem correlation_continuous {f : V → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (correlation f) := by
  have he : correlation f =
      convolution f (fun y => f (-y)) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    simp [correlation, convolution_mul]
  rw [he]
  exact (hc.comp_homeomorph (Homeomorph.neg V)).continuous_convolution_right
    _ hf.locallyIntegrable (hf.comp continuous_neg)

/-- Translation invariance identifies a difference sample with an integrated product. -/
theorem correlation_sub (f : V → ℝ) (a b : V) :
    correlation f (a - b) = ∫ y, f (y + a) * f (y + b) := by
  unfold correlation
  rw [← integral_add_right_eq_self (fun y => f y * f (y - (a - b))) a]
  simp only [show ∀ y : V, y + a - (a - b) = y + b from fun y => by abel]

theorem correlation_pd {f : V → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    PositiveKernel (correlation f) := by
  intro ι _ p
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (.ext fun i j => ?_) fun c => ?_
  · simp only [star_trivial, Matrix.of_apply, correlation_sub]
    exact integral_congr_ae <| ae_of_all _ fun y => mul_comm _ _
  let g (i : ι) (y : V) := f (y + p i)
  have hi (i j : ι) : Integrable (fun y => g i y * g j y) := by
    have hg (k : ι) : Continuous (g k) := hf.comp (continuous_id.add continuous_const)
    exact ((hg i).mul (hg j)).integrable_of_hasCompactSupport
      ((hc.comp_homeomorph (Homeomorph.addRight (p i))).mul_right (f' := g j))
  let term (i j : ι) (y : V) := c i * (g i y * g j y * c j)
  have ht (i j : ι) : Integrable (term i j) := ((hi i j).mul_const _).const_mul _
  calc
    0 ≤ ∫ y, (∑ i, c i * g i y) ^ 2 := integral_nonneg fun y => sq_nonneg _
    _ = ∫ y, ∑ i, ∑ j, term i j y := by
      refine integral_congr_ae <| ae_of_all _ fun y => ?_
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold term
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, correlation_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => ht i j)]
      simp only [term, g, integral_const_mul, integral_mul_const]

/-- A normalized positive definite bump vanishing outside the open ball of radius `r`. -/
structure IsBump (r : ℝ) (b : V → ℝ) : Prop where
  cont : Continuous b
  pd : PositiveKernel b
  zero : b 0 = 1
  nonneg : ∀ x, 0 ≤ b x
  small : ∀ x, b x ≠ 0 → ‖x‖ < r

/-- Normalize the autocorrelation of a radial tent of half the required radius. -/
theorem exists_bump {r : ℝ} (hr : 0 < r) : ∃ b, IsBump r b := by
  let f (x : V) := max (r / 2 - ‖x‖) 0
  have hf : Continuous f := (continuous_const.sub continuous_norm).max continuous_const
  have hn (x) : 0 ≤ f x := le_max_right _ _
  have hs (x) (hx : r / 2 ≤ ‖x‖) : f x = 0 := max_eq_right (sub_nonpos.mpr hx)
  have hc : HasCompactSupport f := by
    refine .intro (isCompact_closedBall (0 : V) (r / 2)) fun x hx => hs x ?_
    simp [Metric.mem_closedBall] at hx
    exact hx.le
  have h0 : 0 < correlation f 0 := by
    have hf0 : 0 < f 0 := by simp [f, hr]
    simp only [correlation, sub_zero]
    exact (hf.mul hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hc.mul_right (f' := f)) (fun x => mul_self_nonneg _) (mul_pos hf0 hf0).ne'
  refine ⟨fun x => correlation f x / correlation f 0,
    (correlation_continuous hf hc).div_const _, kernel_div (correlation_pd hf hc) h0.le,
    div_self h0.ne', fun x => div_nonneg (integral_nonneg fun y => mul_nonneg (hn _) (hn _)) h0.le,
    fun x hx => ?_⟩
  by_contra! h
  have hz (y : V) : f y * f (y - x) = 0 := by
    by_cases hy : r / 2 ≤ ‖y‖
    · rw [hs y hy, zero_mul]
    have hxy : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le y (y - x)
    rw [hs (y - x) (by linarith), mul_zero]
  exact hx (by simp [correlation, hz])

end Annular.GramInterpolation
