-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

/-!
# Strict covering for plane sections with `D < x * y`
Version 1.00. Part V, §3, estimate (12) by an affine bound on the reciprocal.
-/

@[expose] public section
namespace Projected

set_option autoImplicit false

/-- The chord of `1 / (4 * D)` between `1` and `15 / 8`. -/
private theorem tall_reciprocal_chord {D : ℝ} (hlo : 1 < D) (hhi : D ≤ 15 / 8) :
    1 / (4 * D) ≤ 1 / 4 - 2 / 15 * (D - 1) := by
  have hpos : 0 < 4 * D := by linarith only [hlo]
  rw [div_le_iff₀ hpos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr hhi)]

/-- After replacing the reciprocal by its chord, the expression increases
in each variable up to the corner `(14/9, 4/3, 1)`. -/
private theorem tall_corner_bound {x y z : ℝ}
    (hx : x ≤ 14 / 9) (hy₀ : 0 ≤ y) (hy : y ≤ 4 / 3) (hz : z ≤ 1) :
    x + y + z + (1 / 4 - 2 / 15 * (x * y * z - 1)) < 4 := by
  have hxy : x * y ≤ 15 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hx hy₀, hy]
  have hx' : x ≤ 15 / 2 := by linarith only [hx]
  have hz_step := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hz)
  have hy_step := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy)
  nlinarith only [hz_step, hy_step, hx]

/-- Part V, §3. Successive rounding gives the strict form of (12) when
the squared plane area `x * y` exceeds the squared covolume `D`. -/
theorem tall_section_strict {x y z D : ℝ}
    (hprod : D = x * y * z)
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxcube : x ^ 3 ≤ 2 * D) (hlo : 1 < D) (hhi : D ≤ 1 + Real.sqrt 3 / 2)
    (hxy : D < x * y) :
    x + y + z + 1 / (4 * D) < 4 := by
  have hD : D ≤ 15 / 8 := by
    nlinarith only [hhi, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      sq_nonneg (Real.sqrt 3 - 7 / 4)]
  have hxhi : x ≤ 14 / 9 := by
    by_contra! h
    have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14 / 9) h.le 3
    linarith only [hc, hxcube, hD]
  have hxy₀ : 0 < x * y := by linarith only [hlo, hxy]
  have hzhi : z ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hxy₀).mp
    rw [mul_one, ← hprod]
    exact hxy.le
  have hy₀ : 0 ≤ y := by linarith only [hx, hy]
  have hyhi : y ≤ 4 / 3 := by linarith only [hz, hzhi]
  refine lt_of_le_of_lt (add_le_add le_rfl (tall_reciprocal_chord hlo hD)) ?_
  rw [hprod]
  exact tall_corner_bound hxhi hy₀ hyhi hzhi

end Projected
