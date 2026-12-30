-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import D4GaussianOptimality.Foundation

@[expose] public section

noncomputable section

namespace Projected.LargeSections

set_option autoImplicit false

/-!
Part V, Section 3, estimate (11).

We use the polynomial identity
  x + y + z = 2 + xyz + (x - 1)(1 - y) + (xy - 1)(1 - z).
Each correction term admits a rational upper bound by completing a square.
-/

private theorem determinant_upper_bound {D : ℝ}
    (hD : D ≤ 1 + Real.sqrt 3 / 2) :
    D ≤ 28 / 15 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs' : Real.sqrt 3 ≤ 26 / 15 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt 3 - 26 / 15)]
  linarith only [hD, hs']

private theorem first_length_upper_bound {x D : ℝ}
    (hxD : x ^ 3 ≤ 2 * D) (hD : D ≤ 28 / 15) :
    x ≤ 14 / 9 := by
  by_contra! h
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14 / 9) h.le 3
  linarith only [hc, hxD, hD]

private theorem determinant_reciprocal_bound {D : ℝ}
    (hlo : 1 ≤ D) (hhi : D ≤ 28 / 15) :
    D + 1 / D ≤ 28 / 15 + 15 / 28 := by
  have hpos : 0 < D := by
    linarith only [hlo]
  have hl : 15 / 28 ≤ D := by
    linarith only [hlo]
  have hp := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hl)
  have hinv : 1 / D ≤ 28 / 15 + 15 / 28 - D := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hp]
  linarith only [hinv]

/-- The first correction is bounded by the maximum of
`(x - 1) * (1 - 3 * x / 4)`, attained at `x = 7 / 6`. -/
private theorem first_correction_bound {x y : ℝ}
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) :
    (x - 1) * (1 - y) ≤ 1 / 48 := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  nlinarith only [hp, sq_nonneg (6 * x - 7)]

/-- For `z ≤ 1` use the upper bound on `u` and complete a square.
For `1 ≤ z` the lower bound on `u` suffices. -/
private theorem second_correction_bound {u z : ℝ}
    (hu : 47 / 50 ≤ u) (hz : z ≤ 2)
    (huz : u ≤ 56 / 27 * z) :
    (u - 1) * (1 - z) ≤ 841 / 6048 := by
  rcases le_total z 1 with h | h
  · have hp := mul_nonneg (sub_nonneg.mpr huz) (sub_nonneg.mpr h)
    nlinarith only [hp, sq_nonneg (112 * z - 83)]
  · have hp := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)
    nlinarith only [hp, hz]

/-- A rational version of estimate (11), valid throughout the slightly
larger determinant interval `[1, 28 / 15]`. -/
theorem estimate11_of_le_28_div_15 {x y z D : ℝ}
    (hDlo : 1 ≤ D) (hDhi : D ≤ 28 / 15)
    (hprod : x * y * z = D)
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxcube : x ^ 3 ≤ 2 * D)
    (hxy : 47 / 50 ≤ x * y) :
    x + y + z + 1 / D < 4 + 9 / 16 := by
  have hy0 : 0 ≤ y := by
    linarith only [hx, hy]
  have hz0 : 0 ≤ z := by
    linarith only [hy0, hz]
  have hxhi : x ≤ 14 / 9 :=
    first_length_upper_bound hxcube hDhi
  have hzhi : z ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right hxy hz0
    linarith only [hm, hprod, hDhi]
  have hxyz : x * y ≤ 56 / 27 * z := by
    have hm := mul_le_mul_of_nonneg_right hxhi hy0
    linarith only [hm, hz]
  have h₁ := first_correction_bound hx hy
  have h₂ := second_correction_bound hxy hzhi hxyz
  have h₃ := determinant_reciprocal_bound hDlo hDhi
  calc
    x + y + z + 1 / D =
        2 + (D + 1 / D) + (x - 1) * (1 - y) +
          (x * y - 1) * (1 - z) := by
      rw [← hprod]
      ring
    _ ≤ 2 + (28 / 15 + 15 / 28) + 1 / 48 + 841 / 6048 := by
      exact add_le_add (add_le_add (add_le_add le_rfl h₃) h₁) h₂
    _ < 4 + 9 / 16 := by norm_num

/-- Part V, Section 3, estimate (11) for the remaining plane sections. -/
theorem estimate11 {x y z D : ℝ}
    (hDlo : 1 < D) (hDhi : D ≤ 1 + Real.sqrt 3 / 2)
    (hprod : x * y * z = D)
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxcube : x ^ 3 ≤ 2 * D)
    (hxy : 47 / 50 ≤ x * y) :
    x + y + z + 1 / D < 4 + 9 / 16 := by
  exact estimate11_of_le_28_div_15 hDlo.le
    (determinant_upper_bound hDhi) hprod hx hy hz hxcube hxy

end Projected.LargeSections
