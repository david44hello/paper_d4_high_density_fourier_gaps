-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

/-!
# The sequence lemma for squared covolume at most one
Version 1.00. Affine bounds on the three squared lengths give Part V, §1, (10)
throughout the interval `[1/2, 1]`.
-/
@[expose] public section

namespace Projected

set_option autoImplicit false

/-- The chord joining the two endpoint values of the squared gap. -/
private theorem short_gap_chord {D : ℝ} (hlo : 1 / 2 ≤ D) (hhi : D ≤ 1) :
    (1 + 2 * D) / 4 ≤ 1 - 1 / (4 * D) := by
  have hpos : 0 < 4 * D := by linarith only [hlo]
  rw [le_sub_comm, div_le_iff₀ hpos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

/-- Part V, §1, condition (10) for the three successive squared lengths
when the squared covolume lies in `[1/2, 1]`. -/
theorem estimate10_of_le_one {x y z D : ℝ}
    (hprod : D = x * y * z)
    (hx : 1 ≤ x) (hy : 3 * x / 4 ≤ y) (hz : 3 * y / 4 ≤ z)
    (hxcube : x ^ 3 ≤ 2 * D) (hlo : 1 / 2 ≤ D) (hhi : D ≤ 1) :
    (x + y + z) / 4 - 3 / 16 * min x (min y z) < 1 - 1 / (4 * D) := by
  have hylo : 3 / 4 ≤ y := by linarith only [hx, hy]
  have hy0 : 0 ≤ y := by linarith only [hylo]
  have hz0 : 0 ≤ z := by linarith only [hy0, hz]
  have hyz : y * z ≤ D := by
    rw [hprod, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hy0 hz0) hx
  -- The tangent to the cube at one bounds x.
  have hxhi : x ≤ 2 / 3 + 2 * D / 3 := by
    have hp : 0 ≤ x + 2 := by linarith only [hx]
    nlinarith only [hxcube, mul_nonneg (sq_nonneg (x - 1)) hp]
  -- The tangent to 3y²/4 at 2/3 is strict since y ≥ 3/4.
  have hyhi : y < 1 / 3 + D := by
    have hp : 0 < y - 2 / 3 := by linarith only [hylo]
    nlinarith only [hyz, mul_le_mul_of_nonneg_left hz hy0, sq_pos_of_pos hp]
  have hzhi : z ≤ 4 * D / 3 := by
    linarith only [hyz, mul_le_mul_of_nonneg_right hylo hz0]
  -- Of the three upper bounds, 4D/3 is smallest for D ≤ 1.
  refine lt_of_lt_of_le ?_ (short_gap_chord hlo hhi)
  simp only [min_def]
  split_ifs <;> linarith only [hxhi, hyhi, hzhi, hhi]

end Projected
