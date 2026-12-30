-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Stretch

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem dualStretch_norm_sq (t : ℝ) (x : E4) :
    ‖(dualStretch t).toEuclideanLin x‖ ^ 2 =
      ((t ^ 3)⁻¹) ^ 2 * (x 0) ^ 2 + t ^ 2 * (‖x‖ ^ 2 - (x 0) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
    toEuclideanLin_apply_coord, dualStretch, Matrix.diagonal]
  ring

theorem dual_lower_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/20) (v : D4) (hv : (v : E4) ≠ 0) :
    1 - s ≤ ‖(1 / Real.sqrt 2 : ℝ) • (dualStretch (1+s)).toEuclideanLin (v : E4)‖ := by
  have ha : 0 ≤ 1 - 3 * s := by linarith only [hs']
  -- Squaring the inverse-cube estimate retains the quadratic term.
  have haxis : (1 - 3 * s) ^ 2 ≤ (((1 + s) ^ 3)⁻¹) ^ 2 := by
    refine pow_le_pow_left₀ ha ?_ 2
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc
      (1 - 3 * s) * (1 + s) ^ 3 =
          1 - s ^ 2 * (6 + 8 * s + 3 * s ^ 2) := by ring
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hx : |v.val 0| ≤ 1 ∨ 2 ≤ |v.val 0| := by
    obtain ⟨z, hz, _⟩ := v.property
    rw [hz 0, ← Int.cast_abs]
    exact_mod_cast (show |z 0| ≤ 1 ∨ 2 ≤ |z 0| by omega)
  have hfirst := mul_le_mul_of_nonneg_right haxis (sq_nonneg (v.val 0))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div,
    inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div,
    le_div_iff₀ (by norm_num), dualStretch_norm_sq]
  refine le_trans ?_ (add_le_add hfirst le_rfl)
  rcases hx with hx | hx
  · have hx2 : (v.val 0) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hmin : 2 ≤ ‖v.val‖ ^ 2 := by
      obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
      have hp : (0 : ℝ) < (m : ℝ) := by
        linarith only [hm, pow_pos (norm_pos_iff.mpr hv) 2]
      have hm1 : 1 ≤ m :=
        Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith only [hm, hm1']
    have horder : (1 - 3 * s) ^ 2 ≤ (1 + s) ^ 2 :=
      pow_le_pow_left₀ ha (by linarith only [hs]) 2
    have htotal := mul_le_mul_of_nonneg_left hmin (sq_nonneg (1 + s))
    have hslack := mul_nonneg (sub_nonneg.mpr horder) (sub_nonneg.mpr hx2)
    linear_combination htotal + hslack + 8 * sq_nonneg s
  · have hx2 : 4 ≤ (v.val 0) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
      norm_num [sq_abs] at h
      exact h
    have hcoord : (v.val 0) ^ 2 ≤ ‖v.val‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v.val 0) 2
    calc
      (1 - s) ^ 2 * 2 ≤ (1 - 3 * s) ^ 2 * 4 := by
        nlinarith only [hs', sq_nonneg s]
      _ ≤ (1 - 3 * s) ^ 2 * (v.val 0) ^ 2 :=
        mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcoord))

end BallRigidity
