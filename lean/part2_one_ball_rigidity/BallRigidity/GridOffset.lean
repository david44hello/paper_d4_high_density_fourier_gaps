-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exceptional

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem grid_bound {N : ℕ} {r : ℝ} (hr : 0 < r) (a : Fin 4 → Fin N) :
    ‖gridOffset r a‖ ≤ 4*r*(N:ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    ‖gridOffset r a‖ ^ 2 = ∑ i : Fin 4, ‖gridOffset r a i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ _i : Fin 4, (2*r*(N:ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖2*r*((a i).val:ℝ)‖ ^ 2 ≤ (2*r*(N:ℝ)) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a i).isLt.le)
          (by positivity)) 2
    _ = (4*r*(N:ℝ)) ^ 2 := by
      rw [Fin.sum_univ_four]
      ring

theorem grid_separated {N : ℕ} {r : ℝ} (hr : 0 < r) {a b : Fin 4 → Fin N}
    (hab : a ≠ b) :
    2*r ≤ dist (gridOffset r a) (gridOffset r b) := by
  have hne : ¬ ∀ i, (a i).val = (b i).val :=
    fun h => hab (funext fun i => Fin.ext (h i))
  obtain ⟨i, hi⟩ := not_forall.mp hne
  have hstep {m n : ℕ} (h : m < n) :
      2*r ≤ |2*r*(n:ℝ) - 2*r*(m:ℝ)| := by
    rw [← mul_sub]
    refine le_trans ?_ (le_abs_self _)
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show m + 1 ≤ n from h)
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (gridOffset r a - gridOffset r b) i)
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  change 2*r ≤ |2*r*((a i).val:ℝ) - 2*r*((b i).val:ℝ)|
  rcases lt_or_gt_of_ne hi with h | h
  · rw [abs_sub_comm]
    exact hstep h
  · exact hstep h

end BallRigidity
