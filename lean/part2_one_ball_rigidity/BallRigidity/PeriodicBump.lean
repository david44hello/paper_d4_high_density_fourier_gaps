-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Periodize
public import BallRigidity.Normalized
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical ContDiff

theorem shifted_smooth (b : E4 → ℝ) (hb : ContDiff ℝ ∞ b)
    (hz : ∀ x, 73/100 ≤ ‖x‖ → b x = 0) :
    ContDiff ℝ ∞ (shiftedSum b) ∧
    (∀ x, Summable (fun v : D4 => b (x - dualPt v))) ∧
    (∀ x v, shiftedSum b (x - dualPt v) = shiftedSum b x) := by
  have hnorm (v : D4) : ‖dualPt v‖ = ‖v.val‖ / Real.sqrt 2 := by
    rw [dualPt, norm_smul, Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_sq (norm_nonneg (Q0Mat.toEuclideanLin v.val)),
      Q0Mat_norm_sq_q, Real.sqrt_sq (norm_nonneg v.val),
      div_mul_eq_mul_div, one_mul]
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  let W (x : E4) : Finset D4 := checkerboard.window (2 * (‖x‖ + 3))
  -- The same finite window suffices throughout the unit ball about x.
  have hsum (x y : E4) (hy : y ∈ Metric.ball x 1) :
      HasSum (fun v : D4 => b (y - dualPt v))
        (∑ v ∈ W x, b (y - dualPt v)) := by
    refine hasSum_sum_of_ne_finset_zero fun v hv => ?_
    apply hz
    apply le_of_not_gt
    intro hlt
    apply hv
    apply (Config.mem_window (X := checkerboard) (i := v)
      (r := 2 * (‖x‖ + 3))).mpr
    change ‖v.val‖ < 2 * (‖x‖ + 3)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri := norm_le_norm_sub_add (dualPt v) y
    rw [norm_sub_rev (dualPt v) y] at htri
    have hd : ‖dualPt v‖ < ‖x‖ + 3 := by
      linarith only [htri, hlt, hy, norm_le_norm_sub_add y x]
    rw [hnorm, div_lt_iff₀ hs0] at hd
    calc
      ‖v.val‖ < (‖x‖ + 3) * Real.sqrt 2 := hd
      _ ≤ (‖x‖ + 3) * 2 := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 2 * (‖x‖ + 3) := mul_comm _ _
  have hfinite (s : Finset D4) :
      ContDiff ℝ ∞ (fun y : E4 => ∑ v ∈ s, b (y - dualPt v)) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact contDiff_const
    | insert v s hv ih =>
        simp only [Finset.sum_insert hv]
        have ht : ContDiff ℝ ∞ (fun y : E4 => y - dualPt v) :=
          contDiff_id.sub contDiff_const
        exact (hb.comp ht).add ih
  refine ⟨?_, fun x => (hsum x x (Metric.mem_ball_self zero_lt_one)).summable, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    refine (hfinite (W x)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact (hsum x y hy).tsum_eq
  · intro x v
    unfold shiftedSum
    refine Eq.trans ?_ ((latticeAdd v).tsum_eq (fun w : D4 => b (x - dualPt w)))
    refine tsum_congr fun w => ?_
    change b (x - dualPt v - dualPt w) = b (x - dualPt (latticeAdd v w))
    have hadd : dualPt (latticeAdd v w) = dualPt v + dualPt w := by
      have hval : (latticeAdd v w).val = v.val + w.val := rfl
      simp only [dualPt, hval, map_add, smul_add]
    rw [hadd, sub_add_eq_sub_sub]

end BallRigidity
end
end
