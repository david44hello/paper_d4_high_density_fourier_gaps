-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.LossBound
public import BallRigidity.KernelTaylor

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem trace_average {S C e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (hs : 10 ≤ S) (hd : δ ≤ S⁻¹) (hc : 0 < C)
    {θ : Probe4} (hp : ProbeAt S⁻¹ θ) (hk : SmoothDecay S C (kernel θ))
    (hE : Summable (pointError D S)) :
    |trAvg D θ| ≤ 200000*C / S^6 * (∑' x, pointError D S x) := by
  have hS : 1 ≤ S := by linarith only [hs]
  let z (x : D4) := D.X.pos (D.label x)
  let d (x : D4) := kernel θ (z x) - kernel θ x.val
  let R (x : D4) := d x - grad θ x.val (D.u x)
  -- The two exact probe sums cancel after reindexing.
  have hX : HasSum (fun x : D4 => kernel θ (z x)) (1/2) :=
    D.label.hasSum_iff.mpr (probe_sum D.gap hs hd hp)
  have hL : HasSum (fun x : D4 => kernel θ x.val) (1/2) :=
    probe_sum ((gap_zero checkerboard).mpr FourierGaps.checkerboard_gap)
      hs (inv_nonneg.mpr (zero_le_one.trans hS)) hp
  have hdif : HasSum d (1/2 - 1/2) := hX.sub hL
  rw [sub_self] at hdif
  -- The weighted Taylor bound gives absolute summability of the remainder.
  have hbound (x : D4) : ‖R x‖ ≤ 100000*C / S^6 * pointError D S x := by
    rw [Real.norm_eq_abs]
    exact (weighted_taylor hS hc hk x.val (z x) (norm_at_image D he x)).1
  have hn : Summable (fun x => ‖R x‖) :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg (R x)) hbound
      (hE.mul_left (100000*C / S^6))
  have hR : Summable R := Summable.of_norm hn
  have hsum : |∑' x, R x| ≤ 100000*C / S^6 * (∑' x, pointError D S x) := by
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hn).trans
      (hn.tsum_le_tsum hbound (hE.mul_left _))
  -- Subtract the remainder to obtain the first-order sum.
  have hgrad : HasSum (fun x : D4 => grad θ x.val (D.u x)) (-(∑' x, R x)) := by
    have h : HasSum (fun x : D4 => d x - (d x - grad θ x.val (D.u x)))
        (0 - ∑' x, R x) := hdif.sub hR.hasSum
    simpa only [sub_sub_cancel, zero_sub] using h
  rw [trAvg, hgrad.tsum_eq, neg_mul_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

end BallRigidity

end

end
