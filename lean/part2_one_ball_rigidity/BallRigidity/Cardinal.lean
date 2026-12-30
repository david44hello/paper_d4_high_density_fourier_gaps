-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.DualCover
public import BallRigidity.PeriodicBump
public import BallRigidity.CardinalFourier

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap ContDiff

/-- Normalize a compactly supported bump by its positive dual-lattice periodization. -/
theorem cardinal_cut : ∃ χ : Probe4, CardinalCut χ := by
  let b : ContDiffBump (0 : E4) :=
    { rIn := 71 / 100
      rOut := 73 / 100
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hb_one (x : E4) (hx : ‖x‖ ≤ 71 / 100) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx
  have hb_zero (x : E4) (hx : 73 / 100 ≤ ‖x‖) : b x = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    exact hx
  obtain ⟨hH, hsum, hper⟩ := shifted_smooth b b.contDiff hb_zero
  -- The covering radius guarantees a summand equal to one at every point.
  have hpos (q : E4) : 0 < shiftedSum b q := by
    obtain ⟨v, hv⟩ := dual_cover q
    have hle : b (q - dualPt v) ≤ shiftedSum b q :=
      (hsum q).le_tsum v (fun _ _ => b.nonneg)
    rw [hb_one _ hv] at hle
    exact zero_lt_one.trans_le hle
  let g : E4 → ℝ := fun q => 2 / shiftedSum b q * b q
  have hg : ContDiff ℝ ∞ g := by
    have hconst : ContDiff ℝ ∞ (fun _ : E4 => (2 : ℝ)) := contDiff_const
    exact (hconst.div hH (fun q => (hpos q).ne')).mul b.contDiff
  let f : E4 → ℂ := fun q => (g q : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
  have hf_zero (q : E4) (hq : 73 / 100 ≤ ‖q‖) : f q = 0 := by
    change ((2 / shiftedSum b q * b q : ℝ) : ℂ) = 0
    rw [hb_zero q hq, mul_zero, Complex.ofReal_zero]
  have hsub : tsupport f ⊆ Metric.closedBall (0 : E4) (73 / 100) := by
    refine closure_minimal (fun q hq => ?_) Metric.isClosed_closedBall
    change f q ≠ 0 at hq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hq (hf_zero q h.le))
  have hc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (73 / 100))
      (isClosed_tsupport f) hsub
  let χ : Probe4 := HasCompactSupport.toSchwartzMap (f := f) hc hf
  -- Periodicity makes the normalizing factor common to all translates.
  have htotal (q : E4) : (∑' v : D4, χ (q - dualPt v)) = 2 := by
    have hshift (v : D4) :
        g (q - dualPt v) = 2 / shiftedSum b q * b (q - dualPt v) := by
      dsimp only [g]
      rw [hper q v]
    have hreal : (∑' v : D4, g (q - dualPt v)) = 2 := by
      calc
        _ = ∑' v : D4, 2 / shiftedSum b q * b (q - dualPt v) :=
          tsum_congr hshift
        _ = 2 / shiftedSum b q * shiftedSum b q := tsum_mul_left
        _ = 2 := div_mul_cancel₀ _ (hpos q).ne'
    change (∑' v : D4, (g (q - dualPt v) : ℂ)) = 2
    rw [← Complex.ofReal_tsum]
    exact (congrArg Complex.ofReal hreal).trans (by norm_num)
  refine ⟨χ, hc, hsub, ?_, cardinal_fourier χ htotal⟩
  -- Near zero only the translate indexed by the origin contributes.
  filter_upwards [Metric.ball_mem_nhds (0 : E4)
    (show (0 : ℝ) < 27 / 100 by norm_num)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  let z : D4 := ⟨0, d4_zero_mem⟩
  have hz : dualPt z = 0 := by
    simp only [dualPt, z, map_zero, smul_zero]
  have hoff (v : D4) (hv : v ≠ z) : χ (q - dualPt v) = 0 := by
    have hmin : 1 ≤ ‖dualPt v‖ :=
      FourierGaps.dual_minimum v (fun h => hv (Subtype.ext h))
    have htri := norm_sub_norm_le (dualPt v) q
    rw [norm_sub_rev (dualPt v) q] at htri
    exact hf_zero (q - dualPt v) (by linarith only [hq, hmin, htri])
  have h := htotal q
  rw [tsum_eq_single z hoff, hz, sub_zero] at h
  exact h

end BallRigidity

end

end
