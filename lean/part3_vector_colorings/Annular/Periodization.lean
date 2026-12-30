-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.UniformRows
public import Annular.KeptLimit
public import Annular.BoxCount
public import Annular.Cut

/-! # Periodic approximation on compact tests with a common local bound -/
@[expose] public section
noncomputable section
namespace Annular.Grid
open FourierGaps MeasureTheory Filter Metric
open scoped Classical Topology ENNReal

/-- Every subsequential limit in the lower-energy statement can be used.
The period configurations need not have a uniform bound on their site counts. -/
theorem approximate (hplan : Planning) (hpack : Pack) : PhysicalApproximation := by
  intro X a ha hd he σ η hl
  let := hl.localMass
  obtain ⟨H⟩ := hplan X a ha hd he σ η hl
  choose Y P hY _ hrow using fun j =>
    hpack X (H.r j) (H.L j) (H.s j) (H.S j) (H.b j) (H.d j)
      (H.nonempty j) (H.length j) (H.pad j)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (H.lower j)) (H.covers j) (H.density j)
  refine ⟨Y, P, hY, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := H.bounded
    let M := ENNReal.ofReal C * ENNReal.ofReal (((4 : ℝ) + 1)^4)
    have hM : M ≠ ∞ := by unfold M; finiteness
    refine ⟨2 * M.toReal, fun j y => ?_⟩
    let := (rows_bounded (P j)).isLocallyFiniteMeasure
    have hb : framePairs X (H.r j) (ball 0 4) ≤ M :=
      measure_ball_le_of_unitBall (hC j) 0 (by norm_num)
    have hcomp := rows_ball_le_framePairs (P j) (H.lower j) (H.width j) (hrow j)
    have hle := (periodic_rows_ball_le (P j) (hY j) y).trans
      (mul_le_mul_of_nonneg_left (hcomp.trans (ENNReal.toReal_mono hM hb)) (by norm_num))
    simpa only [ofReal_measureReal measure_ball_lt_top.ne] using ENNReal.ofReal_le_ofReal hle
  · intro f hf hc
    obtain ⟨B, _, hoff⟩ := hc.exists_pos_le_norm
    apply (kept_limit H f hf hc).congr'
    filter_upwards [H.thick.eventually (eventually_ge_atTop (2 * B))] with j hj
    exact (hrow j f (fun x hx => hoff x
      (le_trans (by linarith) ((mul_le_mul_of_nonneg_right (H.lower j)
        (H.pad j).le).trans hx)))).2.symm

end Annular.Grid
