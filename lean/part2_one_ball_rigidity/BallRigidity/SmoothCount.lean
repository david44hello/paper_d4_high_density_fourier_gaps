-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reference

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory
open scoped Topology Classical ENNReal

private theorem smooth_count_window (X : Config) (F : E4 → ℝ)
    (r : ℝ) (w y : E4) :
    HasSum (fun i : X.Site => (Metric.ball (X.pos i + w) r).indicator F y)
      (F y * (((X.translate (w - y)).window r).card : ℝ)) := by
  let s : Finset X.Site := (X.translate (w - y)).window r
  have hmem (i : X.Site) :
      i ∈ s ↔ y ∈ Metric.ball (X.pos i + w) r := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, add_sub_assoc]
    exact Config.mem_window (X := X.translate (w - y)) (i := i) (r := r)
  have he :
      (∑ i ∈ s, (Metric.ball (X.pos i + w) r).indicator F y) =
        F y * (s.card : ℝ) := by
    calc
      _ = ∑ _i ∈ s, F y := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Set.indicator_of_mem ((hmem i).mp hi) F
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  change HasSum (fun i : X.Site => (Metric.ball (X.pos i + w) r).indicator F y)
    (F y * (s.card : ℝ))
  rw [← he]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  exact Set.indicator_of_notMem (mt (hmem i).mpr hi) F

private theorem smooth_count_shift {F : E4 → ℝ} (hc : Continuous F)
    (a : E4) (r : ℝ) :
    (∫⁻ y, ENNReal.ofReal ((Metric.ball a r).indicator F y)) =
      ∫⁻ t in Metric.ball (0 : E4) r, ENNReal.ofReal (F (a + t)) := by
  let g : E4 → ℝ := (Metric.ball a r).indicator F
  have hg : Measurable g :=
    hc.measurable.indicator Metric.isOpen_ball.measurableSet
  have hp : MeasurePreserving (fun t : E4 => t + a) volume volume :=
    measurePreserving_add_right volume a
  have hmem (t : E4) :
      t + a ∈ Metric.ball a r ↔ t ∈ Metric.ball (0 : E4) r := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  calc
    (∫⁻ y, ENNReal.ofReal (g y)) =
        ∫⁻ y, ENNReal.ofReal (g y) ∂Measure.map (fun t : E4 => t + a) volume := by
      rw [hp.map_eq]
    _ = ∫⁻ t, ENNReal.ofReal (g (t + a)) :=
      lintegral_map hg.ennreal_ofReal hp.measurable
    _ = ∫⁻ t, (Metric.ball (0 : E4) r).indicator
          (fun u => ENNReal.ofReal (F (a + u))) t := by
      refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [g]
      by_cases ht : t ∈ Metric.ball (0 : E4) r
      · rw [Set.indicator_of_mem ((hmem t).mpr ht),
          Set.indicator_of_mem ht, add_comm t a]
      · rw [Set.indicator_of_notMem (mt (hmem t).mp ht),
          Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
    _ = _ := by
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet]

set_option maxHeartbeats 600000 in
theorem smooth_count {X : Config} {F : E4 → ℝ}
    (hc : Continuous F) (hi : Integrable F volume) (hn : ∀ x, 0 ≤ F x)
    (hs : ∀ t : E4, HasSum (fun i : X.Site => F (X.pos i + t)) (1/2))
    (r : ℝ) (w : E4) :
    Integrable (fun y => F y * (((X.translate (w-y)).window r).card : ℝ)) volume ∧
    (∫ y, F y * (((X.translate (w-y)).window r).card : ℝ)) =
      (1/2) * volume.real (Metric.ball (0 : E4) r) := by
  let _ := X.countable
  let B : Set E4 := Metric.ball (0 : E4) r
  let a (i : X.Site) : E4 := X.pos i + w
  let g (i : X.Site) : E4 → ℝ := (Metric.ball (a i) r).indicator F
  let H (y : E4) : ℝ := F y * (((X.translate (w - y)).window r).card : ℝ)
  let G (i : X.Site) (y : E4) : ℝ≥0∞ := ENNReal.ofReal (g i y)
  let Q (i : X.Site) (t : E4) : ℝ≥0∞ := ENNReal.ofReal (F (a i + t))

  have hsum (y : E4) : HasSum (fun i : X.Site => g i y) (H y) :=
    smooth_count_window X F r w y
  have hg0 (i : X.Site) (y : E4) : 0 ≤ g i y :=
    Set.indicator_nonneg (fun x _ => hn x) y
  have hH0 (y : E4) : 0 ≤ H y :=
    mul_nonneg (hn y) (Nat.cast_nonneg _)
  have hHm : AEStronglyMeasurable H volume := by
    have hm (i : X.Site) : AEStronglyMeasurable (g i) volume :=
      hi.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet
    have he : H = fun y => ∑' i : X.Site, g i y :=
      funext fun y => (hsum y).tsum_eq.symm
    rw [he]
    exact AEStronglyMeasurable.tsum hm

  have hG (i : X.Site) : Measurable (G i) := by
    have hm : Measurable (g i) :=
      hc.measurable.indicator Metric.isOpen_ball.measurableSet
    exact hm.ennreal_ofReal
  have hQ (i : X.Site) : Measurable (Q i) := by
    have hm : Continuous (fun t : E4 => F (a i + t)) :=
      hc.comp (continuous_const.add continuous_id)
    exact hm.measurable.ennreal_ofReal
  have hshift (i : X.Site) :
      (∫⁻ y, G i y) = ∫⁻ t in B, Q i t :=
    smooth_count_shift hc (a i) r

  have hcount (y : E4) :
      ENNReal.ofReal (H y) = ∑' i : X.Site, G i y := by
    rw [← (hsum y).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => hg0 i y) (hsum y).summable
  have hconstant (t : E4) :
      (∑' i : X.Site, Q i t) = ENNReal.ofReal (1 / 2) := by
    have h : HasSum (fun i : X.Site => F (a i + t)) (1 / 2) := by
      simpa only [a, add_assoc] using hs (w + t)
    rw [← h.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun i => hn (a i + t)) h.summable).symm

  have hmass :
      (∫⁻ y, ENNReal.ofReal (H y)) =
        ENNReal.ofReal (1 / 2) * volume B := by
    calc
      _ = ∫⁻ y, ∑' i : X.Site, G i y := by
        simp_rw [hcount]
      _ = ∑' i : X.Site, ∫⁻ y, G i y :=
        lintegral_tsum (fun i => (hG i).aemeasurable)
      _ = ∑' i : X.Site, ∫⁻ t in B, Q i t :=
        tsum_congr hshift
      _ = ∫⁻ t in B, ∑' i : X.Site, Q i t :=
        (lintegral_tsum (μ := volume.restrict B) (fun i => (hQ i).aemeasurable)).symm
      _ = ∫⁻ _t in B, ENNReal.ofReal (1 / 2) := by
        simp_rw [hconstant]
      _ = _ := setLIntegral_const B _

  change Integrable H volume ∧
    (∫ y, H y) = (1 / 2) * (volume B).toReal
  constructor
  · refine ⟨hHm, ?_⟩
    change (∫⁻ y, ‖H y‖ₑ) < ⊤
    have hnorm (y : E4) : ‖H y‖ₑ = ENNReal.ofReal (H y) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hH0 y)]
    simp_rw [hnorm]
    rw [hmass]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hH0) hHm,
      hmass, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end BallRigidity
