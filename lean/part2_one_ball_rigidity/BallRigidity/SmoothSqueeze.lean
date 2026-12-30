-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Counting

@[expose] public section
noncomputable section
namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory
open scoped Topology Classical

set_option autoImplicit false

private def squeezeVolume (r : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : E4) r)

private def squeezeMass (F : E4 → ℝ) (L : ℝ) : ℝ :=
  ∫ y, (Metric.ball (0 : E4) L).indicator F y

private def squeezeCount (X : Config) (r : ℝ) (w : E4) : ℝ :=
  (((X.translate w).window r).card : ℝ)

/-- The mass captured by expanding balls tends to the total mass. -/
private theorem squeezeMass_tendsto {F : E4 → ℝ} (hi : Integrable F volume)
    (hn : ∀ x, 0 ≤ F x) (hm : (∫ x, F x) = 1) :
    Tendsto (squeezeMass F) atTop (𝓝 1) := by
  have hd := tendsto_integral_filter_of_dominated_convergence
    (F := fun (L : ℝ) (y : E4) => (Metric.ball (0 : E4) L).indicator F y)
    (f := F) (bound := F) (l := atTop) (μ := volume)
    (Filter.Eventually.of_forall fun _ =>
      hi.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
    (Filter.Eventually.of_forall fun L => Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ => hn x) y)]
      exact Set.indicator_le_self' (fun x _ => hn x) y)
    hi
    (Filter.Eventually.of_forall fun y => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖y‖] with L hL
      have hy : y ∈ Metric.ball (0 : E4) L := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hL
      exact (Set.indicator_of_mem hy F).symm)
  rw [← hm]
  exact hd

private theorem squeezeCount_zero (X : Config) (r : ℝ) :
    squeezeCount X r 0 = ((X.window r).card : ℝ) := by
  have he : ((X.translate 0).window r : Finset X.Site) = X.window r := by
    refine Finset.ext fun i => ?_
    refine (Config.mem_window (X := X.translate 0) (r := r) (i := i)).trans ?_
    change ‖X.pos i + 0‖ < r ↔ i ∈ X.window r
    rw [add_zero]
    exact (Config.mem_window (X := X) (r := r) (i := i)).symm
  exact congrArg (fun s : Finset X.Site => (s.card : ℝ)) he

/-- A shift of norm less than `L` preserves every occurrence when
the radius is enlarged by `L`. -/
private theorem squeezeCount_le (X : Config) (r : ℝ) (w : E4)
    {y : E4} {L : ℝ} (hy : ‖y‖ < L) :
    squeezeCount X r w ≤ squeezeCount X (r + L) (w - y) := by
  have hsub : ((X.translate w).window r : Finset X.Site) ⊆
      (X.translate (w - y)).window (r + L) := by
    intro i hi
    have hx : ‖X.pos i + w‖ < r :=
      (Config.mem_window (X := X.translate w) (r := r) (i := i)).mp hi
    refine (Config.mem_window (X := X.translate (w - y))
      (r := r + L) (i := i)).mpr ?_
    change ‖X.pos i + (w - y)‖ < r + L
    rw [← add_sub_assoc]
    exact (norm_sub_le _ _).trans_lt (add_lt_add hx hy)
  unfold squeezeCount
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- The outer average controls every translated count. The inner average
then controls the original count up to the contribution of the tail. -/
private theorem squeeze_bounds {X : Config} {F : E4 → ℝ}
    (hi : Integrable F volume) (hn : ∀ x, 0 ≤ F x) (hm : (∫ x, F x) = 1)
    (h : ∀ (s : ℝ) (w : E4),
      Integrable (fun y => F y * squeezeCount X s (w - y)) volume ∧
      (∫ y, F y * squeezeCount X s (w - y)) = (1 / 2) * squeezeVolume s)
    {L : ℝ} (hL : 0 < squeezeMass F L) (r : ℝ) :
    (1 / 2) * squeezeVolume (r - L) ≤
      ((X.window r).card : ℝ) +
        (1 - squeezeMass F L) * ((1 / 2) / squeezeMass F L) * squeezeVolume r ∧
    ((X.window r).card : ℝ) ≤
      ((1 / 2) / squeezeMass F L) * squeezeVolume (r + L) := by
  let B := Metric.ball (0 : E4) L
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBi : Integrable (B.indicator F) volume := hi.indicator hB
  have hmB : (∫ y, B.indicator F y) = squeezeMass F L := rfl
  have hnorm (y : E4) (hy : y ∈ B) : ‖y‖ < L := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hy

  have hupper (s : ℝ) (w : E4) :
      squeezeCount X s w ≤ ((1 / 2) / squeezeMass F L) * squeezeVolume (s + L) := by
    obtain ⟨hint, havg⟩ := h (s + L) w
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm (squeezeCount X s w)]
    calc
      squeezeMass F L * squeezeCount X s w =
          ∫ y, B.indicator F y * squeezeCount X s w := by
            rw [integral_mul_const, hmB]
      _ ≤ ∫ y, F y * squeezeCount X (s + L) (w - y) := by
        refine integral_mono (hBi.mul_const (squeezeCount X s w)) hint ?_
        intro y
        change B.indicator F y * squeezeCount X s w ≤
          F y * squeezeCount X (s + L) (w - y)
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy]
          exact mul_le_mul_of_nonneg_left (squeezeCount_le X s w (hnorm y hy)) (hn y)
        · rw [Set.indicator_of_notMem hy, zero_mul]
          refine mul_nonneg (hn y) ?_
          unfold squeezeCount
          exact Nat.cast_nonneg _
      _ = _ := havg

  constructor
  · let N : ℝ := (X.window r).card
    let T : ℝ := ((1 / 2) / squeezeMass F L) * squeezeVolume r
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have htail : Integrable (fun y => F y - B.indicator F y) volume :=
      hi.sub hBi
    have htail_mass : (∫ y, F y - B.indicator F y) = 1 - squeezeMass F L := by
      rw [integral_sub hi hBi, hm, hmB]
    obtain ⟨hint, havg⟩ := h (r - L) 0
    calc
      (1 / 2) * squeezeVolume (r - L) =
          ∫ y, F y * squeezeCount X (r - L) (0 - y) := havg.symm
      _ ≤ ∫ y, (F y * N + (F y - B.indicator F y) * T) := by
        refine integral_mono hint ((hi.mul_const N).add (htail.mul_const T)) ?_
        intro y
        change F y * squeezeCount X (r - L) (0 - y) ≤
          F y * N + (F y - B.indicator F y) * T
        rw [zero_sub]
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, sub_self, zero_mul, add_zero]
          have hneg : ‖-y‖ < L := by
            rw [norm_neg]
            exact hnorm y hy
          have hs := squeezeCount_le X (r - L) (-y) hneg
          rw [sub_add_cancel, sub_self, squeezeCount_zero] at hs
          exact mul_le_mul_of_nonneg_left hs (hn y)
        · rw [Set.indicator_of_notMem hy, sub_zero]
          have hs := hupper (r - L) (-y)
          rw [sub_add_cancel] at hs
          exact (mul_le_mul_of_nonneg_left hs (hn y)).trans
            (le_add_of_nonneg_left (mul_nonneg (hn y) hN))
      _ = N + (1 - squeezeMass F L) * T := by
        rw [integral_add (hi.mul_const N) (htail.mul_const T),
          integral_mul_const, integral_mul_const, hm, htail_mass, one_mul]
      _ = _ := by
        dsimp only [T]
        rw [← mul_assoc]
  · simpa only [squeezeCount_zero] using hupper r 0

/-- Exact smoothed ball counts with a nonnegative kernel of unit mass
imply half-density. -/
theorem density_squeeze {X : Config} {F : E4 → ℝ} (hi : Integrable F volume)
    (hn : ∀ x, 0 ≤ F x) (hm : (∫ x, F x) = 1)
    (h : ∀ (r : ℝ) (w : E4),
      Integrable (fun y => F y * (((X.translate (w-y)).window r).card : ℝ)) volume ∧
      (∫ y, F y * (((X.translate (w-y)).window r).card : ℝ)) =
        (1/2) * volume.real (Metric.ball (0 : E4) r)) : X.HalfDensity := by
  have hmass := squeezeMass_tendsto hi hn hm
  have hpos : ∀ᶠ L : ℝ in atTop, 0 < squeezeMass F L :=
    (tendsto_order.mp hmass).1 0 zero_lt_one
  have hc := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div hmass one_ne_zero
  rw [div_one] at hc
  have hlo := ((hmass.const_sub 1).mul hc).const_sub (1 / 2 : ℝ)
  rw [sub_self, zero_mul, sub_zero] at hlo

  unfold Config.HalfDensity
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨L, hL, hbL⟩ := (hpos.and ((tendsto_order.mp hlo).1 b hb)).exists
    have ht := ((FourierGaps.ball_volume_ratio (-L)).const_mul (1 / 2 : ℝ)).sub_const
      ((1 - squeezeMass F L) * ((1 / 2) / squeezeMass F L))
    rw [mul_one] at ht
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp ht).1 b hbL]
      with r hr hbr
    have hv : 0 < squeezeVolume r :=
      ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
        measure_ball_lt_top.ne
    have hd := div_le_div_of_nonneg_right
      (squeeze_bounds (X := X) hi hn hm h hL r).1 hv.le
    rw [add_div, mul_div_cancel_right₀ _ hv.ne', mul_div_assoc,
      sub_eq_add_neg r L] at hd
    exact lt_of_lt_of_le hbr (sub_le_iff_le_add.mpr hd)
  · intro b hb
    obtain ⟨L, hL, hbL⟩ := (hpos.and ((tendsto_order.mp hc).2 b hb)).exists
    have ht := (FourierGaps.ball_volume_ratio L).const_mul
      ((1 / 2) / squeezeMass F L)
    rw [mul_one] at ht
    filter_upwards [(tendsto_order.mp ht).2 b hbL] with r hbr
    have hv : 0 ≤ squeezeVolume r := ENNReal.toReal_nonneg
    have hd := div_le_div_of_nonneg_right
      (squeeze_bounds (X := X) hi hn hm h hL r).2 hv
    rw [mul_div_assoc] at hd
    exact lt_of_le_of_lt hd hbr

end BallRigidity
