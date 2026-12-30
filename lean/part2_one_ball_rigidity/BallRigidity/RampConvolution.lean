-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ramp

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory
open scoped Topology Classical

theorem bump_overlap {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1/10)
    (f : ℝ → ℝ) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (he : ∀ x, f (-x) = f x) (hi : ∀ x, |x| ≤ 4*h → f x = 1)
    (ho : ∀ x, 4*h + h^2/4 ≤ |x| → f x = 0)
    (z : ℝ) (hz : h^2/4 ≤ z) (hz' : z ≤ 3*h) :
    (∫ x : ℝ, f x * f (z-x)) = (∫ x : ℝ, f x) - z := by
  have hz0 : 0 ≤ z := le_trans (by positivity : 0 ≤ h^2/4) hz
  have hf : Integrable f := by
    apply hc.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : ℝ) (4*h + h^2/4)) ?_
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact ho x (lt_of_not_ge hx).le

  -- Split at zero and translate the nonpositive half by z.
  let p : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator f
  let q : ℝ → ℝ := (Set.Iic (0 : ℝ)).indicator f
  let c : ℝ → ℝ := (Set.Ioc (0 : ℝ) z).indicator (fun _ => (1 : ℝ))
  have hp : Integrable p := hf.indicator measurableSet_Ioi
  have hq : Integrable q := hf.indicator measurableSet_Iic
  have hqz : Integrable (fun x : ℝ => q (x-z)) := hq.comp_sub_right z
  have hsum : Integrable (fun x : ℝ => p x + q (x-z)) := hp.add hqz
  have hci : Integrable c := by
    unfold c
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hmass : (∫ x : ℝ, c x) = z := by
    unfold c
    rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hz0]
  have hsplit : (∫ x : ℝ, p x) + (∫ x : ℝ, q x) = ∫ x : ℝ, f x := by
    rw [← integral_add hp hq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rcases le_or_gt x 0 with hx | hx
    · simp [p, q, Set.indicator, hx, not_lt.mpr hx]
    · simp [p, q, Set.indicator, hx, not_le.mpr hx]

  -- On the left, either the first factor is one or the second vanishes.
  have hleft (x : ℝ) (hx : x ≤ 0) :
      f x * f (z-x) = f (z-x) := by
    rcases le_or_gt |x| (4*h) with hx' | hx'
    · rw [hi x hx', one_mul]
    · rw [abs_of_nonpos hx] at hx'
      have hfar : 4*h + h^2/4 ≤ |z-x| := by
        linarith only [hx', hz, le_abs_self (z-x)]
      rw [ho (z-x) hfar, mul_zero]
  have hflat (t : ℝ) (ht : 0 ≤ t) (htz : t ≤ z) : f t = 1 := by
    apply hi
    rw [abs_of_nonneg ht]
    linarith only [htz, hz', hh]

  -- The interval (0,z] accounts exactly for the overlap of the two halves.
  have hpoint (x : ℝ) :
      f x * f (z-x) + c x = p x + q (x-z) := by
    have he' : f (x-z) = f (z-x) := by
      simpa only [neg_sub] using he (z-x)
    simp only [p, q, c, Set.indicator, Set.mem_Ioi, Set.mem_Iic,
      Set.mem_Ioc, sub_nonpos, he']
    rcases le_or_gt x 0 with hx | hx
    · simp [not_lt.mpr hx, hx.trans hz0, hleft x hx]
    rcases le_or_gt x z with hxz | hxz
    · have hx1 := hflat x hx.le hxz
      have hy1 := hflat (z-x) (sub_nonneg.mpr hxz) (sub_le_self z hx.le)
      simp [hx, hxz, hx1, hy1]
    · have hr := hleft (z-x) (sub_nonpos.mpr hxz.le)
      rw [sub_sub_cancel, mul_comm] at hr
      simp [hx, not_le.mpr hxz, hr]

  calc
    (∫ x : ℝ, f x * f (z-x)) =
        ∫ x : ℝ, (p x + q (x-z)) - c x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact eq_sub_iff_add_eq.mpr (hpoint x)
    _ = (∫ x : ℝ, f x) - z := by
      rw [integral_sub hsum hci, integral_add hp hqz,
        integral_sub_right_eq_self (μ := (volume : Measure ℝ)) q z,
        hsplit, hmass]

end BallRigidity
end
