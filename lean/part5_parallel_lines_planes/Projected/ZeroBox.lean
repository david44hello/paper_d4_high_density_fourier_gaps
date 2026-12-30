-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.CombSampling
public import FourierGaps.LineWindow
public import FourierGaps.LineReflection
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Constant coefficients in a transverse gap
Version 1.00. Parts V.4 and VI.1. A product of small tests at the origin
detects the constant coefficient of an even harmonic.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps.Line

set_option autoImplicit false

/-- Only the origin contributes to the integer samples of this window.
Poisson summation therefore gives total Fourier sample mass one. -/
private theorem zero_box_test {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Test, HasCompactSupport f ∧ tsupport f ⊆ Metric.ball 0 ε ∧
      HasSum (atInt f) 1 := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨W, _, hc⟩ := window_exists hr hr'
  obtain ⟨f, hf, hs, h0, _⟩ := W.test 0
  have hsmall (x : ℝ) (hx : x ∈ tsupport f) : |x| < min ε 1 :=
    (abs_le.mpr (hs hx)).trans_lt hc
  refine ⟨f, hf, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (lt_min_iff.mp (hsmall x hx)).1
  · have hz (n : ℤ) (hn : n ≠ 0) : f ((n : ℝ) * 1) = 0 := by
      rw [mul_one]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact hn'.not_gt (lt_min_iff.mp (hsmall _ hx)).2
    unfold atInt
    simpa [h0] using comb_sampling (q := 1) zero_lt_one 0 f hz 0

private theorem unit_product {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ}
    (hf : HasSum f 1) (hg : HasSum g 1) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) 1 := by
  simpa only [one_mul] using
    hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- A positive planar gap forces a constant coefficient to vanish. -/
theorem BoxGap₂.const_eq_zero {c : ℂ} {a b : E4} {R : ℝ}
    (h : BoxGap₂ (fun _ => c) a b R) (hR : 0 < R) : c = 0 := by
  have ho : IsOpen {p : ℝ × ℝ | ‖p.1 • a + p.2 • b‖ ^ 2 < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (0, 0) (by simpa using hR)
  rw [← ball_prod_same] at hsub
  obtain ⟨f, hf, hs, hsum⟩ := zero_box_test hε
  have hbox := h f f hf hf (by
    intro s hs' t ht
    refine ⟨0, 0, ?_⟩
    simp only [Int.cast_zero, sub_zero]
    exact @hsub (s, t) ⟨hs hs', hs ht⟩)
  simpa only [mul_one] using ((unit_product hsum hsum).mul_left c).unique hbox

/-- A positive three-dimensional gap forces a constant coefficient to vanish. -/
theorem BoxGap₃.const_eq_zero {c : ℂ} {a b d : E4} {R : ℝ}
    (h : BoxGap₃ (fun _ => c) a b d R) (hR : 0 < R) : c = 0 := by
  have ho : IsOpen {p : ℝ × ℝ × ℝ | ‖p.1 • a + p.2.1 • b + p.2.2 • d‖ ^ 2 < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (0, 0, 0) (by simpa using hR)
  simp only [← ball_prod_same] at hsub
  obtain ⟨f, hf, hs, hsum⟩ := zero_box_test hε
  have hbox := h f f f hf hf hf (by
    intro s hs' t ht u hu
    refine ⟨0, 0, 0, ?_⟩
    simp only [Int.cast_zero, sub_zero]
    exact @hsub (s, t, u) ⟨hs hs', hs ht, hs hu⟩)
  simp only [mul_assoc] at hbox
  have hprod := unit_product hsum (unit_product hsum hsum)
  simpa only [mul_one] using (hprod.mul_left c).unique hbox

end Projected
