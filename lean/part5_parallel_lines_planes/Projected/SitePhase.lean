-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection
public import Projected.PositiveTest
import all Projected.DiskShift

/-!
# From a local Fourier atom to the phase at every site
Version 1.00. Part IV, §10. Center a nonnegative weight at each site and
compare its sum with the sum after translation to the normal frequency.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform MeasureTheory Filter
open scoped InnerProductSpace ContDiff

set_option autoImplicit false

-- Modulation moves the spatial weight without changing the test at zero.
private theorem site_modulate {f : Test} (hc : HasCompactSupport f) (hf : f 0 = 1) (y : ℝ) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧ g 0 = 1 ∧
      ∀ x : ℝ, (𝓕 g) x = (𝓕 f) (x - y) := by
  let χ (t : ℝ) := freq t (y : ℂ)
  have hχ : ContDiff ℝ ∞ χ := by
    have ht : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul ht).mul contDiff_const).cexp
  have hk : HasCompactSupport ((f : ℝ → ℂ) * χ) := hc.mul_right
  let g : Test := hk.toSchwartzMap ((f.smooth ⊤).mul hχ)
  have hg (t : ℝ) : g t = f t * freq t (y : ℂ) := rfl
  refine ⟨g, hk, tsupport_mul_subset_left (f := f) (g := χ), by simp [hg, hf, freq], ?_⟩
  intro x
  rw [SchwartzMap.fourier_coe g, SchwartzMap.fourier_coe f, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [hg, freq, smul_eq_mul, Real.inner_apply]
  rw [mul_comm (f t), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem site_translate {g : Test} {r : ℝ} (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Set.Ioo (-r) r) (hg : g 0 = 1) (c : ℝ) :
    HasCompactSupport (diskTranslate g (-c)) ∧
      tsupport (diskTranslate g (-c)) ⊆ Set.Ioo (c - r) (c + r) ∧
      diskTranslate g (-c) c = 1 := by
  obtain ⟨hk, ht⟩ := diskTranslate_support hc (-c)
  refine ⟨hk, ?_, by rw [diskTranslate_apply, add_neg_cancel, hg]⟩
  intro x hx
  obtain ⟨hl, hu⟩ := hs (ht x hx)
  exact ⟨by linarith, by linarith⟩

variable {X : Config}

/-- The unit amplitude of the local atom forces the same phase at every
occurrence in its fiber, including sites of arbitrary multiplicity. -/
theorem Mixed.site_phase (D : Mixed X) {u : Pair} {ν : E4}
    (hu : Axes D.a u) (hν : horizontal D.a ν) {A : Label → ℂ} (hA : ∀ z, ‖A z‖ = 1)
    {r : ℝ} (hr : 0 < r)
    (he : ∀ g h : Test, HasCompactSupport g → HasCompactSupport h →
      tsupport g ⊆ Set.Ioo (hcoords u ν 0 - r) (hcoords u ν 0 + r) →
      tsupport h ⊆ Set.Ioo (hcoords u ν 1 - r) (hcoords u ν 1 + r) →
      ∀ z, D.eval u 0 g h z = dualSample u g h ν * A z) :
    ∀ i, phase4 (-ν) (X.pos i) = A (D.f i) := by
  obtain ⟨f, hc, hs, hf, hF, hne⟩ := exists_positive_test (lt_min hr (by norm_num : (0 : ℝ) < 1/2))
  choose w hw hwf using hF
  have hpos : 0 < w 0 := (hw 0).lt_of_ne fun h => hne (by rw [hwf, ← h, Complex.ofReal_zero])
  have hsr := hs.trans (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hsd := hs.trans (Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  intro i
  obtain ⟨g, hgc, hgs, hg, hfg⟩ := site_modulate hc hf ⟪u 0, X.pos i⟫_ℝ
  obtain ⟨h, hhc, hhs, hh, hfh⟩ := site_modulate hc hf ⟪u 1, X.pos i⟫_ℝ
  let W (x : E4) := w (⟪u 0, x⟫_ℝ - ⟪u 0, X.pos i⟫_ℝ) * w (⟪u 1, x⟫_ℝ - ⟪u 1, X.pos i⟫_ℝ)
  have hW (x : E4) : planarValue u g h x = (W x : ℂ) := by
    simp only [planarValue, hfg, hfh, hwf, W, Complex.ofReal_mul]
  -- The unshifted test measures the total weight in this fiber.
  have hd : InDisk g h D.M := by
    intro s hs' t ht'
    obtain ⟨hsl, hsu⟩ := hsd (hgs hs')
    obtain ⟨htl, htu⟩ := hsd (hhs ht')
    linarith only [sq_lt_sq' hsl hsu, sq_lt_sq' htl htu, D.data.low]
  have hsum := D.disk (D.f i) u hu 0 g h hgc hhc hd
  simp only [sub_zero, hW, hg, hh, mul_one] at hsum
  -- Translation by the negative coordinates multiplies W by the desired phase.
  obtain ⟨hgc', hgs', hg'⟩ := site_translate hgc (hgs.trans hsr) hg (hcoords u ν 0)
  obtain ⟨hhc', hhs', hh'⟩ := site_translate hhc (hhs.trans hsr) hh (hcoords u ν 1)
  have hp := D.eval_sum hu 0 (diskTranslate g (-hcoords u ν 0))
    (diskTranslate h (-hcoords u ν 1)) (D.f i)
  rw [he _ _ hgc' hhc' hgs' hhs', dualSample, hg', hh', one_mul, one_mul] at hp
  have hneg : horizontal D.a (-ν) := fun k => by rw [inner_neg_right, hν k, neg_zero]
  have hshift := diskTranslate_planarValue D.ha hu hneg g h
  have hcoord (k : Fin 2) : hcoords u (-ν) k = -hcoords u ν k := inner_neg_right _ _
  simp only [hcoord] at hshift
  refine weighted_phase_eq (w := fun j : D.fiber (D.f i) => W (X.pos j.val))
    (u := fun j => phase4 (-ν) (X.pos j.val)) (i := ⟨i, rfl⟩)
    (fun _ => mul_nonneg (hw _) (hw _)) (fun _ => phase_norm _ _) (hA _)
    (Complex.hasSum_ofReal.mp hsum) (hp.congr_fun ?_) ?_
  · intro j
    rw [sub_zero, hshift, hW, mul_comm]
  · simpa only [W, sub_self] using mul_pos hpos hpos

end Projected
