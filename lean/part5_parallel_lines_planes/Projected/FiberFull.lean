-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Axes
public import FourierGaps.LineWindow
public import FourierGaps.LineReflection

/-!
# Affine span of a fiber with a positive disk gap
Version 1.00. Translating one factor of a product test detects a site off each horizontal level.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

private theorem translate_fourier_at_zero (f : Test) (r : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ r f)) 0 = (𝓕 f) 0 := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, SchwartzMap.compSubConstCLM_apply]
  exact integral_sub_right_eq_self (μ := (volume : Measure ℝ)) f r

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M : ℝ}

/-- If every first coordinate relative to p vanished, shifting the first test
away from zero would preserve every summand while changing the sum from q to zero. -/
theorem DiskGap.exists_inner_ne_zero (hg : DiskGap X S a q M) (hq : 0 < q)
    (hM : 0 < M) (hu : Axes a u) (p : E4) :
    ∃ i : S, ⟪u 0, X.pos i.val - p⟫_ℝ ≠ 0 := by
  by_contra! hall
  let r := Real.sqrt M / 4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨W, _, hc⟩ := window_exists (half_pos hr) (half_lt_self hr)
  obtain ⟨f, hf, hs, hf0, _⟩ := W.test 0
  let g : Test := SchwartzMap.compSubConstCLM ℂ r f
  have hgs : tsupport g ⊆ Set.Icc (r - W.c) (r + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    obtain ⟨hl, hu'⟩ := hs (subset_tsupport f (show f (x - r) ≠ 0 from hx))
    exact ⟨by linarith only [hl], by linarith only [hu']⟩
  have hgc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hgs
  have hg0 : g 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => (sub_pos.mpr hc).not_ge (hgs h).1
  -- Both products fit inside the square of half-width √M / 2.
  have hfs : tsupport f ⊆ Set.Icc (-(2*r)) (2*r) :=
    hs.trans (Set.Icc_subset_Icc (by linarith only [hc, hr]) (by linarith only [hc, hr]))
  have hgs' : tsupport g ⊆ Set.Icc (-(2*r)) (2*r) :=
    hgs.trans (Set.Icc_subset_Icc (by linarith only [hc, hr]) (by linarith only [hc, hr]))
  have hdisk (φ : Test) (hφ : tsupport φ ⊆ Set.Icc (-(2*r)) (2*r)) :
      InDisk φ f M := by
    intro s hs' t ht
    have h₁ := sq_le_sq' (hφ hs').1 (hφ hs').2
    have h₂ := sq_le_sq' (hfs ht).1 (hfs ht).2
    unfold r at h₁ h₂
    linarith only [h₁, h₂, Real.sq_sqrt hM.le, hM]
  have hsum := hg u hu p f f hf hf (hdisk f hfs)
  have hshift := hg u hu p g f hgc hf (hdisk g hgs')
  rw [hf0, mul_one, mul_one] at hsum
  rw [hg0, mul_zero, zero_mul] at hshift
  apply (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne')
  refine HasSum.unique (hsum.congr_fun ?_) hshift
  intro i
  simp only [planarValue, hall i, g, translate_fourier_at_zero]

theorem DiskGap.nonempty (hg : DiskGap X S a q M) (hq : 0 < q)
    (hM : 0 < M) (ha : LinearIndependent ℝ a) : Nonempty S := by
  obtain ⟨u, hu⟩ := axes_exists ha
  obtain ⟨i, _⟩ := hg.exists_inner_ne_zero hq hM hu 0
  exact ⟨i⟩

/-- Center the test at a site and take the first axis in the prescribed direction. -/
theorem DiskGap.fullFiber (hg : DiskGap X S a q M) (hq : 0 < q)
    (hM : 0 < M) (ha : LinearIndependent ℝ a) : FullFiber X S a := by
  obtain ⟨j⟩ := hg.nonempty hq hM ha
  intro v hv hn
  have hw : horizontal a (‖v‖⁻¹ • v) := by
    intro k
    rw [real_inner_smul_right, hv k, mul_zero]
  obtain ⟨u, hu, hu0⟩ := axes_first ha hw (norm_smul_inv_norm (𝕜 := ℝ) hn)
  obtain ⟨i, hi⟩ := hg.exists_inner_ne_zero hq hM hu (X.pos j.val)
  refine ⟨i, j, fun he => hi ?_⟩
  rw [hu0, real_inner_smul_left, he, mul_zero]

theorem DiskGap.fullFiber_and_nonempty (hg : DiskGap X S a q M) (hq : 0 < q)
    (hM : 0 < M) (ha : LinearIndependent ℝ a) : FullFiber X S a ∧ Nonempty S :=
  ⟨hg.fullFiber hq hM ha, hg.nonempty hq hM ha⟩

end Projected
