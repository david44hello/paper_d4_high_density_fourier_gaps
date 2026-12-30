-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.PositiveProbe

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ContDiff Topology Classical

/-- Modulation preserves the support of the test and translates its Fourier transform. -/
theorem Gap.translate {X : Config} {δ : ℝ} (h : Gap X δ) (t : E4) :
    Gap (X.translate t) δ := by
  intro f hc hs
  let m : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun y : E4 => ⟪t, y⟫_ℝ) :=
      (innerSL ℝ t).contDiff
    have hp : ContDiff ℝ ∞ (fun y : E4 => -2 * π * ⟪t, y⟫_ℝ) :=
      contDiff_const.mul hi
    have hz : ContDiff ℝ ∞
        (fun y : E4 => ((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    unfold m
    exact (hz.mul contDiff_const).cexp
  let g : E4 → ℂ := fun y => m y * f y
  have hg : tsupport g ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    change m y * f y ≠ 0 at hy
    exact subset_tsupport f (right_ne_zero_of_mul hy)
  have hk : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk (hm.mul (f.smooth ⊤))
  have hψ (y : E4) : ψ y = m y * f y := rfl
  have hzero : ψ 0 = f 0 := by
    simp [hψ, m]
  have hshift (x : E4) : (𝓕 ψ) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f,
      Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hty : ⟪t, y⟫_ℝ = ⟪y, t⟫_ℝ := real_inner_comm _ _
    simp only [hψ, m, smul_eq_mul, inner_add_right, hty]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_assoc (Complex.exp _) (Complex.exp _)]
  have hsum := h ψ hk (hg.trans hs)
  change HasSum (fun i : X.Site => (𝓕 f) (X.pos i + t)) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hzero] using hsum

namespace GapShiftAux

private def probeCut : ContDiffBump (0 : ℝ) :=
  { rIn := (1 / 200 : ℝ) ^ 2
    rOut := (1 / 100 : ℝ) ^ 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def probeBump : 𝓢(E4, ℂ) :=
  radialBumpSchwartz probeCut

private theorem probeBump_apply (y : E4) :
    probeBump y = ((probeCut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl

private theorem probeBump_zero (y : E4) (hy : 1 / 100 ≤ ‖y‖) :
    probeBump y = 0 := by
  rw [probeBump_apply, Complex.ofReal_eq_zero]
  apply probeCut.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 100) hy 2

private theorem probeBump_re_integrable :
    Integrable (fun y : E4 => (probeBump y).re) :=
  (probeBump.integrable (μ := volume)).re

private theorem probeBump_mass_pos :
    0 < ∫ y : E4, (probeBump y).re := by
  have hcont : Continuous (fun y : E4 => (probeBump y).re) :=
    Complex.continuous_re.comp probeBump.continuous
  refine integral_pos_of_integrable_nonneg_ne_zero
    (x := (0 : E4)) hcont probeBump_re_integrable ?_ ?_
  · intro y
    change 0 ≤ (probeBump y).re
    rw [probeBump_apply, Complex.ofReal_re]
    exact probeCut.nonneg
  · have hzero : probeCut 0 = 1 :=
      probeCut.one_of_mem_closedBall
        (Metric.mem_closedBall_self probeCut.rIn_pos.le)
    change (probeBump 0).re ≠ 0
    simp [probeBump_apply, hzero]

/-- The Fourier transform of the real even bump is real-valued. -/
private theorem probeBump_fourier_im (x : E4) :
    ((𝓕 probeBump) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, probeBump_apply, norm_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

/-- The Fourier phase stays within `[-π/4, π/4]` on the bump support. -/
private theorem probe_cos_lower (x y : E4)
    (hx : ‖x‖ ≤ 5) (hy : ‖y‖ ≤ 1 / 100) :
    Real.cos (π / 4) ≤ Real.cos (-2 * π * ⟪y, x⟫_ℝ) := by
  have hi : |⟪y, x⟫_ℝ| ≤ 1 / 100 * 5 :=
    (abs_real_inner_le_norm y x).trans
      (mul_le_mul hy hx (norm_nonneg x) (by norm_num))
  rw [← Real.cos_abs (-2 * π * ⟪y, x⟫_ℝ)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi
    (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
  calc
    2 * π * |⟪y, x⟫_ℝ| ≤ 2 * π * (1 / 100 * 5) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ π / 4 := by linarith [Real.pi_pos]

/-- A uniform positive lower bound for the Fourier transform of the bump. -/
private theorem probeBump_fourier_lower (x : E4) (hx : ‖x‖ ≤ 5) :
    Real.cos (π / 4) * (∫ y : E4, (probeBump y).re) ≤
      ((𝓕 probeBump) x).re := by
  let H : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * probeBump y
  have hH : Integrable H := by
    refine (probeBump.integrable (μ := volume)).norm.mono' ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · dsimp only [H]
      exact ((Continuous.cexp (by fun_prop)).mul
        probeBump.continuous).aestronglyMeasurable
    · dsimp only [H]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hHre : Integrable (fun y : E4 => (H y).re) := hH.re
  have hre : ((𝓕 probeBump) x).re = ∫ y : E4, (H y).re := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    change (∫ y : E4, H y).re = _
    exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hH).symm
  rw [hre, ← integral_const_mul]
  refine integral_mono
    (probeBump_re_integrable.const_mul (Real.cos (π / 4))) hHre ?_
  intro y
  change Real.cos (π / 4) * (probeBump y).re ≤ (H y).re
  by_cases hy : 1 / 100 ≤ ‖y‖
  · simp [H, probeBump_zero y hy]
  · have hy' : ‖y‖ ≤ 1 / 100 := (lt_of_not_ge hy).le
    simp only [H, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      probeBump_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (probe_cos_lower x y hx hy') probeCut.nonneg

/-- The self-convolution of the small radial bump. -/
private def probeSquare : 𝓢(E4, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) probeBump probeBump

private theorem probeSquare_support :
    tsupport probeSquare ⊆ Metric.closedBall (0 : E4) (1 / 50) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxnorm
  change probeSquare x ≠ 0 at hx
  apply hx
  unfold probeSquare
  rw [SchwartzMap.convolution_apply]
  change (∫ y : E4, probeBump y * probeBump (x - y)) = 0
  have hzero : ∀ y : E4, probeBump y * probeBump (x - y) = 0 := by
    intro y
    by_cases hy : 1 / 100 ≤ ‖y‖
    · rw [probeBump_zero y hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 100 := lt_of_not_ge hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      have hsub : 1 / 100 ≤ ‖x - y‖ := by linarith
      rw [probeBump_zero (x - y) hsub, mul_zero]
  simp only [hzero, integral_zero]

private theorem probeSquare_compact :
    HasCompactSupport probeSquare := by
  rw [HasCompactSupport]
  exact IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : E4) (1 / 50))
    (isClosed_tsupport _) probeSquare_support

private theorem probeSquare_fourier (x : E4) :
    ((𝓕 probeSquare) x).re = ((𝓕 probeBump) x).re ^ 2 := by
  unfold probeSquare
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change ((𝓕 probeBump) x * (𝓕 probeBump) x).re = _
  rw [Complex.mul_re, probeBump_fourier_im x, zero_mul, sub_zero, sq]

/-- Retain the support radius of the self-convolution in the probe statement. -/
theorem positive_probe_small :
    ∃ (f : 𝓢(E4, ℂ)) (c : ℝ), HasCompactSupport f ∧
      tsupport f ⊆ Metric.closedBall (0 : E4) (1 / 50) ∧
      0 < c ∧
      (∀ x : E4, 0 ≤ ((𝓕 f) x).re) ∧
      (∀ x : E4, ‖x‖ ≤ 5 → c ≤ ((𝓕 f) x).re) := by
  let a : ℝ := Real.cos (π / 4) * (∫ y : E4, (probeBump y).re)
  have hcos : 0 < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have ha : 0 < a := mul_pos hcos probeBump_mass_pos
  refine ⟨probeSquare, a ^ 2, probeSquare_compact, probeSquare_support,
    pow_pos ha 2, ?_, ?_⟩
  · intro x
    rw [probeSquare_fourier]
    exact sq_nonneg _
  · intro x hx
    rw [probeSquare_fourier]
    exact pow_le_pow_left₀ ha.le (probeBump_fourier_lower x hx) 2

end GapShiftAux

/-- A gap of radius at least one half uniformly bounds the number of
occurrences in every translated window of radius three. -/
theorem gap_window_bound :
    ∃ N : ℕ, ∀ (X : Config) (δ : ℝ), δ ≤ 1 / 2 → Gap X δ →
      ∀ t : E4, ((X.translate t).window 3).card ≤ N := by
  obtain ⟨f, c, hk, hs, hc, hp, hb⟩ := GapShiftAux.positive_probe_small
  let a : ℂ := (1 / 2 : ℂ) * f 0
  obtain ⟨N, hN⟩ := exists_nat_gt (a.re / c)
  refine ⟨N, ?_⟩
  intro X δ hδ h t
  let Y : Config := X.translate t
  let W : Finset Y.Site := Y.window 3
  let F : Y.Site → ℂ := fun i => (𝓕 f) (Y.pos i)
  have hY : Gap Y δ := h.translate t
  have hr : (1 / 50 : ℝ) < 1 - δ := by linarith only [hδ]
  have hsum : HasSum F a :=
    hY f hk (hs.trans (Metric.closedBall_subset_ball hr))
  have ht : Tendsto (fun s : Finset Y.Site => ∑ i ∈ s, F i)
      atTop (𝓝 a) := hsum
  have hbound : (W.card : ℝ) * c ≤ a.re := by
    refine ge_of_tendsto ((Complex.continuous_re.tendsto a).comp ht) ?_
    filter_upwards [eventually_ge_atTop W] with s hWs
    change (W.card : ℝ) * c ≤ (∑ i ∈ s, F i).re
    have hre : (∑ i ∈ s, F i).re = ∑ i ∈ s, (F i).re :=
      map_sum Complex.reCLM F s
    rw [hre]
    calc
      (W.card : ℝ) * c = ∑ _i ∈ W, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ W, (F i).re := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : ‖Y.pos i‖ < 3 :=
          (Config.mem_window (X := Y) (r := 3) (i := i)).mp hi
        exact hb (Y.pos i) (hi'.le.trans (by norm_num))
      _ ≤ ∑ i ∈ s, (F i).re :=
        Finset.sum_le_sum_of_subset_of_nonneg hWs
          (fun i _ _ => hp (Y.pos i))
  have hle : (W.card : ℝ) ≤ (N : ℝ) :=
    ((le_div_iff₀ hc).mpr hbound).trans hN.le
  change W.card ≤ N
  exact_mod_cast hle

end BallRigidity

end

end
