-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Section 2: The Sampling Lemma
Version 1.00. Proves that for a translation-bounded counting measure `μ` in `ℝⁿ` with open
Fourier gap `μ̂ = q δ₀` on `B_r(0)`, finite Fourier support in `B_D(0)`, and an open set
`Ω ⊆ B_{D/2}(0)` of volume `> q` with at most one partner per point (`t - s ∈ supp μ̂ ∩ B_D(0)`),
some nonzero frequency `v ∈ supp μ̂ ∩ B_D(0)` is saturated on `μ`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Sampling

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Smooth radial bumps and nonnegative band-limited Schwartz probability densities -/

/-- Smooth radial compactly supported Schwartz function `ξ ↦ b(‖ξ‖²)` on `ℝⁿ`. -/
def radialBumpSchwartz {n : ℕ} (b : ContDiffBump (0 : ℝ)) : 𝓢(E n, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E n => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E n) (Real.sqrt b.rOut))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le hlt.le)
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq (E n)).1))

theorem radialBumpSchwartz_apply {n : ℕ} (b : ContDiffBump (0 : ℝ)) (ξ : E n) :
    radialBumpSchwartz b ξ = ((b (‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

theorem radialBumpSchwartz_tsupport_subset {n : ℕ} (b : ContDiffBump (0 : ℝ)) :
    tsupport (radialBumpSchwartz (n := n) b : E n → ℂ) ⊆ Metric.closedBall 0 (Real.sqrt b.rOut) := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
  simp only [Function.mem_support, ne_eq, radialBumpSchwartz_apply, Complex.ofReal_eq_zero] at hξ
  have hlt : ‖ξ‖ ^ 2 < b.rOut := by
    by_contra hge; push Not at hge
    exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hlt.le

theorem radialBumpSchwartz_hasCompactSupport {n : ℕ} (b : ContDiffBump (0 : ℝ)) :
    HasCompactSupport (radialBumpSchwartz (n := n) b : E n → ℂ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt b.rOut))
    (isClosed_tsupport _) (radialBumpSchwartz_tsupport_subset b)

theorem radialBumpSchwartz_eq_one_of_norm_le {n : ℕ} (b : ContDiffBump (0 : ℝ))
    {ξ : E n} (hξ : ‖ξ‖ ^ 2 ≤ b.rIn) : radialBumpSchwartz b ξ = 1 := by
  rw [radialBumpSchwartz_apply]
  have h1 : b (‖ξ‖ ^ 2) = 1 := b.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hξ)
  simp [h1]

/-- For any `v : E n` and `0 < r₁ < r₂`, a smooth real-valued bump in `𝓢(E n, ℂ)` equal to `1`
on `closedBall v r₁` and compactly supported inside `ball v r₂`. -/
def bumpAt {n : ℕ} (v : E n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : 𝓢(E n, ℂ) :=
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := r₁ ^ 2
      rOut := ((r₁ + r₂) / 2) ^ 2
      rIn_pos := pow_pos hr₁ 2
      rIn_lt_rOut := pow_lt_pow_left₀ (by linarith) hr₁.le (by norm_num) }
  (radialBumpSchwartz (n := n) b).compSubConstCLM ℂ v

theorem bumpAt_eq_one {n : ℕ} (v : E n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {ξ : E n} (hξ : dist ξ v ≤ r₁) : bumpAt v hr₁ hr₁₂ ξ = 1 := by
  change radialBumpSchwartz _ (ξ - v) = 1
  apply radialBumpSchwartz_eq_one_of_norm_le
  have : ‖ξ - v‖ ≤ r₁ := by simpa [dist_eq_norm] using hξ
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem bumpAt_tsupport_subset {n : ℕ} (v : E n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    tsupport (bumpAt v hr₁ hr₁₂ : E n → ℂ) ⊆ Metric.ball v r₂ := by
  refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall |>.trans
    (Metric.closedBall_subset_ball (by linarith : (r₁ + r₂) / 2 < r₂))
  simp only [Function.mem_support, ne_eq] at hξ
  have hmem : ξ - v ∈ tsupport (radialBumpSchwartz (n := n)
      { rIn := r₁ ^ 2, rOut := ((r₁ + r₂) / 2) ^ 2,
        rIn_pos := pow_pos hr₁ 2,
        rIn_lt_rOut := pow_lt_pow_left₀ (by linarith) hr₁.le (by norm_num) } : E n → ℂ) :=
    subset_closure hξ
  have hsub := radialBumpSchwartz_tsupport_subset _ hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.sqrt_sq (by linarith)] at hsub
  simpa [Metric.mem_closedBall, dist_eq_norm] using hsub

theorem bumpAt_hasCompactSupport {n : ℕ} (v : E n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    HasCompactSupport (bumpAt v hr₁ hr₁₂ : E n → ℂ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall v r₂) (isClosed_tsupport _)
    ((bumpAt_tsupport_subset v hr₁ hr₁₂).trans Metric.ball_subset_closedBall)

/-- Shifting a Schwartz function in frequency by `v` modulates its Fourier transform by
`e^{-2πi ⟨v, x⟩}`. -/
theorem fourier_compSubConst {n : ℕ} (v : E n) (f : 𝓢(E n, ℂ)) (x : E n) :
    (𝓕 (f.compSubConstCLM ℂ v)) x =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) * (𝓕 f) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hshift :
      (∫ ξ : E n, Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (ξ - v)) =
      (∫ η : E n, Complex.exp (((-2 * Real.pi * ⟪η + v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f η) := by
    have := integral_sub_right_eq_self (μ := (volume : Measure (E n)))
      (fun ξ : E n => Complex.exp (((-2 * Real.pi * ⟪ξ + v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ) v
    simpa [sub_add_cancel] using this
  change (∫ ξ : E n, Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (ξ - v)) = _
  rw [hshift]
  have hfac : ∀ η : E n,
      Complex.exp (((-2 * Real.pi * ⟪η + v, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f η =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
        (Complex.exp (((-2 * Real.pi * ⟪η, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f η) := by
    intro η
    simp only [smul_eq_mul, inner_add_left, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [show (-2 * (Real.pi : ℂ) * ((⟪η, x⟫_ℝ : ℂ) + (⟪v, x⟫_ℝ : ℂ))) * Complex.I =
      -2 * (Real.pi : ℂ) * Complex.I * (⟪v, x⟫_ℝ : ℂ) +
      (-2 * (Real.pi : ℂ) * (⟪η, x⟫_ℝ : ℂ)) * Complex.I by ring, Complex.exp_add]
    ring
  simp_rw [hfac, integral_const_mul]

/-- Existence of a band-limited Schwartz test `f` supported in `B_ε(0)` with `f 0 = 1` whose
Fourier transform `ψ = 𝓕 f` is real, nonnegative everywhere, and strictly positive at `0`. -/
theorem exists_pos_prob_schwartz (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(E n, ℂ),
      HasCompactSupport (f : E n → ℂ) ∧
      tsupport (f : E n → ℂ) ⊆ Metric.ball (0 : E n) ε ∧
      f 0 = 1 ∧
      (∀ x : E n, ((𝓕 f) x).im = 0 ∧ 0 ≤ ((𝓕 f) x).re) ∧
      0 < ((𝓕 f) 0).re := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := (ε / 4) ^ 2
      rOut := (ε / 3) ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num) }
  let h : 𝓢(E n, ℂ) := radialBumpSchwartz (n := n) b
  have hh_zero : ∀ ξ : E n, ε / 3 ≤ ‖ξ‖ → h ξ = 0 := by
    intro ξ hξ
    rw [radialBumpSchwartz_apply, Complex.ofReal_eq_zero]
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖)]
    exact pow_le_pow_left₀ (by positivity) hξ 2
  have hh_re_pos : 0 < ∫ ξ : E n, (h ξ).re := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      (Complex.continuous_re.comp h.continuous) (h.integrable (μ := volume)).re ?_ ?_
    · intro ξ; change 0 ≤ b (‖ξ‖ ^ 2); exact b.nonneg
    · change (h 0).re ≠ 0
      rw [radialBumpSchwartz_eq_one_of_norm_le b (by simp [b]; positivity)]
      simp
  have hh_im_fourier : ∀ x : E n, ((𝓕 h) x).im = 0 := by
    intro x
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, h, radialBumpSchwartz_apply, norm_neg, inner_neg_left,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]
  let g : 𝓢(E n, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h h
  have hg_supp : tsupport (g : E n → ℂ) ⊆ Metric.closedBall (0 : E n) (2 * ε / 3) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hx
    change g x = 0
    unfold g
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E n, h y * h (x - y)) = 0
    have hzero : ∀ y : E n, h y * h (x - y) = 0 := by
      intro y
      by_cases hy : ε / 3 ≤ ‖y‖
      · rw [hh_zero y hy, zero_mul]
      · push Not at hy
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - y) y
        rw [hh_zero (x - y) (by linarith), mul_zero]
    simp [hzero]
  have hg0_val : g 0 = ∫ y : E n, (((b (‖y‖ ^ 2)) ^ 2 : ℝ) : ℂ) := by
    unfold g
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E n, h y * h (0 - y)) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [h, radialBumpSchwartz_apply, sq]
  have hg0_re : (g 0).re = ∫ y : E n, (b (‖y‖ ^ 2)) ^ 2 := by
    rw [hg0_val]
    have h1 : (∫ y : E n, (((b (‖y‖ ^ 2)) ^ 2 : ℝ) : ℂ)) =
        ((∫ y : E n, (b (‖y‖ ^ 2)) ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [h1, Complex.ofReal_re]
  have hg0_im : (g 0).im = 0 := by
    rw [hg0_val]
    have h1 : (∫ y : E n, (((b (‖y‖ ^ 2)) ^ 2 : ℝ) : ℂ)) =
        ((∫ y : E n, (b (‖y‖ ^ 2)) ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [h1, Complex.ofReal_im]
  have hg0_pos : 0 < (g 0).re := by
    rw [hg0_re]
    have hint : Integrable (fun y : E n => (b (‖y‖ ^ 2)) ^ 2) := by
      have h1 : Integrable (fun y : E n => (h y).re) := (h.integrable (μ := volume)).re
      refine h1.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact ((b.continuous.comp (continuous_norm.pow 2)).pow 2).aestronglyMeasurable
      · change |(b (‖y‖ ^ 2)) ^ 2| ≤ b (‖y‖ ^ 2)
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [b.nonneg (x := ‖y‖ ^ 2), b.le_one (x := ‖y‖ ^ 2)]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
      ((b.continuous.comp (continuous_norm.pow 2)).pow 2) hint
      (fun y => sq_nonneg _) ?_
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [hb0]
  let c : ℝ := (g 0).re
  have hc : 0 < c := hg0_pos
  have hg0_eq : g 0 = (c : ℂ) := Complex.ext rfl hg0_im
  let f : 𝓢(E n, ℂ) := ((c⁻¹ : ℝ) : ℂ) • g
  have hf_tsupp : tsupport (f : E n → ℂ) ⊆ Metric.closedBall (0 : E n) (2 * ε / 3) := by
    refine (closure_mono (fun x hx => ?_)).trans hg_supp
    simp only [Function.mem_support, ne_eq, f, SchwartzMap.smul_apply, smul_eq_mul] at hx
    exact right_ne_zero_of_mul hx
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * ε / 3))
      (isClosed_tsupport _) hf_tsupp
  · exact hf_tsupp.trans (Metric.closedBall_subset_ball (by linarith))
  · change ((c⁻¹ : ℝ) : ℂ) * g 0 = 1
    rw [hg0_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  · intro x
    have hf_fourier : (𝓕 f) x = ((c⁻¹ : ℝ) : ℂ) * ((𝓕 h) x * (𝓕 h) x) := by
      dsimp only [f, g]
      rw [FourierSMul.fourier_smul, SchwartzMap.smul_apply, smul_eq_mul,
        SchwartzMap.fourier_convolution]
      rfl
    rw [hf_fourier]
    have him := hh_im_fourier x
    constructor
    · simp [Complex.mul_im, Complex.mul_re, him]
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, him,
        mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_self_nonneg _)
  · have hf_fourier : (𝓕 f) 0 = ((c⁻¹ : ℝ) : ℂ) * ((𝓕 h) 0 * (𝓕 h) 0) := by
      dsimp only [f, g]
      rw [FourierSMul.fourier_smul, SchwartzMap.smul_apply, smul_eq_mul,
        SchwartzMap.fourier_convolution]
      rfl
    rw [hf_fourier]
    have him := hh_im_fourier 0
    have hre0 : ((𝓕 h) 0).re = ∫ ξ : E n, (h ξ).re := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_smul]
      exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM (h.integrable (μ := volume))).symm
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, him,
      mul_zero, hre0]
    exact mul_pos (inv_pos.mpr hc) (mul_pos hh_re_pos hh_re_pos)

/-! ### 2. Pointwise multiplication of Schwartz functions and telescoping partition of unity -/

/-- Pointwise product of two Schwartz functions `f, g : 𝓢(E n, ℂ)`. -/
def mulSchwartz {n : ℕ} (f g : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) f.hasTemperateGrowth g

theorem mulSchwartz_apply {n : ℕ} (f g : 𝓢(E n, ℂ)) (ξ : E n) :
    mulSchwartz f g ξ = f ξ * g ξ := by
  simp [mulSchwartz, mul_comm]

theorem tsupport_mulSchwartz_subset_left {n : ℕ} (f g : 𝓢(E n, ℂ)) :
    tsupport (mulSchwartz f g : E n → ℂ) ⊆ tsupport (f : E n → ℂ) := by
  refine closure_minimal (fun ξ hξ => ?_) (isClosed_tsupport _)
  simp only [Function.mem_support, ne_eq, mulSchwartz_apply, mul_eq_zero, not_or] at hξ
  exact subset_closure hξ.1

theorem tsupport_mulSchwartz_subset_right {n : ℕ} (f g : 𝓢(E n, ℂ)) :
    tsupport (mulSchwartz f g : E n → ℂ) ⊆ tsupport (g : E n → ℂ) := by
  refine closure_minimal (fun ξ hξ => ?_) (isClosed_tsupport _)
  simp only [Function.mem_support, ne_eq, mulSchwartz_apply, mul_eq_zero, not_or] at hξ
  exact subset_closure hξ.2

/-- Telescoping partition of unity: if `f : 𝓢(E n, ℂ)` has compact support disjoint from
`X.fourierSupport` (and `X` is translation-bounded), then `∑' i, (𝓕 f)(X.pos i) = 0`. -/
theorem tsum_fourier_eq_zero_of_disjoint_support {n : ℕ} {X : ConfigD n}
    (hTB : X.TranslationBounded) (f : 𝓢(E n, ℂ))
    (hf_comp : HasCompactSupport (f : E n → ℂ))
    (hdisj : Disjoint (tsupport (f : E n → ℂ)) X.fourierSupport) :
    ∑' i : X.Site, (𝓕 f) (X.pos i) = 0 := by
  -- For each ξ ∈ tsupport f, ξ ∉ X.fourierSupport gives an open ball B(ξ, r_ξ) where all tests vanish.
  have hloc : ∀ ξ ∈ tsupport (f : E n → ℂ), ∃ r : ℝ, 0 < r ∧
      ∀ g : 𝓢(E n, ℂ), HasCompactSupport (g : E n → ℂ) →
        tsupport (g : E n → ℂ) ⊆ Metric.ball ξ r → ∑' i : X.Site, (𝓕 g) (X.pos i) = 0 := by
    intro ξ hξ
    have hnot : ξ ∉ X.fourierSupport := Set.disjoint_left.mp hdisj hξ
    unfold ConfigD.fourierSupport at hnot
    simp only [Set.mem_setOf_eq, not_forall, not_exists, not_and, not_not] at hnot
    rcases hnot with ⟨U, hU, hξU, hvan⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ξ hξU
    exact ⟨r, hr, fun g hgc hgs => hvan g hgc (hgs.trans hball)⟩
  -- Cover compact tsupport f by finitely many open balls B(ξ_k, r_k / 3)
  let cover : (ξ : tsupport (f : E n → ℂ)) → Set (E n) :=
    fun ξ => Metric.ball ξ.1 ((hloc ξ.1 ξ.2).choose / 3)
  have hcov_open : ∀ ξ : tsupport (f : E n → ℂ), IsOpen (cover ξ) := fun _ => Metric.isOpen_ball
  have hcov_sub : tsupport (f : E n → ℂ) ⊆ ⋃ ξ : tsupport (f : E n → ℂ), cover ξ := by
    intro ξ hξ
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (by linarith [(hloc ξ hξ).choose_spec.1])⟩
  obtain ⟨S, hScov⟩ := hf_comp.elim_finite_subcover cover hcov_open hcov_sub
  -- Telescoping induction on a list L of points in S:
  -- given any g with compact support, ∑ (𝓕 g) = ∑ (𝓕 g') with g' vanishing on ⋃_{ξ ∈ L} cover ξ
  have hstep : ∀ (L : List (tsupport (f : E n → ℂ))) (g : 𝓢(E n, ℂ)),
      HasCompactSupport (g : E n → ℂ) →
      ∃ g' : 𝓢(E n, ℂ),
        HasCompactSupport (g' : E n → ℂ) ∧
        (∀ x : E n, (∃ ξ ∈ L, x ∈ cover ξ) → g' x = 0) ∧
        (∀ x : E n, g x = 0 → g' x = 0) ∧
        (∑' i : X.Site, (𝓕 g) (X.pos i)) = ∑' i : X.Site, (𝓕 g') (X.pos i) := by
    intro L
    induction L with
    | nil =>
      intro g hgc
      exact ⟨g, hgc, by simp, fun _ hx => hx, rfl⟩
    | cons ξ₀ L ih =>
      intro g hgc
      let r₀ : ℝ := (hloc ξ₀.1 ξ₀.2).choose
      have hr₀ : 0 < r₀ := (hloc ξ₀.1 ξ₀.2).choose_spec.1
      have hvan₀ := (hloc ξ₀.1 ξ₀.2).choose_spec.2
      let η : 𝓢(E n, ℂ) := bumpAt ξ₀.1 (r₁ := r₀ / 3) (r₂ := r₀) (by linarith) (by linarith)
      let g₁ : 𝓢(E n, ℂ) := g - mulSchwartz η g
      have hηg_supp : tsupport (mulSchwartz η g : E n → ℂ) ⊆ Metric.ball ξ₀.1 r₀ :=
        (tsupport_mulSchwartz_subset_left η g).trans (bumpAt_tsupport_subset ξ₀.1 _ _)
      have hηg_comp : HasCompactSupport (mulSchwartz η g : E n → ℂ) :=
        IsCompact.of_isClosed_subset (isCompact_closedBall ξ₀.1 r₀) (isClosed_tsupport _)
          (hηg_supp.trans Metric.ball_subset_closedBall)
      have hg₁_comp : HasCompactSupport (g₁ : E n → ℂ) := hgc.sub hηg_comp
      have hsum_eq : ∑' i : X.Site, (𝓕 g) (X.pos i) = ∑' i : X.Site, (𝓕 g₁) (X.pos i) := by
        have hlin : ∀ i : X.Site, (𝓕 g₁) (X.pos i) = (𝓕 g) (X.pos i) - (𝓕 (mulSchwartz η g)) (X.pos i) := by
          intro i
          change (𝓕 (g - mulSchwartz η g)) (X.pos i) = _
          rw [sub_eq_add_neg, FourierAdd.fourier_add, show (-mulSchwartz η g : 𝓢(E n, ℂ)) = (-1 : ℂ) • mulSchwartz η g by
            ext x; simp, FourierSMul.fourier_smul]
          simp [sub_eq_add_neg]
        simp_rw [hlin]
        rw [(hTB.summable_schwartz (𝓕 g)).tsum_sub (hTB.summable_schwartz (𝓕 (mulSchwartz η g))),
          hvan₀ (mulSchwartz η g) hηg_comp hηg_supp, sub_zero]
      obtain ⟨g', hg'_comp, hg'_zero, hg'_zpres, hsum_ih⟩ := ih g₁ hg₁_comp
      refine ⟨g', hg'_comp, ?_, ?_, hsum_eq.trans hsum_ih⟩
      · intro x hx
        rcases hx with ⟨ξ, hξ, hxξ⟩
        rcases List.mem_cons.mp hξ with rfl | hξL
        · apply hg'_zpres x
          change g x - mulSchwartz η g x = 0
          rw [mulSchwartz_apply]
          have hη1 : η x = 1 := bumpAt_eq_one ξ.1 _ _ (le_of_lt (by simpa [cover, Metric.mem_ball] using hxξ))
          rw [hη1, one_mul, sub_self]
        · exact hg'_zero x ⟨ξ, hξL, hxξ⟩
      · intro x hgx
        apply hg'_zpres x
        change g x - mulSchwartz η g x = 0
        rw [mulSchwartz_apply, hgx, mul_zero, sub_zero]
  obtain ⟨g', _, hg'_zero, hg'_zpres, hsum_eq⟩ := hstep S.toList f hf_comp
  have hg'_eq_zero : g' = 0 := by
    ext x
    by_cases hx : x ∈ tsupport (f : E n → ℂ)
    · have hmem := hScov hx
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨ξ, hξS, hxξ⟩
      exact hg'_zero x ⟨ξ, Finset.mem_toList.mpr hξS, hxξ⟩
    · exact hg'_zpres x (image_eq_zero_of_notMem_tsupport hx)
  rw [hsum_eq, hg'_eq_zero]
  simp

end AnnularFourierD4.Sampling
