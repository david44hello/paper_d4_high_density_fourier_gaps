-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private def unitCut : ContDiffBump (0 : ℝ) :=
  { rIn := (1 / 4 : ℝ) ^ 2
    rOut := (1 / 2 : ℝ) ^ 2
    rIn_pos := by norm_num
    rIn_lt_rOut := by norm_num }

private def unitBump : Probe4 :=
  radialBumpSchwartz unitCut

private theorem unitBump_apply (y : E4) :
    unitBump y = ((unitCut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl

private theorem unitBump_zero (y : E4) (hy : 1 / 2 ≤ ‖y‖) :
    unitBump y = 0 := by
  rw [unitBump_apply, Complex.ofReal_eq_zero]
  apply unitCut.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hy 2

/-- The Fourier transform of the real even bump is real-valued. -/
private theorem unitBump_fourier_real (x : E4) :
    (𝓕 unitBump) x = (((𝓕 unitBump) x).re : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, unitBump_apply, norm_neg, inner_neg_left,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

private def unitSquare : Probe4 :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) unitBump unitBump

private theorem unitSquare_support :
    tsupport unitSquare ⊆ Metric.closedBall (0 : E4) 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxnorm
  change unitSquare x ≠ 0 at hx
  apply hx
  unfold unitSquare
  rw [SchwartzMap.convolution_apply]
  change (∫ y : E4, unitBump y * unitBump (x - y)) = 0
  have hzero : ∀ y : E4, unitBump y * unitBump (x - y) = 0 := by
    intro y
    by_cases hy : 1 / 2 ≤ ‖y‖
    · rw [unitBump_zero y hy, zero_mul]
    · have hy' : ‖y‖ < 1 / 2 := lt_of_not_ge hy
      have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - y) y
      have hsub : 1 / 2 ≤ ‖x - y‖ := by
        linarith only [hxnorm, hy', htri]
      rw [unitBump_zero (x - y) hsub, mul_zero]
  simp only [hzero, integral_zero]

/-- At zero the self-convolution is the integral of the squared bump. -/
private theorem unitSquare_zero :
    ∃ a : ℝ, 0 < a ∧ unitSquare 0 = (a : ℂ) := by
  let p : E4 → ℝ := fun y => (unitBump y).re * (unitBump y).re
  have hc : Continuous (fun y : E4 => (unitBump y).re) :=
    Complex.continuous_re.comp unitBump.continuous
  have hp : Continuous p := hc.mul hc
  have hk : HasCompactSupport p := by
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : E4) (1 / 2)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    simp [p, unitBump_zero y (lt_of_not_ge hy).le]
  have hi : Integrable p volume :=
    hp.integrable_of_hasCompactSupport hk
  refine ⟨∫ y : E4, p y, ?_, ?_⟩
  · refine integral_pos_of_integrable_nonneg_ne_zero
      (x := (0 : E4)) hp hi ?_ ?_
    · intro y
      exact mul_self_nonneg (unitBump y).re
    · have hzero : unitCut 0 = 1 :=
        unitCut.one_of_mem_closedBall
          (Metric.mem_closedBall_self unitCut.rIn_pos.le)
      change p 0 ≠ 0
      simp [p, unitBump_apply, hzero]
  · unfold unitSquare
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E4, unitBump y * unitBump (0 - y)) = _
    simp only [p, zero_sub, unitBump_apply, norm_neg, Complex.ofReal_re,
      ← Complex.ofReal_mul]
    exact integral_ofReal

/-- The Fourier transform of the self-convolution is a real square. -/
private theorem unitSquare_fourier (x : E4) :
    ‖(𝓕 unitSquare) x‖ = ((𝓕 unitSquare) x).re := by
  unfold unitSquare
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change ‖(𝓕 unitBump) x * (𝓕 unitBump) x‖ =
    ((𝓕 unitBump) x * (𝓕 unitBump) x).re
  rw [unitBump_fourier_real x, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _),
    Complex.ofReal_re]

private theorem probe_norm_mul {a : ℝ} (ha : 0 ≤ a)
    {z : ℂ} (hz : ‖z‖ = z.re) :
    ‖(a : ℂ) * z‖ = ((a : ℂ) * z).re := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, hz,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Normalize the self-convolution to have value one at zero. -/
theorem base_probe : ∃ θ : Probe4, ProbeAt 1 θ := by
  obtain ⟨a, ha, hzero⟩ := unitSquare_zero
  let θ : Probe4 := ((a⁻¹ : ℝ) : ℂ) • unitSquare
  have hs : tsupport θ ⊆ Metric.closedBall (0 : E4) 1 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    change ((a⁻¹ : ℝ) : ℂ) * unitSquare x ≠ 0 at hx
    exact unitSquare_support (subset_tsupport unitSquare (right_ne_zero_of_mul hx))
  have hc : HasCompactSupport θ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 1)
      (isClosed_tsupport θ) hs
  refine ⟨θ, hc, hs, ?_, ?_⟩
  · change ((a⁻¹ : ℝ) : ℂ) * unitSquare 0 = 1
    rw [hzero, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne',
      Complex.ofReal_one]
  · intro x
    dsimp only [θ]
    rw [FourierTransform.fourier_smul]
    exact probe_norm_mul (inv_nonneg.mpr ha.le) (unitSquare_fourier x)

/-- Fourier change of variables for dilation of a four-dimensional test. -/
private theorem probe_fourier_scale {θ ψ : Probe4} {S : ℝ}
    (hs : 0 < S) (hψ : scaledTest θ ψ S) (x : E4) :
    (𝓕 ψ) x = (S ^ 4)⁻¹ • (𝓕 θ) (S⁻¹ • x) := by
  have hs0 : 0 ≤ S := hs.le
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  let f : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪y, S⁻¹ • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • θ y
  have hscale : (∫ y : E4, f (S • y)) =
      (S ^ 4)⁻¹ • (∫ y : E4, f y) := by
    simpa only [hdim, inv_pow] using
      Measure.integral_comp_smul_of_nonneg (μ := volume) f S (hR := hs0)
  rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe θ,
    Real.fourier_eq', Real.fourier_eq']
  refine Eq.trans ?_ hscale
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hinner : ⟪S • y, S⁻¹ • x⟫_ℝ = ⟪y, x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  simp only [f, hψ y, hinner]

/-- Dilating the test preserves its normalization and contracts its support. -/
theorem scale_probe {θ : Probe4} (hp : ProbeAt 1 θ) {S : ℝ} (hS : 1 ≤ S) :
    ∃ ψ : Probe4, scaledTest θ ψ S ∧ ProbeAt S⁻¹ ψ := by
  obtain ⟨_, hsupp, hzero, hfourier⟩ := hp
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one hS
  let g : E4 → ℂ := fun k => θ (S • k)
  have hlin : ContDiff ℝ ∞ (fun k : E4 => S • k) :=
    (S • ContinuousLinearMap.id ℝ E4).contDiff
  have hg : ContDiff ℝ ∞ g := (θ.smooth ⊤).comp hlin
  have hsub : tsupport g ⊆ Metric.closedBall (0 : E4) S⁻¹ := by
    refine closure_minimal (fun k hk => ?_) Metric.isClosed_closedBall
    change θ (S • k) ≠ 0 at hk
    have hk' : S • k ∈ Metric.closedBall (0 : E4) 1 :=
      hsupp (subset_tsupport θ hk)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs.le] at hk'
    rw [Metric.mem_closedBall, dist_zero_right, ← one_div,
      le_div_iff₀ hs, mul_comm]
    exact hk'
  have hc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) S⁻¹)
      (isClosed_tsupport g) hsub
  let ψ : Probe4 := HasCompactSupport.toSchwartzMap (f := g) hc hg
  have hψ : scaledTest θ ψ S := fun _ => rfl
  refine ⟨ψ, hψ, hc, hsub, ?_, ?_⟩
  · rw [hψ 0, smul_zero, hzero]
  · intro x
    rw [probe_fourier_scale hs hψ x, Complex.real_smul]
    exact probe_norm_mul (inv_nonneg.mpr (pow_nonneg hs.le 4))
      (hfourier (S⁻¹ • x))

end BallRigidity

end

end
