-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.RampConvolution
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

/-- A smooth even cutoff with the prescribed plateau and support radii. -/
private theorem ramp_cutoff {h : ℝ} (hh : 0 < h) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x, f (-x) = f x) ∧
      (∀ x, |x| ≤ 4*h → f x = 1) ∧
      (∀ x, 4*h + h^2/4 ≤ |x| → f x = 0) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 4*h
      rOut := 4*h + h^2/4
      rIn_pos := by positivity
      rIn_lt_rOut := lt_add_of_pos_right _ (by positivity) }
  have hin (x : ℝ) (hx : |x| ≤ 4*h) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  have hout (x : ℝ) (hx : 4*h + h^2/4 ≤ |x|) : b x = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact hx
  -- Taking the even part preserves both radii and the bounds on the cutoff.
  let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (b x + b (-x))
  have hs : ContDiff ℝ ∞ f := by
    have hneg : ContDiff ℝ ∞ (fun x : ℝ => -x) := contDiff_id.neg
    exact contDiff_const.mul (b.contDiff.add (b.contDiff.comp hneg))
  refine ⟨f, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ (1 / 2 : ℝ) * (b x + b (-x))
    exact mul_nonneg (by norm_num) (add_nonneg b.nonneg b.nonneg)
  · intro x
    have h₁ : b x ≤ 1 := b.le_one
    have h₂ : b (-x) ≤ 1 := b.le_one
    dsimp only [f]
    linarith only [h₁, h₂]
  · intro x
    dsimp only [f]
    rw [neg_neg, add_comm (b (-x)) (b x)]
  · intro x hx
    have hx' : |-x| ≤ 4*h := by rwa [abs_neg]
    norm_num [f, hin x hx, hin (-x) hx']
  · intro x hx
    have hx' : 4*h + h^2/4 ≤ |-x| := by rwa [abs_neg]
    simp only [f, hout x hx, hout (-x) hx', add_zero, mul_zero]

/-- The mass of a cutoff bounded by one is at most its support length. -/
private theorem ramp_mass_le {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Integrable f volume) (hb : ∀ x, f x ≤ 1)
    (ho : ∀ x, R ≤ |x| → f x = 0) :
    (∫ x : ℝ, f x) ≤ 2 * R := by
  calc
    _ = ∫ x in Set.Icc (-R) R, f x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact ho x (le_of_not_gt fun h => hx (abs_le.mp h.le))
    _ ≤ ∫ _x in Set.Icc (-R) R, (1 : ℝ) := by
      have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-R) R) volume :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      exact setIntegral_mono_on hf.integrableOn hone measurableSet_Icc
        (fun x _ => hb x)
    _ = 2 * R := by
      have hdiff : 0 ≤ R - -R :=
        sub_nonneg.mpr ((neg_nonpos.mpr hR).trans hR)
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal hdiff]
      ring

/-- The Fourier transform of a real even Schwartz function is real. -/
private theorem ramp_fourier_real (f : ℝ → ℝ) (he : ∀ x, f (-x) = f x)
    (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = (f x : ℂ)) (t : ℝ) :
    (𝓕 φ) t = (((𝓕 φ) t).re : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, hφ, he, inner_neg_left, map_mul,
      ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

/-- Fourier inversion at zero computes the integral of a nonnegative transform. -/
private theorem ramp_fourier_mass (g : 𝓢(ℝ, ℂ))
    (hg : ∀ t, ‖(𝓕 g) t‖ = ((𝓕 g) t).re) :
    (∫ t : ℝ, ‖(𝓕 g) t‖) = (g 0).re := by
  have hinv : (∫ t : ℝ, (𝓕 g) t) = g 0 := by
    have he : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
    have h := congrArg (fun ψ : 𝓢(ℝ, ℂ) => ψ 0) he
    change (𝓕 (𝓕 g)) (-(0 : ℝ)) = g 0 at h
    rw [neg_zero, SchwartzMap.fourier_coe (𝓕 g), Real.fourier_eq'] at h
    simpa using h
  have hi : Integrable (fun t : ℝ => (𝓕 g) t) volume := (𝓕 g).integrable (μ := volume)
  simp_rw [hg]
  rw [← hinv]
  exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hi

/- Self-convolution of the smooth cutoff gives the required ramp. -/
set_option maxHeartbeats 600000 in
theorem exists_ramp {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1/10) :
    ∃ (A : ℝ) (g : 𝓢(ℝ, ℂ)), Ramp h A g := by
  obtain ⟨f, hs, hn, hb, he, hi, ho⟩ := ramp_cutoff hh
  let R : ℝ := 4*h + h^2/4
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  let F : ℝ → ℂ := fun x => (f x : ℂ)
  have hFsub : tsupport F ⊆ Set.Icc (-R) R := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (f x : ℂ) ≠ 0 at hx
    have hlt : |x| < R := by
      apply lt_of_not_ge
      intro hout
      exact hx (Complex.ofReal_eq_zero.mpr (ho x hout))
    exact abs_le.mp hlt.le
  have hFc : HasCompactSupport F :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport F) hFsub
  have hFs : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hs
  let φ : 𝓢(ℝ, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := F) hFc hFs
  have hφ (x : ℝ) : φ x = (f x : ℂ) := rfl
  have hfint : Integrable f volume := by
    have hint : Integrable (fun x : ℝ => (φ x).re) volume :=
      (φ.integrable (μ := volume)).re
    simpa only [hφ, Complex.ofReal_re] using hint
  let A : ℝ := ∫ x : ℝ, f x
  have hA0 : 0 ≤ A := integral_nonneg hn
  have hA : A ≤ 10*h := by
    refine (ramp_mass_le hR f hfint hb ho).trans ?_
    dsimp only [R]
    nlinarith only [hh, mul_le_mul_of_nonneg_left h1 hh.le]
  let g : 𝓢(ℝ, ℂ) :=
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) φ φ
  have hg (z : ℝ) :
      g z = ((∫ x : ℝ, f x * f (z - x) : ℝ) : ℂ) := by
    unfold g
    rw [SchwartzMap.convolution_apply]
    change (∫ x : ℝ, φ x * φ (z - x)) = _
    simp only [hφ, ← Complex.ofReal_mul]
    exact integral_ofReal
  have hnorm (t : ℝ) : ‖(𝓕 g) t‖ = ((𝓕 g) t).re := by
    unfold g
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    change ‖(𝓕 φ) t * (𝓕 φ) t‖ = ((𝓕 φ) t * (𝓕 φ) t).re
    rw [ramp_fourier_real f he φ hφ t, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _),
      Complex.ofReal_re]
  refine ⟨A, g, hA0, hA, hnorm, ?_, ?_⟩
  · rw [ramp_fourier_mass g hnorm, hg 0, Complex.ofReal_re]
    unfold A
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun x => mul_nonneg (hn x) (hn (0 - x)))
      hfint (Eventually.of_forall fun x => ?_)
    exact mul_le_of_le_one_right (hn x) (hb (0 - x))
  · intro z hz hz'
    rw [hg z]
    exact congrArg Complex.ofReal
      (bump_overlap hh h1 f hs.continuous hn hb he hi ho z hz hz')

end BallRigidity

end

end
