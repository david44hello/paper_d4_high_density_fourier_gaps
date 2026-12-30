-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem smoothScale_kernel {θ ψ : Probe4} {S : ℝ}
    (hS : 0 < S) (hψ : scaledTest θ ψ S) :
    kernel ψ = fun x : E4 => S⁻¹ ^ 4 • kernel θ (S⁻¹ • x) := by
  funext x
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  have hFourier : (𝓕 ψ) x = S⁻¹ ^ 4 • (𝓕 θ) (S⁻¹ • x) := by
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe θ,
      Real.fourier_eq', Real.fourier_eq']
    let F : E4 → ℂ := fun k =>
      Complex.exp (((-2 * π * ⟪k, S⁻¹ • x⟫_ℝ : ℝ) : ℂ) * Complex.I) • θ k
    have hF : (∫ k : E4, F (S • k)) = S⁻¹ ^ 4 • (∫ k : E4, F k) := by
      simpa only [hdim, inv_pow] using
        (Measure.integral_comp_smul_of_nonneg (μ := volume) F S (hR := hS.le))
    refine Eq.trans ?_ hF
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hinner : ⟪S • k, S⁻¹ • x⟫_ℝ = ⟪k, x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hS.ne', one_mul]
    simp only [F, hψ k, hinner]
  unfold kernel
  rw [hFourier]
  exact map_smul Complex.reCLM (S⁻¹ ^ 4) ((𝓕 θ) (S⁻¹ • x))

private theorem smoothScale_fderiv {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E4 → F} (hf : Differentiable ℝ f)
    (r : ℝ) (n : ℕ) :
    fderiv ℝ (fun x : E4 => r ^ n • f (r • x)) =
      fun x : E4 => r ^ (n + 1) • fderiv ℝ f (r • x) := by
  let L : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
  let M : F →L[ℝ] F := r ^ n • ContinuousLinearMap.id ℝ F
  funext x
  have hd : HasFDerivAt (fun y : E4 => r ^ n • f (r • y))
      (M.comp ((fderiv ℝ f (L x)).comp L)) x :=
    M.hasFDerivAt.comp x ((hf (L x)).hasFDerivAt.comp x L.hasFDerivAt)
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change r ^ n • (fderiv ℝ f (r • x) (r • v)) =
    r ^ (n + 1) • (fderiv ℝ f (r • x) v)
  rw [map_smul, smul_smul, pow_succ]

private theorem smoothScale_hessian (f : E4 → ℝ) (x : E4) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro u
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro v
  have h (a b : E4) :=
    ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f x) ![a, b]
  simp only [iteratedFDeriv_two_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [mul_assoc]
  exact h u v

private theorem smoothScale_norm {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S C d : ℝ} (hS : 0 < S) (n : ℕ)
    {u : F} (hu : ‖u‖ ≤ C * d) :
    ‖S⁻¹ ^ n • u‖ ≤ C / S ^ n * d := by
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ S⁻¹ ^ n by positivity),
    div_eq_mul_inv, ← inv_pow, mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem smoothScale_schwartz (f : 𝓢(E4, ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S →
      SmoothDecay S C (fun x : E4 => S⁻¹ ^ 4 • f (S⁻¹ • x)) := by
  let B : ℝ := (2 : ℝ) ^ 12 *
    ((Finset.Iic (12, 2)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  let C : ℝ := |B| + 1
  have hC : 0 < C := by
    unfold C
    positivity
  have hBC : B ≤ C :=
    (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have hf : ContDiff ℝ 2 (f : E4 → ℝ) := f.smooth 2
  have hd : Differentiable ℝ (fderiv ℝ f) := by
    intro y
    have hy : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
      hf.contDiffAt.fderiv_right (m := 1) le_rfl
    exact hy.differentiableAt one_ne_zero
  refine ⟨C, hC, ?_⟩
  intro S hS
  refine ⟨?_, ?_⟩
  · let L : E4 →L[ℝ] E4 := S⁻¹ • ContinuousLinearMap.id ℝ E4
    let M : ℝ →L[ℝ] ℝ := S⁻¹ ^ 4 • ContinuousLinearMap.id ℝ ℝ
    exact M.contDiff.comp (hf.comp L.contDiff)
  intro x
  have hx : ‖S⁻¹ • x‖ = ‖x‖ / S := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ S⁻¹ by positivity),
      div_eq_mul_inv, mul_comm]
  have hb (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n f (S⁻¹ • x)‖ ≤ C * decay S x 12 := by
    rw [decay, ← hx, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (12, 2)) (k := 12) (n := n)
      le_rfl hn f (S⁻¹ • x)).trans hBC
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := (smoothScale_hessian f (S⁻¹ • x)).trans (hb 2 le_rfl)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  rw [← Real.norm_eq_abs,
    smoothScale_fderiv (hf.differentiable (by decide)) S⁻¹ 4,
    smoothScale_fderiv hd S⁻¹ 5]
  have last := smoothScale_norm (F := E4 →L[ℝ] E4 →L[ℝ] ℝ) (u := fderiv ℝ (fderiv ℝ f) (S⁻¹ • x)) (C := C) (d := decay S x 12) hS 6 h2
  exact ⟨smoothScale_norm hS 4 h0, smoothScale_norm hS 5 h1, last⟩

theorem smooth_scale (θ : Probe4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ), 1 ≤ S → ∀ ψ : Probe4, scaledTest θ ψ S →
      SmoothDecay S C (kernel ψ) := by
  let f : 𝓢(E4, ℝ) := SchwartzMap.postcompCLM Complex.reCLM (𝓕 θ)
  have hf : kernel θ = (f : E4 → ℝ) := by
    funext x
    simp only [f, kernel, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply]
  obtain ⟨C, hC, hb⟩ := smoothScale_schwartz f
  refine ⟨C, hC, ?_⟩
  intro S hS ψ hψ
  have hs : 0 < S := zero_lt_one.trans_le hS
  rw [smoothScale_kernel hs hψ, hf]
  exact hb S hs

end BallRigidity

end

end
