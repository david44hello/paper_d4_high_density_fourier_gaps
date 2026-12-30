-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tensor tests for the line gap
Version 1.00. Compactly supported coordinate tests and their Fourier factorization in four dimensions.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierTransform MeasureTheory
open scoped SchwartzMap

theorem hasCompactSupport_coord_prod (f : Fin 4 → 𝓢(ℝ, ℂ))
    (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x : E4 => ∏ i, f i (x i)) := by
  have hK : IsCompact (Set.univ.pi (fun i => tsupport (f i))) :=
    isCompact_univ_pi fun i => (hf i).isCompact
  refine HasCompactSupport.of_support_subset_isCompact
    (hK.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))) ?_
  intro x hx
  change (∏ i, f i (x i)) ≠ 0 at hx
  refine ⟨x.ofLp, fun i _ => subset_tsupport (f i) ?_, rfl⟩
  exact Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)

/-- The product of four compactly supported one-dimensional Schwartz tests. -/
def tensorTest (f : Fin 4 → 𝓢(ℝ, ℂ)) (hf : ∀ i, HasCompactSupport (f i)) : 𝓢(E4, ℂ) :=
  (hasCompactSupport_coord_prod f hf).toSchwartzMap (by
    refine contDiff_prod fun i _ => ?_
    exact ((f i).smooth ⊤).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

@[simp] theorem tensorTest_apply (f : Fin 4 → 𝓢(ℝ, ℂ)) (hf : ∀ i, HasCompactSupport (f i))
    (x : E4) : tensorTest f hf x = ∏ i, f i (x i) := rfl

theorem tensorTest_compact (f : Fin 4 → 𝓢(ℝ, ℂ)) (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (tensorTest f hf) :=
  hasCompactSupport_coord_prod f hf

/-- In Euclidean coordinates the Fourier transform factors into the four line transforms. -/
theorem tensorTest_fourier (f : Fin 4 → 𝓢(ℝ, ℂ)) (hf : ∀ i, HasCompactSupport (f i))
    (ξ : E4) : (𝓕 (tensorTest f hf)) ξ = ∏ i, (𝓕 (f i)) (ξ i) := by
  simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← integral_fintype_prod_eq_prod (μ := fun _ : Fin 4 => (volume : Measure ℝ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [tensorTest_apply, PiLp.inner_apply, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]

end Projected
