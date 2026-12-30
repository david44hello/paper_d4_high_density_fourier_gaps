-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Charts
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# From reciprocal tests to physical energies

For a radial Schwartz test the forward and inverse transforms agree. The
physical rows include the diagonal, while the reciprocal discrepancy omits
the common unit atom at zero.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps FourierTransform MeasureTheory
open scoped SchwartzMap

variable {f : 𝓢(V, ℂ)} {k : ℝ → ℝ}

/-- Reflection across the perpendicular bisector transports the Fourier
integral between two points of equal norm. -/
theorem Radial.fourier (hf : Radial f) : Radial (𝓕 f) := by
  intro x y hxy
  obtain ⟨A, hA⟩ : ∃ A : V ≃ₗᵢ[ℝ] V, A x = y := ⟨_, Submodule.reflection_sub hxy⟩
  have hcomp : ⇑f ∘ A = ⇑f := funext fun z => hf _ _ (A.norm_map z)
  rw [← hA, SchwartzMap.fourier_coe, ← Real.fourier_comp_linearIsometry, hcomp]

theorem Radial.fourierInv_eq_fourier (hf : Radial f) : 𝓕⁻ f = 𝓕 f := by
  ext x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact hf.fourier _ _ (norm_neg x)

theorem radial_fourier_of_profile (hf : ∀ x, f x = (k (‖x‖ ^ 2) : ℂ)) :
    Radial (𝓕 f) := by
  apply Radial.fourier
  intro x y hxy
  rw [hf, hf, hxy]

/-- Take real parts in the full Poisson identity, before removing the zero mode. -/
theorem FourierPair.radialTest_integral {σ η : Measure V} (hp : FourierPair σ η)
    (hf : ∀ x, f x = (k (‖x‖ ^ 2) : ℂ)) :
    Integrable (radialTest k) η ∧
    (∫ x, ((𝓕 f) x).re ∂σ) = (∫ x, radialTest k x ∂η) / 2 := by
  obtain ⟨hσ, hη, he⟩ := hp f
  have hk : radialTest k = fun x => (f x).re := by
    funext x
    rw [hf, Complex.ofReal_re, radialTest]
  rw [hk]
  refine ⟨hη.re, ?_⟩
  calc
    _ = (∫ x, (𝓕 f) x ∂σ).re := integral_re hσ
    _ = (∫ x, f x ∂η).re / 2 := by rw [he, one_div, inv_mul_eq_div, Complex.div_ofNat_re]
    _ = _ := congrArg (· / 2) (integral_re hη).symm

/-- At half density the periodic and checkerboard diffraction measures each
have unit mass at zero. Removing it leaves the physical difference unchanged. -/
theorem discrepancy_eq_energyDifference (hf : ∀ x, f x = (k (‖x‖ ^ 2) : ℂ))
    {X : Config} (P : Presentation X) (hd : X.HalfDensity) :
    Integrable (radialTest k) (away (diffraction P)) ∧
    discrepancy (diffraction P) k = energyDifference P (𝓕 f) := by
  have hp := periodic_pair P hd
  obtain ⟨hi, he⟩ := hp.transform.radialTest_integral hf
  obtain ⟨hiD, heD⟩ := Gaussian.reference_pair.radialTest_integral hf
  refine ⟨hi.mono_measure Measure.restrict_le_self, ?_⟩
  rw [discrepancy, Gaussian.integral_away hi hp.atom,
    ← Gaussian.latticeMeasure.eq_def dualD4, Gaussian.integral_away hiD Gaussian.reference_atom,
    sub_sub_sub_cancel_right, energyDifference, he, heD, sub_div]

end Annular
