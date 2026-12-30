-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.IteratedSplit
public import Annular.VerticalDefs
public import Annular.Radial

/-!
# Iterated Fourier transformation in horizontal and vertical variables

The Fourier character splits over the orthogonal blocks. Integrability of the
full Fourier integrand then permits vertical integration first.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierTransform MeasureTheory
open scoped InnerProductSpace SchwartzMap

/-- The iterated transform of an integrable function in block coordinates
agrees with its full transform at the concatenated frequency. -/
theorem fourier_joinBlocks {f : W → ℂ} (hf : Integrable f) (x v : V) :
    (𝓕 (fun ξ : V => (𝓕 (fun y : V => f (joinBlocks (ξ, y)))) v)) x =
      (𝓕 f) (joinBlocks (x, v)) := by
  rw [Real.fourier_eq, Real.fourier_eq f,
    integral_eq_iterated_joinBlocks ((Real.fourierIntegral_convergent_iff _).2 hf)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [Real.fourier_eq, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [inner_joinBlocks, neg_add, AddChar.map_add_eq_mul, mul_smul]
  rfl

/-- The direct and dual radial profiles at sums of squared block lengths. -/
theorem iterated_fourier {g : Profiles} (hg : RadialPair g) : Vertical.IteratedFourier g := by
  obtain ⟨f, hdirect, hdual⟩ := hg.schwartz
  intro x v
  have h := fourier_joinBlocks (f := ⇑f) f.integrable x v
  rw [← SchwartzMap.fourier_coe, hdual] at h
  simpa only [hdirect, norm_sq_joinBlocks] using h

end Annular
