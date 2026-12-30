-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.VerticalSections

/-!
# Interchanging the horizontal Fourier integral and the vertical sum
-/

@[expose] public section
noncomputable section

namespace Annular.Vertical

open D4GaussianOptimality Real FourierTransform MeasureTheory
open scoped InnerProductSpace SchwartzMap

/-- Multiplication by the Fourier character preserves the summable integrals of
norms. The integral of the sum therefore gives the sum of the transforms. -/
theorem fourier_tsum {ι : Type} [Countable ι] (f : ι → V → ℂ)
    (hi : ∀ i, Integrable (f i))
    (hs : Summable fun i => ∫ ξ, ‖f i ξ‖) (x : V) :
    HasSum (fun i => (𝓕 (f i)) x) ((𝓕 (fun ξ => ∑' i, f i ξ)) x) := by
  let q (i : ι) (ξ : V) := 𝐞 (-⟪ξ, x⟫_ℝ) • f i ξ
  have hq (i : ι) : Integrable (q i) :=
    (Real.fourierIntegral_convergent_iff x).mpr (hi i)
  have hn : Summable fun i => ∫ ξ, ‖q i ξ‖ := by
    simpa only [q, Circle.norm_smul] using hs
  have h := hasSum_integral_of_summable_integral_norm hq hn
  simpa only [q, Real.fourier_eq, Circle.smul_def, smul_eq_mul, tsum_mul_left] using h

variable {g : Profiles}

/-- Integrability for the horizontal variable and summability of the resulting
norms over the full reciprocal lattice. -/
structure SummableSections (g : Profiles) : Prop where
  integrable : ∀ v : V, Integrable (partialFourier g v)
  summable : Summable fun v : dualD4 => ∫ ξ, ‖partialFourier g v.val ξ‖

/-- A vertical sum of partial transforms identified pointwise with a scaled
Schwartz test yields a sum of values of the full transform. -/
theorem fourier_partial (hit : IteratedFourier g) (hs : SummableSections g)
    {S : Set V} [Countable S] (hS : S ⊆ dualD4) (k : 𝓢(V, ℂ)) (c : ℂ)
    (hk : ∀ ξ, (∑' v : S, partialFourier g v.val ξ) = c * k ξ) (x : V) :
    (↑(∑' v : S, g.dual (‖x‖ ^ 2 + ‖v.val‖ ^ 2)) : ℂ) = c * (𝓕 k) x := by
  have hsum := hs.summable.comp_injective (Set.inclusion_injective hS)
  change Summable (fun v : S => ∫ ξ, ‖partialFourier g v.val ξ‖) at hsum
  have h := (fourier_tsum (fun v : S => partialFourier g v.val)
    (fun v => hs.integrable v.val) hsum x).tsum_eq
  have hfull (v : V) : (𝓕 (partialFourier g v)) x =
      (g.dual (‖x‖ ^ 2 + ‖v‖ ^ 2) : ℂ) := hit x v
  have heq : (fun ξ => ∑' v : S, partialFourier g v.val ξ) = ⇑(c • k) := funext hk
  simp_rw [hfull] at h
  rw [heq, ← SchwartzMap.fourier_coe, fourier_smul] at h
  rw [Complex.ofReal_tsum]
  exact h

end Annular.Vertical

namespace Annular

open D4GaussianOptimality FourierTransform Vertical
open scoped SchwartzMap

variable {g : Profiles}

/-- Combining vertical Poisson summation with the horizontal Fourier integral. -/
theorem vertical_transform_of_summable (hg : RadialPair g) (hs : SchwartzSums g)
    (hit : IteratedFourier g) (hi : SummableSections g) :
    ∃ a b : 𝓢(V, ℂ),
      (∀ x : V, a x = ((F g (‖x‖ ^ 2) + 3 * J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ x : V, b x = ((F g (‖x‖ ^ 2) - J g (‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ x : V, (𝓕 a) x = 2 * (vertical g x : ℂ)) ∧
      (∀ x : V, (𝓕 b) x = (2 / 3 : ℂ) * (remaining g x : ℂ)) := by
  obtain ⟨a, b, ha, hb⟩ := hs
  let := countable_d4
  let := countable_other
  refine ⟨a, b, ha, hb, fun x => ?_, fun x => ?_⟩
  · have h := fourier_partial hit hi d4_subset a (1 / 2)
      (fun ξ => by rw [ha]; exact (poisson_slices hg ξ).1) x
    rw [vertical, h]
    ring
  · have h := fourier_partial hit hi (show other ⊆ dualD4 from Set.sdiff_subset) b (3 / 2)
      (fun ξ => by rw [hb]; exact (poisson_slices hg ξ).2) x
    rw [remaining, h]
    ring

end Annular
