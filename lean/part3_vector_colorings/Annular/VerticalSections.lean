-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.VerticalLattice
public import Annular.Radial
public import Annular.IteratedSplit

/-!
# Radial sections and vertical Poisson summation

Restriction to a coordinate plane preserves the Schwartz class. At each fixed
horizontal argument, Poisson summation relates two sums of the partial Fourier
transform to the direct profiles.
-/

@[expose] public section
noncomputable section

namespace Annular.Vertical

open D4GaussianOptimality Real FourierTransform
open scoped SchwartzMap

/-- A four-dimensional section of a profile in the squared norm. -/
def slice (p : ℝ → ℝ) (ξ y : V) : ℂ := p (‖ξ‖ ^ 2 + ‖y‖ ^ 2)

/-- Fourier transform in the second variable, with its frequency listed first. -/
def partialFourier (g : Profiles) (v ξ : V) : ℂ := (𝓕 (slice g.direct ξ)) v

variable {g : Profiles}

private theorem plane (ξ : V) :
    ∃ j : V → W, j.HasTemperateGrowth ∧ ∀ y, ‖j y‖ ^ 2 = ‖ξ‖ ^ 2 + ‖y‖ ^ 2 := by
  let L := joinBlocksEquiv.toContinuousLinearMap
  refine ⟨fun y => L (ξ, y), ?_, fun y => ?_⟩
  · have heq : (fun y : V => L (ξ, y)) =
        L ∘ ((fun _ => (ξ, (0 : V))) + ⇑(ContinuousLinearMap.inr ℝ V V)) := by
      funext y
      simp
    rw [heq]
    exact L.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const (ξ, (0 : V))).add
        (ContinuousLinearMap.inr ℝ V V).hasTemperateGrowth)
  · exact norm_sq_joinBlocks (ξ, y)

theorem schwartz_slice {p : ℝ → ℝ} (f : 𝓢(W, ℂ))
    (hf : ∀ z, f z = (p (‖z‖ ^ 2) : ℂ)) (ξ : V) :
    ∃ s : 𝓢(V, ℂ), ⇑s = slice p ξ := by
  obtain ⟨j, hj, hjn⟩ := plane ξ
  have hu : ∃ (k : ℕ) (C : ℝ), ∀ y, ‖y‖ ≤ C * (1 + ‖j y‖) ^ k := by
    refine ⟨1, 1, fun y => ?_⟩
    rw [pow_one, one_mul]
    nlinarith [hjn y, sq_nonneg ‖ξ‖, norm_nonneg (j y)]
  refine ⟨SchwartzMap.compCLM ℂ hj hu f, ?_⟩
  funext y
  change f (j y) = _
  rw [hf, hjn]
  rfl

theorem direct_slice (hg : RadialPair g) (ξ : V) :
    ∃ s : 𝓢(V, ℂ), ⇑s = slice g.direct ξ := by
  obtain ⟨f, hf, _⟩ := hg.schwartz
  exact schwartz_slice f hf ξ

theorem dual_slice (hg : RadialPair g) (ξ : V) :
    ∃ s : 𝓢(V, ℂ), ⇑s = slice g.dual ξ := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  exact schwartz_slice (𝓕 f) hf ξ

theorem summable_reciprocal (f : 𝓢(V, ℂ)) :
    Summable fun v : dualD4 => f v.val := by
  let L : V →L[ℝ] V := (1 / √2 : ℝ) • Q0Mat.toEuclideanLin.toContinuousLinearMap
  have hu : ∃ (k : ℕ) (C : ℝ), ∀ y, ‖y‖ ≤ C * (1 + ‖L y‖) ^ k := by
    refine ⟨1, √2, fun y => ?_⟩
    change ‖y‖ ≤ √2 * (1 + ‖(1 / √2 : ℝ) • Q0Mat.toEuclideanLin y‖) ^ 1
    rw [pow_one, poissonPoint_norm, mul_add, mul_div_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  apply reciprocal.summable_iff.mp
  exact Summable.of_norm (summable_D4_norm_schwartz
    (SchwartzMap.compCLM ℂ L.hasTemperateGrowth hu f))

/-- Absolute convergence of the real profile sum on any selection of cosets. -/
theorem summable_slice {p : ℝ → ℝ} {ξ : V} {S : Set V} (hS : S ⊆ dualD4)
    (hs : ∃ s : 𝓢(V, ℂ), ⇑s = slice p ξ) :
    Summable fun v : S => p (‖ξ‖ ^ 2 + ‖v.val‖ ^ 2) := by
  obtain ⟨s, hs⟩ := hs
  have h := (summable_reciprocal s).comp_injective (Set.inclusion_injective hS)
  change Summable (fun v : S => s v.val) at h
  rw [hs] at h
  exact Complex.summable_ofReal.mp h

theorem summable_direct (hg : RadialPair g) {S : Set V} (hS : S ⊆ dualD4) (ξ : V) :
    Summable fun v : S => g.direct (‖ξ‖ ^ 2 + ‖v.val‖ ^ 2) :=
  summable_slice hS (direct_slice hg ξ)

theorem summable_dual (hg : RadialPair g) {S : Set V} (hS : S ⊆ dualD4) (x : V) :
    Summable fun v : S => g.dual (‖x‖ ^ 2 + ‖v.val‖ ^ 2) :=
  summable_slice hS (dual_slice hg x)

theorem summable_partial (hg : RadialPair g) (ξ : V) :
    Summable fun v : dualD4 => partialFourier g v.val ξ := by
  obtain ⟨s, hs⟩ := direct_slice hg ξ
  unfold partialFourier
  rw [← hs, ← SchwartzMap.fourier_coe]
  exact summable_reciprocal _

theorem split_schwartz (f : 𝓢(V, ℂ)) :
    (∑' v : dualD4, f v.val) =
      (∑' v : D4, f v.val) + ∑' v : other, f v.val :=
  split_sum f (summable_reciprocal f)

/-- The two vertical sums of the partial transform, before the horizontal transform. -/
theorem poisson_slices (hg : RadialPair g) (ξ : V) :
    (∑' v : D4, partialFourier g v.val ξ) =
      (1 / 2 : ℂ) * ↑(F g (‖ξ‖ ^ 2) + 3 * J g (‖ξ‖ ^ 2)) ∧
    (∑' v : other, partialFourier g v.val ξ) =
      (3 / 2 : ℂ) * ↑(F g (‖ξ‖ ^ 2) - J g (‖ξ‖ ^ 2)) := by
  obtain ⟨s, hs⟩ := direct_slice hg ξ
  have he (v : V) : s (-v) = s v := by rw [hs]; simp [slice]
  have h := poisson_even s he
  have h' := poisson s
  rw [split_schwartz s] at h
  rw [split_schwartz (𝓕 s)] at h'
  have hf : (∑' v : D4, s v.val) = (F g (‖ξ‖ ^ 2) : ℂ) := by
    rw [hs, F, Complex.ofReal_tsum]
    rfl
  have hj : (∑' v : other, s v.val) = 3 * (J g (‖ξ‖ ^ 2) : ℂ) := by
    rw [hs, J, Complex.ofReal_div, Complex.ofReal_tsum]
    unfold slice
    push_cast
    ring
  rw [hf, hj] at h
  rw [hf] at h'
  unfold partialFourier
  rw [← hs, ← SchwartzMap.fourier_coe]
  push_cast
  refine ⟨h, ?_⟩
  linear_combination -2 * h' - h

end Annular.Vertical
