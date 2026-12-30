-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Cells
public import Annular.Geometric

/-!
# Radial testing of the matched pairs

The physical and reference length measures each contain a distinguished
diagonal, a sum over retained labels and a remainder. Integrability on the
full rows gives integrability on every piece before the two sums are subtracted.
-/

@[expose] public section
noncomputable section
namespace Annular

open FourierGaps D4GaussianOptimality MeasureTheory
open scoped SchwartzMap

/-- Test one side of a length decomposition. The map `p v` gives the vector
whose length is recorded for label `v` and a given displacement. -/
private theorem hasSum_retained {σ rest : Measure V} {μ : D4Nonzero → Measure V}
    (p : D4Nonzero → V → V) (hp : ∀ v, Continuous (p v))
    (hs : lengths σ = Measure.dirac 0 +
      (Measure.sum fun v => (μ v).map (fun u => ‖p v u‖)) + lengths rest)
    {f : 𝓢(V, ℂ)} (hf : Radial f) (hi : Integrable (⇑f) σ) :
    (∀ v, Integrable (fun u => (f (p v u)).re) (μ v)) ∧
    HasSum (fun v => ∫ u, (f (p v u)).re ∂μ v)
      ((∫ x, (f x).re ∂σ) - (∫ x, (f x).re ∂rest) - (f 0).re) := by
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let g : ℝ → ℝ := fun t => (f (t • e)).re
  have hg : Continuous g :=
    Complex.continuous_re.comp (f.continuous.comp (continuous_id.smul continuous_const))
  have hval (x : V) : g ‖x‖ = (f x).re :=
    congrArg Complex.re (hf _ _ (by simp [norm_smul, he]))
  have hzero : g 0 = (f 0).re := by simpa only [norm_zero] using hval 0
  have hmap (ν : Measure V) : (∫ x, (f x).re ∂ν) = ∫ r, g r ∂lengths ν := by
    rw [lengths, integral_map continuous_norm.aemeasurable hg.aestronglyMeasurable]
    simp only [hval]
  have hall : Integrable g (lengths σ) := by
    apply (integrable_map_measure hg.aestronglyMeasurable continuous_norm.aemeasurable).mpr
    simp only [Function.comp_def, hval]
    exact hi.re
  rw [hs] at hall
  have hsum := hall.left_of_add_measure.right_of_add_measure
  constructor
  · intro v
    have hv := (hsum.mono_measure (Measure.le_sum _ v)).comp_measurable (hp v).norm.measurable
    simpa only [Function.comp_def, hval] using hv
  · rw [hmap σ, hmap rest, hs,
      integral_add_measure hall.left_of_add_measure hall.right_of_add_measure,
      integral_add_measure hall.left_of_add_measure.left_of_add_measure hsum,
      integral_dirac, hzero, add_sub_cancel_right, add_sub_cancel_left]
    refine (hasSum_integral_measure hsum).congr_fun fun v => ?_
    rw [integral_map (hp v).norm.aemeasurable hg.aestronglyMeasurable]
    simp only [hval]

/-- The same displacement law on both sides lets us subtract the retained
integrals label by label. The diagonal cancels, leaving both discarded rows. -/
theorem SplitRows.matchingRows {X : Config} {P : Presentation X} {θ A : ℝ}
    {μ : D4Nonzero → Measure V} {left right : Measure V}
    (hs : SplitRows P θ A μ left right) : MatchingRows P θ A μ left right := by
  refine ⟨hs.physical, hs.reference, fun f hf => ?_⟩
  let := Vertical.countable_d4
  obtain ⟨hl, hls⟩ := hasSum_retained (fun v u => v.val + u)
    (fun _ => continuous_const.add continuous_id) hs.left_eq hf (integrable_rows P f)
  obtain ⟨hr, hrs⟩ := hasSum_retained (fun v _ => v.val)
    (fun _ => continuous_const) hs.right_eq hf
    (Gaussian.lattice_integrable (summable_D4_norm_schwartz f))
  have h := hls.sub hrs
  simp_rw [integral_sub (hl _) (hr _)]
  rw [energyDifference, h.tsum_eq]
  ring

/-- A geometric splitting supplies the radial energy identity with the
original coordinates, tolerance and constants. -/
theorem atlas_of_geometry {θ : ℝ} (hg : GeometricCharts θ) : Atlas θ := by
  obtain ⟨A, k, hA, h⟩ := hg
  refine ⟨A, k, hA, fun X P hd => ?_⟩
  obtain ⟨μ, z₀, left, right, hc, hs⟩ := h X P hd
  exact ⟨μ, z₀, left, right, hc, hs.matchingRows⟩

end Annular
