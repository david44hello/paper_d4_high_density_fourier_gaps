-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Cutoff
public import Annular.Far
public import Annular.UniformSchwartz
public import Annular.Pressure
public import Annular.PressureBound
public import Annular.TestDual

/-!
# Canceling the dilation coefficient
Version 1.00. The origin cutoff changes the physical dilation derivative
by exactly minus two. This determines a bounded correction independently
of the competitor.
-/

@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Filter Real FourierGaps FourierTransform
open scoped SchwartzMap

variable {g : Profiles} {r : ℝ} {u : Cutoffs g r}

lemma SmoothCuts.pressure_origin (hu : SmoothCuts u) :
    pressure (𝓕 hu.originSchwartz) = -2 := by
  apply origin_pressure hu.originSchwartz _ hu.below
  · intro x hx
    simp [u.origin_zero _ hx]
  · simp [u.origin_one]

/-- The corrected test is constructed in reciprocal space. Its Fourier transform
is a uniformly bounded Schwartz family with no first-order dilation term. -/
theorem corrected_family (hu : SmoothCuts u) :
    ∃ (k : ℝ → 𝓢(V, ℂ)) (c : ℝ → ℝ) (M : ℝ), 0 < M ∧
      SchwartzBound (fun T => 𝓕 (k T)) ∧
      ∀ T : ℝ, 1 ≤ T → |c T| ≤ M ∧ pressure (𝓕 (k T)) = 0 ∧
        ∀ x : V, k T x = (u.k T (c T) (‖x‖^2) : ℂ) := by
  obtain ⟨tail, ht, he⟩ := u.exists_far_schwartz hu
  let base : ℝ → 𝓢(V, ℂ) := fun T => hu.centerSchwartz + tail T
  have hb : SchwartzBound base := (SchwartzBound.const hu.centerSchwartz).add ht
  obtain ⟨M, hM, hm⟩ := hb.fourier.pressure_bound
  let c : ℝ → ℝ := fun T => pressure (𝓕 (base T)) / 2
  have hc (T : ℝ) (hT : 1 ≤ T) : |c T| ≤ M := by
    unfold c
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hm T hT]
  let k := fun T => base T + c T • hu.originSchwartz
  have hk : SchwartzBound k := hb.add ((SchwartzBound.const hu.originSchwartz).smul hc)
  refine ⟨k, c, M, hM, hk.fourier, fun T hT => ⟨hc T hT, ?_, ?_⟩⟩
  · unfold k
    change pressure (fourierCLM ℝ 𝓢(V, ℂ) (base T + c T • hu.originSchwartz)) = 0
    rw [map_add, map_smul, pressure_add, pressure_smul]
    change pressure (𝓕 (base T)) + c T * pressure (𝓕 hu.originSchwartz) = 0
    rw [hu.pressure_origin]
    unfold c
    ring
  · intro x
    simp only [k, base, add_apply, smul_apply,
      SmoothCuts.centerSchwartz_apply, SmoothCuts.originSchwartz_apply, he T hT,
      Complex.real_smul, Cutoffs.k, correction, Complex.ofReal_add, Complex.ofReal_mul]

/-- A uniform bound for pressure-free radial tests suffices for equation (5). -/
def ZeroPressureBound (θ : ℝ) : Prop :=
  ∀ f : ℝ → 𝓢(V, ℂ), SchwartzBound f →
    ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, 1 ≤ T → Radial (f T) → pressure (f T) = 0 →
    ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      |energyDifference P (f T)| ≤ M * (P.badMass θ + P.strain θ)

theorem test_estimate {θ : ℝ} (hc : SmoothChoice g) (hp : ZeroPressureBound θ) :
    TestEstimate g θ := by
  intro s hs
  obtain ⟨r, hr, u, hu⟩ := hc s hs
  obtain ⟨k, c, M, hM, hk, he⟩ := corrected_family hu
  obtain ⟨L, _, hl⟩ := hp _ hk
  refine ⟨r, hr, hu.below, u, c, max M L, hM.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  obtain ⟨hc', hz, h⟩ := he T hT
  refine ⟨hc'.trans (le_max_left _ _), fun X P hd => ?_⟩
  obtain ⟨hi, heq⟩ := discrepancy_eq_energyDifference h P hd
  refine ⟨hi, ?_⟩
  rw [heq]
  exact (hl T hT (radial_fourier_of_profile h) hz X P hd).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (bad_nonneg P θ) (strain_nonneg P θ)))

end Annular
