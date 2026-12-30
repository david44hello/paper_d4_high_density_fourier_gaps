-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.ProbeMeanCell
public import Annular.ProbeMeanSpatial
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Finite Fourier expansion of a translated probe

The cell formula uses subtraction of a displacement. For the probe, both the
configuration translation and the spatial argument are added to the positions.
At half density the constant term cancels exactly.
-/

@[expose] public section
noncomputable section
namespace Annular.ProbeMean

open D4GaussianOptimality FourierGaps FourierTransform MeasureTheory Cell
open scoped Classical ENNReal ComplexConjugate SchwartzMap

variable (p : Probe) {X : Config} (P : Presentation X) {r : ℝ}

/-- The parameter of the low-frequency set is the squared radius. -/
theorem exists_radius : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ tsupport p.test ⊆ lowSet r := by
  obtain ⟨s, ⟨hs, hs'⟩, h⟩ :=
    exists_pos_lt_subset_ball zero_lt_one p.compact.isCompact.isClosed p.support
  refine ⟨s ^ 2, sq_pos_of_pos hs, by nlinarith, fun x hx => ?_⟩
  have hx' : ‖x‖ < s := by simpa using h hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx'.le 2

/-- Nonzero reciprocal modes in the closed low-frequency ball. -/
def band (r : ℝ) : Finset (modes P) :=
  (finite_modes_of_bounded P (K := lowSet r ∩ ({0} : Set V)ᶜ)
    ((low_compact r).isBounded.subset Set.inter_subset_left)).toFinset

theorem mem_band (ξ : modes P) : ξ ∈ band P r ↔ ξ.val ∈ lowSet r ∧ ξ.val ≠ 0 :=
  Set.Finite.mem_toFinset _

/-- The diffraction mass away from zero counts each reciprocal vector once. -/
theorem lowMass_eq_sum (r : ℝ) :
    lowMass (diffraction P) r = ∑ ξ ∈ band P r, ‖amplitude P ξ‖ ^ 2 := by
  let := countable_modes P
  let K := lowSet r ∩ ({0} : Set V)ᶜ
  have hmem (ξ : modes P) : ξ ∈ band P r ↔ ξ.val ∈ K := mem_band P ξ
  rw [lowMass, Measure.real_def, away, Measure.restrict_apply (low_compact r).measurableSet,
    diffraction, Measure.sum_apply_of_countable, tsum_eq_sum (s := band P r)]
  · have he (ξ : modes P) (hξ : ξ ∈ band P r) :
        (ENNReal.ofReal (‖amplitude P ξ‖ ^ 2) • Measure.dirac ξ.val) K =
          ENNReal.ofReal (‖amplitude P ξ‖ ^ 2) := by
      simp [(hmem ξ).mp hξ]
    rw [Finset.sum_congr rfl he, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp
  · intro ξ hξ
    change (ENNReal.ofReal (‖amplitude P ξ‖ ^ 2) • Measure.dirac ξ.val) K = 0
    simp [Measure.dirac_apply, mt (hmem ξ).mpr hξ]

private theorem phase_shift (t y ξ : V) :
    conj (phase (-(t + y)) ξ) = phase y ξ * phase t ξ := by
  have hneg (x : V) : phase (-x) ξ = conj (phase x ξ) := by
    simpa [show phase 0 ξ = 1 by simp [phase]] using phase_sub 0 x ξ
  rw [hneg, starRingEnd_self_apply, add_comm, ← sub_neg_eq_add, phase_sub, hneg,
    starRingEnd_self_apply]

/-- The centered Fourier series of the shifted observation is finite. -/
theorem value_series (hd : X.HalfDensity) (hr : tsupport p.test ⊆ lowSet r) (t y : V) :
    p.value (X.translate t) y =
      ∑ ξ ∈ band P r, ((1 / 2 : ℂ) * p.test ξ * amplitude P ξ * phase y ξ) * phase t ξ := by
  let z : modes P := ⟨0, fun _ => ⟨0, by simp⟩⟩
  have hz : z ∉ band P r := fun h => ((mem_band P z).mp h).2 rfl
  have ha : amplitude P z = 1 := by
    have hn : (P.size : ℂ) ≠ 0 := by exact_mod_cast (periodic_size_pos P hd).ne'
    simp [amplitude, z, inv_mul_cancel₀ hn]
  have hratio : (P.size : ℂ) / (volume.real (latticeFundDomain P.basis) : ℂ) = 1 / 2 := by
    simpa using congrArg Complex.ofReal (periodic_density_eq_half P hd)
  have hsum := (hasSum_shift P p.test (-(t + y))).tsum_eq
  simp only [sub_neg_eq_add, hratio, phase_shift] at hsum
  rw [value_translate, Probe.value, hsum, tsum_eq_sum (s := insert z (band P r))]
  · have hphase (x : V) : phase x z = 1 := by simp [phase, z]
    rw [Finset.sum_insert hz, ha, hphase, hphase, one_mul, one_mul, one_mul,
      mul_add, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro ξ hξ
    have htest : p.test ξ = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      apply hξ
      by_cases he : ξ.val = 0
      · exact Finset.mem_insert.mpr (.inl (Subtype.ext he))
      · exact Finset.mem_insert_of_mem ((mem_band P ξ).mpr ⟨hr h, he⟩)
    rw [htest, mul_zero]

/-- Parseval gives the same mean square for every spatial shift. -/
theorem integral_value_sq (hd : X.HalfDensity) (hr : tsupport p.test ⊆ lowSet r) (y : V) :
    (∫ t, ‖p.value (X.translate t) y‖ ^ 2 ∂law P) =
      ∑ ξ ∈ band P r, (‖p.test ξ‖ ^ 2 / 4) * ‖amplitude P ξ‖ ^ 2 := by
  simp_rw [value_series p P hd hr]
  rw [parseval P (band P r) (fun ξ => (1 / 2 : ℂ) * p.test ξ * amplitude P ξ * phase y ξ)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  simp [norm_phase]
  ring

end Annular.ProbeMean
