-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.RestoreFourier
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Support of the limiting diffraction

A nonnegative smooth bump detects every point of the support of a locally
finite positive measure. Applied to the restored pairings, this places the
diffraction on the spectrum and identifies it inside the unit gap.
-/

@[expose] public section
noncomputable section
namespace Annular
open FourierGaps MeasureTheory Filter FourierTransform
open scoped Classical SchwartzMap Topology ENNReal InnerProductSpace ContDiff

variable {X : Config} {a : ℝ} {σ η : Measure V}

namespace Restoration

/-- A real bump regarded as a complex Schwartz test inside a neighborhood. -/
lemma bump_test {x : V} {U : Set V} (hU : U ∈ 𝓝 x) :
    ∃ b : ContDiffBump x, tsupport b ⊆ U ∧ ∃ f : 𝓢(V, ℂ),
      HasCompactSupport f ∧ tsupport f ⊆ U ∧ ∀ y, f y = Complex.ofReal (b y) := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump x := ⟨r / 2, r, by positivity, half_lt_self hr⟩
  have hb : tsupport b ⊆ U := by rw [b.tsupport_eq]; exact hs
  have hk : HasCompactSupport (Complex.ofReal ∘ b) := b.hasCompactSupport.comp_left
    Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ (Complex.ofReal ∘ b) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  exact ⟨b, hb, hk.toSchwartzMap hd, hk,
    (tsupport_comp_subset Complex.ofReal_zero b).trans hb, fun _ => rfl⟩

/-- Vanishing of all smooth pairings on a neighborhood excludes its center
from the support. -/
lemma notMem_support [IsLocallyFiniteMeasure η] {x : V} {U : Set V} (hU : U ∈ 𝓝 x)
    (h : ∀ f : 𝓢(V, ℂ), HasCompactSupport f → tsupport f ⊆ U → (∫ y, f y ∂η) = 0) :
    x ∉ η.support := by
  intro hx
  obtain ⟨b, _, f, hf, hs, he⟩ := bump_test hU
  have hpos : 0 < η (Function.support b) := by
    rw [b.support_eq]
    exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds _ b.rOut_pos)
  have hi := (integral_pos_iff_support_of_nonneg (f := ⇑b) (fun _ => b.nonneg)
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)).mpr hpos
  have hz := h f hf hs
  simp only [he, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  exact hi.ne' hz

/-- On an open set, smooth compact tests detect nullity. -/
theorem measure_zero_of_integral_eq_zero [IsLocallyFiniteMeasure η] {U : Set V}
    (ho : IsOpen U)
    (h : ∀ f : 𝓢(V, ℂ), HasCompactSupport f → tsupport f ⊆ U → (∫ y, f y ∂η) = 0) :
    η U = 0 :=
  measure_mono_null (fun _ hx => notMem_support (ho.mem_nhds hx) h)
    Measure.measure_compl_support

end Restoration

/-- Every support point of the limiting diffraction belongs to the
distributional Fourier support of the configuration. -/
theorem PairLimit.support_subset_spectrum (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) : η.support ⊆ spectrum X := by
  let _ := hl.localFreq
  intro x hx
  rintro ⟨U, ho, hu, h⟩
  refine Restoration.notMem_support (ho.mem_nhds hu) ?_ hx
  intro f hf hs
  refine hl.integral_eq_of_hasSum hb hd f hf hs fun g hg hgs _ => ?_
  rw [mul_zero]
  exact h g hg hgs

/-- The support conclusion does not require a bound on the limiting energy. -/
theorem PairLimit.onSpectrum (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) : OnSpectrum X η :=
  measure_mono_null (Set.compl_subset_compl.mpr (hl.support_subset_spectrum hb hd))
    Measure.measure_compl_support

theorem restoring : Restoring := by
  intro X a _ hb hd _ σ η hl
  exact hl.onSpectrum hb hd

/-- No diffraction occurs in the punctured open unit ball. -/
theorem PairLimit.punctured_unitBall (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (hu : X.UnitGap) :
    η {x | 0 < ‖x‖ ∧ ‖x‖ < 1} = 0 := by
  let _ := hl.localFreq
  refine Restoration.measure_zero_of_integral_eq_zero
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) ?_
  intro f hf hs
  have ht : tsupport f ⊆ Metric.ball 0 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (hs hx).2
  rw [hl.integral_unitGap hb hd hu f hf ht]
  exact image_eq_zero_of_notMem_tsupport fun h => by simpa using (hs h).1

private lemma restrict_of_punctured_null (h : η {x | 0 < ‖x‖ ∧ ‖x‖ < 1} = 0) :
    η.restrict (Metric.ball 0 1) = η {0} • Measure.dirac 0 := by
  rw [← Measure.restrict_singleton]
  apply Measure.restrict_congr_set
  refine ae_eq_set.mpr ⟨measure_mono_null ?_ h, ?_⟩
  · intro x hx
    simpa [Metric.mem_ball, norm_pos_iff, and_comm] using hx
  · rw [Set.sdiff_eq_empty.mpr (Set.singleton_subset_iff.mpr
      (Metric.mem_ball_self zero_lt_one)), measure_empty]

/-- The half-density normalization cancels the factor in the gap pairing.
A single bump through zero then determines the central atom. -/
theorem PairLimit.mass_at_zero (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (hu : X.UnitGap) :
    η {0} = 1 := by
  obtain ⟨b, hs, f, hf, ht, he⟩ := Restoration.bump_test
    (Metric.ball_mem_nhds (0 : V) zero_lt_one)
  have hzero : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hi := hl.integral_unitGap hb hd hu f hf ht
  simp only [he, integral_complex_ofReal, Complex.ofReal_inj] at hi
  have hoff : ∀ x, x ∉ Metric.ball 0 1 → b x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (mt (@hs _) hx)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    restrict_of_punctured_null (hl.punctured_unitBall hb hd hu),
    integral_smul_measure, integral_dirac, hzero, smul_eq_mul, mul_one] at hi
  exact (ENNReal.toReal_eq_one_iff _).mp hi

/-- The restriction of the diffraction to the open gap is a unit point mass. -/
theorem PairLimit.restrict_unitBall (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (hu : X.UnitGap) :
    η.restrict (Metric.ball 0 1) = Measure.dirac 0 := by
  rw [restrict_of_punctured_null (hl.punctured_unitBall hb hd hu),
    hl.mass_at_zero hb hd hu, one_smul]

/-- The two conclusions inside the unit gap for the same pair limit. -/
theorem PairLimit.unitGap (hl : PairLimit X a σ η)
    (hb : X.TranslationBounded) (hd : X.HalfDensity) (hu : X.UnitGap) :
    η {0} = 1 ∧ η {x | 0 < ‖x‖ ∧ ‖x‖ < 1} = 0 :=
  ⟨hl.mass_at_zero hb hd hu, hl.punctured_unitBall hb hd hu⟩

end Annular
