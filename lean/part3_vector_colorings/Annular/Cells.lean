-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.LatticePoisson
public import Annular.Transfer
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Periodic Fourier support and diffraction

Poisson summation over the labelled motif gives the Fourier pairing with a test.
A test around just one reciprocal vector detects its coefficient independently
of all other modes. Averaging over origins in the motif turns the mean
phase into its squared norm and yields the Fourier pair formula.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps FourierTransform MeasureTheory Real
open scoped Classical ENNReal InnerProductSpace SchwartzMap Topology ComplexConjugate

variable {X : Config} (P : Presentation X)

theorem countable_modes : Countable (modes P) :=
  (latticeDualEquiv P.basis P.independent).symm.injective.countable

/-- Reciprocal modes are the image of the integer grid under the inverse transpose. -/
theorem modes_closed_discrete : IsClosed (modes P) ∧ IsDiscrete (modes P) := by
  let T := (latticeTransposeEquiv P.basis P.independent).symm
  have hcast : Topology.IsClosedEmbedding
      (Pi.map (fun _ : Fin 4 => ((↑) : ℤ → ℝ))) :=
    .piMap fun _ => Real.isClosedEmbedding_intCast
  have h : Topology.IsClosedEmbedding (fun n => T (intVec n)) :=
    T.toHomeomorph.isClosedEmbedding.comp
      ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.isClosedEmbedding.comp hcast)
  have hr : modes P = Set.range (fun n => T (intVec n)) := by
    ext ξ
    constructor
    · intro hξ
      obtain ⟨n, hn⟩ := (latticeDualEquiv P.basis P.independent).surjective ⟨ξ, hξ⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact (latticeDualEquiv P.basis P.independent n).property
  rw [hr]
  exact ⟨h.isClosed_range, h.toIsEmbedding.toIsInducing.isDiscrete_range⟩

theorem finite_modes_of_bounded {K : Set V} (hK : Bornology.IsBounded K) :
    {ξ : modes P | ξ.val ∈ K}.Finite := by
  have h := Metric.finite_isBounded_inter_isClosed (modes_closed_discrete P).2 hK
    (modes_closed_discrete P).1
  exact (h.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    fun ξ hξ => ⟨hξ, ξ.property⟩

theorem diffraction_locally_finite : IsLocallyFiniteMeasure (diffraction P) := by
  let := countable_modes P
  constructor
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  rw [diffraction, Measure.sum_apply _ measurableSet_ball]
  let s := (finite_modes_of_bounded P (Metric.isBounded_ball (x := x) (r := 1))).toFinset
  rw [tsum_eq_sum (s := s)]
  · apply ENNReal.sum_lt_top.mpr
    intro ξ _
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball]
    rw [Set.indicator]
    split_ifs <;> simp
  · intro ξ hξ
    have hn : ξ.val ∉ Metric.ball x 1 := fun h => hξ (Set.Finite.mem_toFinset _ |>.mpr h)
    simp [Measure.dirac_apply' _ measurableSet_ball, hn]

namespace Cell

/-- Cycle phase with the sign of the distributional Fourier transform. -/
def phase (x ξ : V) : ℂ := Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

theorem norm_phase (x ξ : V) : ‖phase x ξ‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem phase_sub (x a ξ : V) :
    phase (x - a) ξ = phase x ξ * conj (phase a ξ) := by
  unfold phase
  rw [inner_sub_left, Complex.ofReal_sub, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

/-- Reflection preserves the integer inner-product conditions. -/
def negModes : modes P ≃ modes P :=
  let n : modes P → modes P := fun ξ => ⟨-ξ.val, fun i => by
    obtain ⟨m, hm⟩ := ξ.property i
    exact ⟨-m, by rw [inner_neg_left, hm, Int.cast_neg]⟩⟩
  let h : Function.Involutive n := fun ξ => Subtype.ext (neg_neg ξ.val)
  ⟨n, n, h, h⟩

theorem summable_phase (f : 𝓢(V, ℂ)) (x : V) :
    Summable fun ξ : modes P => phase x ξ * f ξ := by
  apply Summable.of_norm
  simp only [norm_mul, norm_phase, one_mul]
  exact summable_latticeDual_norm_schwartz P.basis P.independent f

/-- Testing the Fourier transform of a single coset, reindexing after Fourier inversion. -/
theorem poisson_translate (f : 𝓢(V, ℂ)) (x : V) :
    (∑' n, (𝓕 f) (x + latticeShift P.basis n)) =
      (volume.real (latticeFundDomain P.basis) : ℂ)⁻¹ *
        ∑' ξ : modes P, phase x ξ * f ξ := by
  have hff (y : V) : (𝓕 (𝓕 f)) (-y) = f y := by
    change (𝓕⁻ (𝓕 f) : 𝓢(V, ℂ)) y = f y
    rw [fourierInv_fourier_eq]
  rw [poisson_lattice_schwartz P.basis P.independent, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  change (∑' ξ : modes P, Complex.exp (2 * π * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ)) *
    (𝓕 (𝓕 f)) ξ.val) = _
  rw [← (negModes P).tsum_eq]
  refine tsum_congr fun ξ => ?_
  change Complex.exp (2 * π * Complex.I * (⟪x, -ξ.val⟫_ℝ : ℂ)) * (𝓕 (𝓕 f)) (-ξ.val) = _
  rw [hff, inner_neg_right, Complex.ofReal_neg]
  simp only [phase, mul_neg, neg_mul]

/-- The unnormalized coefficient is the sum of the phases, also for an empty list. -/
theorem sum_phase (ξ : V) :
    ∑ i, phase (P.motif i) ξ = (P.size : ℂ) * amplitude P ξ := by
  change _ = (P.size : ℂ) * ((P.size : ℂ)⁻¹ * ∑ i, phase (P.motif i) ξ)
  by_cases h : P.size = 0
  · have : IsEmpty (Fin P.size) := by rw [h]; infer_instance
    simp
  · rw [mul_inv_cancel_left₀ (by exact_mod_cast h : (P.size : ℂ) ≠ 0)]

include P in
theorem summable_sites_shift (f : 𝓢(V, ℂ)) (a : V) :
    Summable fun j : X.Site => f (X.pos j - a) := by
  rw [← P.label.summable_iff]
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun i => ?_, (hasSum_fintype _).summable⟩
  simp only [Function.comp_apply, P.sites, add_sub_right_comm]
  exact summable_lattice_norm_schwartz P.basis P.independent f (P.motif i - a)

/-- Poisson pairing for the whole configuration after shifting the origin by `a`.
The sum is over occurrences, even if motif points coincide. -/
theorem hasSum_shift (f : 𝓢(V, ℂ)) (a : V) :
    HasSum (fun j : X.Site => (𝓕 f) (X.pos j - a))
      (((P.size : ℂ) / (volume.real (latticeFundDomain P.basis) : ℂ)) *
        ∑' ξ : modes P, amplitude P ξ * conj (phase a ξ) * f ξ) := by
  have h := summable_sites_shift P (𝓕 f) a
  apply h.hasSum_iff.mpr
  have hprod : Summable fun c => (𝓕 f) (X.pos (P.label c) - a) := P.label.summable_iff.mpr h
  rw [← P.label.tsum_eq, hprod.tsum_prod, tsum_fintype]
  simp only [P.sites, add_sub_right_comm, poisson_translate]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum
    (f := fun i (ξ : modes P) => phase (P.motif i - a) ξ * f ξ)
    (fun i _ => summable_phase P f (P.motif i - a))]
  simp_rw [phase_sub, ← Finset.sum_mul, sum_phase, mul_assoc]
  rw [tsum_mul_left, div_eq_mul_inv]
  ring

end Cell

/-- The distributional Fourier transform is the mean phase on the reciprocal
lattice times the number of occurrences per unit volume. -/
theorem hasSum_cell (f : 𝓢(V, ℂ)) :
    HasSum (fun j : X.Site => (𝓕 f) (X.pos j))
      (((P.size : ℂ) / (volume.real (latticeFundDomain P.basis) : ℂ)) *
        ∑' ξ : modes P, amplitude P ξ * f ξ) := by
  simpa [Cell.phase] using Cell.hasSum_shift P f 0

/-- A smooth test supported near a single mode detects its coefficient. -/
theorem mem_spectrum_of_amplitude_ne_zero (ξ : modes P) (ha : amplitude P ξ ≠ 0) :
    ξ.val ∈ spectrum X := by
  rintro ⟨U, hU, hξ, hz⟩
  obtain ⟨O, hO, hsingle⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp (modes_closed_discrete P).2 ξ.val ξ.property
  have ho : ξ.val ∈ O := (show ξ.val ∈ O ∩ modes P by rw [hsingle]; simp).1
  obtain ⟨g, hg, hc, hd, _, hgξ⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((hU.inter hO).mem_nhds (show ξ.val ∈ U ∩ O from ⟨hξ, ho⟩))
  have hc' : HasCompactSupport (Complex.ofReal ∘ g) := hc.comp_left Complex.ofReal_zero
  let f : 𝓢(V, ℂ) := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
  have hs : tsupport f ⊆ U ∩ O := (tsupport_comp_subset Complex.ofReal_zero g).trans hg
  have hf : f ξ = 1 := by
    change (g ξ : ℂ) = 1
    rw [hgξ, Complex.ofReal_one]
  have hzero (η : modes P) (hne : η ≠ ξ) : amplitude P η * f η = 0 := by
    suffices h : f η = 0 by rw [h, mul_zero]
    by_contra hn
    have hm : η.val ∈ O ∩ modes P :=
      ⟨(hs (subset_tsupport f (show η.val ∈ Function.support f from hn))).2, η.property⟩
    rw [hsingle] at hm
    exact hne (Subtype.ext hm)
  have he := (hasSum_cell P f).unique (hz f hc' (hs.trans Set.inter_subset_left))
  rw [tsum_eq_single ξ hzero, hf, mul_one] at he
  have hn : (P.size : ℂ) ≠ 0 := fun h => ha (by simp [amplitude, h])
  have hv := volume_real_latticeFundDomain_pos P.basis P.independent
  exact mul_ne_zero (div_ne_zero hn (Complex.ofReal_ne_zero.mpr hv.ne')) ha he

/-- The spectrum consists of the reciprocal modes with nonvanishing mean phase. -/
theorem spectrum_eq_nonzero_modes :
    spectrum X = {ξ | ξ ∈ modes P ∧ amplitude P ξ ≠ 0} := by
  let S := {ξ | ξ ∈ modes P ∧ amplitude P ξ ≠ 0}
  have hc : IsClosed S := isClosed_of_subset_discrete_closed (fun _ h => h.1)
    (modes_closed_discrete P).2 (modes_closed_discrete P).1
  ext x
  constructor
  · intro hx
    by_contra hn
    refine hx ⟨Sᶜ, hc.isOpen_compl, hn, ?_⟩
    intro f _ hs
    have hz (ξ : modes P) : amplitude P ξ * f ξ = 0 := by
      by_cases ha : amplitude P ξ = 0
      · exact mul_eq_zero_of_left ha _
      · have hf : f ξ = 0 := by
          by_contra hf
          exact hs (subset_tsupport f (show ξ.val ∈ Function.support f from hf)) ⟨ξ.property, ha⟩
        exact mul_eq_zero_of_right _ hf
    simpa only [hz, tsum_zero, mul_zero] using hasSum_cell P f
  · exact fun hx => mem_spectrum_of_amplitude_ne_zero P ⟨x, hx.1⟩ hx.2

theorem diffraction_on_spectrum : OnSpectrum X (diffraction P) := by
  let := countable_modes P
  rw [OnSpectrum, diffraction, Measure.sum_apply_of_countable]
  refine tsum_eq_zero_iff.mpr fun ξ => ?_
  by_cases h : amplitude P ξ = 0
  · simp [h]
  · simp [Measure.dirac_apply, mem_spectrum_of_amplitude_ne_zero P ξ h]

theorem cell_support : CellSupport :=
  fun _ P _ => ⟨diffraction_locally_finite P, diffraction_on_spectrum P⟩

/-- A reciprocal mode has mass equal to the squared norm of its amplitude. -/
theorem diffraction_singleton {ξ : V} (hξ : ξ ∈ modes P) :
    diffraction P {ξ} = ENNReal.ofReal (‖amplitude P ξ‖ ^ 2) := by
  let := countable_modes P
  rw [diffraction, Measure.sum_apply_of_countable, tsum_eq_single (⟨ξ, hξ⟩ : modes P)]
  · simp
  · intro η hη
    have h : η.val ≠ ξ := fun he => hη (Subtype.ext he)
    simp [h]

theorem diffraction_zero (h : P.size ≠ 0) : diffraction P {0} = 1 := by
  have hzero : (0 : V) ∈ modes P := fun _ => ⟨0, by simp⟩
  have hn : (P.size : ℂ) ≠ 0 := by exact_mod_cast h
  rw [diffraction_singleton P hzero]
  simp [amplitude, inv_mul_cancel₀ hn]

/-- For a periodic counting measure, the Fourier and diffraction supports agree. -/
theorem support_diffraction : (diffraction P).support = spectrum X := by
  refine Set.Subset.antisymm
    (Measure.support_subset_of_isClosed (spectrum_closed X) (diffraction_on_spectrum P)) ?_
  rw [spectrum_eq_nonzero_modes P]
  intro ξ hξ
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  rw [diffraction_singleton P hξ.1]
  exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hξ.2))

/-- Averaging over the motif gives an amplitude in the unit disk. -/
theorem norm_amplitude_le_one (ξ : V) : ‖amplitude P ξ‖ ≤ 1 := by
  change ‖(P.size : ℂ)⁻¹ * ∑ i, Cell.phase (P.motif i) ξ‖ ≤ 1
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ i, Cell.phase (P.motif i) ξ‖ ≤ (P.size : ℝ) := by
    simpa [Cell.norm_phase] using
      norm_sum_le (Finset.univ : Finset (Fin P.size)) (fun i => Cell.phase (P.motif i) ξ)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (P.size : ℝ)⁻¹)).trans ?_
  by_cases hz : (P.size : ℝ) = 0
  · simp [hz]
  · exact (inv_mul_cancel₀ hz).le

theorem integrable_diffraction (f : 𝓢(V, ℂ)) : Integrable (⇑f) (diffraction P) := by
  let := countable_modes P
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ξ => ?_)
    (summable_latticeDual_norm_schwartz P.basis P.independent f)
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_amplitude_le_one P _))

theorem integral_diffraction (f : 𝓢(V, ℂ)) :
    (∫ ξ, f ξ ∂diffraction P) =
      ∑' ξ : modes P, (‖amplitude P ξ‖ ^ 2 : ℝ) • f ξ := by
  let := countable_modes P
  rw [diffraction, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

namespace Cell

include P in
theorem integrable_shift (f : 𝓢(V, ℂ)) (a : V) :
    Integrable (⇑f) (Measure.sum fun j : X.Site => Measure.dirac (X.pos j - a)) := by
  let := X.countable
  apply integrable_sum_measure (fun _ => integrable_dirac (by simp))
  simpa only [integral_dirac] using (summable_sites_shift P f a).norm

end Cell

theorem integrable_rows (f : 𝓢(V, ℂ)) : Integrable (⇑f) (rows P) := by
  by_cases h : P.size = 0
  · have : IsEmpty (Fin P.size) := by rw [h]; infer_instance
    simp [rows]
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (by exact_mod_cast h))
    exact integrable_finsetSum_measure.mpr fun i _ => Cell.integrable_shift P f (P.motif i)

/-- A Schwartz test on the full rows includes all self terms. -/
theorem integral_rows (f : 𝓢(V, ℂ)) :
    (∫ x, f x ∂rows P) =
      (P.size : ℂ)⁻¹ * ∑ i, ∑' j, f (X.pos j - P.motif i) := by
  rw [rows, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => Cell.integrable_shift P f (P.motif i))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sum_measure (Cell.integrable_shift P f (P.motif i))]
  simp only [integral_dirac]

namespace Cell

theorem summable_shift_series (f : 𝓢(V, ℂ)) (a : V) :
    Summable fun ξ : modes P => amplitude P ξ * conj (phase a ξ) * f ξ := by
  refine Summable.of_norm_bounded
    (summable_latticeDual_norm_schwartz P.basis P.independent f) (fun ξ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_phase, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_amplitude_le_one P _)

/-- The second motif average contributes the conjugate mean phase. -/
theorem average_phase (ξ : V) (z : ℂ) :
    (P.size : ℂ)⁻¹ * (∑ i, amplitude P ξ * conj (phase (P.motif i) ξ) * z) =
      (‖amplitude P ξ‖ ^ 2 : ℝ) • z := by
  have hc : conj (amplitude P ξ) =
      (P.size : ℂ)⁻¹ * ∑ i, conj (phase (P.motif i) ξ) := by
    simp only [amplitude, phase, map_mul, map_inv₀, map_natCast, map_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Complex.real_smul, Complex.ofReal_pow,
    ← Complex.mul_conj', hc]
  ring

end Cell

/-- Poisson summation for the row measure. The coefficient is the motif size
divided by the volume of a fundamental cell. -/
theorem integral_rows_fourier (f : 𝓢(V, ℂ)) :
    (∫ x, (𝓕 f) x ∂rows P) =
      (((P.size : ℝ) / volume.real (latticeFundDomain P.basis) : ℝ) : ℂ) *
        ∫ ξ, f ξ ∂diffraction P := by
  rw [integral_rows, integral_diffraction, Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [(Cell.hasSum_shift P f _).tsum_eq]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum
    (f := fun i (ξ : modes P) =>
      amplitude P ξ * conj (Cell.phase (P.motif i) ξ) * f ξ)
    (fun i _ => Cell.summable_shift_series P f (P.motif i)), mul_left_comm, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun ξ => Cell.average_phase P ξ (f ξ)

/-- Periodic pair measures in the half-density normalization. -/
theorem fourierPair_of_ratio
    (hd : (P.size : ℝ) / volume.real (latticeFundDomain P.basis) = 1 / 2) :
    FourierPair (rows P) (diffraction P) := by
  intro f
  refine ⟨integrable_rows P (𝓕 f), integrable_diffraction P f, ?_⟩
  rw [integral_rows_fourier, hd]
  norm_num

end Annular
