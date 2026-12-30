-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Cells
public import Annular.PeriodicCounting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Parseval on a period cell

The period matrix takes uniform measure on the half-open unit cube to
normalized volume on the cell. In these coordinates the reciprocal characters
are products of integer characters on the unit interval.
-/

@[expose] public section
noncomputable section

namespace Annular.Cell

open FourierGaps D4GaussianOptimality MeasureTheory Real
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

variable {X : Config} (P : Presentation X)

/-- Uniform translation in the period cell. -/
def law : Measure V :=
  ENNReal.ofReal (volume.real (latticeFundDomain P.basis))⁻¹ •
    volume.restrict (latticeFundDomain P.basis)

theorem integrable_law_iff {f : V → ℝ} :
    Integrable f (law P) ↔ IntegrableOn f (latticeFundDomain P.basis) volume :=
  integrable_smul_measure (ENNReal.ofReal_pos.mpr
    (inv_pos.mpr (volume_real_latticeFundDomain_pos _ P.independent))).ne' ENNReal.ofReal_ne_top

theorem mean_eq_integral (φ : Config → ℝ) :
    P.mean φ = ∫ t, φ (X.translate t) ∂law P := by
  rw [law, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  rfl

private def cube : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun _ => Set.Ico 0 1

private def cellMap (u : Fin 4 → ℝ) : V :=
  latticeLinearEquiv P.basis P.independent (WithLp.toLp 2 u)

private theorem measurable_cellMap : Measurable (cellMap P) :=
  (latticeLinearEquiv P.basis P.independent).continuous.measurable.comp
    (PiLp.volume_preserving_toLp (Fin 4)).measurable

private theorem law_eq_map : law P = (volume.restrict cube).map (cellMap P) := by
  let A := latticeLinearEquiv P.basis P.independent
  have hpre : cellMap P ⁻¹' latticeFundDomain P.basis = cube := by
    ext u
    constructor
    · rintro ⟨t, ht, he⟩
      have h : WithLp.toLp 2 u = WithLp.toLp 2 t :=
        A.injective (he.trans (latticeLinearEquiv_apply _ P.independent (WithLp.toLp 2 t)).symm)
      have hu : u = t := congrArg WithLp.ofLp h
      exact hu.symm ▸ (show t ∈ cube from fun i _ => ht i)
    · intro hu
      exact ⟨u, fun i => hu i (Set.mem_univ i), latticeLinearEquiv_apply _ P.independent _⟩
  have hm : MeasurableSet (latticeFundDomain P.basis) := by
    simpa [Periodic.cell] using Periodic.measurableSet_cell P.basis P.independent 0
  have hmap : Measure.map (cellMap P) volume = Measure.map A volume := by
    change Measure.map (A ∘ WithLp.toLp 2) volume = Measure.map A volume
    rw [← Measure.map_map A.continuous.measurable
      (PiLp.volume_preserving_toLp (Fin 4)).measurable,
      (PiLp.volume_preserving_toLp (Fin 4)).map_eq]
  rw [← hpre, ← Measure.restrict_map (measurable_cellMap P) hm, hmap]
  unfold A
  rw [latticeLinearEquiv_map_volume, Measure.restrict_smul]
  rfl

instance law_probability : IsProbabilityMeasure (law P) where
  measure_univ := by
    rw [law_eq_map, Measure.map_apply (measurable_cellMap P) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, cube, Real.volume_pi_Ico]
    simp

private def character (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (2 * π * Complex.I) * (x : ℂ))

private theorem integral_character (k : ℤ) :
    (∫ x in Set.Ico (0 : ℝ) 1, character k x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [character, Measure.real_def]
  have hc : (k : ℂ) * (2 * π * Complex.I) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
        Complex.I_ne_zero)
  unfold character
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I, hk]

private theorem integral_cube (m : Fin 4 → ℤ) :
    (∫ u in cube, Complex.exp (2 * π * Complex.I *
      ((∑ i, u i * (m i : ℝ) : ℝ) : ℂ))) = if m = 0 then 1 else 0 := by
  have he (u : Fin 4 → ℝ) : Complex.exp (2 * π * Complex.I *
      ((∑ i, u i * (m i : ℝ) : ℝ) : ℂ)) = ∏ i, character (m i) (u i) := by
    unfold character
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  change (∫ u, ∏ i, character (m i) (u i) ∂(Measure.pi
    (fun _ : Fin 4 => (volume : Measure ℝ))).restrict cube) = _
  rw [cube, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i => character (m i))]
  simp_rw [integral_character]
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      exact hm (funext h)
    rw [ite_eq_right hm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem phase_product (t ξ η : V) :
    phase t ξ * conj (phase t η) =
      Complex.exp (2 * π * Complex.I * (⟪t, η - ξ⟫_ℝ : ℂ)) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_sub]
  ring

/-- Reciprocal characters are orthonormal for normalized cell volume. -/
theorem phase_orthogonality (ξ η : modes P) :
    (∫ t, phase t ξ * conj (phase t η) ∂law P) = if ξ = η then 1 else 0 := by
  let m : Fin 4 → ℤ := fun i => (η.property i).choose - (ξ.property i).choose
  let T := latticeTransposeEquiv P.basis P.independent
  have hm : T (η.val - ξ.val) = intVec m := by
    ext i
    change (latticeTransposeEquiv P.basis P.independent (η.val - ξ.val)) i = (m i : ℝ)
    rw [latticeTransposeEquiv_apply, inner_sub_left, (η.property i).choose_spec,
      (ξ.property i).choose_spec]
    exact (Int.cast_sub _ _).symm
  have hz : intVec 0 = 0 := by ext i; simp [intVec]
  have hm0 : m = 0 ↔ ξ = η := by
    rw [← intVec_injective.eq_iff, ← hm, hz, map_eq_zero_iff _ T.injective, sub_eq_zero]
    exact ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
  have hinner (u : Fin 4 → ℝ) :
      ⟪cellMap P u, η.val - ξ.val⟫_ℝ = ∑ i, u i * (m i : ℝ) := by
    unfold cellMap
    rw [latticeLinearEquiv_inner, hm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [intVec, dotProduct, mul_comm]
  have hc : Continuous (fun t : V =>
      Complex.exp (2 * π * Complex.I * (⟪t, η.val - ξ.val⟫_ℝ : ℂ))) := by fun_prop
  simp_rw [phase_product]
  rw [law_eq_map, integral_map (measurable_cellMap P).aemeasurable hc.aestronglyMeasurable]
  simp_rw [hinner]
  simp only [integral_cube, hm0]

/-- Parseval for a finite trigonometric polynomial on the cell. -/
theorem parseval (A : Finset (modes P)) (c : modes P → ℂ) :
    (∫ t, ‖∑ ξ ∈ A, c ξ * phase t ξ‖ ^ 2 ∂law P) = ∑ ξ ∈ A, ‖c ξ‖ ^ 2 := by
  let f (ξ η : modes P) (t : V) :=
    (c ξ * conj (c η)) * (phase t ξ * conj (phase t η))
  have he (t : V) : ((‖∑ ξ ∈ A, c ξ * phase t ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ξ ∈ A, ∑ η ∈ A, f ξ η t := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun η _ => ?_
    unfold f
    ring
  have hf (ξ η : modes P) : Integrable (f ξ η) (law P) := by
    apply Integrable.const_mul
    refine (integrable_const (μ := law P) (1 : ℝ)).mono' ?_ (.of_forall fun t => ?_)
    · exact (show Continuous (fun t => phase t ξ * conj (phase t η)) by
        unfold phase; fun_prop).aestronglyMeasurable
    · simp [norm_phase]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum A (fun i _ => integrable_finsetSum A (fun j _ => hf i j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum A (fun j _ => hf i j)]
  simp [f, integral_const_mul, phase_orthogonality, mul_ite, hi, Complex.mul_conj']

end Annular.Cell
