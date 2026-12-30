-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Estimate
public import Annular.VerticalLattice

/-!
# Gaussian discrepancy and the reciprocal checkerboard

Poisson summation compares the full physical rows and the full reciprocal
measures. Both physical energies omit one diagonal term. Both reciprocal
measures have mass one at the origin.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps Real MeasureTheory FourierTransform
open scoped Classical ENNReal SchwartzMap Matrix

namespace Gaussian

theorem lattice_integrable {L : Set V} [Countable L] {E : Type*} [NormedAddCommGroup E]
    {f : V → E}
    (hf : Summable fun v : L => ‖f v.val‖) :
    Integrable f (latticeMeasure L) := by
  unfold latticeMeasure
  refine integrable_sum_measure (fun _ => integrable_dirac (by simp)) ?_
  simpa only [integral_dirac] using hf

theorem lattice_integral {L : Set V} [Countable L] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : V → E} (hi : Integrable f (latticeMeasure L)) :
    (∫ x, f x ∂latticeMeasure L) = ∑' v : L, f v.val := by
  rw [latticeMeasure, integral_sum_measure hi]
  simp only [integral_dirac]

/-- Pull a Schwartz function back along the reciprocal parametrization. -/
theorem summable_dual_norm (f : 𝓢(V, ℂ)) :
    Summable fun v : dualD4 => ‖f v.val‖ := by
  let A : V →L[ℝ] V := (1 / √2 : ℝ) • Q0Mat.toEuclideanLin.toContinuousLinearMap
  have hb : ∀ x : V, ‖x‖ ≤ √2 * (1 + ‖A x‖) ^ 1 := by
    intro x
    have hn : ‖Q0Mat.toEuclideanLin x‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Q0Mat_norm_sq_q x)
    change ‖x‖ ≤ √2 * (1 + ‖(1 / √2 : ℝ) • Q0Mat.toEuclideanLin x‖) ^ 1
    rw [pow_one, norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_add,
      ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  rw [← Vertical.reciprocal.summable_iff]
  exact summable_D4_norm_schwartz
    (SchwartzMap.compCLM ℂ A.hasTemperateGrowth ⟨1, √2, hb⟩ f)

/-- The full reciprocal integral can also be evaluated on the two vertical
families, with the origin in the checkerboard summand. -/
theorem dual_integral_split (f : 𝓢(V, ℂ)) :
    (∫ x, f x ∂latticeMeasure dualD4) =
      (∑' v : D4, f v.val) + ∑' v : other, f v.val := by
  let := Vertical.countable_dual
  have hs := summable_dual_norm f
  rw [lattice_integral (lattice_integrable hs)]
  exact Vertical.split_sum f (Summable.of_norm hs)

/-- Poisson summation in the same convention as the periodic row identity. -/
theorem reference_pair : FourierPair (latticeMeasure D4) (latticeMeasure dualD4) := by
  let := Vertical.countable_d4
  let := Vertical.countable_dual
  intro f
  have hσ := lattice_integrable (summable_D4_norm_schwartz (𝓕 f))
  have hη := lattice_integrable (summable_dual_norm f)
  refine ⟨hσ, hη, ?_⟩
  rw [lattice_integral hσ, lattice_integral hη]
  let e : D4 ≃ D4 := {
    toFun := fun v => ⟨-v.val, d4_neg_mem v.property⟩
    invFun := fun v => ⟨-v.val, d4_neg_mem v.property⟩
    left_inv := fun v => Subtype.ext (neg_neg _)
    right_inv := fun v => Subtype.ext (neg_neg _) }
  rw [← e.tsum_eq]
  change (∑' v : D4, (𝓕⁻ f) v.val) = _
  rw [Vertical.poisson, fourier_fourierInv_eq]

theorem reference_atom : latticeMeasure dualD4 {0} = 1 := by
  let := Vertical.countable_dual
  let o : dualD4 := ⟨0, Vertical.d4_subset d4_zero_mem⟩
  rw [latticeMeasure, Measure.sum_apply_of_countable, tsum_eq_single o]
  · simp [o]
  · intro v hv
    have h : v.val ≠ 0 := fun he => hv (Subtype.ext he)
    simp [h]

/-- Removing the origin from the physical sum gives the reference energy. -/
theorem reference_physical {a : ℝ} (ha : 0 < a) :
    (checkerboard.energy a).toReal =
      (∫ x, exp (-a * ‖x‖ ^ 2) ∂latticeMeasure D4) - 1 := by
  let := Vertical.countable_d4
  have hs : Summable (fun v : D4 => exp (-a * ‖v.val‖ ^ 2)) := by
    simpa using summable_D4_poly_exp a ha 0 0
  have hi := lattice_integrable (f := fun x : V => exp (-a * ‖x‖ ^ 2)) hs.norm
  have hu : D4Nonzero ∪ {0} = D4 := by
    ext x
    by_cases hx : x = 0
    · simp [hx, d4_zero_mem]
    · simp [D4Nonzero, hx]
  have hd : Disjoint D4Nonzero {0} := Set.disjoint_singleton_right.mpr fun h => h.2 rfl
  have hsum := Summable.tsum_union_of_disjoint (f := fun x : V => exp (-a * ‖x‖ ^ 2))
    hd (summable_D4Nonzero_exp a ha) (hasSum_fintype _).summable
  rw [hu, tsum_singleton (0 : V) (fun x : V => exp (-a * ‖x‖ ^ 2))] at hsum
  have hn : 0 ≤ energyD4 a := tsum_nonneg fun _ => (exp_pos _).le
  rw [reference_energy a ha, reference, ENNReal.toReal_ofReal hn, lattice_integral hi, hsum]
  simp [energyD4]

/-- For a full Fourier pair, the normalized energy including the diagonal
equals half the integral of the radial test including the zero mode. -/
theorem full_formula {σ η : Measure V} (hp : FourierPair σ η) {a : ℝ} (ha : 0 < a) :
    Integrable (radialTest (gaussian (scale a))) η ∧
    factor a * (∫ x, exp (-a * ‖x‖ ^ 2) ∂σ) =
      (∫ x, radialTest (gaussian (scale a)) x ∂η) / 2 := by
  have hT := scale_pos ha
  obtain ⟨_, hi, he⟩ := hp (gaussianSchwartz (scale a) hT)
  have h₁ : π / scale a = a / π := by unfold scale; field_simp
  have h₂ : π ^ 2 / scale a = a := by unfold scale; field_simp
  have hk : radialTest (gaussian (scale a)) =
      fun x : V => exp (scale a) / scale a * exp (-scale a * ‖x‖ ^ 2) := by
    funext x
    unfold radialTest gaussian
    rw [div_mul_eq_mul_div, ← exp_add]
    ring_nf
  rw [hk]
  constructor
  · have hr : Integrable (fun x : V => exp (-scale a * ‖x‖ ^ 2)) η := hi.re
    exact hr.const_mul _
  · simp only [fourier_gaussianSchwartz, gaussianSchwartz_apply, h₁, h₂,
      integral_complex_ofReal, integral_const_mul] at he
    have hreal : (a / π) ^ 2 * (∫ x, exp (-a * ‖x‖ ^ 2) ∂σ) =
        1 / 2 * ∫ x, exp (-scale a * ‖x‖ ^ 2) ∂η := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using he
    rw [integral_const_mul, factor, mul_right_comm, hreal]
    ring

/-- Splitting off the origin is valid for the integrable full test. -/
theorem integral_away {η : Measure V} {f : V → ℝ} (hi : Integrable f η) (h : η {0} = 1) :
    (∫ x, f x ∂away η) = (∫ x, f x ∂η) - f 0 := by
  have he := integral_add_compl (measurableSet_singleton (0 : V)) hi
  rw [integral_singleton, measureReal_def, h, ENNReal.toReal_one, one_smul] at he
  exact eq_sub_of_add_eq' he

end Gaussian

/-- The squared length of a nonzero reciprocal vector is a positive integer. -/
theorem reference_modes : ReferenceModes := by
  let := Vertical.countable_dual
  unfold ReferenceModes away
  rw [ae_restrict_iff' (measurableSet_singleton _).compl, Measure.ae_sum_iff]
  intro v
  rw [ae_dirac_eq, Filter.eventually_pure]
  intro hv
  obtain ⟨w, rfl⟩ := Vertical.reciprocal.surjective v
  obtain ⟨n, hn⟩ := d4_norm_sq_even _ w.property
  have he : ‖(Vertical.reciprocal w).val‖ ^ 2 = (n : ℝ) := by
    rw [Vertical.reciprocal_norm, div_pow, sq_sqrt (by norm_num), hn]
    ring
  have hp : (0 : ℝ) < n := he ▸ sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact ⟨n, Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne'), he⟩

/-- Subtract the full identities, cancelling the two diagonal terms and
the contributions of the two reciprocal atoms at the origin. -/
theorem gaussian_formula : GaussianFormula := by
  intro a ha X P hd
  have hp := periodic_pair P hd
  obtain ⟨hi, he⟩ := Gaussian.full_formula hp.transform ha
  obtain ⟨hiD, heD⟩ := Gaussian.full_formula Gaussian.reference_pair ha
  refine ⟨hi.mono_measure Measure.restrict_le_self, ?_⟩
  rw [delta, periodic_energy_toReal P hd ha, Gaussian.reference_physical ha,
    sub_sub_sub_cancel_right, mul_sub, he, heD, discrepancy,
    Gaussian.integral_away hi hp.atom, ← Gaussian.latticeMeasure.eq_def dualD4,
    Gaussian.integral_away hiD Gaussian.reference_atom]
  ring

end Annular
