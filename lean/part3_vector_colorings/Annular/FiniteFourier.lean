-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier partners of finite window pair measures

The squared modulus of the sum of negative cycle characters expands over ordered
pairs of labels, including the diagonal. The factor of two in the density accounts
for the normalization in `FourierPair`.
-/

@[expose] public section
noncomputable section

namespace Annular
open FourierGaps MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ENNReal

namespace FiniteFourier

variable {ι : Type*}

section Counting

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [NormedAddCommGroup E]

/-- A finite list of labeled point masses integrates every normed group valued function. -/
theorem integrable_sum_dirac (s : Finset ι) (p : ι → α) (g : α → E) :
    Integrable g (∑ i ∈ s, Measure.dirac (p i)) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Repeated points are counted once for each label. -/
theorem integral_sum_dirac (s : Finset ι) (p : ι → α) (g : α → E) :
    (∫ x, g x ∂(∑ i ∈ s, Measure.dirac (p i))) = ∑ i ∈ s, g (p i) := by
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp_rw [integral_dirac]

end Counting

section Window

variable {E : Type*} [NormedAddCommGroup E]

/-- In an empty window the sum of point masses is zero even before scaling. -/
theorem integrable_framePairs (X : Config) (r : ℝ) (g : V → E) :
    Integrable g (framePairs X r) := by
  by_cases h : (X.window r).Nonempty
  · apply Integrable.smul_measure
    · exact integrable_finsetSum_measure.mpr fun _ _ => integrable_sum_dirac _ _ _
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr h.card_pos.ne')
  · simp [framePairs, Finset.not_nonempty_iff_eq_empty.mp h]

/-- The normalized ordered difference sum, valid also when the cardinality is zero. -/
theorem integral_framePairs [NormedSpace ℝ E] [CompleteSpace E]
    (X : Config) (r : ℝ) (g : V → E) :
    (∫ x, g x ∂framePairs X r) = ((X.window r).card : ℝ)⁻¹ •
      ∑ i ∈ X.window r, ∑ j ∈ X.window r, g (X.pos j - X.pos i) := by
  rw [framePairs, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ => integrable_sum_dirac _ _ _)]
  simp_rw [integral_sum_dirac]

end Window

variable (s : Finset ι) (p : ι → V)

/-- Lebesgue density of the Fourier partner. Real division gives zero for an empty sum. -/
def density (ξ : V) : ℝ :=
  2 / (s.card : ℝ) * ‖∑ i ∈ s, (𝐞 (-⟪ξ, p i⟫_ℝ) : ℂ)‖ ^ 2

theorem density_nonneg (ξ : V) : 0 ≤ density s p ξ := by
  unfold density
  positivity

theorem continuous_density : Continuous (density s p) := by
  unfold density
  fun_prop

/-- Conjugating the first factor gives the difference in the order used by `framePairs`. -/
theorem norm_sum_sq (ξ : V) :
    (↑(‖∑ i ∈ s, (𝐞 (-⟪ξ, p i⟫_ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (𝐞 (-⟪ξ, p j - p i⟫_ℝ) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

theorem density_smul (ξ : V) (z : ℂ) :
    density s p ξ • z = (2 / (s.card : ℝ)) •
      ∑ i ∈ s, ∑ j ∈ s, 𝐞 (-⟪ξ, p j - p i⟫_ℝ) • z := by
  rw [density, mul_smul, Complex.real_smul (z := z), norm_sum_sq]
  simp only [Finset.sum_mul, Circle.smul_def, smul_eq_mul]

/-- The positive measure obtained from the finite character sum. -/
def partner : Measure V :=
  volume.withDensity fun ξ => ENNReal.ofReal (density s p ξ)

theorem partner_locallyFinite : IsLocallyFiniteMeasure (partner s p) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_density s p)

variable {f : V → ℂ}

/-- Each summand of the expanded density times the test is integrable. -/
theorem integrable_partner (hf : Integrable f) : Integrable f (partner s p) := by
  rw [partner, integrable_withDensity_iff_integrable_smul'
    (continuous_density s p).measurable.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg s p _), density_smul]
  apply Integrable.fun_smul
  exact integrable_finsetSum s fun _ _ => integrable_finsetSum s fun _ _ =>
    (Real.fourierIntegral_convergent_iff _).mpr hf

/-- Integrate the expansion term by term using the cycle Fourier transform. -/
theorem integral_partner (hf : Integrable f) :
    (∫ ξ, f ξ ∂partner s p) = (2 / (s.card : ℝ)) •
      ∑ i ∈ s, ∑ j ∈ s, 𝓕 f (p j - p i) := by
  rw [partner, integral_withDensity_eq_integral_toReal_smul
    (continuous_density s p).measurable.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg s p _), density_smul]
  rw [integral_smul, integral_finsetSum s]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_finsetSum s]
    · simp_rw [Real.fourier_eq]
    · exact fun _ _ => (Real.fourierIntegral_convergent_iff _).mpr hf
  · exact fun _ _ => integrable_finsetSum s fun _ _ =>
      (Real.fourierIntegral_convergent_iff _).mpr hf

/-- The explicit absolutely continuous partner works for every centered window. -/
theorem fourierPair_partner (X : Config) (r : ℝ) :
    FourierPair (framePairs X r) (partner (X.window r) X.pos) := by
  intro f
  refine ⟨integrable_framePairs X r _, integrable_partner _ _ f.integrable, ?_⟩
  rw [integral_framePairs, integral_partner _ _ f.integrable, SchwartzMap.fourier_coe]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

end FiniteFourier

/-- Every finite window has a positive Fourier partner, including the empty window. -/
theorem framePairs_fourier (X : Config) (r : ℝ) : ∃ η, FourierPair (framePairs X r) η :=
  ⟨_, FiniteFourier.fourierPair_partner X r⟩

end Annular
