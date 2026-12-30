-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights
import Annular.BochnerBase
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The probability representation of admissible weights

Mathlib's characteristic functions use angular frequencies. Applying Bochner's theorem
to the kernel at the argument `(2 * π)⁻¹ • t` gives a measure in cycles per unit length.
Reflection preserves this measure by uniqueness of characteristic functions. For such
a measure the characteristic function is real, so either sign of the exponent gives
the same cosine integral.
-/

@[expose] public section
noncomputable section

namespace Annular
open MeasureTheory Bochner
open scoped ComplexOrder InnerProductSpace Real

open scoped MatrixOrder in
/-- Real test vectors suffice for the restriction to the reals. For the other direction
we extend a factorization of the real matrix as a Gram matrix to the complex numbers. -/
private lemma posSemidef_ofReal_iff {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    refine .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_) fun c ↦ ?_
    · simpa [Complex.star_def] using h.isHermitian.apply i j
    · simpa only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.zero_le_real] using h.dotProduct_mulVec_nonneg (fun i ↦ (c i : ℂ))
  · intro h
    classical
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    convert Matrix.posSemidef_conjTranspose_mul_self (B.map Complex.ofReal) using 1
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply]

/-- The finite kernel tests also allow repeated points and arbitrary finite index types. -/
private lemma positiveKernel_iff (m : V → ℝ) :
    PositiveKernel m ↔ IsPositiveDefinite (fun x ↦ (m x : ℂ)) := by
  constructor
  · intro h n p
    exact (posSemidef_ofReal_iff _).2 (h _ p)
  · intro h ι _ p
    exact (posSemidef_ofReal_iff _).1 (h.posSemidef p)

private lemma charFun_map_neg (μ : Measure V) (t : V) :
    charFun (μ.map fun y ↦ -y) t = charFun μ (-t) := by
  simpa only [neg_one_smul] using charFun_map_smul (μ := μ) (-1) t

/-- For an even measure the imaginary part vanishes. Taking the real part inside the
integral gives the cosine formula with frequencies in cycles per unit length. -/
private lemma charFun_eq_cosine {μ : Measure V} [IsFiniteMeasure μ]
    (hs : μ.map (fun y ↦ -y) = μ) (x : V) :
    charFun μ ((2 * π) • x) = Complex.ofReal (∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ) := by
  have hreal (t : V) : ((charFun μ t).re : ℂ) = charFun μ t := by
    rw [← Complex.conj_eq_iff_re, ← charFun_neg, ← charFun_map_neg, hs]
  rw [← hreal]
  apply congrArg Complex.ofReal
  have hi : Integrable (fun y ↦ Complex.exp (⟪y, (2 * π) • x⟫_ℝ * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ ?_)
    simp
  calc
    _ = ∫ y, (Complex.exp (⟪y, (2 * π) • x⟫_ℝ * Complex.I)).re ∂μ := (integral_re hi).symm
    _ = _ := by
      congr 1 with y
      rw [Complex.exp_ofReal_mul_I_re, real_inner_smul_right, real_inner_comm x]

/-- A weight is admissible precisely when it has values in the unit interval and its
kernel is the cosine transform of an even probability measure. -/
theorem admissible_iff_probability (h : V → ℝ) : Admissible h ↔ ByProbability h := by
  constructor
  · intro hh
    let φ : V → ℂ := fun t ↦ kernel h ((2 * π)⁻¹ • t)
    have hc : Continuous φ := by
      have := hh.cont
      unfold φ kernel
      fun_prop
    have hpd : IsPositiveDefinite φ :=
      ((positiveKernel_iff _).1 hh.pd).comp_addMonoidHom
        (DistribSMul.toAddMonoidHom V (2 * π)⁻¹)
    obtain ⟨ν, hν⟩ := (isPositiveDefinite_iff_exists_charFun_eq hc).1 hpd
    let μ := (ν : Measure V)
    have heq (t : V) : charFun μ t = (kernel h ((2 * π)⁻¹ • t) : ℂ) := congrFun hν t
    have hp : IsProbabilityMeasure μ := by
      apply isProbabilityMeasure_iff_real.2
      apply Complex.ofReal_eq_one.mp
      rw [← charFun_zero, heq, smul_zero]
      norm_num [kernel, hh.zero]
    have hs : μ.map (fun y ↦ -y) = μ := by
      refine Measure.ext_of_charFun (funext fun t ↦ ?_)
      rw [charFun_map_neg, heq, heq, smul_neg]
      simp only [kernel, hh.even]
    refine ⟨hh.bounds, μ, hp, hs, fun x ↦ Complex.ofReal_inj.mp ?_⟩
    rw [← charFun_eq_cosine hs, heq, inv_smul_smul₀ (by positivity)]
  · rintro ⟨hb, μ, hp, hs, hμ⟩
    have heq (x : V) : charFun μ ((2 * π) • x) = (kernel h x : ℂ) := by
      rw [charFun_eq_cosine hs, hμ x]
    have hrep (x : V) : h x = (1 + 3 * (charFun μ ((2 * π) • x)).re) / 4 := by
      rw [heq, Complex.ofReal_re, kernel]
      ring
    refine ⟨?_, ?_, ?_, hb, ?_⟩
    · rw [funext hrep]
      fun_prop
    · rw [hrep]
      norm_num
    · intro x
      rw [hrep, hrep x, smul_neg, charFun_neg, Complex.conj_re]
    · apply (positiveKernel_iff _).2
      simp_rw [← heq]
      exact (isPositiveDefinite_charFun μ).comp_addMonoidHom
        (DistribSMul.toAddMonoidHom V (2 * π))

end Annular
