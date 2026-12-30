-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Core
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gram-Vector Box Interpolation and Hat-Kernel Fourier Transform

Shared unconditional foundation for Sections 1 and 2:
given any finite grid points `p : ι → E4` with `N`-scaled distinct differences having
`ℓ∞` norm at least `1`, nonnegative weights `w : ι → ℝ` with `∑ w_j² = 1`, and a real PSD
matrix `M` with unit diagonal and entries `≥ -1/3`, the weighted hat-kernel autocorrelation
`m(ξ) = ∑_{j,k} w_j w_k M_{jk} hatKernel(N • (ξ - p j + p k))` is the cycle Fourier transform
of an explicit even probability measure on `ℝ⁴` and satisfies `m(ξ) ≥ -1/3` everywhere.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-- Every real positive semidefinite matrix `M` on a finite type `ι` is the Gram matrix
of a family of vectors `u : ι → (ι → ℝ)`. -/
theorem posSemidef_gram_vectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ u : ι → (ι → ℝ), ∀ j k : ι, M j k = ∑ α : ι, u j α * u k α := by
  let U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hM.isHermitian.eigenvalues
  refine ⟨fun j α => U j α * Real.sqrt (ev α), fun j k => ?_⟩
  have hspec := hM.isHermitian.spectral_theorem
  have hM_eq : M = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
  have hjk := congrFun (congrFun hM_eq j) k
  rw [hjk]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hnn : 0 ≤ ev α := Matrix.PosSemidef.eigenvalues_nonneg hM α
  calc U j α * ev α * U k α
      = U j α * (Real.sqrt (ev α) * Real.sqrt (ev α)) * U k α := by rw [Real.mul_self_sqrt hnn]
    _ = U j α * Real.sqrt (ev α) * (U k α * Real.sqrt (ev α)) := by ring

/-- 1D sinc² probability density `g(t) = (sin(π t) / (π t))²` (with `g 0 = 1`) has
cycle cosine Fourier transform equal to the tent function `max 0 (1 - |s|)`. -/
def sincSq (t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2

theorem sincSq_nonneg (t : ℝ) : 0 ≤ sincSq t := by
  unfold sincSq; split_ifs <;> positivity

theorem sincSq_even (t : ℝ) : sincSq (-t) = sincSq t := by
  unfold sincSq
  by_cases ht : t = 0
  · simp [ht]
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    simp only [ht, hnt, ↓reduceIte, mul_neg, Real.sin_neg, neg_div_neg_eq]

private lemma sincSq_le_one (t : ℝ) : sincSq t ≤ 1 := by
  unfold sincSq
  split_ifs with ht
  · exact le_rfl
  · have hpi_t : |Real.pi * t| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht)
    have hsin : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
    have hdiv : |Real.sin (Real.pi * t) / (Real.pi * t)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero ht))).mpr hsin
    have hsq : (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 =
        |Real.sin (Real.pi * t) / (Real.pi * t)| ^ 2 := (sq_abs _).symm
    rw [hsq]
    nlinarith [abs_nonneg (Real.sin (Real.pi * t) / (Real.pi * t))]

private lemma sincSq_measurable : Measurable sincSq := by
  unfold sincSq
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
    (continuous_const.mul continuous_id).measurable).pow_const 2

theorem sincSq_integrable : Integrable sincSq volume := by
  have h1 : IntegrableOn sincSq (Set.Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      sincSq_measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sincSq_nonneg t)]
    exact sincSq_le_one t
  have h2 : IntegrableOn sincSq (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (Real.pi ^ 2)⁻¹ * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' sincSq_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sincSq_nonneg t)]
    unfold sincSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht_pos.ne')]
    rw [div_pow, mul_pow]
    have hsin2 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hden_pos : 0 < Real.pi ^ 2 * t ^ 2 := by positivity
    calc Real.sin (Real.pi * t) ^ 2 / (Real.pi ^ 2 * t ^ 2)
        ≤ 1 / (Real.pi ^ 2 * t ^ 2) := div_le_div_of_nonneg_right hsin2 hden_pos.le
      _ = (Real.pi ^ 2)⁻¹ * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have h3 : IntegrableOn sincSq (Set.Iio (-1 : ℝ)) volume := by
    have hneg : IntegrableOn (fun t : ℝ => sincSq (-t)) (Set.Iio (-1 : ℝ)) volume := by
      have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext t; simp
      rw [← hpre]
      exact hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h2
    exact hneg.congr_fun (fun t _ => sincSq_even t) measurableSet_Iio
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : t < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← huniv]
  exact (h3.union h1).union h2

private def tentC (u : ℝ) : ℂ := ((max (0 : ℝ) (1 - |u|) : ℝ) : ℂ)

private lemma continuous_tentC : Continuous tentC :=
  Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.sub continuous_abs))

private lemma integrable_tentC : Integrable tentC volume := by
  refine continuous_tentC.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  apply hu
  simp only [tentC, Complex.ofReal_eq_zero, max_eq_left_iff]
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · have : |u| = -u := abs_of_neg (by linarith)
    linarith
  · have : |u| = u := abs_of_pos (by linarith)
    linarith

private lemma tent_cos_integral (t : ℝ) :
    2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * Real.pi * t * u) = sincSq t := by
  by_cases ht : t = 0
  · subst ht
    simp only [sincSq, ↓reduceIte, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := by
      intro u _
      convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2) using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  · set c : ℝ := 2 * Real.pi * t
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    let F : ℝ → ℝ := fun x =>
      (1 - x) * Real.sin (c * x) / c - Real.cos (c * x) / c ^ 2
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - u) * Real.cos (c * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1
        norm_num
      have hcx : HasDerivAt (fun x : ℝ => c * x) c u := by
        simpa using (hasDerivAt_id' u).const_mul c
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * u) * c) u :=
        (Real.hasDerivAt_sin (c * u)).comp u hcx
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (c * x)) (-Real.sin (c * u) * c) u :=
        (Real.hasDerivAt_cos (c * u)).comp u hcx
      have hprod : HasDerivAt (fun x : ℝ => (1 - x) * Real.sin (c * x))
          ((-1) * Real.sin (c * u) + (1 - u) * (Real.cos (c * u) * c)) u :=
        h1.mul hsin
      have htot := (hprod.div_const c).sub (hcos.div_const (c ^ 2))
      convert htot using 1
      field_simp [hc]
      ring
    have hint : IntervalIntegrable (fun u : ℝ => (1 - u) * Real.cos (c * u)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero, sub_neg_eq_add]
    unfold sincSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht)]
    have hcos2 : Real.cos (c) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have : c = 2 * (Real.pi * t) := by simp only [c]; ring
      rw [this, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    rw [hcos2]
    have hpit : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    simp only [c]
    field_simp [hpit]
    ring

private lemma fourier_tentC (t : ℝ) : (𝓕 tentC) t = (sincSq t : ℂ) := by
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_comm t]
  have hzero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 →
      Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have htent : tentC u = 0 := by
      simp only [tentC, Complex.ofReal_eq_zero, max_eq_left_iff]
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [htent, mul_zero]
  have hset : (∫ u : ℝ, Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u) =
      ∫ u in Set.Icc (-1 : ℝ) 1, Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const).neg)).mul
        continuous_const)).mul continuous_tentC
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft :
      (∫ u in (-1 : ℝ)..0, Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u) =
      ∫ u in (0 : ℝ)..1, Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * tentC u := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u)
      (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have htent_neg : tentC (-u) = tentC u := by simp [tentC, abs_neg]
    rw [htent_neg]
    ring_nf
  have hcont_pos : Continuous (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * tentC u) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).mul
        continuous_const)).mul continuous_tentC
  rw [hleft, ← intervalIntegral.integral_add (hcont_pos.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 0 1)]
  have hcongr :
      (∫ u in (0 : ℝ)..1,
        (Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * tentC u +
         Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * tentC u)) =
      ∫ u in (0 : ℝ)..1, (((2 * ((1 - u) * Real.cos (2 * Real.pi * t * u)) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have htent_u : tentC u = ((1 - u : ℝ) : ℂ) := by
      simp only [tentC]
      rw [abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
    rw [htent_u]
    have harg : (2 * Real.pi * (u * t) : ℝ) = 2 * Real.pi * t * u := by ring
    have harg' : (2 * Real.pi * -(u * t) : ℝ) = -(2 * Real.pi * t * u) := by ring
    rw [harg, harg', Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    tent_cos_integral t]

theorem sincSq_fourier_cos (s : ℝ) :
    ∫ t : ℝ, sincSq t * Real.cos (2 * Real.pi * s * t) = max 0 (1 - |s|) := by
  have hF_eq : 𝓕 tentC = fun t => (sincSq t : ℂ) := funext fourier_tentC
  have hF_int : Integrable (𝓕 tentC) volume := by
    rw [hF_eq]
    exact sincSq_integrable.ofReal
  have hinv := congrFun (continuous_tentC.fourierInv_fourier_eq integrable_tentC hF_int) s
  rw [hF_eq] at hinv
  have hre := congrArg Complex.re hinv
  simp only [tentC, Complex.ofReal_re] at hre
  rw [Real.fourierInv_eq] at hre
  simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_comm s] at hre
  have hint_c : Integrable (fun t : ℝ =>
      Complex.exp (↑(2 * Real.pi * (t * s)) * Complex.I) * (sincSq t : ℂ)) volume := by
    refine Integrable.mono' sincSq_integrable ?_ (ae_of_all _ fun t => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).mul
          continuous_const)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp sincSq_measurable)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sincSq_nonneg t)]
  have hre_int := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hre_int
  rw [← hre, ← hre_int]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  have : 2 * Real.pi * (t * s) = 2 * Real.pi * s * t := by ring
  rw [this, mul_comm]

/-! ### Scaled 1D and 4D sinc² kernels and Gram-vector box interpolation -/

private def gN (N : ℕ) (t : ℝ) : ℝ := (N : ℝ)⁻¹ * sincSq (t / (N : ℝ))

private lemma gN_nonneg (N : ℕ) (t : ℝ) : 0 ≤ gN N t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sincSq_nonneg _)

private lemma gN_even (N : ℕ) (t : ℝ) : gN N (-t) = gN N t := by
  simp only [gN, neg_div, sincSq_even]

private lemma gN_measurable (N : ℕ) : Measurable (gN N) :=
  measurable_const.mul (sincSq_measurable.comp (measurable_id.div_const (N : ℝ)))

private lemma gN_integrable {N : ℕ} (hN : 1 ≤ N) : Integrable (gN N) volume := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hcomp : Integrable (fun t : ℝ => sincSq ((N : ℝ)⁻¹ * t)) volume :=
    sincSq_integrable.comp_mul_left' (inv_ne_zero hNpos.ne')
  have heq : gN N = fun t : ℝ => (N : ℝ)⁻¹ * sincSq ((N : ℝ)⁻¹ * t) := by
    ext t; simp [gN, div_eq_inv_mul]
  rw [heq]
  exact hcomp.const_mul _

private lemma gN_fourier_exp {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    ∫ t : ℝ, (gN N t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I) =
      ((max (0 : ℝ) (1 - |(N : ℝ) * s|) : ℝ) : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  -- Change of variable `t = N * u`
  have hchg :
      (∫ t : ℝ, (gN N t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)) =
      ∫ u : ℝ, (sincSq u : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * u) * Complex.I) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (g := fun t : ℝ => (gN N t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I))
      (a := (N : ℝ))
    rw [abs_of_pos (inv_pos.mpr hNpos)] at hcomp
    -- `hcomp : ∫ x, f (N * x) = N⁻¹ • ∫ y, f y`
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hfun : (fun u : ℝ => (gN N ((N : ℝ) * u) : ℂ) *
        Complex.exp (↑(2 * Real.pi * s * ((N : ℝ) * u)) * Complex.I)) =
        fun u : ℝ => ((N : ℝ)⁻¹ : ℂ) *
          ((sincSq u : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * u) * Complex.I)) := by
      ext u
      simp only [gN, mul_div_cancel_left₀ u hNne, Complex.ofReal_mul, Complex.ofReal_inv]
      ring_nf
    rw [hfun, integral_const_mul] at hcomp
    have hsmul : ((N : ℝ)⁻¹ : ℝ) •
        (∫ t : ℝ, (gN N t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)) =
        ((N : ℝ)⁻¹ : ℂ) *
          (∫ t : ℝ, (gN N t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)) := by
      simp [Complex.real_smul]
    rw [hsmul] at hcomp
    have hinv_ne : ((N : ℝ)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hNne
    exact (mul_left_cancel₀ hinv_ne hcomp).symm
  rw [hchg]
  have hint_c : Integrable (fun u : ℝ =>
      (sincSq u : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * u) * Complex.I)) volume := by
    refine Integrable.mono' sincSq_integrable ?_ (ae_of_all _ fun u => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp sincSq_measurable).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)).measurable).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sincSq_nonneg u)]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have hre := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre
    rw [← hre, ← sincSq_fourier_cos ((N : ℝ) * s)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  · rw [Complex.ofReal_im]
    have him := Complex.imCLM.integral_comp_comm hint_c
    simp only [Complex.imCLM_apply] at him
    rw [← him]
    have hodd : ∀ u : ℝ,
        ((sincSq (-u) : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * (-u)) * Complex.I)).im =
        -(((sincSq u : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * u) * Complex.I)).im) := by
      intro u
      simp only [sincSq_even, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, mul_neg, Real.sin_neg]
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun u : ℝ => ((sincSq u : ℂ) * Complex.exp (↑(2 * Real.pi * ((N : ℝ) * s) * u) * Complex.I)).im)
    simp_rw [hodd] at hneg
    rw [integral_neg] at hneg
    linarith

private def GN (N : ℕ) (y : E4) : ℝ := ∏ i : Fin 4, gN N (y i)

private lemma GN_nonneg (N : ℕ) (y : E4) : 0 ≤ GN N y :=
  Finset.prod_nonneg fun i _ => gN_nonneg N (y i)

private lemma GN_even (N : ℕ) (y : E4) : GN N (-y) = GN N y := by
  simp only [GN]
  refine Finset.prod_congr rfl fun i _ => ?_
  change gN N (-y i) = gN N (y i)
  exact gN_even N (y i)

private lemma GN_measurable (N : ℕ) : Measurable (GN N) :=
  Finset.measurable_prod _ fun i _ => (gN_measurable N).comp (EuclideanSpace.proj i).continuous.measurable

private lemma GN_integrable {N : ℕ} (hN : 1 ≤ N) : Integrable (GN N) volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
      (volume : Measure (Fin 4 → ℝ)) (volume : Measure E4) :=
    PiLp.volume_preserving_toLp (Fin 4)
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
  have hfun : (GN N ∘ MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) =
      fun x : Fin 4 → ℝ => ∏ i : Fin 4, gN N (x i) := by
    ext x; simp [GN]
  rw [hfun]
  exact Integrable.fintype_prod (f := fun _ : Fin 4 => gN N) (fun _ => gN_integrable hN)

private lemma GN_fourier_exp {N : ℕ} (hN : 1 ≤ N) (v : E4) :
    ∫ y : E4, (GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪v, y⟫_ℝ) * Complex.I) =
      (hatKernel ((N : ℝ) • v) : ℂ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
      (volume : Measure (Fin 4 → ℝ)) (volume : Measure E4) :=
    PiLp.volume_preserving_toLp (Fin 4)
  rw [← hmp.integral_comp' (g := fun y : E4 =>
      (GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪v, y⟫_ℝ) * Complex.I))]
  have hfactor : ∀ x : Fin 4 → ℝ,
      (GN N (MeasurableEquiv.toLp 2 (Fin 4 → ℝ) x) : ℂ) *
        Complex.exp (↑(2 * Real.pi * ⟪v, MeasurableEquiv.toLp 2 (Fin 4 → ℝ) x⟫_ℝ) * Complex.I) =
      ∏ i : Fin 4, (gN N (x i) : ℂ) * Complex.exp (↑(2 * Real.pi * v i * x i) * Complex.I) := by
    intro x
    simp only [GN, Complex.ofReal_prod, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : 2 * Real.pi * (x i * v i) = 2 * Real.pi * v i * x i := by ring
    simp [this]
  simp_rw [hfactor]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun i x => (gN N x : ℂ) * Complex.exp (↑(2 * Real.pi * v i * x) * Complex.I))]
  simp_rw [gN_fourier_exp hN]
  rw [hatKernel, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rfl

private lemma hatKernel_nonneg (x : E4) : 0 ≤ hatKernel x :=
  Finset.prod_nonneg fun _ _ => le_max_left 0 _

private lemma hatKernel_zero : hatKernel (0 : E4) = 1 := by
  simp [hatKernel]

private lemma gram_box_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (hN : 1 ≤ N)
    (p : ι → E4)
    (hsep : ∀ j k : ι, j ≠ k → ∃ i : Fin 4, (1 : ℝ) ≤ |(N : ℝ) * (p j i - p k i)|)
    (w : ι → ℝ)
    (M : Matrix ι ι ℝ) (u : ι → (ι → ℝ))
    (hMu : ∀ j k : ι, M j k = ∑ α : ι, u j α * u k α)
    (hnorm : ∑ j : ι, (w j) ^ 2 * M j j = 1) :
    ∃ lam : Measure E4, IsEvenProb lam ∧
      ∀ ξ : E4, fourierCos lam ξ =
        ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k)) := by
  let S : E4 → ℝ := fun y =>
    ∑ α : ι, ‖∑ j : ι, ((w j * u j α : ℝ) : ℂ) *
      Complex.exp (-(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I))‖ ^ 2
  let ρ : E4 → ℝ := fun y => GN N y * S y
  have hS_eq : ∀ y : E4,
      ((S y : ℝ) : ℂ) =
        ∑ j : ι, ∑ k : ι, ((w j * w k * M j k : ℝ) : ℂ) *
          Complex.exp (↑(2 * Real.pi * ⟪p k - p j, y⟫_ℝ) * Complex.I) := by
    intro y
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [S, Complex.ofReal_sum]
    simp_rw [hnormSq, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMu j k]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
      map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_neg, mul_mul_mul_comm, ← Complex.exp_add]
    have hexp :
        -(↑(2 : ℝ) * ↑Real.pi * ↑⟪p j, y⟫_ℝ * Complex.I) +
          ↑(2 : ℝ) * ↑Real.pi * ↑⟪p k, y⟫_ℝ * Complex.I =
        ↑(2 : ℝ) * ↑Real.pi * ↑⟪p k - p j, y⟫_ℝ * Complex.I := by
      rw [inner_sub_left]
      push_cast
      ring
    rw [hexp]
    ring
  have hS_nonneg : ∀ y : E4, 0 ≤ S y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_even : ∀ y : E4, S (-y) = S y := by
    intro y
    refine Finset.sum_congr rfl fun α _ => ?_
    have hconj :
        (∑ j : ι, ((w j * u j α : ℝ) : ℂ) *
          Complex.exp (-(↑(2 * Real.pi * ⟪p j, -y⟫_ℝ) * Complex.I))) =
        starRingEnd ℂ (∑ j : ι, ((w j * u j α : ℝ) : ℂ) *
          Complex.exp (-(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul,
        Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
      push_cast
      ring_nf
    rw [hconj, Complex.norm_conj]
  have hS_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E4, S y ≤ C := by
    refine ⟨∑ α : ι, (∑ j : ι, |w j * u j α|) ^ 2,
      Finset.sum_nonneg fun _ _ => sq_nonneg _, fun y => ?_⟩
    refine Finset.sum_le_sum fun α _ => ?_
    have htri : ‖∑ j : ι, ((w j * u j α : ℝ) : ℂ) *
        Complex.exp (-(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I))‖ ≤
        ∑ j : ι, |w j * u j α| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (-(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I))‖ = 1 := by
        rw [show -(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I) =
            (↑(-(2 * Real.pi * ⟪p j, y⟫_ℝ)) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, mul_one]
    nlinarith [norm_nonneg (∑ j : ι, ((w j * u j α : ℝ) : ℂ) *
      Complex.exp (-(↑(2 * Real.pi * ⟪p j, y⟫_ℝ) * Complex.I)))]
  have hS_meas : Measurable S := by
    refine Finset.measurable_sum _ fun α _ => ?_
    refine (continuous_norm.measurable.comp ?_).pow_const 2
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const).neg)).measurable
  have hρ_nonneg : ∀ y : E4, 0 ≤ ρ y := fun y => mul_nonneg (GN_nonneg N y) (hS_nonneg y)
  have hρ_even : ∀ y : E4, ρ (-y) = ρ y := fun y => by simp only [ρ, GN_even, hS_even]
  have hρ_meas : Measurable ρ := (GN_measurable N).mul hS_meas
  have hρ_int : Integrable ρ volume := by
    obtain ⟨C, hC0, hC⟩ := hS_bdd
    refine ((GN_integrable hN).const_mul C).mono' hρ_meas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nonneg y)]
    calc ρ y = GN N y * S y := rfl
      _ ≤ GN N y * C := mul_le_mul_of_nonneg_left (hC y) (GN_nonneg N y)
      _ = C * GN N y := mul_comm _ _
  -- Compute `∫ y, ρ y * cos(2π ⟨ξ, y⟩) = m ξ`
  have hcos_eval : ∀ ξ : E4,
      ∫ y : E4, ρ y * Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ) =
        ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k)) := by
    intro ξ
    have hint_c : Integrable (fun y : E4 =>
        (ρ y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I)) volume := by
      refine hρ_int.mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp hρ_meas).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.inner continuous_id))).mul
              continuous_const)).measurable).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hρ_nonneg y)]
    have hre := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre
    have hstep1 :
        (∫ y : E4, ρ y * Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ)) =
        (∫ y : E4, (ρ y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I)).re := by
      rw [← hre]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hstep1]
    have hexpand : ∀ y : E4,
        (ρ y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) =
        ∑ j : ι, ∑ k : ι, ((w j * w k * M j k : ℝ) : ℂ) *
          ((GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ - p j + p k, y⟫_ℝ) * Complex.I)) := by
      intro y
      have hρ_c : (ρ y : ℂ) = (GN N y : ℂ) * (S y : ℂ) := Complex.ofReal_mul _ _
      rw [hρ_c, hS_eq y]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hexp :
          Complex.exp (↑(2 * Real.pi * ⟪p k - p j, y⟫_ℝ) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * ⟪ξ - p j + p k, y⟫_ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hin : ⟪p k - p j, y⟫_ℝ + ⟪ξ, y⟫_ℝ = ⟪ξ - p j + p k, y⟫_ℝ := by
          rw [inner_add_left, inner_sub_left, inner_sub_left]; ring
        rw [← hin]
        push_cast
        ring
      calc (GN N y : ℂ) * (((w j * w k * M j k : ℝ) : ℂ) *
              Complex.exp (↑(2 * Real.pi * ⟪p k - p j, y⟫_ℝ) * Complex.I)) *
            Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I)
          = ((w j * w k * M j k : ℝ) : ℂ) * ((GN N y : ℂ) *
              (Complex.exp (↑(2 * Real.pi * ⟪p k - p j, y⟫_ℝ) * Complex.I) *
               Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I))) := by ring
        _ = _ := by rw [hexp]
    have hterm_int : ∀ j k : ι, Integrable (fun y : E4 =>
        ((w j * w k * M j k : ℝ) : ℂ) *
          ((GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ - p j + p k, y⟫_ℝ) * Complex.I))) volume := by
      intro j k
      refine ((GN_integrable hN).const_mul |w j * w k * M j k|).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (measurable_const.mul
          ((Complex.continuous_ofReal.measurable.comp (GN_measurable N)).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_const.inner continuous_id))).mul
                continuous_const)).measurable)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (GN_nonneg N y)]
    have hint_fsum : ∀ (s : Finset ι) (f : ι → E4 → ℂ),
        (∀ a ∈ s, Integrable (f a) volume) →
        Integrable (fun y : E4 => ∑ a ∈ s, f a y) volume := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        simp only [Finset.sum_cons]
        exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have hint_sum : ∀ (s : Finset ι) (f : ι → E4 → ℂ),
        (∀ a ∈ s, Integrable (f a) volume) →
        (∫ y : E4, ∑ a ∈ s, f a y) = ∑ a ∈ s, ∫ y : E4, f a y := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        simp only [Finset.sum_cons]
        have h1 := integral_add (hf a (Finset.mem_cons_self a s))
          (hint_fsum s f fun b hb => hf b (Finset.mem_cons_of_mem hb))
        rw [h1, ih fun b hb => hf b (Finset.mem_cons_of_mem hb)]
    simp_rw [hexpand]
    rw [hint_sum Finset.univ (fun j y => ∑ k : ι, ((w j * w k * M j k : ℝ) : ℂ) *
        ((GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ - p j + p k, y⟫_ℝ) * Complex.I)))
        (fun j _ => hint_fsum Finset.univ (fun k y => ((w j * w k * M j k : ℝ) : ℂ) *
          ((GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ - p j + p k, y⟫_ℝ) * Complex.I)))
          (fun k _ => hterm_int j k))]
    simp_rw [hint_sum Finset.univ (fun k y => ((w _ * w k * M _ k : ℝ) : ℂ) *
        ((GN N y : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ - p _ + p k, y⟫_ℝ) * Complex.I)))
        (fun k _ => hterm_int _ k), integral_const_mul, GN_fourier_exp hN]
    simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Total mass is 1 (evaluate at `ξ = 0` and use `hsep`)
  have hmass : ∫ y : E4, ρ y = 1 := by
    have h0 := hcos_eval 0
    simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one, zero_sub] at h0
    rw [h0]
    have hoff : ∀ j k : ι, j ≠ k →
        w j * w k * M j k * hatKernel ((N : ℝ) • (-p j + p k)) = 0 := by
      intro j k hjk
      obtain ⟨i, hi⟩ := hsep j k hjk
      have hhat : hatKernel ((N : ℝ) • (-p j + p k)) = 0 := by
        rw [hatKernel]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hcoord : |((N : ℝ) • (-p j + p k)) i| = |(N : ℝ) * (p j i - p k i)| := by
          change |(N : ℝ) * (-p j i + p k i)| = _
          rw [show (N : ℝ) * (-p j i + p k i) = -((N : ℝ) * (p j i - p k i)) by ring, abs_neg]
        rw [hcoord, max_eq_left (by linarith)]
      rw [hhat, mul_zero]
    calc ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (-p j + p k))
        = ∑ j : ι, (w j * w j * M j j * hatKernel ((N : ℝ) • (-p j + p j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j (fun k _ hkj => hoff j k hkj.symm)
            (fun h => absurd (Finset.mem_univ j) h)]
      _ = ∑ j : ι, (w j) ^ 2 * M j j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [neg_add_cancel, smul_zero, hatKernel_zero, mul_one]
          ring
      _ = 1 := hnorm
  -- Construct `lam := volume.withDensity (fun y => ENNReal.ofReal (ρ y))`
  let lam : Measure E4 := volume.withDensity (fun y => ENNReal.ofReal (ρ y))
  have hprob : IsProbabilityMeasure lam := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nonneg), hmass, ENNReal.ofReal_one]
  have heven : lam.map (fun x : E4 => -x) = lam := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
      withDensity_apply _ hS]
    have hmp : MeasurePreserving (fun x : E4 => -x) (volume : Measure E4) (volume : Measure E4) :=
      Measure.measurePreserving_neg volume
    have hpre := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg E4).measurableEmbedding
      (fun y : E4 => ENNReal.ofReal (ρ y)) S
    simpa [Function.comp_apply, hρ_even] using hpre
  refine ⟨lam, ⟨hprob, heven⟩, fun ξ => ?_⟩
  rw [fourierCos]
  dsimp only [lam]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun y : E4 => ENNReal.ofReal (ρ y))
    (ENNReal.measurable_ofReal.comp hρ_meas)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hρ_nonneg _), smul_eq_mul]
  exact hcos_eval ξ

/-- Unified Gram-vector box-interpolation theorem for Sections 1 and 2:
for any `N ≥ 1`, injective grid `p : ι → E4` whose distinct `N`-scaled differences have at least
one coordinate of absolute value `≥ 1`, nonnegative weights `w : ι → ℝ` with `∑ w_j² = 1`, and
real PSD `M` with unit diagonal and entries `≥ -1/3`, the hat-kernel autocorrelation is the
cycle Fourier transform of an even probability measure and is `≥ -1/3` everywhere. -/
theorem box_interp_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (hN : 1 ≤ N)
    (p : ι → E4)
    (hsep : ∀ j k : ι, j ≠ k → ∃ i : Fin 4, (1 : ℝ) ≤ |(N : ℝ) * (p j i - p k i)|)
    (w : ι → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_norm : ∑ j : ι, (w j) ^ 2 = 1)
    (M : Matrix ι ι ℝ) (hM_psd : M.PosSemidef) (hM_diag : ∀ j, M j j = 1)
    (hM_lb : ∀ j k, -(1 / 3 : ℝ) ≤ M j k) :
    let m : E4 → ℝ := fun ξ =>
      ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k))
    (∃ lam : Measure E4, IsEvenProb lam ∧ ∀ ξ, fourierCos lam ξ = m ξ) ∧
    (∀ ξ, -(1 / 3 : ℝ) ≤ m ξ) ∧
    Admissible (fun ξ => (1 + 3 * m ξ) / 4) := by
  dsimp only
  obtain ⟨u, hu⟩ := posSemidef_gram_vectors hM_psd
  have hnormM : ∑ j : ι, (w j) ^ 2 * M j j = 1 := by
    simp only [hM_diag, mul_one, hw_norm]
  obtain ⟨lam, hlam_ep, hlam_fc⟩ := gram_box_interp N hN p hsep w M u hu hnormM
  -- Lower bound `-(1/3) ≤ m ξ` using the all-ones rank-1 PSD matrix
  have hlb : ∀ ξ : E4, -(1 / 3 : ℝ) ≤
      ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k)) := by
    intro ξ
    by_cases hne : Nonempty ι
    · obtain ⟨j₀⟩ := hne
      let M1 : Matrix ι ι ℝ := fun _ _ => 1
      let u1 : ι → (ι → ℝ) := fun _ α => if α = j₀ then 1 else 0
      have hM1u : ∀ j k : ι, M1 j k = ∑ α : ι, u1 j α * u1 k α := by
        intro j k
        simp [M1, u1]
      have hnorm1 : ∑ j : ι, (w j) ^ 2 * M1 j j = 1 := by
        simp only [M1, mul_one, hw_norm]
      obtain ⟨lam1, ⟨hprob1, _⟩, hfc1⟩ := gram_box_interp N hN p hsep w M1 u1 hM1u hnorm1
      have hsum_le1 :
          ∑ j : ι, ∑ k : ι, w j * w k * hatKernel ((N : ℝ) • (ξ - p j + p k)) ≤ 1 := by
        have h1 : fourierCos lam1 ξ ≤ 1 := (abs_le.mp (fourierCos_abs_le_one (μ := lam1) ξ)).2
        rw [hfc1 ξ] at h1
        simpa [M1] using h1
      have hge :
          -(1 / 3 : ℝ) * (∑ j : ι, ∑ k : ι, w j * w k * hatKernel ((N : ℝ) • (ξ - p j + p k))) ≤
          ∑ j : ι, ∑ k : ι, w j * w k * M j k * hatKernel ((N : ℝ) • (ξ - p j + p k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hnn : 0 ≤ w j * w k * hatKernel ((N : ℝ) • (ξ - p j + p k)) :=
          mul_nonneg (mul_nonneg (hw_nn j) (hw_nn k)) (hatKernel_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right (hM_lb j k) hnn
        linarith
      linarith
    · exfalso
      have : IsEmpty ι := not_nonempty_iff.mp hne
      simp at hw_norm
  refine ⟨⟨lam, hlam_ep, hlam_fc⟩, hlb, ?_⟩
  refine ⟨fun ξ => by linarith [hlb ξ], lam, hlam_ep, fun ξ => ?_⟩
  rw [weightOf, hlam_fc ξ]

end CheckerboardWeights
