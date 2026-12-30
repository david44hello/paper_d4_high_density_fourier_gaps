-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Foundation.LatticeDefs
public import Annular.Foundation.Lattice
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
/-! # Fourier summation on the four-dimensional checkerboard -/
@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology

/-! ## Section 1: 4D Schwartz space helpers and general 4D Poisson summation -/

section SchwartzPoisson

/-- Helper: `D₄` is closed under addition. -/
theorem d4_add_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x + y ∈ D4 := by
  rcases hx with ⟨zx, hzx, hxev⟩
  rcases hy with ⟨zy, hzy, hyev⟩
  refine ⟨fun i => zx i + zy i, fun i => ?_, ?_⟩
  · simp [hzx i, hzy i]
  · simpa [Finset.sum_add_distrib] using hxev.add hyev

/-- Helper: `D₄` contains `0`. -/
theorem d4_zero_mem : (0 : E4) ∈ D4 := by
  refine ⟨0, fun i => by simp, ?_⟩
  simp

/-- Helper: `D₄` is closed under negation. -/
theorem d4_neg_mem {x : E4} (hx : x ∈ D4) : -x ∈ D4 := by
  rcases hx with ⟨zx, hzx, hxev⟩
  refine ⟨fun i => -zx i, fun i => ?_, ?_⟩
  · simp [hzx i]
  · simpa [Finset.sum_neg_distrib] using hxev.neg

/-- Helper: `D₄` is closed under subtraction. -/
theorem d4_sub_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x - y ∈ D4 := by
  rw [sub_eq_add_neg]
  exact d4_add_mem hx (d4_neg_mem hy)

/-- Helper: `(1 + ‖x‖)^k * exp (-c * ‖x‖^2)` is uniformly bounded on `E4` for any `c > 0`, `k : ℕ`. -/
private lemma exists_bound_one_add_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2) ≤ C := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-c * t ^ 2) ≤ ((k : ℝ) / c) ^ k + 1 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · calc t ^ k * Real.exp (-c * t ^ 2)
          ≤ 1 ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ ht ht1 k)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_nonneg _) (by positivity)
        _ = 1 := by simp
        _ ≤ ((k : ℝ) / c) ^ k + 1 := by linarith [pow_nonneg (div_nonneg (Nat.cast_nonneg k) hc.le) k]
    · push Not at ht1
      have hge : 1 ≤ t := ht1.le
      have hexp : (c * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * t ^ 2) := by
        simpa using Real.pow_div_factorial_le_exp (c * t ^ 2) (by positivity) k
      have hpos : 0 < Real.exp (c * t ^ 2) := Real.exp_pos _
      have hpow_ge : t ^ k ≤ t ^ (2 * k) := by
        calc t ^ k = t ^ k * 1 := (mul_one _).symm
          _ ≤ t ^ k * t ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hge) (by positivity)
          _ = t ^ (2 * k) := by rw [← pow_add, two_mul]
      have hfact : t ^ k * Real.exp (-c * t ^ 2) ≤ (Nat.factorial k : ℝ) / c ^ k := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
        have h1' : (c * t ^ 2) ^ k = c ^ k * t ^ (2 * k) := by
          rw [mul_pow, ← pow_mul, mul_comm]
        rw [h1'] at hexp
        have h2' : c ^ k * t ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c * t ^ 2) := by
          have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp
          have hck : c ^ k * t ^ k ≤ c ^ k * t ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          linarith
        have hck_pos : 0 < c ^ k := pow_pos hc k
        calc t ^ k = (c ^ k * t ^ k) / c ^ k := by field_simp
          _ ≤ ((Nat.factorial k : ℝ) * Real.exp (c * t ^ 2)) / c ^ k :=
            div_le_div_of_nonneg_right h2' hck_pos.le
          _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * t ^ 2) := by ring
      have hfact_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
        exact_mod_cast Nat.factorial_le_pow k
      calc t ^ k * Real.exp (-c * t ^ 2)
          ≤ (Nat.factorial k : ℝ) / c ^ k := hfact
        _ ≤ (k : ℝ) ^ k / c ^ k := div_le_div_of_nonneg_right hfact_le (by positivity)
        _ = ((k : ℝ) / c) ^ k := (div_pow _ _ _).symm
        _ ≤ ((k : ℝ) / c) ^ k + 1 := by linarith
  refine ⟨2 ^ k * (((k : ℝ) / c) ^ k + 2), by positivity, fun x => ?_⟩
  have h1x : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) k]) (by positivity)
    · push Not at hx
      calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖x‖ ^ k := mul_pow 2 ‖x‖ k
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp_le1 : Real.exp (-c * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  calc (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)
      ≤ (2 ^ k * (1 + ‖x‖ ^ k)) * Real.exp (-c * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1x (Real.exp_nonneg _)
    _ = 2 ^ k * (Real.exp (-c * ‖x‖ ^ 2) + ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by ring
    _ ≤ 2 ^ k * (((k : ℝ) / c) ^ k + 2) := by
        have htx := h1 ‖x‖ (norm_nonneg x)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Helper: `T ^ k * exp (-c * T)` is uniformly bounded for `T ≥ 0` when `c > 0`. -/
private lemma exists_bound_pow_mul_exp_linear {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → T ^ k * Real.exp (-c * T) ≤ C := by
  refine ⟨(Nat.factorial k : ℝ) / c ^ k, by positivity, fun T hT => ?_⟩
  have hexp : (c * T) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * T) := by
    simpa using Real.pow_div_factorial_le_exp (c * T) (by positivity) k
  have hpos : 0 < Real.exp (c * T) := Real.exp_pos _
  have hck : 0 < c ^ k := pow_pos hc k
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  rw [mul_pow] at hexp
  have h1 : c ^ k * T ^ k ≤ Real.exp (c * T) * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp
  calc T ^ k = (c ^ k * T ^ k) / c ^ k := by field_simp
    _ ≤ (Real.exp (c * T) * (Nat.factorial k : ℝ)) / c ^ k :=
      div_le_div_of_nonneg_right h1 hck.le
    _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * T) := by ring

/-- Derivative norm of `s ↦ exp (-a * s)` on `ℝ`. -/
private lemma norm_iteratedFDeriv_exp_neg_mul (a : ℝ) (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) s‖ = |a| ^ i * Real.exp (-a * s) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.exp (-a * t)) =
      fun t : ℝ => (-a) ^ j * Real.exp (-a * t) := by
    intro j
    induction j with
    | zero => ext t; simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have h1 : HasDerivAt (fun u : ℝ => (-a) ^ j * Real.exp (-a * u))
          ((-a) ^ j * ((-a) * Real.exp (-a * t))) t := by
        have hlin : HasDerivAt (fun u : ℝ => -a * u) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        have hexp : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (Real.exp (-a * t) * (-a)) t :=
          hlin.exp
        convert hexp.const_mul ((-a) ^ j) using 1
        ring
      rw [h1.deriv]
      ring
  rw [hderiv i, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Uniform Faà di Bruno derivative bound for `ξ ↦ exp (-a * ‖ξ‖²)` on `E4`. -/
private lemma exists_norm_iteratedFDeriv_gaussian_bound (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ ξ : E4,
      ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖ ≤
        C * (max 1 a) ^ n * (1 + ‖ξ‖) ^ d * Real.exp (-a * ‖ξ‖ ^ 2) := by
  have htg : Function.HasTemperateGrowth (fun x : E4 => ‖x‖ ^ 2) :=
    Function.hasTemperateGrowth_norm_sq E4
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := htg.norm_iteratedFDeriv_le_uniform n
  refine ⟨k₁ * n, (Nat.factorial n : ℝ) * (1 + C₁) ^ n, by positivity, fun a ha ξ => ?_⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (-a * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2) := htg.1
  have hC_bound : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) (‖ξ‖ ^ 2)‖ ≤
        (max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2) := by
    intro i hi
    rw [norm_iteratedFDeriv_exp_neg_mul, abs_of_pos ha]
    have hle1 : a ≤ max 1 a := le_max_right 1 a
    have hge1 : 1 ≤ max 1 a := le_max_left 1 a
    have hpow : a ^ i ≤ (max 1 a) ^ n :=
      (pow_le_pow_left₀ ha.le hle1 i).trans (pow_le_pow_right₀ hge1 hi)
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have hD_bound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖ ≤
        ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
    intro i hi1 hin
    calc ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖
        ≤ C₁ * (1 + ‖ξ‖) ^ k₁ := h₁ i hin ξ
      _ ≤ (1 + C₁) * (1 + ‖ξ‖) ^ k₁ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
          apply le_self_pow₀ _ (by omega)
          exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  have hcomp := norm_iteratedFDeriv_comp_le hg hf (mod_cast le_top) ξ hC_bound hD_bound
  calc ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖
      ≤ (Nat.factorial n : ℝ) * ((max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2)) *
          ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n := hcomp
    _ = (Nat.factorial n : ℝ) * (1 + C₁) ^ n * (max 1 a) ^ n * (1 + ‖ξ‖) ^ (k₁ * n) *
          Real.exp (-a * ‖ξ‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Real Gaussian `x ↦ exp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℝ)`. -/
def gaussianSchwartzReal (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℝ) where
  toFun x := Real.exp (-a * ‖x‖ ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (Function.hasTemperateGrowth_norm_sq E4).1)
  decay' k n := by
    obtain ⟨d, C, hC, hb⟩ := exists_norm_iteratedFDeriv_gaussian_bound n
    obtain ⟨B, hB, hBnd⟩ := exists_bound_one_add_norm_pow_mul_exp ha (k + d)
    refine ⟨C * (max 1 a) ^ n * B, fun x => ?_⟩
    have hnorm : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k * (C * (max 1 a) ^ n * (1 + ‖x‖) ^ d * Real.exp (-a * ‖x‖ ^ 2)) :=
          mul_le_mul hnorm (hb a ha x) (norm_nonneg _) (by positivity)
      _ = C * (max 1 a) ^ n * ((1 + ‖x‖) ^ (k + d) * Real.exp (-a * ‖x‖ ^ 2)) := by
          rw [pow_add]; ring
      _ ≤ C * (max 1 a) ^ n * B :=
          mul_le_mul_of_nonneg_left (hBnd x) (by positivity)

/-- Complex Gaussian `x ↦ cexp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def gaussianSchwartz (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartzReal a ha)

@[simp]
lemma gaussianSchwartz_apply (a : ℝ) (ha : 0 < a) (x : E4) :
    gaussianSchwartz a ha x = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := rfl

lemma fourier_gaussianSchwartz (a : ℝ) (ha : 0 < a) (ξ : E4) :
    (𝓕 (gaussianSchwartz a ha)) ξ =
      (((Real.pi / a) ^ 2 * Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hfun : (gaussianSchwartz a ha : E4 → ℂ) =
      fun v : E4 => Complex.exp (-(a : ℂ) * (‖v‖ ^ 2 : ℂ)) := by
    ext v
    simp only [gaussianSchwartz_apply]
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [SchwartzMap.fourier_coe, hfun]
  have hfg := fourier_gaussian_innerProductSpace (V := E4) (b := (a : ℂ)) (by simpa using ha) ξ
  have hdim : (Module.finrank ℝ E4 / 2 : ℂ) = (2 : ℂ) := by
    have : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
    rw [this]; norm_num
  rw [hfg, hdim]
  have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (2 : ℂ) = (((Real.pi / a) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  have hexp_eq : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ) / (a : ℂ)) =
      ((Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hcpow, hexp_eq, ← Complex.ofReal_mul]

/-- For any real-valued even Schwartz function `f : 𝓢(E4, ℂ)`, its inverse Fourier transform
is given by the real cosine integral. -/
private lemma fourierInv_even_real_eq_cos (f : 𝓢(E4, ℂ))
    (hreal : ∀ ξ, (f ξ).im = 0) (heven : ∀ ξ, f (-ξ) = f ξ) (x : E4) :
    (𝓕⁻ f) x = ((∫ ξ : E4, (f ξ).re * Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hint_c : Integrable
      (fun ξ : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ) := by
    refine f.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((Continuous.cexp (by fun_prop)).mul f.continuous).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
            ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
  have hrew : (fun ξ : E4 => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ) =
      fun ξ : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ := by
    ext ξ; rw [smul_eq_mul, real_inner_comm]; congr 2; push_cast; ring
  rw [hrew]
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have harg : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
        ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hreal ξ]
    ring
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    have hfun : (fun ξ : E4 =>
        Complex.imCLM (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ)) =
        fun ξ : E4 => (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
      ext ξ
      have harg : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
          ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [Complex.imCLM_apply, harg, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hreal ξ]
      ring
    rw [hfun]
    have hneg : (∫ ξ : E4, (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ)) =
        ∫ ξ : E4, (f (-ξ)).re * Real.sin (2 * Real.pi * ⟪x, -ξ⟫_ℝ) :=
      ((Measure.measurePreserving_neg (volume : Measure E4)).integral_comp
        (MeasurableEquiv.neg E4).measurableEmbedding
        (fun ξ : E4 => (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ))).symm
    have hodd : (fun ξ : E4 => (f (-ξ)).re * Real.sin (2 * Real.pi * ⟪x, -ξ⟫_ℝ)) =
        fun ξ : E4 => -((f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ)) := by
      ext ξ
      rw [heven ξ, inner_neg_right, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg
    linarith

/-- Summability of `∏ i : Fin 4, (1 + |z i|)^(-2)` over `ℤ⁴`. -/
private lemma summable_int4_prod_rpow :
    Summable fun z : Fin 4 → ℤ => ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
  have hnat : Summable fun n : ℕ => (1 + (n : ℝ)) ^ (-2 : ℝ) := by
    have h := (Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num : (1 : ℝ) < 2)
    have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have h1 := (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ))).mpr h
      refine h1.congr fun n => ?_
      rw [Real.rpow_neg (by positivity), one_div]
    exact hshift.congr fun n => by push_cast; ring_nf
  have h1d : Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-2 : ℝ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      invFun := fun z => ((z 0, z 1), (z 2, z 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  rw [← e.summable_iff]
  have h01 := h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  have hall := h01.mul_of_nonneg h01 (fun _ => by positivity) (fun _ => by positivity)
  refine hall.congr fun p => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.prod_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Pointwise comparison `(1 + ‖intVec z + y‖)^(-8) ≤ (1 + ‖y‖)^8 * ∏ i, (1 + |z i|)^(-2)`. -/
private lemma one_add_norm_shift_rpow_le (z : Fin 4 → ℤ) (y : E4) :
    (1 + ‖intVec z + y‖) ^ (-8 : ℝ) ≤
      (1 + ‖y‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
  have htri : 1 + ‖intVec z‖ ≤ (1 + ‖y‖) * (1 + ‖intVec z + y‖) := by
    have h1 : ‖intVec z‖ ≤ ‖intVec z + y‖ + ‖y‖ := by
      simpa using norm_sub_le (intVec z + y) y
    nlinarith [norm_nonneg y, norm_nonneg (intVec z + y)]
  have hprod_le : ∏ i : Fin 4, (1 + |(z i : ℝ)|) ≤ (1 + ‖intVec z‖) ^ 4 := by
    have hcoord : ∀ i : Fin 4, 1 + |(z i : ℝ)| ≤ 1 + ‖intVec z‖ := fun i => by
      have hi : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      linarith
    calc ∏ i : Fin 4, (1 + |(z i : ℝ)|)
        ≤ ∏ _i : Fin 4, (1 + ‖intVec z‖) := by
          gcongr with i _
          simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      _ = (1 + ‖intVec z‖) ^ 4 := by simp
  have hprod_pos : 0 < ∏ i : Fin 4, (1 + |(z i : ℝ)|) :=
    Finset.prod_pos fun _ _ => by positivity
  have hpow8 : (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2 ≤ ((1 + ‖y‖) * (1 + ‖intVec z + y‖)) ^ 8 := by
    calc (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2
        ≤ ((1 + ‖intVec z‖) ^ 4) ^ 2 := pow_le_pow_left₀ hprod_pos.le hprod_le 2
      _ = (1 + ‖intVec z‖) ^ 8 := by ring
      _ ≤ ((1 + ‖y‖) * (1 + ‖intVec z + y‖)) ^ 8 := pow_le_pow_left₀ (by positivity) htri 8
  have hprod_rpow : ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) =
      (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ (-2 : ℝ) := by
    simp only [Fin.prod_univ_four]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod_rpow]
  have h1 : (1 + ‖intVec z + y‖) ^ (-8 : ℝ) = ((1 + ‖intVec z + y‖) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ (-2 : ℝ) = ((∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hprod_pos.le, Real.rpow_natCast]
  rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at hpow8
  linarith

/-- Every Schwartz function on `E4` decays faster than `(1 + ‖x‖)^(-8)`. -/
private lemma schwartz_norm_le_rpow_neg8 (f : 𝓢(E4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-8 : ℝ) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) le_rfl le_rfl f
  set B : ℝ := 2 ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun x => ?_⟩
  have hx := h x
  simp only [norm_iteratedFDeriv_zero] at hx
  have hpos : 0 < (1 + ‖x‖) ^ 8 := by positivity
  have hinv : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- Every Schwartz function on `E4` is absolutely summable over `ℤ⁴` (with any shift `y`). -/
lemma summable_int4_norm_schwartz (f : 𝓢(E4, ℂ)) (y : E4) :
    Summable fun z : Fin 4 → ℤ => ‖f (intVec z + y)‖ := by
  obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((summable_int4_prod_rpow.mul_left ((1 + ‖y‖) ^ 8)).mul_left C)
  calc ‖f (intVec z + y)‖
      ≤ C * (1 + ‖intVec z + y‖) ^ (-8 : ℝ) := hle (intVec z + y)
    _ ≤ C * ((1 + ‖y‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z y) hC

/-- Every Schwartz function on `E4` is absolutely summable over `D₄`. -/
lemma summable_D4_norm_schwartz (f : 𝓢(E4, ℂ)) :
    Summable fun v : D4 => ‖f (v : E4)‖ := by
  have hZ : Summable fun z : Fin 4 → ℤ => ‖f (intVec z)‖ := by
    simpa using summable_int4_norm_schwartz f 0
  let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
  have hinj : Function.Injective emb := by
    intro u v huv
    apply Subtype.ext; ext i
    rw [u.2.choose_spec.1 i, v.2.choose_spec.1 i]
    exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) huv
  have hcomp := hZ.comp_injective hinj
  refine hcomp.congr fun v => ?_
  have hv : intVec (emb v) = (v : E4) := by
    ext i; simp [intVec, emb, (v.2.choose_spec.1 i).symm]
  simp [hv]

/-- Helper: `UnitAddTorus (Fin 4)` quotient map from `Fin 4 → ℝ`. -/
private def toTorus4 (x : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (x i : UnitAddCircle)

/-- 4D Poisson summation on `ℤ⁴` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_Z4_schwartz (f : 𝓢(E4, ℂ)) :
    (∑' z : Fin 4 → ℤ, f (intVec z)) = ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m) := by
  let Fraw : (Fin 4 → ℝ) → ℂ := fun x => ∑' z : Fin 4 → ℤ, f (WithLp.toLp 2 x + intVec z)
  have hFraw_per : ∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
      Fraw (fun i => x i + (k i : ℝ)) = Fraw x := by
    intro x k
    dsimp [Fraw]
    rw [← (Equiv.addLeft (-k)).tsum_eq]
    refine tsum_congr fun z => ?_
    congr 1; ext i
    change x i + (k i : ℝ) + ((-k i + z i : ℤ) : ℝ) = x i + (z i : ℝ)
    push_cast; ring
  have hFraw_cont : Continuous Fraw := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
    let R : ℝ := ‖WithLp.toLp 2 x₀‖ + 2
    have hR : 0 ≤ R := by positivity
    let u : (Fin 4 → ℤ) → ℝ := fun z => C * (1 + R) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)
    have hu : Summable u := (summable_int4_prod_rpow.mul_left ((1 + R) ^ 8)).mul_left C |>.congr fun z => by
      dsimp [u]; ring
    have hcont_on : ContinuousOn Fraw (Metric.ball x₀ 1) := by
      refine continuousOn_tsum (fun z => (f.continuous.comp (by fun_prop)).continuousOn) hu
        (fun z x hx => ?_)
      have hx_norm : ‖WithLp.toLp 2 x‖ ≤ R := by
        have hdiff : ‖WithLp.toLp 2 x - WithLp.toLp 2 x₀‖ ≤ 2 * ‖x - x₀‖ := by
          rw [EuclideanSpace.norm_eq]
          have hle_i : ∀ i : Fin 4, ‖(x - x₀) i‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := fun i =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - x₀) i) 2
          have hsum : ∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2 ≤ 4 * ‖x - x₀‖ ^ 2 := by
            calc ∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2
                ≤ ∑ _i : Fin 4, ‖x - x₀‖ ^ 2 := Finset.sum_le_sum fun i _ => hle_i i
              _ = 4 * ‖x - x₀‖ ^ 2 := by simp
          calc √(∑ i : Fin 4, ‖(WithLp.toLp 2 x - WithLp.toLp 2 x₀) i‖ ^ 2)
              = √(∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2) := rfl
            _ ≤ √(4 * ‖x - x₀‖ ^ 2) := Real.sqrt_le_sqrt hsum
            _ = 2 * ‖x - x₀‖ := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
                norm_num
        have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri : ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 x₀‖ + ‖WithLp.toLp 2 x₀‖ := by
          simpa using norm_add_le (WithLp.toLp 2 x - WithLp.toLp 2 x₀) (WithLp.toLp 2 x₀)
        linarith
      calc ‖f (WithLp.toLp 2 x + intVec z)‖
          = ‖f (intVec z + WithLp.toLp 2 x)‖ := by rw [add_comm]
        _ ≤ C * (1 + ‖intVec z + WithLp.toLp 2 x‖) ^ (-8 : ℝ) := hle _
        _ ≤ C * ((1 + ‖WithLp.toLp 2 x‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z _) hC
        _ ≤ C * ((1 + R) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
            gcongr
        _ = u z := by dsimp [u]; ring
    exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  -- Descend `Fraw` to `C(UnitAddTorus (Fin 4), ℂ)`
  have hwell : ∀ x y : Fin 4 → ℝ, toTorus4 x = toTorus4 y → Fraw x = Fraw y := by
    intro x y hxy
    have hk : ∀ i : Fin 4, ∃ k : ℤ, x i = y i + (k : ℝ) := by
      intro i
      have hi : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hxy i
      rw [QuotientAddGroup.eq_iff_sub_mem] at hi
      rcases AddSubgroup.mem_zmultiples_iff.mp hi with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hk
    have hx : x = fun i => y i + (k i : ℝ) := funext hk
    rw [hx, hFraw_per]
  have hsurj : Function.Surjective toTorus4 := fun t =>
    ⟨fun i => Quotient.out (t i), funext fun i => Quotient.out_eq (t i)⟩
  let Ffun : UnitAddTorus (Fin 4) → ℂ := fun t => Fraw (Function.surjInv hsurj t)
  have hFfun_comp : ∀ x : Fin 4 → ℝ, Ffun (toTorus4 x) = Fraw x := fun x =>
    hwell _ _ (Function.surjInv_eq hsurj (toTorus4 x))
  have hFfun_cont : Continuous Ffun := by
    have hopen : IsOpenMap toTorus4 := by
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨x, hxU, rfl⟩
      rw [isOpen_pi_iff] at hU
      obtain ⟨I, V, hV_open, hV_sub⟩ := hU x hxU
      let W : Set (UnitAddTorus (Fin 4)) :=
        Set.univ.pi (fun i : Fin 4 => (fun r : ℝ => (r : UnitAddCircle)) '' (if i ∈ I then V i else Set.univ))
      refine ⟨W, ?_, ?_, ?_⟩
      · rintro t ht
        have hch : ∀ i : Fin 4, ∃ r : ℝ, r ∈ (if i ∈ I then V i else Set.univ) ∧ (r : UnitAddCircle) = t i :=
          fun i => ht i (Set.mem_univ i)
        choose r hr_mem hr_eq using hch
        refine ⟨r, hV_sub fun i hi => ?_, funext hr_eq⟩
        have h := hr_mem i
        simp only [Finset.mem_coe.mp hi, ↓reduceIte] at h
        exact h
      · refine isOpen_set_pi Set.finite_univ fun i _ => ?_
        apply QuotientAddGroup.isOpenMap_coe
        split_ifs with hi
        · exact (hV_open i hi).1
        · exact isOpen_univ
      · intro i _
        refine ⟨x i, ?_, rfl⟩
        split_ifs with hi
        · exact (hV_open i hi).2
        · trivial
    have hcont : Continuous toTorus4 := continuous_pi fun i =>
      (QuotientAddGroup.continuous_mk).comp (continuous_apply i)
    have hq : Topology.IsQuotientMap toTorus4 := hopen.isQuotientMap hcont hsurj
    rw [hq.continuous_iff]
    convert hFraw_cont using 1
    ext x; exact hFfun_comp x
  let F : C(UnitAddTorus (Fin 4), ℂ) := ⟨Ffun, hFfun_cont⟩
  -- Compute the `m`-th Fourier coefficient of `F` = `(𝓕 f) (intVec m)`
  have hcoeff : ∀ m : Fin 4 → ℤ, UnitAddTorus.mFourierCoeff F m = (𝓕 f) (intVec m) := by
    intro m
    rw [UnitAddTorus.mFourierCoeff_eq_integral F m (0 : Fin 4 → ℝ)]
    have hbox_eq : {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
        Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) := by
      ext x; simp
    rw [hbox_eq]
    have hmF_eq : ∀ x : Fin 4 → ℝ,
        UnitAddTorus.mFourier (-m) (toTorus4 x) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x, intVec m⟫_ℝ : ℂ)) := by
      intro x
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus4, Pi.neg_apply,
        AddCircle.fourier_coe_apply, Int.cast_neg]
      rw [← Complex.exp_sum]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, intVec, WithLp.ofLp_toLp, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hintegrand : ∀ x : Fin 4 → ℝ,
        UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle)) • F (fun i => (x i : UnitAddCircle)) =
          ∑' z : Fin 4 → ℤ,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ)) *
              f (WithLp.toLp 2 x + intVec z) := by
      intro x
      change UnitAddTorus.mFourier (-m) (toTorus4 x) • Ffun (toTorus4 x) = _
      rw [hFfun_comp, hmF_eq, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun z => ?_
      congr 1
      rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
      have hphase : Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec z, intVec m⟫_ℝ : ℂ)) = 1 := by
        have hint : ⟪intVec z, intVec m⟫_ℝ = ((∑ i : Fin 4, z i * m i : ℤ) : ℝ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, intVec, mul_comm]
        rw [hint]
        have harg : -2 * (Real.pi : ℂ) * Complex.I * (((∑ i : Fin 4, z i * m i : ℤ) : ℝ) : ℂ) =
            ((-(∑ i : Fin 4, z i * m i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hphase, mul_one]
    simp_rw [hintegrand]
    let Q : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)
    let g : (Fin 4 → ℤ) → (Fin 4 → ℝ) → ℂ := fun z x =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ)) *
        f (WithLp.toLp 2 x + intVec z)
    have hnorm_g : ∀ z x, ‖g z x‖ = ‖f (WithLp.toLp 2 x + intVec z)‖ := by
      intro z x
      dsimp [g]
      rw [norm_mul]
      have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
          (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ))‖ = 1 := by
        have : -2 * (Real.pi : ℂ) * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ) =
            ((-2 * Real.pi * ⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hg_meas : ∀ z, AEStronglyMeasurable (g z) (volume.restrict Q) := fun z =>
      ((Continuous.cexp (by fun_prop)).mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable
    have hg_lint : ∑' z : Fin 4 → ℤ, ∫⁻ x in Q, ‖g z x‖ₑ ≠ ⊤ := by
      obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
      have hQvol : volume Q = 1 := by
        dsimp [Q]; rw [Real.volume_pi_Ioc]; simp
      have hbound : ∀ z : Fin 4 → ℤ, ∫⁻ x in Q, ‖g z x‖ₑ ≤
          ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
        intro z
        have hle_pt : ∀ x ∈ Q, ‖g z x‖ ≤ C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
          intro x hx
          rw [hnorm_g, add_comm]
          have hxnorm : ‖WithLp.toLp 2 x‖ ≤ 2 := by
            rw [EuclideanSpace.norm_eq]
            have hsum : ∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2 ≤ 4 := by
              calc ∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2
                  ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                    have hxi := hx i (Set.mem_univ i)
                    simp only [Real.norm_eq_abs, abs_of_pos hxi.1]
                    nlinarith [hxi.1, hxi.2]
                _ = 4 := by simp
            calc √(∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt hsum
              _ = 2 := by norm_num
          calc ‖f (intVec z + WithLp.toLp 2 x)‖
              ≤ C * (1 + ‖intVec z + WithLp.toLp 2 x‖) ^ (-8 : ℝ) := hle _
            _ ≤ C * ((1 + ‖WithLp.toLp 2 x‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z _) hC
            _ ≤ C * ((1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by gcongr
            _ = _ := by ring
        calc ∫⁻ x in Q, ‖g z x‖ₑ
            ≤ ∫⁻ _x in Q, ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
              refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x hx => ?_
              rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (by simpa using hle_pt x hx)
          _ = ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) * volume Q := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
              rw [hQvol, mul_one]
      have hsum_real : Summable fun z : Fin 4 → ℤ =>
          C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) :=
        (summable_int4_prod_rpow.mul_left ((1 + 2) ^ 8)).mul_left C |>.congr fun z => by ring
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hg_meas hg_lint]
    -- Shift each integral from `Q` to `Q_z = ∏ i, (z i, z i + 1]`
    let Qz : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun z =>
      Set.univ.pi (fun i : Fin 4 => Set.Ioc (z i : ℝ) ((z i : ℝ) + 1))
    let H : (Fin 4 → ℝ) → ℂ := fun y =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 y, intVec m⟫_ℝ : ℂ)) *
        f (WithLp.toLp 2 y)
    have hshift : ∀ z : Fin 4 → ℤ, ∫ x in Q, g z x = ∫ y in Qz z, H y := by
      intro z
      let dz : Fin 4 → ℝ := fun i => (z i : ℝ)
      have hpre : (fun x : Fin 4 → ℝ => x + dz) ⁻¹' Qz z = Q := by
        ext x
        simp only [Set.mem_preimage, Qz, Q, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_Ioc, Pi.add_apply, dz]
        constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith
      have hmp : MeasurePreserving (fun x : Fin 4 → ℝ => x + dz) volume volume :=
        measurePreserving_add_right volume dz
      rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight dz) H (Qz z), hpre]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
      have heq : WithLp.toLp 2 (x + dz) = WithLp.toLp 2 x + intVec z := by
        ext i; simp [dz, intVec]
      simp [g, H, heq]
    simp_rw [hshift]
    have hdisj : Pairwise (Function.onFun Disjoint Qz) := by
      intro z₁ z₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      apply hne
      ext i
      have h1 := hy1 i (Set.mem_univ i)
      have h2 := hy2 i (Set.mem_univ i)
      have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
      have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
      have h1' : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
      have h2' : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hunion : ⋃ z : Fin 4 → ℤ, Qz z = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i => Int.ceil (y i) - 1, fun i _ => ?_⟩
      simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one]
      have h1 : y i ≤ (Int.ceil (y i) : ℝ) := Int.le_ceil (y i)
      have h2 : (Int.ceil (y i) : ℝ) - 1 < y i := by
        have := Int.ceil_lt_add_one (y i)
        linarith
      exact ⟨h2, by linarith⟩
    have hH_int : Integrable H volume := by
      have hmp := PiLp.volume_preserving_toLp (Fin 4)
      have hint_E4 : Integrable (fun v : E4 =>
          Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v) volume := by
        refine f.integrable.norm.mono'
          (((Continuous.cexp (by fun_prop)).mul f.continuous).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => ?_)
        rw [norm_mul]
        have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ))‖ = 1 := by
          have : -2 * (Real.pi : ℂ) * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ) =
              ((-2 * Real.pi * ⟪v, intVec m⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, one_mul]
      exact (hmp.integrable_comp_of_integrable hint_E4)
    rw [← integral_iUnion (fun z => MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hdisj
      hH_int.integrableOn, hunion, Measure.restrict_univ]
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hEq_int : ∫ y : Fin 4 → ℝ, H y =
        ∫ v : E4, Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v := by
      exact hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
        (fun v : E4 => Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v)
    rw [hEq_int, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  -- Apply `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` at `0`
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff F) := by
    have hFf := Summable.of_norm (by simpa using summable_int4_norm_schwartz (𝓕 f) 0)
    exact hFf.congr fun m => (hcoeff m).symm
  have hhasSum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff (0 : UnitAddTorus (Fin 4))
  have htsum_eq := hhasSum.tsum_eq
  have hF0 : F (0 : UnitAddTorus (Fin 4)) = ∑' z : Fin 4 → ℤ, f (intVec z) := by
    have h0 : (0 : UnitAddTorus (Fin 4)) = toTorus4 (0 : Fin 4 → ℝ) := by
      ext i; simp [toTorus4]
    rw [h0]
    change Ffun (toTorus4 (0 : Fin 4 → ℝ)) = _
    rw [hFfun_comp]
    dsimp [Fraw]
    refine tsum_congr fun z => ?_
    rw [zero_add]
  rw [hF0] at htsum_eq
  rw [← htsum_eq]
  refine tsum_congr fun m => ?_
  rw [hcoeff m]
  have hm0 : UnitAddTorus.mFourier m (0 : UnitAddTorus (Fin 4)) = 1 := by
    simp [UnitAddTorus.mFourier]
  rw [hm0, smul_eq_mul, mul_one]

/-- 4D Poisson summation on `ℤ⁴` with phase shift `w : E4`. -/
theorem poisson_Z4_schwartz_shift (f : 𝓢(E4, ℂ)) (w : E4) :
    (∑' z : Fin 4 → ℤ, Complex.exp (2 * Real.pi * Complex.I * (⟪w, intVec z⟫_ℝ : ℂ)) * f (intVec z)) =
      ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m - w) := by
  have htg : (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))).HasTemperateGrowth := by
    have hlin : (fun x : E4 => 2 * Real.pi * ⟪w, x⟫_ℝ).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (2 * Real.pi)).mul (Function.hasTemperateGrowth_inner_right w)
    have h1 := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
    have heq : (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))) =
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘ (fun x : E4 => 2 * Real.pi * ⟪w, x⟫_ℝ) := by
      ext x; simp only [Function.comp_apply]; congr 1; push_cast; ring
    rw [heq]; exact h1
  let g : 𝓢(E4, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))) f
  have hg_apply : ∀ x : E4, g x =
      Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ)) * f x := fun x => by
    simp [g, SchwartzMap.smulLeftCLM_apply_apply htg]
  have hFg : ∀ ξ : E4, (𝓕 g) ξ = (𝓕 f) (ξ - w) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hg_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm w x]
    push_cast; ring
  have hp := poisson_Z4_schwartz g
  simp_rw [hg_apply, hFg] at hp
  exact hp

/-- Self-duality helpers for `D₄`. -/
private def halfVecQ (m : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (m i : ℝ) + 1 / 2)

private def halfConstQ : E4 :=
  WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))

private lemma Q0Mat_mul_self_q : Q0Mat * Q0Mat = 1 := by
  have h := Q0Mat_orth
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm] at h
  exact h

private lemma Q0Mat_invol_q (v : E4) : Q0Mat.toEuclideanLin (Q0Mat.toEuclideanLin v) = v := by
  have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ x : E4,
      (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
    intro A B x; ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hmul, Q0Mat_mul_self_q]
  simp

lemma Q0Mat_norm_sq_q (v : E4) : ‖Q0Mat.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hsym : ∀ u w : E4, ⟪u, Q0Mat.toEuclideanLin w⟫_ℝ = ⟪Q0Mat.toEuclideanLin u, w⟫_ℝ := by
    intro u w
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : Q0Mat j i = Q0Mat i j := by
      have := congrFun (congrFun Q0Mat_symm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hsym, Q0Mat_invol_q]

private lemma Q0Mat_coords_q (v : E4) :
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 0 = v 0 + v 1 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 1 = v 0 - v 1 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 2 = v 2 + v 3 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 3 = v 2 - v 3 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Q0Mat, Fin.sum_univ_four] <;>
    field_simp <;> ring

private def d4FromInlQ (m : Fin 4 → ℤ) : D4 :=
  ⟨Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m), by
    have hc := Q0Mat_coords_q (intVec m)
    refine ⟨![m 0 + m 1, m 0 - m 1, m 2 + m 3, m 2 - m 3], ?_, ⟨m 0 + m 2, ?_⟩⟩
    · intro i
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 0 = _; rw [hc.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 1 = _; rw [hc.2.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 2 = _; rw [hc.2.2.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 3 = _; rw [hc.2.2.2]; simp [intVec]
    · simp [Fin.sum_univ_four]; ring⟩

private def d4FromInrQ (m : Fin 4 → ℤ) : D4 :=
  ⟨Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m), by
    have hc := Q0Mat_coords_q (halfVecQ m)
    refine ⟨![m 0 + m 1 + 1, m 0 - m 1, m 2 + m 3 + 1, m 2 - m 3], ?_, ⟨m 0 + m 2 + 1, ?_⟩⟩
    · intro i
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 0 = _; rw [hc.1]; simp [halfVecQ]; ring
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 1 = _; rw [hc.2.1]; simp [halfVecQ]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 2 = _; rw [hc.2.2.1]; simp [halfVecQ]; ring
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 3 = _; rw [hc.2.2.2]; simp [halfVecQ]
    · simp [Fin.sum_univ_four]; ring⟩

private def d4EquivSumQ : ((Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) ≃ D4 where
  toFun s := match s with | Sum.inl m => d4FromInlQ m | Sum.inr m => d4FromInrQ m
  invFun v :=
    let z : Fin 4 → ℤ := fun i => (v.2.choose) i
    if Even (z 0 + z 1) then
      Sum.inl ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, (z 2 + z 3) / 2, (z 2 - z 3) / 2]
    else
      Sum.inr ![(z 0 + z 1 - 1) / 2, (z 0 - z 1 - 1) / 2, (z 2 + z 3 - 1) / 2, (z 2 - z 3 - 1) / 2]
  left_inv s := by
    cases s with
    | inl m =>
      dsimp only
      set v := d4FromInlQ m
      set z := v.2.choose
      have hz := v.2.choose_spec.1
      have hc := Q0Mat_coords_q (intVec m)
      have hz0 : z 0 = m 0 + m 1 := by
        have h : (z 0 : ℝ) = ((m 0 + m 1 : ℤ) : ℝ) := by
          rw [← hz 0]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 0 = _
          rw [hc.1]; simp [intVec]
        exact_mod_cast h
      have hz1 : z 1 = m 0 - m 1 := by
        have h : (z 1 : ℝ) = ((m 0 - m 1 : ℤ) : ℝ) := by
          rw [← hz 1]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 1 = _
          rw [hc.2.1]; simp [intVec]
        exact_mod_cast h
      have hz2 : z 2 = m 2 + m 3 := by
        have h : (z 2 : ℝ) = ((m 2 + m 3 : ℤ) : ℝ) := by
          rw [← hz 2]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 2 = _
          rw [hc.2.2.1]; simp [intVec]
        exact_mod_cast h
      have hz3 : z 3 = m 2 - m 3 := by
        have h : (z 3 : ℝ) = ((m 2 - m 3 : ℤ) : ℝ) := by
          rw [← hz 3]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 3 = _
          rw [hc.2.2.2]; simp [intVec]
        exact_mod_cast h
      have hev : Even (z 0 + z 1) := ⟨m 0, by omega⟩
      simp only [hev, ↓reduceIte]
      congr 1; ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3] <;> omega
    | inr m =>
      dsimp only
      set v := d4FromInrQ m
      set z := v.2.choose
      have hz := v.2.choose_spec.1
      have hc := Q0Mat_coords_q (halfVecQ m)
      have hz0 : z 0 = m 0 + m 1 + 1 := by
        have h : (z 0 : ℝ) = ((m 0 + m 1 + 1 : ℤ) : ℝ) := by
          rw [← hz 0]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 0 = _
          rw [hc.1]; simp [halfVecQ]; ring
        exact_mod_cast h
      have hz1 : z 1 = m 0 - m 1 := by
        have h : (z 1 : ℝ) = ((m 0 - m 1 : ℤ) : ℝ) := by
          rw [← hz 1]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 1 = _
          rw [hc.2.1]; simp [halfVecQ]
        exact_mod_cast h
      have hz2 : z 2 = m 2 + m 3 + 1 := by
        have h : (z 2 : ℝ) = ((m 2 + m 3 + 1 : ℤ) : ℝ) := by
          rw [← hz 2]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 2 = _
          rw [hc.2.2.1]; simp [halfVecQ]; ring
        exact_mod_cast h
      have hz3 : z 3 = m 2 - m 3 := by
        have h : (z 3 : ℝ) = ((m 2 - m 3 : ℤ) : ℝ) := by
          rw [← hz 3]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 3 = _
          rw [hc.2.2.2]; simp [halfVecQ]
        exact_mod_cast h
      have hodd : ¬ Even (z 0 + z 1) := by rintro ⟨k, hk⟩; omega
      simp only [hodd, ↓reduceIte]
      congr 1; ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3] <;> omega
  right_inv v := by
    dsimp only
    set z := v.2.choose
    have hz := v.2.choose_spec.1
    have hsum_ev : Even (z 0 + z 1 + z 2 + z 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using v.2.choose_spec.2
    rcases hsum_ev with ⟨K, hK⟩
    by_cases h01 : Even (z 0 + z 1)
    · simp only [h01, ↓reduceIte]
      rcases h01 with ⟨a, ha⟩
      have hd0 : (z 0 + z 1) / 2 + (z 0 - z 1) / 2 = z 0 := by omega
      have hd1 : (z 0 + z 1) / 2 - (z 0 - z 1) / 2 = z 1 := by omega
      have hd2 : (z 2 + z 3) / 2 + (z 2 - z 3) / 2 = z 2 := by omega
      have hd3 : (z 2 + z 3) / 2 - (z 2 - z 3) / 2 = z 3 := by omega
      apply Subtype.ext; ext i; rw [hz i]
      have hc := Q0Mat_coords_q (intVec ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, (z 2 + z 3) / 2, (z 2 - z 3) / 2])
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 0 = _; rw [hc.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast hd0
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 1 = _; rw [hc.2.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast hd1
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 2 = _; rw [hc.2.2.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val]; exact_mod_cast hd2
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 3 = _; rw [hc.2.2.2]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val]; exact_mod_cast hd3
    · simp only [h01, ↓reduceIte]
      have h01_odd : (z 0 + z 1) % 2 = 1 := by rw [Int.even_iff] at h01; omega
      have hd0 : (z 0 + z 1 - 1) / 2 + (z 0 - z 1 - 1) / 2 + 1 = z 0 := by omega
      have hd1 : (z 0 + z 1 - 1) / 2 - (z 0 - z 1 - 1) / 2 = z 1 := by omega
      have hd2 : (z 2 + z 3 - 1) / 2 + (z 2 - z 3 - 1) / 2 + 1 = z 2 := by omega
      have hd3 : (z 2 + z 3 - 1) / 2 - (z 2 - z 3 - 1) / 2 = z 3 := by omega
      apply Subtype.ext; ext i; rw [hz i]
      have hc := Q0Mat_coords_q (halfVecQ ![(z 0 + z 1 - 1) / 2, (z 0 - z 1 - 1) / 2, (z 2 + z 3 - 1) / 2, (z 2 - z 3 - 1) / 2])
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 0 = (z 0 : ℝ); rw [hc.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (((z 0 + z 1 - 1) / 2 + (z 0 - z 1 - 1) / 2 + 1 : ℤ) : ℝ) = (z 0 : ℝ) := by exact_mod_cast hd0
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 1 = (z 1 : ℝ); rw [hc.2.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (((z 0 + z 1 - 1) / 2 - (z 0 - z 1 - 1) / 2 : ℤ) : ℝ) = (z 1 : ℝ) := by exact_mod_cast hd1
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 2 = (z 2 : ℝ); rw [hc.2.2.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val]
        have h1 : (((z 2 + z 3 - 1) / 2 + (z 2 - z 3 - 1) / 2 + 1 : ℤ) : ℝ) = (z 2 : ℝ) := by exact_mod_cast hd2
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 3 = (z 3 : ℝ); rw [hc.2.2.2]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val]
        have h1 : (((z 2 + z 3 - 1) / 2 - (z 2 - z 3 - 1) / 2 : ℤ) : ℝ) = (z 3 : ℝ) := by exact_mod_cast hd3
        push_cast at h1; linarith

private lemma dual_d4EquivSumQ_inl (m : Fin 4 → ℤ) :
    (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (d4EquivSumQ (Sum.inl m) : E4) = intVec m := by
  change (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) = _
  rw [map_smul, Q0Mat_invol_q, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, one_smul]

private lemma dual_d4EquivSumQ_inr (m : Fin 4 → ℤ) :
    (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (d4EquivSumQ (Sum.inr m) : E4) = halfVecQ m := by
  change (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) = _
  rw [map_smul, Q0Mat_invol_q, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, one_smul]

private lemma countable_D4 : Countable D4 := Function.Injective.countable d4EquivSumQ.symm.injective

/-- 4D Poisson summation on `D₄` with phase shift `q : E4` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_D4_schwartz_shift (f : 𝓢(E4, ℂ)) (q : E4) :
    (∑' v : D4, Complex.exp (2 * Real.pi * Complex.I * (⟪q, (v : E4)⟫_ℝ : ℂ)) * f (v : E4)) =
      (1 / 2 : ℂ) * ∑' v : D4, (𝓕 f) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q) := by
  let d4IntSet : Set (Fin 4 → ℤ) := {z | Even (∑ i : Fin 4, z i)}
  let d4IntEquiv : d4IntSet ≃ D4 :=
    { toFun := fun z => ⟨intVec z.1, ⟨z.1, fun _ => rfl, z.2⟩⟩
      invFun := fun v => ⟨v.2.choose, v.2.choose_spec.2⟩
      left_inv := fun z => by
        ext i
        have h := (⟨intVec z.1, ⟨z.1, fun _ => rfl, z.2⟩⟩ : D4).2.choose_spec.1 i
        change (intVec z.1) i = _ at h
        simp only [intVec, WithLp.ofLp_toLp] at h
        exact_mod_cast h.symm
      right_inv := fun v => by
        ext i; simp only [intVec, WithLp.ofLp_toLp]; exact (v.2.choose_spec.1 i).symm }
  let g : E4 → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (⟪q, x⟫_ℝ : ℂ)) * f x
  have hnorm_Z : Summable fun z : Fin 4 → ℤ => ‖g (intVec z)‖ := by
    have hZ : Summable fun z : Fin 4 → ℤ => ‖f (intVec z)‖ := by
      simpa using summable_int4_norm_schwartz f 0
    refine Summable.of_norm_bounded hZ fun z => ?_
    dsimp [g]
    rw [abs_of_nonneg (norm_nonneg _), norm_mul]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪q, intVec z⟫_ℝ : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪q, intVec z⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪q, intVec z⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have h1 : Summable fun z : Fin 4 → ℤ => g (intVec z) := Summable.of_norm hnorm_Z
  have h2 : Summable fun z : Fin 4 → ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z) := by
    refine Summable.of_norm_bounded hnorm_Z fun z => ?_
    rw [norm_mul]
    have h1' : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪halfConstQ, intVec z⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1', one_mul]
  have hD4_half : (∑' v : D4, g (v : E4)) =
      (1 / 2 : ℂ) * ((∑' z : Fin 4 → ℤ, g (intVec z)) +
        ∑' z : Fin 4 → ℤ,
          Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) := by
    rw [← h1.tsum_add h2, ← tsum_mul_left, ← d4IntEquiv.tsum_eq]
    change (∑' z : d4IntSet, g (intVec z.1)) = _
    rw [tsum_subtype d4IntSet (fun z => g (intVec z))]
    congr 1; ext z
    have hpar : Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) =
        if Even (∑ k : Fin 4, z k) then 1 else -1 := by
      have hh : ⟪halfConstQ, intVec z⟫_ℝ = (1 / 2 : ℝ) * ((∑ k : Fin 4, z k : ℤ) : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, halfConstQ, intVec, Finset.mul_sum, mul_comm]
      rw [hh]
      rcases Int.even_or_odd (∑ k : Fin 4, z k) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hev : Even (∑ k : Fin 4, z k) := ⟨m, hm⟩
        simp only [hev, ↓reduceIte]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (((∑ k : Fin 4, z k : ℤ) : ℝ)) : ℝ) : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hm]; push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      · have hodd : ¬ Even (∑ k : Fin 4, z k) := by rintro ⟨n, hn⟩; omega
        simp only [hodd, ↓reduceIte]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (((∑ k : Fin 4, z k : ℤ) : ℝ)) : ℝ) : ℂ) =
            Real.pi * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hm]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Set.indicator, d4IntSet, Set.mem_ofPred_eq, hpar]
    split_ifs <;> ring
  change (∑' v : D4, g (v : E4)) = _
  rw [hD4_half]
  congr 1
  have hS1 : (∑' z : Fin 4 → ℤ, g (intVec z)) = ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m - q) :=
    poisson_Z4_schwartz_shift f q
  have hS2 : (∑' z : Fin 4 → ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) =
      ∑' m : Fin 4 → ℤ, (𝓕 f) (halfVecQ m - q) := by
    have hrew : (fun z : Fin 4 → ℤ =>
        Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) =
        fun z => Complex.exp (2 * Real.pi * Complex.I * (⟪q + halfConstQ, intVec z⟫_ℝ : ℂ)) * f (intVec z) := by
      ext z; dsimp [g]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; rw [inner_add_left]; push_cast; ring
    rw [hrew, poisson_Z4_schwartz_shift f (q + halfConstQ)]
    let eShift : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addLeft (fun _ : Fin 4 => (1 : ℤ))
    rw [← eShift.tsum_eq]
    refine tsum_congr fun m => ?_
    congr 1; ext i
    change ((1 + m i : ℤ) : ℝ) - (q i + 1 / 2) = (m i : ℝ) + 1 / 2 - q i
    push_cast; ring
  rw [hS1, hS2]
  rw [← d4EquivSumQ.tsum_eq]
  have hsum_inl : Summable fun m : Fin 4 → ℤ => (𝓕 f) (intVec m - q) :=
    Summable.of_norm (by simpa [sub_eq_add_neg] using summable_int4_norm_schwartz (𝓕 f) (-q))
  have hsum_inr : Summable fun m : Fin 4 → ℤ => (𝓕 f) (halfVecQ m - q) := by
    have h := summable_int4_norm_schwartz (𝓕 f) (halfConstQ - q)
    refine Summable.of_norm (h.congr fun m => ?_)
    congr 2; ext i; simp [intVec, halfVecQ, halfConstQ]; ring
  rw [Summable.tsum_sum]
  · congr 1
    · refine tsum_congr fun m => ?_; simp only [dual_d4EquivSumQ_inl]
    · refine tsum_congr fun m => ?_; simp only [dual_d4EquivSumQ_inr]
  · exact hsum_inl.congr fun m => by simp only [Function.comp_apply, dual_d4EquivSumQ_inl]
  · exact hsum_inr.congr fun m => by simp only [Function.comp_apply, dual_d4EquivSumQ_inr]

/-- Unshifted 4D Poisson summation on `D₄` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_D4_schwartz (f : 𝓢(E4, ℂ)) :
    (∑' v : D4, f (v : E4)) =
      (1 / 2 : ℂ) * ∑' v : D4, (𝓕 f) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)) := by
  have h := poisson_D4_schwartz_shift f 0
  simpa using h

end SchwartzPoisson
end D4GaussianOptimality
