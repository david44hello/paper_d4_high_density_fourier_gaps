-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.BoxInterp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2 Supporting Constructions: `sinc⁴` Bump Measure and Gaussian Damping

Provides:
1. `exists_bump_measure`: for any `β > 0`, an explicit even probability measure `ν` on `ℝ⁴`
   (4D product of rescaled `sinc⁴` densities) with finite second moment `∫ ‖x‖² dν < ∞`,
   nonnegative cycle cosine transform `fourierCos ν ≥ 0`, and `fourierCos ν ξ = 0` for `‖ξ‖ ≥ β`.
2. `gaussian_prob_integral` and `gaussian_cos_conv_eq`: exact 4D Gaussian smoothing identities.
3. `damped_fourierCos_ge_neg_one_third`: Gaussian damping in `x`-space preserves `λ̂ ≥ -1/3`.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. 1D `sinc⁴` Density and Tent Self-Convolution -/

private def tent (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

private lemma tent_le_one (u : ℝ) : tent u ≤ 1 := by
  unfold tent
  exact max_le zero_le_one (by linarith [abs_nonneg u])

private lemma tent_even (u : ℝ) : tent (-u) = tent u := by
  simp [tent, abs_neg]

private lemma tent_eq_zero_of_abs_ge_one {u : ℝ} (hu : 1 ≤ |u|) : tent u = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

private lemma tent_continuous : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma tent_integrable : Integrable tent volume := by
  refine tent_continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  apply hu
  refine tent_eq_zero_of_abs_ge_one ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private def tentConv (s : ℝ) : ℝ :=
  ∫ u : ℝ, tent u * tent (s - u)

private lemma tentConv_nonneg (s : ℝ) : 0 ≤ tentConv s :=
  integral_nonneg fun u => mul_nonneg (tent_nonneg u) (tent_nonneg (s - u))

private lemma tentConv_eq_zero_of_abs_ge_two {s : ℝ} (hs : 2 ≤ |s|) : tentConv s = 0 := by
  unfold tentConv
  refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
  change tent u * tent (s - u) = 0
  by_cases hu : 1 ≤ |u|
  · rw [tent_eq_zero_of_abs_ge_one hu, zero_mul]
  · have hsu : 1 ≤ |s - u| := by
      have htri : |s| ≤ |u| + |s - u| := by
        calc |s| = |u + (s - u)| := by ring_nf
          _ ≤ |u| + |s - u| := abs_add_le _ _
      linarith
    rw [tent_eq_zero_of_abs_ge_one hsu, mul_zero]

private lemma tentConv_zero : tentConv 0 = 2 / 3 := by
  unfold tentConv
  have hrew : (fun u : ℝ => tent u * tent (0 - u)) = fun u => (tent u) ^ 2 := by
    ext u; rw [zero_sub, tent_even, sq]
  rw [hrew]
  have hzero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → (tent u) ^ 2 = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have ht0 : tent u = 0 := tent_eq_zero_of_abs_ge_one (by
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)
    rw [ht0]; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun u : ℝ => (tent u) ^ 2) := tent_continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft : (∫ u in (-1 : ℝ)..0, (tent u) ^ 2) = ∫ u in (0 : ℝ)..1, (tent u) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun u : ℝ => (tent u) ^ 2) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => by rw [tent_even]
  rw [hleft]
  have hright : (∫ u in (0 : ℝ)..1, (tent u) ^ 2) = ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have htu : tent u = 1 - u := by
      unfold tent; rw [abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
    rw [htu]
  rw [hright]
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -(1 - x) ^ 3 / 3) ((1 - u) ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; norm_num
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (((3 : ℕ) * (1 - u) ^ 2) * (-1)) u :=
      (hasDerivAt_pow 3 (1 - u)).comp u h1
    convert (h2.neg.div_const 3) using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)]
  norm_num

private lemma tentConv_continuous : Continuous tentConv := by
  refine continuous_of_dominated
    (fun s => (tent_continuous.mul (tent_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun s => ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tent_nonneg u) (tent_nonneg (s - u)))]
      calc tent u * tent (s - u) ≤ tent u * 1 :=
            mul_le_mul_of_nonneg_left (tent_le_one _) (tent_nonneg u)
        _ = tent u := mul_one _)
    tent_integrable
    (ae_of_all _ fun u => continuous_const.mul (tent_continuous.comp (continuous_id.sub continuous_const)))

private lemma tentConv_integrable : Integrable tentConv volume := by
  refine tentConv_continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  apply hs
  refine tentConv_eq_zero_of_abs_ge_two ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private def sinc4 (t : ℝ) : ℝ := (sincSq t) ^ 2

private lemma sinc4_nonneg (t : ℝ) : 0 ≤ sinc4 t := sq_nonneg _

private lemma sinc4_even (t : ℝ) : sinc4 (-t) = sinc4 t := by
  simp [sinc4, sincSq_even]

private lemma sincSq_le_one_local (t : ℝ) : sincSq t ≤ 1 := by
  unfold sincSq
  split_ifs with ht
  · exact le_rfl
  · have hdiv : |Real.sin (Real.pi * t) / (Real.pi * t)| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero ht))).mpr Real.abs_sin_le_abs
    have hsq : (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 =
        |Real.sin (Real.pi * t) / (Real.pi * t)| ^ 2 := (sq_abs _).symm
    rw [hsq]; nlinarith [abs_nonneg (Real.sin (Real.pi * t) / (Real.pi * t))]

private lemma sinc4_le_sincSq (t : ℝ) : sinc4 t ≤ sincSq t := by
  unfold sinc4
  nlinarith [sincSq_nonneg t, sincSq_le_one_local t]

private lemma sinc4_measurable : Measurable sinc4 := by
  have hmeas : Measurable sincSq := by
    unfold sincSq
    refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.div
      (continuous_const.mul continuous_id).measurable).pow_const 2
  exact hmeas.pow_const 2

private lemma sinc4_integrable : Integrable sinc4 volume := by
  refine sincSq_integrable.mono' sinc4_measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sinc4_nonneg t)]
  exact sinc4_le_sincSq t

private lemma sinc4_mul_sq_integrable : Integrable (fun t : ℝ => t ^ 2 * sinc4 t) volume := by
  have hmeas : Measurable (fun t : ℝ => t ^ 2 * sinc4 t) :=
    (measurable_id.pow_const 2).mul sinc4_measurable
  have h1 : IntegrableOn (fun t : ℝ => t ^ 2 * sinc4 t) (Set.Icc (-1 : ℝ) 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (sinc4_nonneg t))]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hs1 : sinc4 t ≤ 1 := (sinc4_le_sincSq t).trans (sincSq_le_one_local t)
    nlinarith [sq_nonneg t, sinc4_nonneg t]
  have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * sinc4 t) (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (Real.pi ^ 4)⁻¹ * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (sinc4_nonneg t))]
    unfold sinc4 sincSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht_pos.ne')]
    have hsin4 : Real.sin (Real.pi * t) ^ 4 ≤ 1 := by
      have h2 := Real.sin_sq_le_one (Real.pi * t)
      have h0 := sq_nonneg (Real.sin (Real.pi * t))
      nlinarith
    have hrew : t ^ 2 * ((Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2) ^ 2 =
        Real.sin (Real.pi * t) ^ 4 / (Real.pi ^ 4 * t ^ 2) := by
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    rw [hrew]
    have hden_pos : 0 < Real.pi ^ 4 * t ^ 2 := by positivity
    calc Real.sin (Real.pi * t) ^ 4 / (Real.pi ^ 4 * t ^ 2)
        ≤ 1 / (Real.pi ^ 4 * t ^ 2) := div_le_div_of_nonneg_right hsin4 hden_pos.le
      _ = (Real.pi ^ 4)⁻¹ * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have h3 : IntegrableOn (fun t : ℝ => t ^ 2 * sinc4 t) (Set.Iio (-1 : ℝ)) volume := by
    have hneg : IntegrableOn (fun t : ℝ => (-t) ^ 2 * sinc4 (-t)) (Set.Iio (-1 : ℝ)) volume := by
      have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by ext t; simp
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr h2
    exact hneg.congr_fun (fun t _ => by dsimp only; rw [neg_sq, sinc4_even]) measurableSet_Iio
  have huniv : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases ha : t < -1
    · exact Or.inl (Or.inl ha)
    · by_cases hb : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, hb⟩)
      · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← huniv]
  exact (h3.union h1).union h2

private lemma tent_cos_integral_local (t : ℝ) :
    2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * Real.pi * t * u) = sincSq t := by
  by_cases ht : t = 0
  · subst ht
    simp only [sincSq, ↓reduceIte, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := by
      intro u _
      convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2) using 1; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  · set c : ℝ := 2 * Real.pi * t
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    let F : ℝ → ℝ := fun x => (1 - x) * Real.sin (c * x) / c - Real.cos (c * x) / c ^ 2
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - u) * Real.cos (c * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; norm_num
      have hcx : HasDerivAt (fun x : ℝ => c * x) c u := by simpa using (hasDerivAt_id' u).const_mul c
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * u) * c) u :=
        (Real.hasDerivAt_sin (c * u)).comp u hcx
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (c * x)) (-Real.sin (c * u) * c) u :=
        (Real.hasDerivAt_cos (c * u)).comp u hcx
      convert ((h1.mul hsin).div_const c).sub (hcos.div_const (c ^ 2)) using 1
      field_simp [hc]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
    simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero, sub_neg_eq_add]
    unfold sincSq
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht)]
    have hcos2 : Real.cos c = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have : c = 2 * (Real.pi * t) := by simp only [c]; ring
      rw [this, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    rw [hcos2]
    have hpit : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    simp only [c]; field_simp [hpit]; ring

private lemma fourier_tent_eq (t : ℝ) :
    ∫ u : ℝ, Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ) = (sincSq t : ℂ) := by
  have hzero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 →
      Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ) = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have htent : tent u = 0 := tent_eq_zero_of_abs_ge_one (by
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)
    rw [htent]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const).neg)).mul
        continuous_const)).mul (Complex.continuous_ofReal.comp tent_continuous)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft :
      (∫ u in (-1 : ℝ)..0, Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ)) =
      ∫ u in (0 : ℝ)..1, Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * (tent u : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ))
      (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => by rw [tent_even]; ring_nf
  have hcont_pos : Continuous (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * (tent u : ℂ)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).mul
        continuous_const)).mul (Complex.continuous_ofReal.comp tent_continuous)
  rw [hleft, ← intervalIntegral.integral_add (hcont_pos.intervalIntegrable 0 1)
    (hcont.intervalIntegrable 0 1)]
  have hcongr :
      (∫ u in (0 : ℝ)..1,
        (Complex.exp (↑(2 * Real.pi * (u * t)) * Complex.I) * (tent u : ℂ) +
         Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ))) =
      ∫ u in (0 : ℝ)..1, (((2 * ((1 - u) * Real.cos (2 * Real.pi * t * u)) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have htent_u : tent u = 1 - u := by
      unfold tent; rw [abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
    rw [htent_u]
    have harg : (2 * Real.pi * (u * t) : ℝ) = 2 * Real.pi * t * u := by ring
    have harg' : (2 * Real.pi * -(u * t) : ℝ) = -(2 * Real.pi * t * u) := by ring
    rw [harg, harg', Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; simp only [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    tent_cos_integral_local t]

private lemma fourier_tentConv_eq (t : ℝ) :
    𝓕 (fun s : ℝ => (tentConv s : ℂ)) t = (sinc4 t : ℂ) := by
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_comm t]
  have hpair_int : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (↑(2 * Real.pi * -(p.1 * t)) * Complex.I) * ((tent p.2 * tent (p.1 - p.2) : ℝ) : ℂ))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * Real.pi * -(p.1 * t)) * Complex.I) * ((tent p.2 * tent (p.1 - p.2) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.mul continuous_const).neg)).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((tent_continuous.comp continuous_snd).mul
            (tent_continuous.comp (continuous_fst.sub continuous_snd))))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hnz : tent p.2 ≠ 0 ∧ tent (p.1 - p.2) ≠ 0 := by
      constructor <;> intro h <;> apply hp <;> simp [h]
    have hp2 : |p.2| < 1 := by
      by_contra h; exact hnz.1 (tent_eq_zero_of_abs_ge_one (not_lt.mp h))
    have hp12 : |p.1 - p.2| < 1 := by
      by_contra h; exact hnz.2 (tent_eq_zero_of_abs_ge_one (not_lt.mp h))
    have hp1 : |p.1| < 2 := by
      calc |p.1| = |p.2 + (p.1 - p.2)| := by ring_nf
        _ ≤ |p.2| + |p.1 - p.2| := abs_add_le _ _
        _ < 2 := by linarith
    exact ⟨⟨by linarith [(abs_lt.mp hp1).1], by linarith [(abs_lt.mp hp1).2]⟩,
           ⟨by linarith [(abs_lt.mp hp2).1], by linarith [(abs_lt.mp hp2).2]⟩⟩
  have hpush : ∀ s : ℝ,
      Complex.exp (↑(2 * Real.pi * -(s * t)) * Complex.I) * (tentConv s : ℂ) =
      ∫ u : ℝ, Complex.exp (↑(2 * Real.pi * -(s * t)) * Complex.I) *
        ((tent u * tent (s - u) : ℝ) : ℂ) := by
    intro s
    unfold tentConv
    have hofR : Complex.ofReal (∫ u : ℝ, tent u * tent (s - u)) =
        ∫ u : ℝ, Complex.ofReal (tent u * tent (s - u)) :=
      (integral_ofReal (f := fun u : ℝ => tent u * tent (s - u))).symm
    rw [hofR, ← integral_const_mul]
  simp_rw [hpush]
  rw [integral_integral_swap hpair_int]
  have hinner : ∀ u : ℝ,
      (∫ s : ℝ, Complex.exp (↑(2 * Real.pi * -(s * t)) * Complex.I) *
        ((tent u * tent (s - u) : ℝ) : ℂ)) =
      (Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ)) * (sincSq t : ℂ) := by
    intro u
    rw [← integral_add_right_eq_self (f := fun s : ℝ =>
      Complex.exp (↑(2 * Real.pi * -(s * t)) * Complex.I) * ((tent u * tent (s - u) : ℝ) : ℂ)) u]
    have hrew : ∀ v : ℝ,
        Complex.exp (↑(2 * Real.pi * -((v + u) * t)) * Complex.I) *
          ((tent u * tent (v + u - u) : ℝ) : ℂ) =
        (Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) * (tent u : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * -(v * t)) * Complex.I) * (tent v : ℂ)) := by
      intro v
      rw [add_sub_cancel_right]
      have hexp : Complex.exp (↑(2 * Real.pi * -((v + u) * t)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * -(v * t)) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp, Complex.ofReal_mul (tent u) (tent v)]; ring
    simp_rw [hrew, integral_const_mul, fourier_tent_eq t]
  simp_rw [hinner, integral_mul_const, fourier_tent_eq t]
  rw [← Complex.ofReal_mul]
  congr 1
  exact (sq (sincSq t)).symm

private lemma sinc4_fourier_cos (s : ℝ) :
    ∫ t : ℝ, sinc4 t * Real.cos (2 * Real.pi * s * t) = tentConv s := by
  have hF_eq : 𝓕 (Complex.ofReal ∘ tentConv) = fun t => (sinc4 t : ℂ) :=
    funext fourier_tentConv_eq
  have hF_int : Integrable (𝓕 (Complex.ofReal ∘ tentConv)) volume := by
    rw [hF_eq]; exact sinc4_integrable.ofReal
  have hinv := congrFun
    ((Complex.continuous_ofReal.comp tentConv_continuous).fourierInv_fourier_eq
      tentConv_integrable.ofReal hF_int) s
  rw [hF_eq] at hinv
  have hre := congrArg Complex.re hinv
  simp only [Function.comp_apply, Complex.ofReal_re] at hre
  rw [Real.fourierInv_eq] at hre
  simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_comm s] at hre
  have hint_c : Integrable (fun t : ℝ =>
      Complex.exp (↑(2 * Real.pi * (t * s)) * Complex.I) * (sinc4 t : ℂ)) volume := by
    refine sinc4_integrable.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).mul
          continuous_const)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp sinc4_measurable)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sinc4_nonneg t)]
  have hre_int := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hre_int
  rw [← hre, ← hre_int]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  ring_nf

/-! ## 2. 4D Rescaled `sinc⁴` Bump Probability Measure `ν` -/

/-- For any `β > 0`, there exists a fixed even probability measure `ν` on `ℝ⁴` with finite
second moment, nonnegative cycle cosine transform `fourierCos ν ≥ 0`, and
`fourierCos ν ξ = 0` for all `‖ξ‖ ≥ β`. -/
theorem exists_bump_measure (β : ℝ) (hβ : 0 < β) :
    ∃ ν : Measure E4, IsEvenProb ν ∧ Integrable (fun x : E4 => ‖x‖ ^ 2) ν ∧
      (∀ ξ : E4, 0 ≤ fourierCos ν ξ) ∧
      (∀ ξ : E4, β ≤ ‖ξ‖ → fourierCos ν ξ = 0) := by
  set c : ℝ := β / 4
  have hc : 0 < c := by positivity
  let ρ₁ : ℝ → ℝ := fun t => (3 / 2 : ℝ) * c * sinc4 (c * t)
  have hρ₁_nn : ∀ t, 0 ≤ ρ₁ t := fun t => mul_nonneg (by positivity) (sinc4_nonneg _)
  have hρ₁_even : ∀ t, ρ₁ (-t) = ρ₁ t := fun t => by simp [ρ₁, mul_neg, sinc4_even]
  have hρ₁_meas : Measurable ρ₁ := measurable_const.mul (sinc4_measurable.comp (measurable_const.mul measurable_id))
  have hρ₁_int : Integrable ρ₁ volume := by
    have hcomp : Integrable (fun t : ℝ => sinc4 (c * t)) volume :=
      sinc4_integrable.comp_mul_left' hc.ne'
    exact hcomp.const_mul ((3 / 2 : ℝ) * c)
  have hρ₁_sq_int : Integrable (fun t : ℝ => t ^ 2 * ρ₁ t) volume := by
    have hcomp : Integrable (fun t : ℝ => (c * t) ^ 2 * sinc4 (c * t)) volume :=
      sinc4_mul_sq_integrable.comp_mul_left' hc.ne'
    have hrew : (fun t : ℝ => t ^ 2 * ρ₁ t) = fun t => ((3 / 2 : ℝ) / c) * ((c * t) ^ 2 * sinc4 (c * t)) := by
      ext t; simp only [ρ₁]; field_simp [hc.ne']
    rw [hrew]
    exact hcomp.const_mul _
  have hρ₁_fourier : ∀ s : ℝ, ∫ t : ℝ, ρ₁ t * Real.cos (2 * Real.pi * s * t) = (3 / 2 : ℝ) * tentConv (s / c) := by
    intro s
    have hrew : (fun t : ℝ => ρ₁ t * Real.cos (2 * Real.pi * s * t)) =
        fun t => ((3 / 2 : ℝ) * c) * (sinc4 (c * t) * Real.cos (2 * Real.pi * (s / c) * (c * t))) := by
      ext t; simp only [ρ₁]
      have harg : 2 * Real.pi * (s / c) * (c * t) = 2 * Real.pi * s * t := by field_simp [hc.ne']
      rw [harg]; ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left (g := fun u : ℝ => sinc4 u * Real.cos (2 * Real.pi * (s / c) * u)) c]
    rw [abs_inv, abs_of_pos hc, smul_eq_mul, sinc4_fourier_cos (s / c)]
    field_simp [hc.ne']
  have hρ₁_mass : ∫ t : ℝ, ρ₁ t = 1 := by
    have h0 := hρ₁_fourier 0
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, zero_div, tentConv_zero] at h0
    linarith
  have hρ₁_exp : ∀ s : ℝ, ∫ t : ℝ, (ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I) =
      (((3 / 2 : ℝ) * tentConv (s / c) : ℝ) : ℂ) := by
    intro s
    have hint_c : Integrable (fun t : ℝ => (ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)) volume := by
      refine hρ₁_int.mono' ?_ (ae_of_all _ fun t => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp hρ₁_meas).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const)).measurable).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hρ₁_nn t)]
    apply Complex.ext
    · have hre := Complex.reCLM.integral_comp_comm hint_c
      simp only [Complex.reCLM_apply] at hre
      rw [← hre, Complex.ofReal_re, ← hρ₁_fourier s]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    · have him := Complex.imCLM.integral_comp_comm hint_c
      simp only [Complex.imCLM_apply] at him
      rw [← him, Complex.ofReal_im]
      have hodd : (∫ t : ℝ, ((ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)).im) =
          -(∫ t : ℝ, ((ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)).im) := by
        have hmp : MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) (volume : Measure ℝ) :=
          Measure.measurePreserving_neg volume
        calc (∫ t : ℝ, ((ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)).im)
            = ∫ t : ℝ, ((ρ₁ (-t) : ℂ) * Complex.exp (↑(2 * Real.pi * s * (-t)) * Complex.I)).im :=
              (hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding _).symm
          _ = ∫ t : ℝ, -((ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)).im := by
              refine integral_congr_ae (ae_of_all _ fun t => ?_)
              dsimp only
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
                hρ₁_even, mul_neg, Real.sin_neg]
          _ = -(∫ t : ℝ, ((ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * s * t) * Complex.I)).im) :=
              integral_neg _
      linarith
  let ρ₄ : E4 → ℝ := fun x => ∏ i : Fin 4, ρ₁ (x i)
  have hρ₄_nn : ∀ x, 0 ≤ ρ₄ x := fun x => Finset.prod_nonneg fun i _ => hρ₁_nn (x i)
  have hρ₄_even : ∀ x, ρ₄ (-x) = ρ₄ x := fun x => Finset.prod_congr rfl fun i _ => hρ₁_even (x i)
  have hρ₄_meas : Measurable ρ₄ :=
    Finset.measurable_prod _ fun i _ => hρ₁_meas.comp (PiLp.continuous_apply 2 _ i).measurable
  have hρ₄_int : Integrable ρ₄ volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => ρ₁ t) (fun _ => hρ₁_int)
  have hρ₄_mass : ∫ x : E4, ρ₄ x = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
    change ∫ x : Fin 4 → ℝ, (∏ i : Fin 4, ρ₁ (x i)) = 1
    rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin 4) (t : ℝ) => ρ₁ t)]
    simp [hρ₁_mass]
  let ν : Measure E4 := volume.withDensity (fun x => ENNReal.ofReal (ρ₄ x))
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ₄_int (ae_of_all _ hρ₄_nn), hρ₄_mass, ENNReal.ofReal_one]
  have heven : ν.map (fun x : E4 => -x) = ν := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
      withDensity_apply _ hS]
    have hmp : MeasurePreserving (fun x : E4 => -x) (volume : Measure E4) (volume : Measure E4) :=
      Measure.measurePreserving_neg volume
    have hpre := hmp.setLIntegral_comp_preimage_emb (Homeomorph.neg E4).measurableEmbedding
      (fun y : E4 => ENNReal.ofReal (ρ₄ y)) S
    simpa [Function.comp_apply, hρ₄_even] using hpre
  have hsq_int : Integrable (fun x : E4 => ‖x‖ ^ 2) ν := by
    dsimp only [ν]
    rw [integrable_withDensity_iff (f := fun x : E4 => ENNReal.ofReal (ρ₄ x))
      (ENNReal.measurable_ofReal.comp hρ₄_meas)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hρ₄_nn _), norm_sq_E4, Finset.sum_mul]
    have hcoord : ∀ k : Fin 4, Integrable (fun x : E4 => (x k) ^ 2 * ρ₄ x) volume := fun k => by
      rw [← (PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
      have hprod_eq : (fun x : Fin 4 → ℝ => (x k) ^ 2 * ρ₄ (WithLp.toLp 2 x)) =
          fun x : Fin 4 → ℝ => ∏ i : Fin 4, (if i = k then (x i) ^ 2 * ρ₁ (x i) else ρ₁ (x i)) := by
        ext x
        simp only [ρ₄, WithLp.ofLp_toLp]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = k then (x i) ^ 2 * ρ₁ (x i) else ρ₁ (x i))
          (Finset.mem_univ k)]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => ρ₁ (x i)) (Finset.mem_univ k)]
        have hcongr : ∏ i ∈ Finset.univ.erase k, (if i = k then (x i) ^ 2 * ρ₁ (x i) else ρ₁ (x i)) =
            ∏ i ∈ Finset.univ.erase k, ρ₁ (x i) :=
          Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hcongr, if_pos rfl]; ring
      change Integrable (fun x : Fin 4 → ℝ => (x k) ^ 2 * ρ₄ (WithLp.toLp 2 x)) volume
      rw [hprod_eq]
      refine Integrable.fintype_prod
        (f := fun (i : Fin 4) (t : ℝ) => if i = k then t ^ 2 * ρ₁ t else ρ₁ t) fun i => ?_
      by_cases hik : i = k
      · simpa [hik] using hρ₁_sq_int
      · simpa [hik] using hρ₁_int
    have hfin := (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
    convert hfin using 1
    ext x
    simp [Fin.sum_univ_four, smul_eq_mul, mul_comm]
  have hfc : ∀ ξ : E4, fourierCos ν ξ = ∏ i : Fin 4, ((3 / 2 : ℝ) * tentConv (ξ i / c)) := by
    intro ξ
    rw [fourierCos]
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x : E4 => ENNReal.ofReal (ρ₄ x))
      (ENNReal.measurable_ofReal.comp hρ₄_meas)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hρ₄_nn _), smul_eq_mul]
    have hint_c : Integrable (fun x : E4 =>
        (ρ₄ x : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I)) volume := by
      refine hρ₄_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp hρ₄_meas).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.inner continuous_id))).mul
              continuous_const)).measurable).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hρ₄_nn x)]
    have hre := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre
    have hstep1 : (∫ x : E4, ρ₄ x * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)) =
        (∫ x : E4, (ρ₄ x : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I)).re := by
      rw [← hre]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hstep1]
    rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
    have hprod_c : (fun x : Fin 4 → ℝ =>
        (ρ₄ (WithLp.toLp 2 x) : ℂ) * Complex.exp (↑(2 * Real.pi * ⟪ξ, WithLp.toLp 2 x⟫_ℝ) * Complex.I)) =
        fun x : Fin 4 → ℝ => ∏ i : Fin 4,
          ((ρ₁ (x i) : ℂ) * Complex.exp (↑(2 * Real.pi * ξ i * x i) * Complex.I)) := by
      ext x
      simp only [ρ₄, WithLp.ofLp_toLp, Complex.ofReal_prod, Finset.prod_mul_distrib,
        ← Complex.exp_sum]
      congr 2
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    change (∫ x : Fin 4 → ℝ, (ρ₄ (WithLp.toLp 2 x) : ℂ) *
        Complex.exp (↑(2 * Real.pi * ⟪ξ, WithLp.toLp 2 x⟫_ℝ) * Complex.I)).re = _
    rw [hprod_c, integral_fintype_prod_volume_eq_prod
      (f := fun (i : Fin 4) (t : ℝ) => (ρ₁ t : ℂ) * Complex.exp (↑(2 * Real.pi * ξ i * t) * Complex.I))]
    simp_rw [hρ₁_exp]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  refine ⟨ν, ⟨hprob, heven⟩, hsq_int, fun ξ => ?_, fun ξ hξ => ?_⟩
  · rw [hfc ξ]
    exact Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (tentConv_nonneg _)
  · rw [hfc ξ]
    have hex : ∃ i : Fin 4, β / 2 ≤ |ξ i| := by
      by_contra hall
      push_neg at hall
      have hsq : ‖ξ‖ ^ 2 < β ^ 2 := by
        rw [norm_sq_E4, Fin.sum_univ_four]
        have h0 : (ξ 0) ^ 2 < (β / 2) ^ 2 := by nlinarith [abs_nonneg (ξ 0), sq_abs (ξ 0), hall 0]
        have h1 : (ξ 1) ^ 2 < (β / 2) ^ 2 := by nlinarith [abs_nonneg (ξ 1), sq_abs (ξ 1), hall 1]
        have h2 : (ξ 2) ^ 2 < (β / 2) ^ 2 := by nlinarith [abs_nonneg (ξ 2), sq_abs (ξ 2), hall 2]
        have h3 : (ξ 3) ^ 2 < (β / 2) ^ 2 := by nlinarith [abs_nonneg (ξ 3), sq_abs (ξ 3), hall 3]
        linarith
      nlinarith [norm_nonneg ξ]
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hge2 : 2 ≤ |ξ i / c| := by
      rw [abs_div, abs_of_pos hc, le_div_iff₀ hc]
      simp only [c]; linarith
    rw [tentConv_eq_zero_of_abs_ge_two hge2, mul_zero]

/-! ## 3. 4D Gaussian Probability Density & Smoothing Preserving `λ̂ ≥ -1/3` -/

/-- Normalized 4D Gaussian probability density `γ_R(y) = R⁴ exp(-π R² ‖y‖²)`. -/
def gaussDensity (R : ℝ) (y : E4) : ℝ :=
  R ^ 4 * Real.exp (-Real.pi * R ^ 2 * ‖y‖ ^ 2)

lemma gaussDensity_nonneg (R : ℝ) (y : E4) : 0 ≤ gaussDensity R y := by
  unfold gaussDensity; positivity

lemma gaussDensity_even (R : ℝ) (y : E4) : gaussDensity R (-y) = gaussDensity R y := by
  simp [gaussDensity, norm_neg]

lemma gaussDensity_continuous (R : ℝ) : Continuous (gaussDensity R) := by
  unfold gaussDensity
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

lemma gaussDensity_integrable {R : ℝ} (hR : 0 < R) : Integrable (gaussDensity R) volume := by
  have hb : 0 < ((Real.pi * R ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E4) hb 0 0
  refine (hint.norm.const_mul (R ^ 4)).mono' (gaussDensity_continuous R).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_nonneg R y), gaussDensity]
  simp only [zero_mul, add_zero]
  have hnorm : ‖Complex.exp (-↑(Real.pi * R ^ 2) * (↑‖y‖ : ℂ) ^ 2)‖ =
      Real.exp (-Real.pi * R ^ 2 * ‖y‖ ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, mul_zero, sub_zero, sq, zero_mul]
    ring
  rw [hnorm]

lemma gaussDensity_integral {R : ℝ} (hR : 0 < R) :
    ∫ y : E4, gaussDensity R y = 1 := by
  unfold gaussDensity
  rw [integral_const_mul]
  have hb : 0 < Real.pi * R ^ 2 := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E4) hb
  have hrew : (fun v : E4 => Real.exp (-Real.pi * R ^ 2 * ‖v‖ ^ 2)) =
      fun v : E4 => Real.exp (-(Real.pi * R ^ 2) * ‖v‖ ^ 2) := by
    ext v; ring_nf
  rw [hrew, h]
  have hdim : Module.finrank ℝ E4 = 4 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim]
  have hpow : (Real.pi / (Real.pi * R ^ 2)) ^ ((4 : ℕ) / 2 : ℝ) = (R ^ 4)⁻¹ := by
    have hdiv : Real.pi / (Real.pi * R ^ 2) = (R ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero, hR.ne']
    rw [hdiv, show ((4 : ℕ) / 2 : ℝ) = (2 : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hR.ne']
  rw [hpow]
  field_simp [hR.ne']

lemma gaussDensity_cos_integral {R : ℝ} (hR : 0 < R) (x : E4) :
    ∫ y : E4, gaussDensity R y * Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ) =
      Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
  have hb : 0 < ((Real.pi * R ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E4) hb (2 * Real.pi * Complex.I) x
  have hdim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  rw [hdim] at h
  have hint_c : Integrable (fun y : E4 =>
      ((R ^ 4 : ℝ) : ℂ) * Complex.exp (-↑(Real.pi * R ^ 2) * (↑‖y‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (↑⟪x, y⟫_ℝ : ℂ))) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E4) hb (2 * Real.pi * Complex.I) x).const_mul _
  have hre := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hre
  have hlhs : (∫ y : E4, gaussDensity R y * Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ)) =
      (∫ y : E4, ((R ^ 4 : ℝ) : ℂ) * Complex.exp (-↑(Real.pi * R ^ 2) * (↑‖y‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (↑⟪x, y⟫_ℝ : ℂ))).re := by
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [gaussDensity]
    rw [Complex.exp_add, ← mul_assoc]
    have h1 : Complex.exp (-↑(Real.pi * R ^ 2) * (↑‖y‖ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * R ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : (2 * ↑Real.pi * Complex.I) * (↑⟪x, y⟫_ℝ : ℂ) = ↑(2 * Real.pi * ⟪y, x⟫_ℝ) * Complex.I := by
      rw [real_inner_comm x y]; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [hlhs, integral_const_mul, h]
  have hcpow : ((Real.pi : ℂ) / ↑(Real.pi * R ^ 2)) ^ ((4 : ℕ) / 2 : ℂ) = (((R ^ 4)⁻¹ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ↑(Real.pi * R ^ 2) = (((R ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero, hR.ne']
    rw [hdiv, show ((4 : ℕ) / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; field_simp [hR.ne']
  have hexp : Complex.exp ((2 * ↑Real.pi * Complex.I) ^ 2 * (↑‖x‖ : ℂ) ^ 2 / (4 * ↑(Real.pi * R ^ 2))) =
      ((Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hI2 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hI2]
    push_cast
    field_simp [Real.pi_ne_zero, hR.ne']
  rw [hcpow, hexp, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hR.ne']

lemma gaussDensity_cos_conv_eq {R : ℝ} (hR : 0 < R) (ξ x : E4) :
    ∫ y : E4, gaussDensity R y * Real.cos (2 * Real.pi * ⟪ξ - y, x⟫_ℝ) =
      Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
  have hexp : ∀ y : E4,
      gaussDensity R y * Real.cos (2 * Real.pi * ⟪ξ - y, x⟫_ℝ) =
      Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) * (gaussDensity R y * Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ)) +
      Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ) * (gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) := by
    intro y
    rw [inner_sub_left, mul_sub, Real.cos_sub]
    ring
  have hint_cos : Integrable (fun y : E4 => gaussDensity R y * Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ)) volume := by
    refine (gaussDensity_integrable hR).mono'
      ((gaussDensity_continuous R).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg R y)]
    calc gaussDensity R y * |Real.cos (2 * Real.pi * ⟪y, x⟫_ℝ)|
        ≤ gaussDensity R y * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (gaussDensity_nonneg R y)
      _ = gaussDensity R y := mul_one _
  have hint_sin : Integrable (fun y : E4 => gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) volume := by
    refine (gaussDensity_integrable hR).mono'
      ((gaussDensity_continuous R).mul
        (Real.continuous_sin.comp (continuous_const.mul (continuous_id.inner continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg R y)]
    calc gaussDensity R y * |Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)|
        ≤ gaussDensity R y * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (gaussDensity_nonneg R y)
      _ = gaussDensity R y := mul_one _
  have hsin_zero : ∫ y : E4, gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ) = 0 := by
    have hodd : (∫ y : E4, gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) =
        -(∫ y : E4, gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) := by
      have hmp : MeasurePreserving (fun y : E4 => -y) (volume : Measure E4) (volume : Measure E4) :=
        Measure.measurePreserving_neg volume
      calc (∫ y : E4, gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ))
          = ∫ y : E4, gaussDensity R (-y) * Real.sin (2 * Real.pi * ⟪-y, x⟫_ℝ) :=
            (hmp.integral_comp (Homeomorph.neg E4).measurableEmbedding _).symm
        _ = ∫ y : E4, -(gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only
            rw [gaussDensity_even, inner_neg_left, mul_neg, Real.sin_neg]; ring
        _ = -(∫ y : E4, gaussDensity R y * Real.sin (2 * Real.pi * ⟪y, x⟫_ℝ)) := integral_neg _
    linarith
  simp_rw [hexp]
  rw [integral_add (hint_cos.const_mul _) (hint_sin.const_mul _),
    integral_const_mul, integral_const_mul, gaussDensity_cos_integral hR x, hsin_zero, mul_zero, add_zero]

/-- Gaussian damping in `x`-space (`exp(-π ‖x‖² / R²)`) preserves `fourierCos ≥ -1/3`
and equals the convolution of `fourierCos lam` with `gaussDensity R`. -/
theorem damped_fourierCos_eq_conv {lam : Measure E4} [IsFiniteMeasure lam]
    {R : ℝ} (hR : 0 < R) (ξ : E4) :
    ∫ x : E4, Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam =
      ∫ y : E4, gaussDensity R y * fourierCos lam (ξ - y) := by
  have hpair_int : Integrable (Function.uncurry fun y x : E4 =>
      gaussDensity R y * Real.cos (2 * Real.pi * ⟪ξ - y, x⟫_ℝ)) (volume.prod lam) := by
    have hdom : Integrable (fun p : E4 × E4 => gaussDensity R p.1 * (1 : ℝ)) (volume.prod lam) :=
      (gaussDensity_integrable hR).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((gaussDensity_continuous R).comp continuous_fst |>.mul
        (Real.continuous_cos.comp (continuous_const.mul
          ((continuous_const.sub continuous_fst).inner continuous_snd)))).aestronglyMeasurable
    · dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg R p.1)]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (gaussDensity_nonneg R p.1)
  have hswap := integral_integral_swap hpair_int
  have h1 : ∀ y : E4, (∫ x : E4, gaussDensity R y * Real.cos (2 * Real.pi * ⟪ξ - y, x⟫_ℝ) ∂lam) =
      gaussDensity R y * fourierCos lam (ξ - y) := fun y => by
    rw [integral_const_mul, fourierCos]
  have h2 : ∀ x : E4, (∫ y : E4, gaussDensity R y * Real.cos (2 * Real.pi * ⟪ξ - y, x⟫_ℝ)) =
      Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) := fun x => by
    rw [gaussDensity_cos_conv_eq hR ξ x, mul_comm]
  simp_rw [h1] at hswap
  simp_rw [h2] at hswap
  exact hswap.symm

theorem damped_fourierCos_ge_neg_one_third {lam : Measure E4} [IsProbabilityMeasure lam]
    (hadm : Admissible (weightOf lam)) {R : ℝ} (hR : 0 < R) (ξ : E4) :
    -(1 / 3 : ℝ) ≤
      ∫ x : E4, Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂lam := by
  rw [damped_fourierCos_eq_conv hR ξ]
  have hint_rhs : Integrable (fun y : E4 => gaussDensity R y * fourierCos lam (ξ - y)) volume := by
    refine (gaussDensity_integrable hR).mono'
      ((gaussDensity_continuous R).mul
        (fourierCos_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg R y)]
    calc gaussDensity R y * |fourierCos lam (ξ - y)|
        ≤ gaussDensity R y * 1 := mul_le_mul_of_nonneg_left (fourierCos_abs_le_one _) (gaussDensity_nonneg R y)
      _ = gaussDensity R y := mul_one _
  calc -(1 / 3 : ℝ) = ∫ y : E4, gaussDensity R y * (-(1 / 3 : ℝ)) := by
        rw [integral_mul_const, gaussDensity_integral hR, one_mul]
    _ ≤ ∫ y : E4, gaussDensity R y * fourierCos lam (ξ - y) := by
        refine integral_mono ((gaussDensity_integrable hR).mul_const _) hint_rhs fun y => ?_
        have hge : -(1 / 3 : ℝ) ≤ fourierCos lam (ξ - y) := by
          have := hadm.1 (ξ - y); rw [weightOf] at this; linarith
        exact mul_le_mul_of_nonneg_left hge (gaussDensity_nonneg R y)

end CheckerboardWeights
