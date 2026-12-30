-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Core
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 6.1: Maximum of the Symmetric Test H and Lower Bound on L(r) - W(r)

Proves:
1. For small `r > 0`, `sSup (shellH '' shellNeighborhood r) = symWorstL r`.
2. For small `r > 0`, `c * r^6 * (1 - distEven (1 / r)^2) ≤ symWorstL r - worstCost r`.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter Asymptotics
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Elementary Trigonometric Taylor Bounds -/

private lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  wlog hx : 0 ≤ x with h
  · have := h (-x) (by linarith)
    simpa [Real.cos_neg] using this
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      have hderiv : HasDerivAt f (-Real.sin t + t) t := by
        have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
          have := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
          convert this using 1; ring
        convert h1.sub h2 using 1; ring
      rw [hderiv.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_le ht0]
  have h0 : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t _
      have hderiv : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
          convert this using 1; ring
        exact h1.sub h2
      rw [hderiv.deriv]
      linarith [cos_ge_one_sub_sq_div_two t]
  have h0 : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma cos_le_one_sub_sq_add_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      have hderiv : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          have := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
            ((hasDerivAt_pow 4 t).div_const 24)
          convert this using 1; ring
        have h2 := Real.hasDerivAt_cos t
        convert h1.sub h2 using 1; ring
      rw [hderiv.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [sin_ge_sub_cube_div_six ht0]
  have h0 : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma sin_le_sub_cube_add_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      have hderiv : HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
            (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
          have := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)
          convert this using 1; ring
        exact h1.sub (Real.hasDerivAt_sin t)
      rw [hderiv.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [cos_le_one_sub_sq_add_four ht0]
  have h0 : f 0 ≤ f x := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, Real.sin_zero] at h0
  linarith

/-! ## 2. Exact Formula and Pairwise Convexity of `shellH (e₁ + z)` -/

private lemma shellH_product_formula (x : E4) :
    shellH x =
      ((∑ i : Fin 4, Real.cos (Real.pi * x i) ^ 2) +
        4 * ∏ i : Fin 4, Real.cos (Real.pi * x i)) / 8 := by
  rw [shellH, shellM_product_formula]
  ring

private lemma shellH_stdBasis_add (z : E4) :
    shellH (stdBasis 0 + z) =
      ((∑ i : Fin 4, Real.cos (Real.pi * z i) ^ 2) -
        4 * ∏ i : Fin 4, Real.cos (Real.pi * z i)) / 8 := by
  rw [shellH_product_formula, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.prod_univ_four, Fin.prod_univ_four]
  have h0 : (stdBasis 0 + z) 0 = 1 + z 0 := by simp [stdBasis]
  have h1 : (stdBasis 0 + z) 1 = z 1 := by simp [stdBasis]
  have h2 : (stdBasis 0 + z) 2 = z 2 := by simp [stdBasis]
  have h3 : (stdBasis 0 + z) 3 = z 3 := by simp [stdBasis]
  rw [h0, h1, h2, h3]
  have hpi : Real.pi * (1 + z 0) = Real.pi * z 0 + Real.pi := by ring
  rw [hpi, Real.cos_add_pi, neg_sq]
  ring

private def hSqrt (t : ℝ) : ℝ := Real.cos (Real.pi * Real.sqrt t)

private def gSqrt (t : ℝ) : ℝ := hSqrt t ^ 2

private def hSqrt' (t : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 2) * (Real.sin (Real.pi * Real.sqrt t) / (Real.pi * Real.sqrt t))

private def hSqrt'' (t : ℝ) : ℝ :=
  (Real.pi ^ 4 / 4) *
    ((Real.sin (Real.pi * Real.sqrt t) -
      Real.pi * Real.sqrt t * Real.cos (Real.pi * Real.sqrt t)) /
      (Real.pi * Real.sqrt t) ^ 3)

private lemma hSqrt_zero : hSqrt 0 = 1 := by simp [hSqrt]

private lemma gSqrt_zero : gSqrt 0 = 1 := by simp [gSqrt, hSqrt_zero]

private lemma gSqrt_eq {t : ℝ} : gSqrt t = (1 + hSqrt (4 * t)) / 2 := by
  simp only [gSqrt, hSqrt]
  have hsq : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  rw [hsq]
  have harg : Real.pi * (2 * Real.sqrt t) = 2 * (Real.pi * Real.sqrt t) := by ring
  rw [harg, Real.cos_two_mul]
  ring

private lemma hasDerivAt_hSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt hSqrt (hSqrt' t) t := by
  have hu : HasDerivAt (fun s => Real.pi * Real.sqrt s) (Real.pi * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul Real.pi
  have hc := (Real.hasDerivAt_cos (Real.pi * Real.sqrt t)).comp t hu
  have hfun : (Real.cos ∘ fun s => Real.pi * Real.sqrt s) = hSqrt := rfl
  rw [hfun] at hc
  convert hc using 1
  simp only [hSqrt']
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma hasDerivAt_hSqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt hSqrt' (hSqrt'' t) t := by
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu_pos : Real.pi * Real.sqrt t ≠ 0 := mul_ne_zero hpi hrt
  have hu : HasDerivAt (fun s => Real.pi * Real.sqrt s) (Real.pi * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul Real.pi
  have hsin : HasDerivAt (fun s => Real.sin (Real.pi * Real.sqrt s))
      (Real.cos (Real.pi * Real.sqrt t) * (Real.pi * (1 / (2 * Real.sqrt t)))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * Real.sqrt t)).comp t hu
  have hdiv : HasDerivAt (fun s => Real.sin (Real.pi * Real.sqrt s) / (Real.pi * Real.sqrt s))
      ((Real.cos (Real.pi * Real.sqrt t) * (Real.pi * (1 / (2 * Real.sqrt t))) * (Real.pi * Real.sqrt t) -
        Real.sin (Real.pi * Real.sqrt t) * (Real.pi * (1 / (2 * Real.sqrt t)))) /
        (Real.pi * Real.sqrt t) ^ 2) t :=
    hsin.div hu hu_pos
  have hmul : HasDerivAt hSqrt'
      (-(Real.pi ^ 2 / 2) *
        ((Real.cos (Real.pi * Real.sqrt t) * (Real.pi * (1 / (2 * Real.sqrt t))) * (Real.pi * Real.sqrt t) -
          Real.sin (Real.pi * Real.sqrt t) * (Real.pi * (1 / (2 * Real.sqrt t)))) /
          (Real.pi * Real.sqrt t) ^ 2)) t :=
    hdiv.const_mul (-(Real.pi ^ 2 / 2))
  convert hmul using 1
  simp only [hSqrt'']
  field_simp
  ring

private lemma hasDerivAt_gSqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt gSqrt (2 * hSqrt' (4 * t)) t := by
  have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hcomp : HasDerivAt (fun s => hSqrt (4 * s)) (hSqrt' (4 * t) * 4) t :=
    (hasDerivAt_hSqrt (by linarith : 0 < 4 * t)).comp t h4
  have hadd := (hcomp.const_add 1).div_const 2
  have hfun : (fun s => (1 + hSqrt (4 * s)) / 2) = gSqrt := funext fun _ => gSqrt_eq.symm
  rw [hfun] at hadd
  convert hadd using 1
  ring

private lemma hasDerivAt_gSqrt' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => 2 * hSqrt' (4 * s)) (8 * hSqrt'' (4 * t)) t := by
  have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hcomp : HasDerivAt (fun s => hSqrt' (4 * s)) (hSqrt'' (4 * t) * 4) t :=
    (hasDerivAt_hSqrt' (by linarith : 0 < 4 * t)).comp t h4
  have hmul := hcomp.const_mul 2
  convert hmul using 1
  ring

private lemma pi_sqrt_le_one {t : ℝ} (ht1 : t ≤ 1 / 16) :
    Real.pi * Real.sqrt t ≤ 1 := by
  have hsq : Real.sqrt t ≤ 1 / 4 := by
    calc Real.sqrt t ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt ht1
      _ = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.sqrt_nonneg t]

private lemma hSqrt''_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) :
    (7 / 96 : ℝ) * Real.pi ^ 4 ≤ hSqrt'' t ∧ hSqrt'' t ≤ (41 / 480 : ℝ) * Real.pi ^ 4 := by
  set u := Real.pi * Real.sqrt t
  have hu0 : 0 < u := mul_pos Real.pi_pos (Real.sqrt_pos.mpr ht0)
  have hu1 : u ≤ 1 := pi_sqrt_le_one ht1
  have hu3 : 0 < u ^ 3 := pow_pos hu0 3
  have hlb_num : (7 / 24 : ℝ) * u ^ 3 ≤ Real.sin u - u * Real.cos u := by
    have hsin := sin_ge_sub_cube_div_six hu0.le
    have hcos := cos_le_one_sub_sq_add_four hu0.le
    have hu5 : u ^ 5 ≤ u ^ 3 := by
      have : u ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    nlinarith
  have hub_num : Real.sin u - u * Real.cos u ≤ (41 / 120 : ℝ) * u ^ 3 := by
    have hsin := sin_le_sub_cube_add_five hu0.le
    have hcos := cos_ge_one_sub_sq_div_two u
    have hu5 : u ^ 5 ≤ u ^ 3 := by
      have : u ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    nlinarith
  have hlb_div : (7 / 24 : ℝ) ≤ (Real.sin u - u * Real.cos u) / u ^ 3 := by
    rw [le_div_iff₀ hu3]; exact hlb_num
  have hub_div : (Real.sin u - u * Real.cos u) / u ^ 3 ≤ (41 / 120 : ℝ) := by
    rw [div_le_iff₀ hu3]; exact hub_num
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  constructor
  · change (7 / 96 : ℝ) * Real.pi ^ 4 ≤ (Real.pi ^ 4 / 4) * ((Real.sin u - u * Real.cos u) / u ^ 3)
    nlinarith
  · change (Real.pi ^ 4 / 4) * ((Real.sin u - u * Real.cos u) / u ^ 3) ≤ (41 / 480 : ℝ) * Real.pi ^ 4
    nlinarith

private lemma hSqrt'_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) :
    hSqrt' t ≤ -(5 / 12 : ℝ) * Real.pi ^ 2 := by
  set u := Real.pi * Real.sqrt t
  have hu0 : 0 < u := mul_pos Real.pi_pos (Real.sqrt_pos.mpr ht0)
  have hu1 : u ≤ 1 := pi_sqrt_le_one ht1
  have hsin := sin_ge_sub_cube_div_six hu0.le
  have hdiv : (5 / 6 : ℝ) ≤ Real.sin u / u := by
    rw [le_div_iff₀ hu0]
    have : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
    nlinarith
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  change -(Real.pi ^ 2 / 2) * (Real.sin u / u) ≤ -(5 / 12 : ℝ) * Real.pi ^ 2
  nlinarith

private lemma gSqrt_superadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 / 64) :
    (Real.pi ^ 4 / 2) * a * b ≤ gSqrt (a + b) + 1 - gSqrt a - gSqrt b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [gSqrt_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [gSqrt_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let ψ : ℝ → ℝ := fun x => gSqrt (x + b) - gSqrt x
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 a) := by
    refine Continuous.continuousOn ?_
    unfold ψ gSqrt hSqrt
    fun_prop
  have hψ_deriv : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt ψ (2 * hSqrt' (4 * (x + b)) - 2 * hSqrt' (4 * x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => gSqrt (y + b)) (2 * hSqrt' (4 * (x + b)) * 1) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_gSqrt (by linarith [hx.1, hb'] : 0 < x + b)).comp x
          ((hasDerivAt_id' x).add_const b)
    have h2 := hasDerivAt_gSqrt hx.1
    convert h1.sub h2 using 1; ring
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope ψ _ ha' hψ_cont hψ_deriv
  have hψ_diff : gSqrt (a + b) + 1 - gSqrt a - gSqrt b = ψ a - ψ 0 := by
    simp only [ψ, zero_add, gSqrt_zero]; ring
  have hstep1 : ψ a - ψ 0 = a * (2 * hSqrt' (4 * (ξ + b)) - 2 * hSqrt' (4 * ξ)) := by
    rw [sub_zero] at hslope1
    have := (eq_div_iff ha'.ne').mp hslope1
    linarith
  have hξ_pos : 0 < ξ := hξ.1
  let φ : ℝ → ℝ := fun x => 2 * hSqrt' (4 * x)
  have hφ_cont : ContinuousOn φ (Set.Icc ξ (ξ + b)) := by
    intro x hx
    exact (hasDerivAt_gSqrt' (lt_of_lt_of_le hξ_pos hx.1)).continuousAt.continuousWithinAt
  have hφ_deriv : ∀ x ∈ Set.Ioo ξ (ξ + b), HasDerivAt φ (8 * hSqrt'' (4 * x)) x :=
    fun x hx => hasDerivAt_gSqrt' (lt_trans hξ_pos hx.1)
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope φ _ (by linarith : ξ < ξ + b) hφ_cont hφ_deriv
  have hstep2 : 2 * hSqrt' (4 * (ξ + b)) - 2 * hSqrt' (4 * ξ) = b * (8 * hSqrt'' (4 * η)) := by
    have hsub : ξ + b - ξ = b := by ring
    rw [hsub] at hslope2
    have := (eq_div_iff hb'.ne').mp hslope2
    dsimp only [φ] at this
    linarith
  have hη_pos : 0 < 4 * η := by linarith [hη.1, hξ_pos]
  have hη_le : 4 * η ≤ 1 / 16 := by linarith [hη.2, hξ.2, hab]
  have hlb := (hSqrt''_bounds hη_pos hη_le).1
  rw [hψ_diff, hstep1, hstep2]
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hab_pos : 0 < a * b := mul_pos ha' hb'
  nlinarith

private lemma hSqrt_submult {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 / 64) :
    hSqrt (a + b) - hSqrt a * hSqrt b ≤ 0 := by
  by_cases ha0 : a = 0
  · subst ha0; simp [hSqrt_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [hSqrt_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let q : ℝ → ℝ := fun x => hSqrt (x + b) - hSqrt x * hSqrt b
  have hq_cont : ContinuousOn q (Set.Icc 0 a) := by
    refine Continuous.continuousOn ?_
    unfold q hSqrt; fun_prop
  have hq_deriv : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt q (hSqrt' (x + b) - hSqrt' x * hSqrt b) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => hSqrt (y + b)) (hSqrt' (x + b) * 1) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_hSqrt (by linarith [hx.1, hb'] : 0 < x + b)).comp x
          ((hasDerivAt_id' x).add_const b)
    have h2 := (hasDerivAt_hSqrt hx.1).mul_const (hSqrt b)
    convert h1.sub h2 using 1; ring
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope q _ ha' hq_cont hq_deriv
  have hq0 : q 0 = 0 := by simp [q, hSqrt_zero]
  have hstep1 : q a = a * (hSqrt' (ξ + b) - hSqrt' ξ * hSqrt b) := by
    rw [hq0, sub_zero, sub_zero] at hslope1
    have := (eq_div_iff ha'.ne').mp hslope1
    linarith
  have hξ_pos : 0 < ξ := hξ.1
  let rfn : ℝ → ℝ := fun y => hSqrt' (ξ + y) - hSqrt' ξ * hSqrt y
  have hr_cont : ContinuousOn rfn (Set.Icc 0 b) := by
    refine ContinuousOn.sub ?_ ?_
    · intro y hy
      exact ((hasDerivAt_hSqrt' (by linarith [hξ_pos, hy.1] : 0 < ξ + y)).comp y
        ((hasDerivAt_id y).const_add ξ)).continuousAt.continuousWithinAt
    · refine Continuous.continuousOn ?_
      unfold hSqrt; fun_prop
  have hr_deriv : ∀ y ∈ Set.Ioo 0 b,
      HasDerivAt rfn (hSqrt'' (ξ + y) - hSqrt' ξ * hSqrt' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun z => hSqrt' (ξ + z)) (hSqrt'' (ξ + y) * 1) y :=
      (hasDerivAt_hSqrt' (by linarith [hξ_pos, hy.1] : 0 < ξ + y)).comp y
        ((hasDerivAt_id y).const_add ξ)
    have h2 := (hasDerivAt_hSqrt hy.1).const_mul (hSqrt' ξ)
    convert h1.sub h2 using 1; ring
  obtain ⟨ζ, hζ, hslope2⟩ := exists_hasDerivAt_eq_slope rfn _ hb' hr_cont hr_deriv
  have hr0 : rfn 0 = 0 := by simp [rfn, hSqrt_zero]
  have hstep2 : rfn b = b * (hSqrt'' (ξ + ζ) - hSqrt' ξ * hSqrt' ζ) := by
    rw [hr0, sub_zero, sub_zero] at hslope2
    have := (eq_div_iff hb'.ne').mp hslope2
    linarith
  have hξζ_pos : 0 < ξ + ζ := by linarith [hξ_pos, hζ.1]
  have hξζ_le : ξ + ζ ≤ 1 / 16 := by linarith [hξ.2, hζ.2, hab]
  have hξ_le : ξ ≤ 1 / 16 := by linarith [hξ.2, hab, hb]
  have hζ_le : ζ ≤ 1 / 16 := by linarith [hζ.2, hab, ha]
  have h1 := (hSqrt''_bounds hξζ_pos hξζ_le).2
  have h2 := hSqrt'_le hξ_pos hξ_le
  have h3 := hSqrt'_le hζ.1 hζ_le
  have hprod : (25 / 144 : ℝ) * Real.pi ^ 4 ≤ hSqrt' ξ * hSqrt' ζ := by
    have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    nlinarith
  have hneg : hSqrt'' (ξ + ζ) - hSqrt' ξ * hSqrt' ζ ≤ 0 := by
    have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
    nlinarith
  have hab_pos : 0 < a * b := mul_pos ha' hb'
  change q a ≤ 0
  rw [hstep1]
  change a * rfn b ≤ 0
  rw [hstep2]
  nlinarith

private lemma hSqrt_nonneg {t : ℝ} (ht1 : t ≤ 1 / 16) : 0 ≤ hSqrt t := by
  unfold hSqrt
  have h1 : Real.pi * Real.sqrt t ≤ 1 := pi_sqrt_le_one ht1
  have h0 : 0 ≤ Real.pi * Real.sqrt t := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg t)
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

private lemma pair_merge_step {a b P : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 / 64)
    (hP : 0 ≤ P) :
    (Real.pi ^ 4 / 2) * a * b ≤
      (gSqrt (a + b) + 1 - 4 * hSqrt (a + b) * P) -
        (gSqrt a + gSqrt b - 4 * hSqrt a * hSqrt b * P) := by
  have h1 := gSqrt_superadd ha hb hab
  have h2 := hSqrt_submult ha hb hab
  nlinarith

/-- Exact simplex bound: for `‖z‖ ≤ 1/8`, `L(‖z‖) - H(e₁ + z) ≥ (π⁴/32) (‖z‖⁴ - ∑ (z i)⁴)`. -/
private lemma symWorstL_sub_shellH_ge (z : E4) (hz : ‖z‖ ≤ 1 / 8) :
    (Real.pi ^ 4 / 32) * (‖z‖ ^ 4 - ∑ i : Fin 4, (z i) ^ 4) ≤
      symWorstL ‖z‖ - shellH (stdBasis 0 + z) := by
  let t : Fin 4 → ℝ := fun i => (z i) ^ 2
  have ht0 : ∀ i, 0 ≤ t i := fun i => sq_nonneg (z i)
  set S := ‖z‖ ^ 2
  have hS_eq : S = t 0 + t 1 + t 2 + t 3 := by
    simp only [S, t, norm_sq_E4, Fin.sum_univ_four]
  have hS_le : S ≤ 1 / 64 := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  have hcos_eq : ∀ i : Fin 4, Real.cos (Real.pi * z i) = hSqrt (t i) := by
    intro i
    simp only [hSqrt, t, Real.sqrt_sq_eq_abs]
    by_cases hzi : 0 ≤ z i
    · rw [abs_of_nonneg hzi]
    · rw [abs_of_neg (not_le.mp hzi), mul_neg, Real.cos_neg]
  have hH : shellH (stdBasis 0 + z) =
      (gSqrt (t 0) + gSqrt (t 1) + gSqrt (t 2) + gSqrt (t 3) -
        4 * (hSqrt (t 0) * hSqrt (t 1) * hSqrt (t 2) * hSqrt (t 3))) / 8 := by
    rw [shellH_stdBasis_add, Fin.sum_univ_four, Fin.prod_univ_four]
    simp only [hcos_eq, gSqrt]
  have hL : symWorstL ‖z‖ = (3 + gSqrt S - 4 * hSqrt S) / 8 := by
    simp only [symWorstL, gSqrt, hSqrt, S, Real.sqrt_sq (norm_nonneg z)]
  have hP1 : 0 ≤ hSqrt (t 2) * hSqrt (t 3) :=
    mul_nonneg (hSqrt_nonneg (by linarith [ht0 0, ht0 1, ht0 3]))
      (hSqrt_nonneg (by linarith [ht0 0, ht0 1, ht0 2]))
  have hP2 : 0 ≤ hSqrt (t 3) :=
    hSqrt_nonneg (by linarith [ht0 0, ht0 1, ht0 2])
  have hs1 := pair_merge_step (ht0 0) (ht0 1) (by linarith [ht0 2, ht0 3]) hP1
  have hs2 := pair_merge_step (add_nonneg (ht0 0) (ht0 1)) (ht0 2) (by linarith [ht0 3]) hP2
  have hs3 := pair_merge_step (add_nonneg (add_nonneg (ht0 0) (ht0 1)) (ht0 2)) (ht0 3)
    (by linarith) zero_le_one
  have hsum_t4 : ∑ i : Fin 4, (z i) ^ 4 = (t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 + (t 3) ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [t]; ring
  have hS4 : ‖z‖ ^ 4 = S ^ 2 := by ring
  rw [hH, hL, hS4, hsum_t4, hS_eq]
  nlinarith

/-! ## 3. Monotonicity of `symWorstL` and Quantitative Gap Bound -/

private lemma symWorstL_sub_ge {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1 / 8) :
    (Real.pi ^ 2 / 10) * (r ^ 2 - s ^ 2) ≤ symWorstL r - symWorstL s := by
  let f : ℝ → ℝ := fun t => -Real.cos (Real.pi * t) - (5 / 12 : ℝ) * Real.pi ^ 2 * t ^ 2
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8)) ?_ ?_ ?_
    · fun_prop
    · exact fun t _ => (by fun_prop : DifferentiableAt ℝ f t).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt f (Real.pi * Real.sin (Real.pi * t) - (5 / 6 : ℝ) * Real.pi ^ 2 * t) t := by
        have h1 : HasDerivAt (fun x => -Real.cos (Real.pi * x)) (Real.pi * Real.sin (Real.pi * t)) t := by
          have hc : HasDerivAt (fun x => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
            (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
          convert hc.neg using 1; ring
        have h2 : HasDerivAt (fun x => (5 / 12 : ℝ) * Real.pi ^ 2 * x ^ 2)
            ((5 / 6 : ℝ) * Real.pi ^ 2 * t) t := by
          have := (hasDerivAt_pow 2 t).const_mul ((5 / 12 : ℝ) * Real.pi ^ 2)
          convert this using 1; ring
        exact h1.sub h2
      rw [hderiv.deriv]
      have hu0 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht.1.le
      have hu1 : Real.pi * t ≤ 1 := by nlinarith [Real.pi_lt_four, ht.1, ht.2]
      have hsin := sin_ge_sub_cube_div_six hu0
      have hu3 : (Real.pi * t) ^ 3 ≤ Real.pi * t := by nlinarith [sq_nonneg (Real.pi * t)]
      nlinarith [Real.pi_pos]
  have hcos_diff : (5 / 12 : ℝ) * Real.pi ^ 2 * (r ^ 2 - s ^ 2) ≤
      Real.cos (Real.pi * s) - Real.cos (Real.pi * r) := by
    have hle := hf_mono ⟨hs, hsr.trans hr⟩ ⟨hs.trans hsr, hr⟩ hsr
    simp only [f] at hle
    linarith
  have hL_id : symWorstL r - symWorstL s =
      (Real.cos (Real.pi * s) - Real.cos (Real.pi * r)) *
        (4 - Real.cos (Real.pi * r) - Real.cos (Real.pi * s)) / 8 := by
    simp only [symWorstL]; ring
  rw [hL_id]
  have hcr : Real.cos (Real.pi * r) ≤ 1 := Real.cos_le_one _
  have hcs : Real.cos (Real.pi * s) ≤ 1 := Real.cos_le_one _
  have hdiff_nn : 0 ≤ Real.cos (Real.pi * s) - Real.cos (Real.pi * r) := by
    have : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith
    nlinarith [sq_nonneg Real.pi]
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hsq_nn : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith
  nlinarith

private lemma shellH_le_symWorstL_on_neighborhood {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8)
    {ξ : E4} (hξ : ξ ∈ shellNeighborhood r) :
    shellH ξ ≤ symWorstL r := by
  rcases hξ with ⟨u, hu, hdist⟩
  obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu
  let z : E4 := g.symm (ξ - u)
  have hz_norm : ‖z‖ ≤ r := by
    rw [show ‖z‖ = ‖ξ - u‖ from g.symm.norm_map (ξ - u)]
    simpa [dist_eq_norm] using hdist
  have hξ_eq : ξ = g (stdBasis 0 + z) := by
    rw [map_add, hgu, g.apply_symm_apply]
    abel
  rw [hξ_eq, shellH_comp_sym hgsym]
  have h1 := symWorstL_sub_shellH_ge z (hz_norm.trans hr)
  have h2 := symWorstL_sub_ge (norm_nonneg z) hz_norm hr
  have h4 : ∑ i : Fin 4, (z i) ^ 4 ≤ ‖z‖ ^ 4 := by
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, norm_sq_E4, Fin.sum_univ_four, Fin.sum_univ_four]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have hterm1 : 0 ≤ (Real.pi ^ 4 / 32) * (‖z‖ ^ 4 - ∑ i : Fin 4, (z i) ^ 4) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h4)
  have hterm2 : 0 ≤ (Real.pi ^ 2 / 10) * (r ^ 2 - ‖z‖ ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [norm_nonneg z])
  linarith

private lemma sSup_shellH_shellNeighborhood {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8) :
    sSup (shellH '' shellNeighborhood r) = symWorstL r := by
  have hmem : (1 + r) • stdBasis 0 ∈ shellNeighborhood r := by
    refine ⟨stdBasis 0, ?_, ?_⟩
    · rw [shellU_eq_union, Finset.mem_union]
      left
      rw [shellAxes, Finset.mem_image]
      refine ⟨(0, true), Finset.mem_univ _, ?_⟩
      simp [signedAxisVec, boolSign]
    · rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        norm_stdBasis, mul_one, Real.norm_of_nonneg hr0]
  have hne : (shellH '' shellNeighborhood r).Nonempty := ⟨_, ⟨(1 + r) • stdBasis 0, hmem, rfl⟩⟩
  have hbdd : BddAbove (shellH '' shellNeighborhood r) :=
    ⟨symWorstL r, by rintro _ ⟨ξ, hξ, rfl⟩; exact shellH_le_symWorstL_on_neighborhood hr0 hr hξ⟩
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨ξ, hξ, rfl⟩; exact shellH_le_symWorstL_on_neighborhood hr0 hr hξ)
  · rw [symWorstL_eq_shellH]
    exact le_csSup hbdd ⟨(1 + r) • stdBasis 0, hmem, rfl⟩

/-- Quantitative lower bound `(2)` of Section 6.1 around `stdBasis 0`. -/
private lemma quantitative_gap_stdBasis {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8)
    (v : E4) (hv : ‖v‖ ≤ 1) :
    ∃ (i₀ : Fin 4) (s₀ : Bool),
      (1 / 4 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2) + r ^ 4 * ‖v - signedAxisVec i₀ s₀‖ ^ 2) ≤
        symWorstL r - shellH (stdBasis 0 + r • v) := by
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => (v i) ^ 2) hne
  let s₀ : Bool := decide (0 ≤ v i₀)
  refine ⟨i₀, s₀, ?_⟩
  have hsign : boolSign s₀ * v i₀ = |v i₀| := by
    by_cases h0 : 0 ≤ v i₀
    · simp [s₀, h0, boolSign, abs_of_nonneg h0]
    · simp [s₀, h0, boolSign, abs_of_neg (not_le.mp h0)]
  have hdiff_sq : ‖v - signedAxisVec i₀ s₀‖ ^ 2 = ‖v‖ ^ 2 + 1 - 2 * |v i₀| := by
    rw [norm_sub_sq_real, norm_signedAxisVec, inner_signedAxisVec, hsign]; ring
  have hnorm_rv : ‖r • v‖ = r * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr0]
  have h1 := symWorstL_sub_ge (mul_nonneg hr0 (norm_nonneg v))
    (by nlinarith : r * ‖v‖ ≤ r) hr
  have h2 := symWorstL_sub_shellH_ge (r • v) (by rw [hnorm_rv]; nlinarith)
  rw [hnorm_rv] at h2
  have hsum4_rv : ∑ i : Fin 4, ((r • v) i) ^ 4 = r ^ 4 * ∑ i : Fin 4, (v i) ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (r * v i) ^ 4 = r ^ 4 * (v i) ^ 4; ring
  rw [hsum4_rv] at h2
  have hmax_le : ∑ i : Fin 4, (v i) ^ 4 ≤ ‖v‖ ^ 2 * (v i₀) ^ 2 := by
    rw [norm_sq_E4, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (v i) ^ 2 ≤ (v i₀) ^ 2 := hi₀ i (Finset.mem_univ i)
    have hnn : 0 ≤ (v i) ^ 2 := sq_nonneg (v i)
    nlinarith
  have hgap_tot :
      (Real.pi ^ 2 / 10) * r ^ 2 * (1 - ‖v‖ ^ 2) +
        (Real.pi ^ 4 / 32) * r ^ 4 * (‖v‖ ^ 2 * (‖v‖ ^ 2 - (v i₀) ^ 2)) ≤
        symWorstL r - shellH (stdBasis 0 + r • v) := by
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
    have hsub1 : (r * ‖v‖) ^ 4 - r ^ 4 * ∑ i : Fin 4, (v i) ^ 4 ≥
        r ^ 4 * (‖v‖ ^ 2 * (‖v‖ ^ 2 - (v i₀) ^ 2)) := by
      have : (r * ‖v‖) ^ 4 = r ^ 4 * (‖v‖ ^ 2 * ‖v‖ ^ 2) := by ring
      nlinarith
    have hsub2 : r ^ 2 - (r * ‖v‖) ^ 2 = r ^ 2 * (1 - ‖v‖ ^ 2) := by ring
    rw [hsub2] at h1
    nlinarith
  have hpi2_lb : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi4_lb : (81 : ℝ) ≤ Real.pi ^ 4 := by nlinarith [Real.pi_gt_three]
  have hr2_le : r ^ 2 ≤ 1 / 64 := by nlinarith
  have hv_le1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hvi_le : (v i₀) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_E4]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀)
  have habs_le : |v i₀| ≤ 1 := by
    have : |v i₀| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (v i₀)]
  have h1v_nn : 0 ≤ 1 - ‖v‖ ^ 2 := by linarith
  have hdiff_nn : 0 ≤ ‖v‖ ^ 2 - (v i₀) ^ 2 := by linarith
  have hterm1_lb : (9 / 10 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) ≤
      (Real.pi ^ 2 / 10) * r ^ 2 * (1 - ‖v‖ ^ 2) := by
    have hnn : 0 ≤ r ^ 2 * (1 - ‖v‖ ^ 2) := mul_nonneg (sq_nonneg r) h1v_nn
    have hmul := mul_le_mul_of_nonneg_right (show (9 / 10 : ℝ) ≤ Real.pi ^ 2 / 10 by linarith) hnn
    linarith [show (Real.pi ^ 2 / 10) * (r ^ 2 * (1 - ‖v‖ ^ 2)) = (Real.pi ^ 2 / 10) * r ^ 2 * (1 - ‖v‖ ^ 2) by ring]
  by_cases hsmall : ‖v‖ ^ 2 ≤ 1 / 4
  · have hvu_le : ‖v - signedAxisVec i₀ s₀‖ ^ 2 ≤ 4 := by
      rw [hdiff_sq]; nlinarith [abs_nonneg (v i₀)]
    have h1v : (3 / 4 : ℝ) ≤ 1 - ‖v‖ ^ 2 := by linarith
    have hterm2_nn : 0 ≤ (Real.pi ^ 4 / 32) * r ^ 4 * (‖v‖ ^ 2 * (‖v‖ ^ 2 - (v i₀) ^ 2)) := by
      positivity
    have hr4_vu : r ^ 4 * ‖v - signedAxisVec i₀ s₀‖ ^ 2 ≤ (1 / 12 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) := by
      have h4r : r ^ 4 ≤ (1 / 64 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg r]
      have h1 : r ^ 4 * ‖v - signedAxisVec i₀ s₀‖ ^ 2 ≤ ((1 / 64 : ℝ) * r ^ 2) * 4 :=
        mul_le_mul h4r hvu_le (sq_nonneg _) (by positivity)
      have h2 : (1 / 16 : ℝ) * r ^ 2 ≤ (1 / 12 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h1v (show (0 : ℝ) ≤ (1 / 12 : ℝ) * r ^ 2 by positivity)
        linarith [show (1 / 12 : ℝ) * r ^ 2 * (1 - ‖v‖ ^ 2) = (1 / 12 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) by ring]
      linarith
    have hr2_nn : 0 ≤ r ^ 2 * (1 - ‖v‖ ^ 2) := mul_nonneg (sq_nonneg r) h1v_nn
    linarith
  · push Not at hsmall
    have hvu_bound : ‖v - signedAxisVec i₀ s₀‖ ^ 2 ≤
        (1 - ‖v‖ ^ 2) + 2 * (‖v‖ ^ 2 - (v i₀) ^ 2) := by
      rw [hdiff_sq]
      have h1 : (1 - |v i₀|) ^ 2 ≤ 1 - |v i₀| := by
        have : 0 ≤ 1 - |v i₀| := by linarith
        have : 1 - |v i₀| ≤ 1 := by linarith [abs_nonneg (v i₀)]
        nlinarith
      have h2 : 1 - |v i₀| ≤ 1 - (v i₀) ^ 2 := by
        have : |v i₀| ^ 2 ≤ |v i₀| := by nlinarith [abs_nonneg (v i₀)]
        rw [sq_abs] at this; linarith
      have h3 : (1 - |v i₀|) ^ 2 = 1 - 2 * |v i₀| + (v i₀) ^ 2 := by
        rw [← sq_abs (v i₀)]; ring
      linarith
    have hterm2_lb : (1 / 2 : ℝ) * (r ^ 4 * (‖v‖ ^ 2 - (v i₀) ^ 2)) ≤
        (Real.pi ^ 4 / 32) * r ^ 4 * (‖v‖ ^ 2 * (‖v‖ ^ 2 - (v i₀) ^ 2)) := by
      have hcoeff2 : (1 / 4 : ℝ) * (‖v‖ ^ 2 - (v i₀) ^ 2) ≤ ‖v‖ ^ 2 * (‖v‖ ^ 2 - (v i₀) ^ 2) :=
        mul_le_mul_of_nonneg_right hsmall.le hdiff_nn
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      have ha : (81 / 32 : ℝ) * r ^ 4 ≤ (Real.pi ^ 4 / 32) * r ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) hr4_nn
      have hmul := mul_le_mul ha hcoeff2 (by positivity) (by positivity)
      have hconst : (1 / 2 : ℝ) * (r ^ 4 * (‖v‖ ^ 2 - (v i₀) ^ 2)) ≤
          (81 / 32 : ℝ) * r ^ 4 * ((1 / 4 : ℝ) * (‖v‖ ^ 2 - (v i₀) ^ 2)) := by
        have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 81 / 128 by norm_num)
          (mul_nonneg hr4_nn hdiff_nn)
        linarith
      linarith
    have hr4_1v : r ^ 4 * (1 - ‖v‖ ^ 2) ≤ (1 / 64 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) := by
      have h4r : r ^ 4 ≤ (1 / 64 : ℝ) * r ^ 2 := by
        have := mul_le_mul_of_nonneg_right hr2_le (sq_nonneg r)
        linarith [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
      have := mul_le_mul_of_nonneg_right h4r h1v_nn
      linarith [show (1 / 64 : ℝ) * r ^ 2 * (1 - ‖v‖ ^ 2) = (1 / 64 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2)) by ring]
    have hr4_vu : r ^ 4 * ‖v - signedAxisVec i₀ s₀‖ ^ 2 ≤
        r ^ 4 * (1 - ‖v‖ ^ 2) + 2 * (r ^ 4 * (‖v‖ ^ 2 - (v i₀) ^ 2)) := by
      have hr4_nn : 0 ≤ r ^ 4 := by positivity
      calc r ^ 4 * ‖v - signedAxisVec i₀ s₀‖ ^ 2
          ≤ r ^ 4 * ((1 - ‖v‖ ^ 2) + 2 * (‖v‖ ^ 2 - (v i₀) ^ 2)) :=
            mul_le_mul_of_nonneg_left hvu_bound hr4_nn
        _ = _ := by ring
    have hr2_nn : 0 ≤ r ^ 2 * (1 - ‖v‖ ^ 2) := mul_nonneg (sq_nonneg r) h1v_nn
    linarith

/-! ## 4. Elementary Upper Bound on `shellH ((1 + δ) • w) - symWorstL δ` -/

private lemma abs_one_sub_cos_le_half_sq (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hl := cos_ge_one_sub_sq_div_two x
  have hu := Real.cos_le_one x
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma abs_prod3_sub_one_le (a b c : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b * c - 1| ≤ |1 - a| + |1 - b| + |1 - c| := by
  have hid : a * b * c - 1 = -(1 - a) * (b * c) - (1 - b) * c - (1 - c) := by ring
  rw [hid]
  have hbc : |b| * |c| ≤ 1 := by nlinarith [abs_nonneg b, abs_nonneg c]
  calc |-(1 - a) * (b * c) - (1 - b) * c - (1 - c)|
      ≤ |-(1 - a) * (b * c) - (1 - b) * c| + |1 - c| := abs_sub _ _
    _ ≤ |-(1 - a) * (b * c)| + |(1 - b) * c| + |1 - c| := by
        linarith [abs_sub (-(1 - a) * (b * c)) ((1 - b) * c)]
    _ = |1 - a| * (|b| * |c|) + |1 - b| * |c| + |1 - c| := by
        simp only [abs_mul, abs_neg]
    _ ≤ |1 - a| * 1 + |1 - b| * 1 + |1 - c| := by
        have h1 : |1 - a| * (|b| * |c|) ≤ |1 - a| * 1 :=
          mul_le_mul_of_nonneg_left hbc (abs_nonneg _)
        have h2 : |1 - b| * |c| ≤ |1 - b| * 1 :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        linarith
    _ = _ := by ring

private lemma shellH_dilated_sub_symWorstL_le {δ r : ℝ} (hδ : |δ| ≤ r) (hr : r ≤ 1 / 8)
    (w : E4) (hw : ‖w‖ ≤ 1) :
    shellH ((1 + δ) • w) - symWorstL δ ≤
      (4 * Real.pi ^ 2) * (‖w - stdBasis 0‖ ^ 2 + r * (1 - ‖w‖ ^ 2)) := by
  have hδ1 : |δ| ≤ 1 := hδ.trans (by linarith)
  have h1δ_pos : 0 ≤ 1 + δ := by linarith [(abs_le.mp hδ1).1]
  have h1δ_le : 1 + δ ≤ 2 := by linarith [(abs_le.mp hδ1).2]
  have h1δ_sq : (1 + δ) ^ 2 ≤ 4 := by nlinarith
  have hr_nn : 0 ≤ r := (abs_nonneg δ).trans hδ
  have hr1 : r ≤ 1 := hr.trans (by norm_num)
  have h1w_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  let y : E4 := (1 + δ) • (w - stdBasis 0)
  have hx_eq : (1 + δ) • w = (1 + δ) • stdBasis 0 + y := by
    simp only [y, smul_sub]; abel
  set c0 := Real.cos (Real.pi * ((1 + δ) • w) 0)
  set c1 := Real.cos (Real.pi * ((1 + δ) • w) 1)
  set c2 := Real.cos (Real.pi * ((1 + δ) • w) 2)
  set c3 := Real.cos (Real.pi * ((1 + δ) • w) 3)
  set c0s := -Real.cos (Real.pi * δ)
  have hH : shellH ((1 + δ) • w) =
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 4 * (c0 * c1 * c2 * c3)) / 8 := by
    rw [shellH_product_formula, Fin.sum_univ_four, Fin.prod_univ_four]
  have hL : symWorstL δ = (c0s ^ 2 + 3 + 4 * c0s) / 8 := by
    simp only [symWorstL, c0s]; ring
  have halg : 8 * (shellH ((1 + δ) • w) - symWorstL δ) =
      (c0 - c0s) * (c0 + c0s + 4) + ((c1 ^ 2 - 1) + (c2 ^ 2 - 1) + (c3 ^ 2 - 1)) +
        4 * c0 * (c1 * c2 * c3 - 1) := by
    rw [hH, hL]; ring
  have hsq_nonpos : (c1 ^ 2 - 1) + (c2 ^ 2 - 1) + (c3 ^ 2 - 1) ≤ 0 := by
    have h1 : c1 ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have h2 : c2 ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have h3 : c3 ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith
  have hns_w : ‖w - stdBasis 0‖ ^ 2 = (w 0 - 1) ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    rw [norm_sq_E4, Fin.sum_univ_four]; simp [stdBasis]
  have hy123 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 4 * ‖w - stdBasis 0‖ ^ 2 := by
    have h1 : y 1 = (1 + δ) * w 1 := by simp [y, stdBasis]
    have h2 : y 2 = (1 + δ) * w 2 := by simp [y, stdBasis]
    have h3 : y 3 = (1 + δ) * w 3 := by simp [y, stdBasis]
    rw [h1, h2, h3]
    have hsum : (1 + δ) ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ≤ 4 * ‖w - stdBasis 0‖ ^ 2 := by
      have hw123 : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ ‖w - stdBasis 0‖ ^ 2 := by
        rw [hns_w]; linarith [sq_nonneg (w 0 - 1)]
      exact mul_le_mul h1δ_sq hw123 (by positivity) (by norm_num)
    linarith [show ((1 + δ) * w 1) ^ 2 + ((1 + δ) * w 2) ^ 2 + ((1 + δ) * w 3) ^ 2 =
      (1 + δ) ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) by ring]
  have hprod_bound : 4 * c0 * (c1 * c2 * c3 - 1) ≤ 8 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 := by
    have hw1 : ((1 + δ) • w) 1 = y 1 := by simp [y, stdBasis]
    have hw2 : ((1 + δ) • w) 2 = y 2 := by simp [y, stdBasis]
    have hw3 : ((1 + δ) • w) 3 = y 3 := by simp [y, stdBasis]
    have h1c : |1 - c1| ≤ Real.pi ^ 2 * y 1 ^ 2 / 2 := by
      simpa [c1, hw1, mul_pow] using abs_one_sub_cos_le_half_sq (Real.pi * y 1)
    have h2c : |1 - c2| ≤ Real.pi ^ 2 * y 2 ^ 2 / 2 := by
      simpa [c2, hw2, mul_pow] using abs_one_sub_cos_le_half_sq (Real.pi * y 2)
    have h3c : |1 - c3| ≤ Real.pi ^ 2 * y 3 ^ 2 / 2 := by
      simpa [c3, hw3, mul_pow] using abs_one_sub_cos_le_half_sq (Real.pi * y 3)
    have habs_prod : |c1 * c2 * c3 - 1| ≤ |1 - c1| + |1 - c2| + |1 - c3| :=
      abs_prod3_sub_one_le c1 c2 c3 (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    have hsum_c : |1 - c1| + |1 - c2| + |1 - c3| ≤ 2 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hy123 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
      linarith
    have hc0 : |c0| ≤ 1 := Real.abs_cos_le_one _
    calc 4 * c0 * (c1 * c2 * c3 - 1) ≤ |4 * c0 * (c1 * c2 * c3 - 1)| := le_abs_self _
      _ = 4 * |c0| * |c1 * c2 * c3 - 1| := by simp [abs_mul]
      _ ≤ 4 * 1 * |c1 * c2 * c3 - 1| := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 (by norm_num : (0 : ℝ) ≤ 4))
            (abs_nonneg (c1 * c2 * c3 - 1))
          exact this
      _ = 4 * |c1 * c2 * c3 - 1| := by ring
      _ ≤ 8 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 := by linarith
  have hc0_diff : |c0 - c0s| ≤
      3 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 + Real.pi ^ 2 * r * (1 - ‖w‖ ^ 2) := by
    have hx0 : Real.pi * ((1 + δ) • w) 0 = Real.pi * (1 + δ) + Real.pi * y 0 := by
      have : ((1 + δ) • w) 0 = (1 + δ) + y 0 := by rw [hx_eq]; simp [stdBasis]
      rw [this]; ring
    have hcos_id : c0 - c0s =
        (1 - Real.cos (Real.pi * y 0)) * Real.cos (Real.pi * δ) +
          Real.sin (Real.pi * y 0) * Real.sin (Real.pi * δ) := by
      dsimp only [c0, c0s]
      rw [hx0, Real.cos_add]
      have hpi : Real.pi * (1 + δ) = Real.pi * δ + Real.pi := by ring
      rw [hpi, Real.cos_add_pi, Real.sin_add_pi]
      ring
    rw [hcos_id]
    have h1 : |(1 - Real.cos (Real.pi * y 0)) * Real.cos (Real.pi * δ)| ≤
        Real.pi ^ 2 * y 0 ^ 2 / 2 := by
      rw [abs_mul]
      have ha : |1 - Real.cos (Real.pi * y 0)| ≤ Real.pi ^ 2 * y 0 ^ 2 / 2 := by
        simpa [mul_pow] using abs_one_sub_cos_le_half_sq (Real.pi * y 0)
      have hb : |Real.cos (Real.pi * δ)| ≤ 1 := Real.abs_cos_le_one _
      calc |1 - Real.cos (Real.pi * y 0)| * |Real.cos (Real.pi * δ)|
          ≤ |1 - Real.cos (Real.pi * y 0)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ ≤ Real.pi ^ 2 * y 0 ^ 2 / 2 := by linarith
    have h2 : |Real.sin (Real.pi * y 0) * Real.sin (Real.pi * δ)| ≤
        Real.pi ^ 2 * |y 0| * r := by
      rw [abs_mul]
      have ha : |Real.sin (Real.pi * y 0)| ≤ Real.pi * |y 0| := by
        calc |Real.sin (Real.pi * y 0)| ≤ |Real.pi * y 0| := Real.abs_sin_le_abs
          _ = Real.pi * |y 0| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      have hb : |Real.sin (Real.pi * δ)| ≤ Real.pi * r := by
        calc |Real.sin (Real.pi * δ)| ≤ |Real.pi * δ| := Real.abs_sin_le_abs
          _ = Real.pi * |δ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ Real.pi * r := mul_le_mul_of_nonneg_left hδ Real.pi_pos.le
      calc |Real.sin (Real.pi * y 0)| * |Real.sin (Real.pi * δ)|
          ≤ (Real.pi * |y 0|) * (Real.pi * r) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
        _ = Real.pi ^ 2 * |y 0| * r := by ring
    have hy0_sq : y 0 ^ 2 ≤ 4 * ‖w - stdBasis 0‖ ^ 2 := by
      have h0 : y 0 = (1 + δ) * (w 0 - 1) := by simp [y, stdBasis]
      have hw0 : (w 0 - 1) ^ 2 ≤ ‖w - stdBasis 0‖ ^ 2 := by
        rw [hns_w]; linarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      rw [h0, mul_pow]
      exact mul_le_mul h1δ_sq hw0 (sq_nonneg _) (by norm_num)
    have hy0_abs : |y 0| ≤ ‖w - stdBasis 0‖ ^ 2 + (1 - ‖w‖ ^ 2) := by
      have h0 : y 0 = -(1 + δ) * (1 - w 0) := by simp [y, stdBasis]; ring
      have h1w : 1 - w 0 = (‖w - stdBasis 0‖ ^ 2 + (1 - ‖w‖ ^ 2)) / 2 := by
        rw [norm_sub_sq_real, norm_stdBasis, inner_stdBasis]; ring
      have hnn : 0 ≤ 1 - w 0 := by rw [h1w]; linarith [sq_nonneg ‖w - stdBasis 0‖]
      rw [h0, abs_mul, abs_neg, abs_of_nonneg h1δ_pos, abs_of_nonneg hnn]
      have hmul := mul_le_mul_of_nonneg_right h1δ_le hnn
      rw [h1w] at hmul ⊢; linarith
    have hterm_a : Real.pi ^ 2 * y 0 ^ 2 / 2 ≤ 2 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy0_sq (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
      linarith
    have hterm_b : Real.pi ^ 2 * |y 0| * r ≤
        Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 + Real.pi ^ 2 * r * (1 - ‖w‖ ^ 2) := by
      have hstep1 : Real.pi ^ 2 * |y 0| * r ≤
          Real.pi ^ 2 * (‖w - stdBasis 0‖ ^ 2 + (1 - ‖w‖ ^ 2)) * r := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy0_abs (sq_nonneg Real.pi)) hr_nn
        exact this
      have hstep2 : Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 * r ≤ Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      linarith
    calc |(1 - Real.cos (Real.pi * y 0)) * Real.cos (Real.pi * δ) +
            Real.sin (Real.pi * y 0) * Real.sin (Real.pi * δ)|
        ≤ |(1 - Real.cos (Real.pi * y 0)) * Real.cos (Real.pi * δ)| +
            |Real.sin (Real.pi * y 0) * Real.sin (Real.pi * δ)| := abs_add_le _ _
      _ ≤ 3 * Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 + Real.pi ^ 2 * r * (1 - ‖w‖ ^ 2) := by linarith
  have hc0_factor : |c0 + c0s + 4| ≤ 6 := by
    have ha := abs_le.mp (Real.abs_cos_le_one (Real.pi * ((1 + δ) • w) 0))
    have hb := abs_le.mp (Real.abs_cos_le_one (Real.pi * δ))
    rw [abs_le]
    dsimp only [c0, c0s]
    constructor <;> linarith
  have hterm1 : (c0 - c0s) * (c0 + c0s + 4) ≤ 6 * |c0 - c0s| := by
    calc (c0 - c0s) * (c0 + c0s + 4) ≤ |(c0 - c0s) * (c0 + c0s + 4)| := le_abs_self _
      _ = |c0 - c0s| * |c0 + c0s + 4| := abs_mul _ _
      _ ≤ |c0 - c0s| * 6 := mul_le_mul_of_nonneg_left hc0_factor (abs_nonneg _)
      _ = 6 * |c0 - c0s| := by ring
  have hpi2_w : 0 ≤ Real.pi ^ 2 * ‖w - stdBasis 0‖ ^ 2 := by positivity
  have hpi2_r : 0 ≤ Real.pi ^ 2 * r * (1 - ‖w‖ ^ 2) := by positivity
  linarith

/-! ## 5. Exact Attainment of `distEven` and Section 6.1 Main Theorem -/

private lemma distEven_eq_round (t : ℝ) :
    distEven t = |t - 2 * (round (t / 2) : ℝ)| ∧ distEven t ≤ 1 := by
  let k : ℤ := round (t / 2)
  have hk : |t / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (t / 2)
  have hbdd : BddBelow (Set.range fun n : ℤ => |t - 2 * (n : ℝ)|) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  have hle : distEven t ≤ |t - 2 * (k : ℝ)| := ciInf_le hbdd k
  have hge : |t - 2 * (k : ℝ)| ≤ distEven t := by
    refine le_ciInf fun n => ?_
    by_cases hnk : n = k
    · subst hnk; exact le_rfl
    · have h1 : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| := by
        have hne : n - k ≠ 0 := sub_ne_zero.mpr hnk
        have : (1 : ℤ) ≤ |n - k| := Int.one_le_abs hne
        exact_mod_cast this
      have hhalf : 1 / 2 ≤ |t / 2 - (n : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub ((n : ℝ) - (k : ℝ)) (t / 2 - (k : ℝ))
        have heq : ((n : ℝ) - (k : ℝ)) - (t / 2 - (k : ℝ)) = -((t / 2) - (n : ℝ)) := by ring
        rw [heq, abs_neg] at htri
        linarith
      have h2k : |t - 2 * (k : ℝ)| = 2 * |t / 2 - (k : ℝ)| := by
        rw [show t - 2 * (k : ℝ) = 2 * (t / 2 - (k : ℝ)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2n : |t - 2 * (n : ℝ)| = 2 * |t / 2 - (n : ℝ)| := by
        rw [show t - 2 * (n : ℝ) = 2 * (t / 2 - (n : ℝ)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have heq : distEven t = |t - 2 * (k : ℝ)| := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq, show t - 2 * (k : ℝ) = 2 * (t / 2 - (k : ℝ)) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma symWorstL_neg (x : ℝ) : symWorstL (-x) = symWorstL x := by
  simp [symWorstL, mul_neg, Real.cos_neg]

private lemma symWorstL_abs (x : ℝ) : symWorstL |x| = symWorstL x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx), symWorstL_neg]

/-- Section 6.1: Worst cost of `H` is `L(r)` for small `r > 0`, and even-dilation mixing gives
the lower bound `c r⁶ (1 - dist(1/r, 2ℤ)²) ≤ L(r) - W(r)`. -/
theorem section6_lower_bound :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        sSup (shellH '' shellNeighborhood r) = symWorstL r ∧
        c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ symWorstL r - worstCost r := by
  refine ⟨1 / 640, 1 / 8, by norm_num, by norm_num, fun r hr0 hr => ?_⟩
  refine ⟨sSup_shellH_shellNeighborhood hr0.le hr, ?_⟩
  let k : ℤ := round (1 / r / 2)
  let m : ℤ := 2 * k
  let δ : ℝ := (m : ℝ) * r - 1
  have hde := distEven_eq_round (1 / r)
  have hδ_abs : |δ| = r * distEven (1 / r) := by
    rw [hde.1]
    have hmul : δ = -r * (1 / r - 2 * (k : ℝ)) := by
      simp only [δ, m]; push_cast; field_simp; ring
    rw [hmul, abs_mul, abs_neg, abs_of_pos hr0]
  have hδ_le_r : |δ| ≤ r := by
    rw [hδ_abs]
    nlinarith [hde.2]
  let ε : ℝ := 1 / (64 * Real.pi ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hεr4_pos : 0 ≤ ε * r ^ 4 := by positivity
  have hεr4_le : ε * r ^ 4 ≤ 1 / 2 := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hr1 : r ≤ 1 := hr.trans (by norm_num)
    have hr4 : r ^ 4 ≤ 1 := by
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r]
    have hε_le : ε ≤ 1 / 2 := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (mul_le_mul hε_le hr4 (by positivity) (by norm_num)).trans (by norm_num)
  let hmix : E4 → ℝ := fun ξ =>
    (1 - ε * r ^ 4) * shellH ξ + (ε * r ^ 4) * shellH ((m : ℝ) • ξ)
  have hmix_adm : Admissible hmix :=
    admissible_convex_comb shellH_admissible (admissible_rescale shellH_admissible (m : ℝ))
      hεr4_pos (by linarith)
  have hmix_sym : ∀ {g : E4 ≃ₗᵢ[ℝ] E4}, IsShellSymmetry g → ∀ ξ, hmix (g ξ) = hmix ξ := by
    intro g hg ξ
    simp only [hmix, shellH_comp_sym hg, ← map_smul g (m : ℝ) ξ]
  have hbound_e1 : ∀ v : E4, ‖v‖ ≤ 1 →
      hmix (stdBasis 0 + r • v) ≤
        symWorstL r - (1 / 640 : ℝ) * r ^ 6 * (1 - distEven (1 / r) ^ 2) := by
    intro v hv
    obtain ⟨i₀, s₀, hgap⟩ := quantitative_gap_stdBasis hr0.le hr v hv
    let u : E4 := signedAxisVec i₀ s₀
    have hu_mem : u ∈ shellU := by
      rw [shellU_eq_union, Finset.mem_union]
      left
      rw [shellAxes, Finset.mem_image]
      exact ⟨(i₀, s₀), Finset.mem_univ _, rfl⟩
    obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu_mem
    let w : E4 := g.symm v
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [show ‖w‖ = ‖v‖ from g.symm.norm_map v]; exact hv
    have hw_diff : ‖w - stdBasis 0‖ = ‖v - u‖ := by
      calc ‖w - stdBasis 0‖ = ‖g (w - stdBasis 0)‖ := (g.norm_map _).symm
        _ = ‖v - u‖ := by rw [map_sub, g.apply_symm_apply, hgu]
    have hper : shellH ((m : ℝ) • (stdBasis 0 + r • v)) = shellH ((1 + δ) • w) := by
      have hm_D4 : (m : ℝ) • stdBasis 0 ∈ D4 := by
        refine ⟨fun i => if i = 0 then m else 0, fun i => ?_, ?_⟩
        · by_cases hi : i = 0 <;> simp [hi, stdBasis]
        · rw [Fin.sum_univ_four]
          refine ⟨k, ?_⟩
          simp [m]; ring
      have harg : (m : ℝ) • (stdBasis 0 + r • v) = (1 + δ) • v + (m : ℝ) • stdBasis 0 := by
        have h1δ : (m : ℝ) * r = 1 + δ := by simp [δ]
        rw [smul_add, smul_smul, h1δ, add_comm]
      rw [harg, shellH_periodic hm_D4]
      have hgw : (1 + δ) • v = g ((1 + δ) • w) := by
        rw [map_smul, g.apply_symm_apply]
      rw [hgw, shellH_comp_sym hgsym]
    have hupper := shellH_dilated_sub_symWorstL_le hδ_le_r hr w hw_norm
    rw [hw_diff, show ‖w‖ = ‖v‖ from g.symm.norm_map v] at hupper
    have hL_diff : (Real.pi ^ 2 / 10) * (r ^ 2 - |δ| ^ 2) ≤ symWorstL r - symWorstL δ := by
      rw [← symWorstL_abs δ]
      exact symWorstL_sub_ge (abs_nonneg δ) hδ_le_r hr
    have hL_factor : r ^ 2 - |δ| ^ 2 = r ^ 2 * (1 - distEven (1 / r) ^ 2) := by
      rw [hδ_abs]; ring
    rw [hL_factor] at hL_diff
    have hmix_eq : hmix (stdBasis 0 + r • v) - symWorstL r =
        -(1 - ε * r ^ 4) * (symWorstL r - shellH (stdBasis 0 + r • v)) +
          (ε * r ^ 4) * (shellH ((1 + δ) • w) - symWorstL δ) -
          (ε * r ^ 4) * (symWorstL r - symWorstL δ) := by
      dsimp only [hmix]; rw [hper]; ring
    have hε_mul : ε * (4 * Real.pi ^ 2) = 1 / 16 := by
      dsimp only [ε]; field_simp; ring
    have hε_L : ε * (Real.pi ^ 2 / 10) = 1 / 640 := by
      dsimp only [ε]; field_simp; ring
    have h1v_nn : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hvu_nn : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
    have hterm_gap :
        (1 - ε * r ^ 4) * ((1 / 4 : ℝ) * (r ^ 2 * (1 - ‖v‖ ^ 2) + r ^ 4 * ‖v - u‖ ^ 2)) ≤
          (1 - ε * r ^ 4) * (symWorstL r - shellH (stdBasis 0 + r • v)) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    have hterm_up :
        (ε * r ^ 4) * (shellH ((1 + δ) • w) - symWorstL δ) ≤
          (1 / 16 : ℝ) * r ^ 4 * (‖v - u‖ ^ 2 + r * (1 - ‖v‖ ^ 2)) := by
      calc (ε * r ^ 4) * (shellH ((1 + δ) • w) - symWorstL δ)
          ≤ (ε * r ^ 4) * ((4 * Real.pi ^ 2) * (‖v - u‖ ^ 2 + r * (1 - ‖v‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hupper hεr4_pos
        _ = (ε * (4 * Real.pi ^ 2)) * r ^ 4 * (‖v - u‖ ^ 2 + r * (1 - ‖v‖ ^ 2)) := by ring
        _ = (1 / 16 : ℝ) * r ^ 4 * (‖v - u‖ ^ 2 + r * (1 - ‖v‖ ^ 2)) := by rw [hε_mul]
    have hterm_L :
        (1 / 640 : ℝ) * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤
          (ε * r ^ 4) * (symWorstL r - symWorstL δ) := by
      calc (1 / 640 : ℝ) * r ^ 6 * (1 - distEven (1 / r) ^ 2)
          = (ε * (Real.pi ^ 2 / 10)) * r ^ 6 * (1 - distEven (1 / r) ^ 2) := by rw [hε_L]
        _ = (ε * r ^ 4) * ((Real.pi ^ 2 / 10) * (r ^ 2 * (1 - distEven (1 / r) ^ 2))) := by ring
        _ ≤ (ε * r ^ 4) * (symWorstL r - symWorstL δ) :=
            mul_le_mul_of_nonneg_left hL_diff hεr4_pos
    have hcancel_vu : (1 / 16 : ℝ) * (r ^ 4 * ‖v - u‖ ^ 2) ≤
        ((1 - ε * r ^ 4) * (1 / 4 : ℝ)) * (r ^ 4 * ‖v - u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcancel_v : (1 / 16 : ℝ) * (r ^ 4 * (r * (1 - ‖v‖ ^ 2))) ≤
        ((1 - ε * r ^ 4) * (1 / 4 : ℝ)) * (r ^ 2 * (1 - ‖v‖ ^ 2)) := by
      have hr3 : r ^ 3 ≤ 1 := by
        have : r ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hstep : r ^ 4 * (r * (1 - ‖v‖ ^ 2)) ≤ r ^ 2 * (1 - ‖v‖ ^ 2) := by
        have : r ^ 4 * r = r ^ 2 * r ^ 3 := by ring
        calc r ^ 4 * (r * (1 - ‖v‖ ^ 2)) = (r ^ 2 * (1 - ‖v‖ ^ 2)) * r ^ 3 := by ring
          _ ≤ (r ^ 2 * (1 - ‖v‖ ^ 2)) * 1 := mul_le_mul_of_nonneg_left hr3 (mul_nonneg (sq_nonneg r) h1v_nn)
          _ = r ^ 2 * (1 - ‖v‖ ^ 2) := mul_one _
      exact mul_le_mul (by linarith) hstep (by positivity) (by linarith)
    linarith
  have hbound_all : ∀ ξ ∈ shellNeighborhood r,
      hmix ξ ≤ symWorstL r - (1 / 640 : ℝ) * r ^ 6 * (1 - distEven (1 / r) ^ 2) := by
    intro ξ hξ
    rcases hξ with ⟨u, hu, hdist⟩
    obtain ⟨g, hgsym, hgu⟩ := shellU_transitive hu
    let v : E4 := r⁻¹ • g.symm (ξ - u)
    have hv : ‖v‖ ≤ 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, g.symm.norm_map]
      rw [inv_mul_le_iff₀ hr0, mul_one]
      simpa [dist_eq_norm] using hdist
    have hξ_eq : ξ = g (stdBasis 0 + r • v) := by
      rw [map_add, hgu, map_smul]
      change ξ = u + r • g (r⁻¹ • g.symm (ξ - u))
      rw [map_smul, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, g.apply_symm_apply]
      abel
    rw [hξ_eq, hmix_sym hgsym]
    exact hbound_e1 v hv
  have hne : (hmix '' shellNeighborhood r).Nonempty := by
    refine ⟨hmix (stdBasis 0), stdBasis 0, ⟨stdBasis 0, ?_, by simp [hr0.le]⟩, rfl⟩
    rw [shellU_eq_union, Finset.mem_union]; left
    rw [shellAxes, Finset.mem_image]
    exact ⟨(0, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
  have hsup : sSup (hmix '' shellNeighborhood r) ≤
      symWorstL r - (1 / 640 : ℝ) * r ^ 6 * (1 - distEven (1 / r) ^ 2) :=
    csSup_le hne (by rintro _ ⟨ξ, hξ, rfl⟩; exact hbound_all ξ hξ)
  have hW : worstCost r ≤ sSup (hmix '' shellNeighborhood r) :=
    worstCost_le_of_admissible r hmix_adm
  linarith

end CheckerboardWeights
