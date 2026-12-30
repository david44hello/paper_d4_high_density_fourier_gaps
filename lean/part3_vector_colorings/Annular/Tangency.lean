-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs
public import Annular.Lift

/-!
# Tangency and the corrected reciprocal test
Version 1.00. The square of the elementary exponential lower bound suffices
in the transition region. The low-frequency gain can be made arbitrarily large.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real Filter MeasureTheory
open scoped Topology

def correction (T : ℝ) (χ far origin : ℝ → ℝ) (c t : ℝ) :=
  χ t + far t * exp (T * (1 - t)) + c * origin t

def residual (T : ℝ) (k : ℝ → ℝ) (t : ℝ) := gaussian T t - k t / T

/-- The quadratic Taylor control at one. -/
def Tangent (g : Profiles) (B δ : ℝ) : Prop :=
  ∀ t : ℝ, |t - 1| ≤ δ → 15 * J g t ≤ -(t - 1) + B * (t - 1)^2

lemma quadratic_exp {x : ℝ} (h : -2 ≤ x) :
    1 + x + x ^ 2 / 4 ≤ exp x := by
  have he : (x / 2 + 1) ^ 2 ≤ exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (add_one_le_exp _) _
  rw [sq (exp _), ← exp_add, add_halves] at he
  linarith

theorem tangent_compare {g : Profiles} {B δ T t : ℝ} (hB : 0 ≤ B)
    (hδ : B * δ ≤ 1 / 4) (hj : Tangent g B δ) (ht : |t - 1| ≤ δ)
    (hT : 0 < T) (hT' : 4 * B ≤ T) :
    15 * J g t ≤ (exp (T * (1 - t)) - 1) / T := by
  apply (hj t ht).trans
  rw [le_div_iff₀ hT]
  by_cases hu : -2 ≤ T * (1 - t)
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hT' hT.le) (sq_nonneg (t - 1))
    linarith only [quadratic_exp hu, h]
  · have hpos : 0 ≤ t - 1 := by
      by_contra! hneg
      exact hu (by nlinarith)
    have hi : B * (t - 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) hB).trans hδ
    have h := mul_le_mul_of_nonneg_right hi (mul_nonneg hpos hT.le)
    linarith only [h, not_le.mp hu, exp_pos (T * (1 - t))]

/-- Choose the coefficient by canceling the dilation derivative.
The origin cutoff has coefficient two. -/
def pressureCorrection (s : ℝ) := -s / 2

theorem pressure_cancels (s : ℝ) : s + 2 * pressureCorrection s = 0 := by
  unfold pressureCorrection
  ring

theorem pressure_bound {s M : ℝ} (hs : |s| ≤ M) : |pressureCorrection s| ≤ M / 2 := by
  rw [pressureCorrection, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr

/-- `r` is a squared frequency. The first cutoff is one on [r,1]. -/
structure Cutoffs (g : Profiles) (r : ℝ) where
  χ : ℝ → ℝ
  far : ℝ → ℝ
  origin : ℝ → ℝ
  B : ℝ
  δ : ℝ
  hB : 0 ≤ B
  hδ : B * δ ≤ 1 / 4
  tangent : Tangent g B δ
  χ_bounds : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1
  χ_near : ∀ t, χ t ≠ 0 → |t - 1| ≤ δ ∧ t < 3 / 2
  χ_one : ∀ t, r ≤ t → t ≤ 1 → χ t = 1
  far_zero : ∀ t, t ≤ 3 / 2 → far t = 0
  far_one : ∀ t, 7 / 4 ≤ t → far t = 1
  far_bounds : ∀ t, far t ∈ Set.Icc (0 : ℝ) 1
  origin_bounds : ∀ t, origin t ∈ Set.Icc (0 : ℝ) 1
  origin_zero : ∀ t, r ≤ t → origin t = 0
  origin_one : origin 0 = 1
  cont : Continuous χ
  far_cont : Continuous far
  origin_cont : Continuous origin

namespace Cutoffs
variable {g : Profiles} {r T c t : ℝ} (u : Cutoffs g r)

def k (T c : ℝ) : ℝ → ℝ := correction T u.χ u.far u.origin c

theorem high (hT : 0 < T) (ht : r < t) (hT' : 4 * u.B ≤ T) :
    15 * u.χ t * J g t ≤ residual T (u.k T c) t := by
  unfold residual gaussian k correction
  rw [u.origin_zero t ht.le, mul_zero, add_zero]
  by_cases hz : u.χ t = 0
  · rw [hz, mul_zero, zero_mul, zero_add, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (exp_pos _).le
      (u.far_bounds t).2)) hT.le
  · have hh := u.χ_near t hz
    have h := mul_le_mul_of_nonneg_left (tangent_compare u.hB u.hδ u.tangent hh.1 hT hT')
      (u.χ_bounds t).1
    rw [u.far_zero t hh.2.le, zero_mul, add_zero, ← sub_div]
    refine le_trans (by convert h using 1; ring) ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_of_le_one_left (exp_pos (T * (1 - t))).le (u.χ_bounds t).2]) hT.le

theorem integer_contact (hr : r < 1) (n : ℕ) (hn : 1 ≤ n) (T c : ℝ) :
    residual T (u.k T c) n = 0 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold residual gaussian k correction
  rw [u.origin_zero _ (hr.le.trans h1), mul_zero, add_zero]
  by_cases hn1 : n = 1
  · subst n
    simp [u.χ_one 1 hr.le le_rfl, u.far_zero 1 (by norm_num)]
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hz : u.χ n = 0 := by
      by_contra h
      linarith [(u.χ_near _ h).2]
    simp [hz, u.far_one _ (by linarith : (7 : ℝ)/4 ≤ n)]

theorem low (hr : r < 1) (ht : t ≤ r) (hT : 0 < T)
    {M : ℝ} (hc : |c| ≤ M) :
    (exp (T * (1 - r)) - (1 + M)) / T ≤ residual T (u.k T c) t := by
  unfold residual gaussian k correction
  rw [u.far_zero t (by linarith), zero_mul, add_zero, ← sub_div]
  apply div_le_div_of_nonneg_right _ hT.le
  apply sub_le_sub
  · exact Real.exp_le_exp.mpr (by gcongr)
  · exact add_le_add (u.χ_bounds t).2
      ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (u.origin_bounds t).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (u.origin_bounds t).2).trans hc))

end Cutoffs

theorem exponential_gain {r : ℝ} (hr : r < 1) (M L : ℝ) :
    ∀ᶠ T : ℝ in atTop, L ≤ (exp (T * (1 - r)) - (1 + M)) / T := by
  have hpos : 0 < (1 - r) ^ 2 := pow_pos (by linarith) _
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * (L + |M|) / (1 - r) ^ 2)] with T hT hT'
  have h0 : 0 < T := by linarith
  have ht : 0 ≤ T * (1 - r) := mul_nonneg h0.le (by linarith)
  have hq := quadratic_exp (show -2 ≤ T * (1 - r) by linarith)
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hT') h0.le
  rw [le_div_iff₀ h0]
  linarith only [h1, ht, hq, (le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) hT)]

end Annular
