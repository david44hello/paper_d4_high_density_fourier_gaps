-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem cost_round (v u : E4) :
    ∃ z : ℤ, (⟪v,u⟫_ℝ - (z : ℝ))^2 ≤ phaseCost v u := by
  let t : ℝ := ⟪v,u⟫_ℝ
  let z : ℤ := ⌊t + 1 / 2⌋
  let x : ℝ := t - (z : ℝ)
  have hx : |x| ≤ 1 / 2 := by
    have hlo : (z : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
    have hhi : t + 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
    dsimp only [x]
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  have hπ : π * |x| ≤ π / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs : 2 * |x| ≤ Real.sin (π * |x|) := by
    convert Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg x)) hπ using 1
    field_simp [Real.pi_ne_zero] <;> ring
  have hcost : phaseCost v u = 2 * Real.sin (π * |x|) ^ 2 := by
    have harg : -2 * π * ⟪v,u⟫_ℝ =
        -(2 * π * x + (z : ℝ) * (2 * π)) := by
      dsimp only [x, t]
      ring
    rw [phaseCost, phase, waveFactor, Complex.exp_ofReal_mul_I_re,
      harg, Real.cos_neg, Real.cos_add_int_mul_two_pi,
      ← Real.cos_abs (2 * π * x), abs_mul,
      abs_of_pos (show 0 < 2 * π by positivity),
      show 2 * π * |x| = π * |x| + π * |x| by ring, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq (π * |x|)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * |x| by positivity) hs 2
  rw [mul_pow, sq_abs] at hsq
  refine ⟨z, ?_⟩
  change x ^ 2 ≤ phaseCost v u
  rw [hcost]
  linarith only [hsq, sq_nonneg x]

theorem near_axis {n u : E4} {d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ v ∈ phaseFamily n, ∃ z : ℤ, |⟪v,u⟫_ℝ - (z : ℝ)| ≤ d)
    (i : Fin 4) :
    ∃ z : ℤ, |u i - (z : ℝ)| ≤ 2*d := by
  have he : ⟪gridBasis i,u⟫_ℝ = u i := (grid_axes i).2.2 u
  by_cases hi : n i = 0
  · have hbase : halfVec (baseSign n) ∈ phaseFamily n := by
      simp [phaseFamily]
    have hturn : halfVec (turnSign n i) ∈ phaseFamily n := by
      rw [phaseFamily, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (Finset.mem_image_of_mem
        (fun j => halfVec (turnSign n j)) (Finset.mem_univ i)))
    have hdiff : halfVec (baseSign n) - halfVec (turnSign n i) = gridBasis i := by
      ext j
      change baseSign n j / 2 - turnSign n i j / 2 = gridBasis i j
      by_cases hj : j = i
      · subst j
        norm_num [turnSign, baseSign, hi, gridBasis, Matrix.one_apply]
      · simp [turnSign, hj, gridBasis, Matrix.one_apply]
    obtain ⟨a, ha⟩ := hc _ hbase
    obtain ⟨b, hb⟩ := hc _ hturn
    refine ⟨a - b, ?_⟩
    rw [← he, ← hdiff, inner_sub_left, Int.cast_sub, sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add ha hb)
  · have haxis : axisDir n i ∈ phaseFamily n := by
      rw [phaseFamily, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Finset.mem_image_of_mem (axisDir n) (Finset.mem_univ i)))
    obtain ⟨a, ha⟩ := hc _ haxis
    rw [axisDir, if_neg hi, real_inner_smul_left, he, baseSign] at ha
    have hd' : d ≤ 2 * d := by linarith only [hd]
    by_cases hp : 0 < n i
    · rw [if_pos hp, neg_one_mul] at ha
      refine ⟨-a, ?_⟩
      rw [Int.cast_neg, show u i - -(a : ℝ) = -(-u i - (a : ℝ)) by ring,
        abs_neg]
      exact ha.trans hd'
    · rw [if_neg hp, one_mul] at ha
      exact ⟨a, ha.trans hd'⟩

end BallRigidity
