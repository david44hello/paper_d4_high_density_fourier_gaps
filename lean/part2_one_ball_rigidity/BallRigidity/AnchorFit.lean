-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchedWindow
public import FourierGaps.CellFit
public import FourierGaps.Propagate

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem anchor_length_bounds {s t δ : ℝ} (hs : 0 ≤ s) (ht : 1 ≤ t)
    (h : |s ^ 2 - t ^ 2| ≤ δ) :
    t - δ ≤ s ∧ s ≤ t + δ := by
  rw [sq_sub_sq, abs_mul] at h
  have hsum : 1 ≤ |s + t| :=
    (ht.trans (le_add_of_nonneg_left hs)).trans (le_abs_self _)
  have hdiff : |s - t| ≤ δ :=
    (le_mul_of_one_le_left (abs_nonneg _) hsum).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  constructor <;> linarith only [hl, hu]

theorem anchor_fit {δ : ℝ} (h0 : 0 ≤ δ) (hs : δ ≤ 1/50000)
    (v : Fin 4 → Bool → E4)
    (hd : ∀ i j : Fin 4, ∀ σ τ : Bool,
      |‖v i σ - v j τ‖^2 - ‖(if σ then (1:ℝ) else -1) • gridBasis i - (if τ then (1:ℝ) else -1) • gridBasis j‖^2| ≤ δ) :
    ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (p : E4), ∀ i (σ : Bool),
      ‖v i σ - (p + (if σ then (1:ℝ) else -1) • O (gridBasis i))‖ ≤ 21 * δ := by
  have hgrid (i : Fin 4) (x : E4) : ⟪gridBasis i, x⟫_ℝ = x i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [gridBasis]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hunit (i : Fin 4) : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hgrid]
    simp [gridBasis, Matrix.one_apply]
  refine FourierGaps.fit_cell h0 hs v ?_ ?_
  · intro i
    have hlen :
        ‖(1 : ℝ) • gridBasis i - (-1 : ℝ) • gridBasis i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [← sub_smul, norm_smul, mul_pow, hunit i]
      norm_num
    have h : |‖v i true - v i false‖ ^ 2 - (2 : ℝ) ^ 2| ≤ δ := by
      rw [← hlen]
      exact hd i i true false
    obtain ⟨hl, hu⟩ :=
      anchor_length_bounds (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2) h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    constructor <;> linarith only [hl, hu, hs]
  · intro i j hij σ τ
    have ho : ⟪gridBasis i, gridBasis j⟫_ℝ = 0 := by
      rw [hgrid]
      simp [gridBasis, Matrix.one_apply, hij]
    have hsign (s : Bool) : ‖(if s then (1 : ℝ) else -1)‖ = 1 := by
      cases s <;> simp
    have hlen :
        ‖(if σ then (1 : ℝ) else -1) • gridBasis i -
          (if τ then (1 : ℝ) else -1) • gridBasis j‖ ^ 2 = 2 := by
      simp only [norm_sub_sq_real, norm_smul, mul_pow, hunit, hsign,
        real_inner_smul_left, real_inner_smul_right, ho]
      norm_num
    have h := hd i j σ τ
    rw [hlen] at h
    have ht : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    refine anchor_length_bounds (norm_nonneg _) ht ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h

end BallRigidity
