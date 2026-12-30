-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem ConeForm.taylor {n w : E4} {B : E4 → ℂ} (h : ConeForm n w B) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E4, |(B u).re| ≤ C*‖u‖^2 ∧
      |(B u).im + 2*Real.pi*⟪w,u⟫_ℝ| ≤ C*‖u‖^2 := by
  induction h with
  | zero =>
      refine ⟨1, zero_lt_one, fun u => ?_⟩
      simpa only [Complex.zero_re, Complex.zero_im, inner_zero_left,
        mul_zero, add_zero, abs_zero, one_mul] using
        And.intro (sq_nonneg ‖u‖) (sq_nonneg ‖u‖)
  | atom v hf _ =>
      refine ⟨1000, by norm_num, fun u => ?_⟩
      simpa only [Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub, inner_neg_left, mul_neg, ← neg_add,
        abs_neg] using phase_small hf u
  | add _ _ ih₁ ih₂ =>
      obtain ⟨C, hC, h₁⟩ := ih₁
      obtain ⟨D, hD, h₂⟩ := ih₂
      refine ⟨C + D, add_pos hC hD, fun u => ?_⟩
      rw [add_mul]
      constructor
      · rw [Complex.add_re]
        exact (abs_add_le _ _).trans (add_le_add (h₁ u).1 (h₂ u).1)
      · rw [Complex.add_im, inner_add_left, mul_add, add_add_add_comm]
        exact (abs_add_le _ _).trans (add_le_add (h₁ u).2 (h₂ u).2)
  | smul r _ ih =>
      obtain ⟨C, hC, hB⟩ := ih
      refine ⟨|r| * C + 1, by positivity, fun u => ?_⟩
      have hscale (x : ℝ) (hx : |x| ≤ C * ‖u‖^2) :
          |r * x| ≤ (|r| * C + 1) * ‖u‖^2 := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left hx (abs_nonneg r)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
      constructor
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact hscale _ (hB u).1
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, real_inner_smul_left,
          mul_left_comm (2 * Real.pi) r, ← mul_add]
        exact hscale _ (hB u).2

theorem cone_lift {n : E4} (hn : ‖n‖ = 1) (w : E4) :
    ∃ B, ConeForm n w B := by
  have hn0 : n ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
  obtain ⟨U, _, hnU, hw⟩ := local_carriers hn0 w
  induction hw using Submodule.span_induction with
  | mem v hv =>
      change ∀ z ∈ U, v ∈ dirs z at hv
      have hvn : v ∈ dirs n := hv n hnU
      have hi : ⟪v, n⟫_ℝ < 0 := by
        rw [real_inner_comm]
        refine lt_trans hvn.2 ?_
        rw [hn]
        norm_num
      have h := ConeForm.smul (-1 : ℝ) (ConeForm.atom v hvn.1 hi)
      rw [neg_one_smul, neg_neg] at h
      exact ⟨_, h⟩
  | zero =>
      exact ⟨_, ConeForm.zero⟩
  | add v z _ _ hv hz =>
      obtain ⟨B, hB⟩ := hv
      obtain ⟨D, hD⟩ := hz
      exact ⟨_, ConeForm.add hB hD⟩
  | smul r v _ hv =>
      obtain ⟨B, hB⟩ := hv
      exact ⟨_, ConeForm.smul r hB⟩

end BallRigidity

end

end
