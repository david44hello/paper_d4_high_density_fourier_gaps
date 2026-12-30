-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem SmallSum.add {ι : Type} {f g : ι → ℂ} {a b : ℝ}
    (hf : SmallSum f a) (hg : SmallSum g b) :
    SmallSum (fun i => f i + g i) (a+b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [hf.1.tsum_add hg.1]
  exact (norm_add_le _ _).trans (add_le_add hf.2 hg.2)

theorem SmallSum.mul {ι : Type} {f : ι → ℂ} {a : ℝ}
    (hf : SmallSum f a) (c : ℂ) :
    SmallSum (fun i => c * f i) (‖c‖ * a) := by
  refine ⟨hf.1.mul_left c, ?_⟩
  rw [tsum_mul_left, norm_mul]
  exact mul_le_mul_of_nonneg_left hf.2 (norm_nonneg c)

theorem coneSmall_extend {X : Config} {n : E4} (D : Fixed X n)
    {A : ℝ → ℂ} {Q : E4 → ℝ}
    (h : ∀ v, frequency v → ⟪v,n⟫_ℝ < 0 → coneSmall D (fun u => 1 - phase v u) A Q)
    {w : E4} {B : E4 → ℂ} (hc : ConeForm n w B) : coneSmall D B A Q := by
  have herr (P R : ℝ) : 0 ≤ spectralError P R := by
    unfold spectralError
    positivity
  induction hc with
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      refine Eventually.of_forall fun P R _ y => ?_
      have hz : HasSum (fun _ : X.Site => (0 : ℂ)) 0 := hasSum_zero
      simp only [zero_mul, one_mul]
      refine ⟨hz.summable, ?_⟩
      rw [hz.tsum_eq, norm_zero]
      exact herr P R
  | atom v hf hi =>
      exact h v hf hi
  | add _ _ ih₁ ih₂ =>
      obtain ⟨C₁, hC₁, h₁⟩ := ih₁
      obtain ⟨C₂, hC₂, h₂⟩ := ih₂
      refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
      filter_upwards [h₁, h₂] with P hp₁ hp₂
      intro R hR y
      simpa only [add_mul] using (hp₁ R hR y).add (hp₂ R hR y)
  | smul r _ ih =>
      obtain ⟨C, hC, hB⟩ := ih
      refine ⟨‖(r : ℂ)‖ * C + 1, by positivity, ?_⟩
      filter_upwards [hB] with P hp
      intro R hR y
      have hs := (hp R hR y).mul (r : ℂ)
      simp only [mul_assoc]
      refine ⟨hs.1, hs.2.trans ?_⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (herr P R)

end BallRigidity

end

end
