-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData
public import BallRigidity.SmoothScale

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem cardinal_kernel_sub {K : E4 → ℝ} {B : ℝ}
    (hB : 0 < B) (hK : SmoothDecay 1 B K)
    {z y : E4} (h : ‖z - y‖ ≤ 1) :
    |K z - K y| ≤ B * 4096 * spatialWeight 1 z * ‖z - y‖ := by
  have hd : Differentiable ℝ K := hK.1.differentiable (by decide)
  have hy : y ∈ Metric.closedBall z 1 := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact h
  have hz : z ∈ Metric.closedBall z 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hseg : segment ℝ y z ⊆ Metric.closedBall z 1 :=
    (convex_closedBall z 1).segment_subset hy hz
  -- Compare the derivative weight along the segment with the weight at z.
  have hbound (w : E4) (hw : w ∈ segment ℝ y z) :
      ‖fderiv ℝ K w‖ ≤ B * 4096 * spatialWeight 1 z := by
    have hwz := Metric.mem_closedBall.mp (hseg hw)
    rw [dist_comm, dist_eq_norm] at hwz
    have hcmp : ‖z‖ ≤ ‖w‖ + 1 := by
      linarith only [hwz, norm_sub_norm_le z w]
    calc
      ‖fderiv ℝ K w‖ ≤ B * spatialWeight 1 w := by
        simpa only [spatialWeight, one_pow, inv_one, one_mul, div_one] using
          (hK.2 w).2.1
      _ ≤ B * (4096 * spatialWeight 1 z) :=
        mul_le_mul_of_nonneg_left
          (weight_compare (s := 1) le_rfl hcmp) hB.le
      _ = B * 4096 * spatialWeight 1 z := (mul_assoc _ _ _).symm
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := K) (f' := fderiv ℝ K) (s := segment ℝ y z)
    (fun w _ => (hd w).hasFDerivAt.hasFDerivWithinAt)
    hbound (by apply convex_segment)
    (by apply left_mem_segment) (by apply right_mem_segment)

theorem cardinal_estimate {χ : Probe4} (hχ : CardinalCut χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (P : Sample ι) (o : ι), o ∈ P.F →
      (∀ x ∈ P.F, (P.l x).val = 0 ↔ x = o) → (∀ x ∈ P.F, ‖P.u x‖ ≤ 1) →
      ∀ v : E4, ‖v‖ ≤ 1 → |P.eval χ 1 v - ⟪v,P.u o⟫_ℝ| ≤ C * P.energy 1 := by
  obtain ⟨B, hB, hscale⟩ := smooth_scale χ
  have ht : scaledTest χ χ 1 := by
    intro k
    rw [one_smul]
  have hK := hscale 1 le_rfl χ ht
  refine ⟨B * 4096, by positivity, ?_⟩
  intro ι P o ho hl hu v hv
  -- The cardinal identity singles out the unique occurrence of the zero label.
  have hsum :
      (∑ x ∈ P.F, ⟪v, P.u x⟫_ℝ * kernel χ (P.l x).val) =
        ⟪v, P.u o⟫_ℝ := by
    rw [Finset.sum_eq_single_of_mem o ho]
    · rw [kernel, hχ.2.2.2 (P.l o), if_pos ((hl o ho).2 rfl),
        Complex.one_re, mul_one]
    · intro x hx hxo
      have hne : (P.l x).val ≠ 0 := fun h => hxo ((hl x hx).1 h)
      rw [kernel, hχ.2.2.2 (P.l x), if_neg hne, Complex.zero_re, mul_zero]
  simp only [eval, one_pow, inv_one, one_mul, one_smul]
  rw [← hsum, ← Finset.sum_sub_distrib, energy, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x hx => ?_
  have hi : |⟪v, P.u x⟫_ℝ| ≤ ‖P.u x‖ := by
    refine (abs_real_inner_le_norm v (P.u x)).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hv (norm_nonneg (P.u x))
  have hk :
      |kernel χ (P.z x) - kernel χ (P.l x).val| ≤
        B * 4096 * spatialWeight 1 (P.z x) * ‖P.u x‖ :=
    cardinal_kernel_sub hB hK (z := P.z x) (y := (P.l x).val) (hu x hx)
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)).trans_eq ?_
  ring

end Sample

end BallRigidity

end

end
