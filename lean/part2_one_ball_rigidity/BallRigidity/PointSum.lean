-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData
public import BallRigidity.Weight
public import BallRigidity.Growth

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem point_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N), 0 ≤ e →
      ∀ j : ℕ, j ≤ 2*N →
      let S := (2:ℝ)^j
      Summable (pointError D S) ∧ (∑' x : D4, pointError D S x) ≤ C*e^2*((N:ℝ)+1)^2*S^6 ∧
      Summable (fun x : D4 => ‖D.u x‖ * decay S x.val 12) := by
  obtain ⟨B, hB, hweight⟩ := weight_sum
  refine ⟨(20000000 : ℝ)^2 * B, by positivity, ?_⟩
  intro e δ f N D he j hj S
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  let w : D4 → ℝ := fun x => decay S x.val 8
  have hd (x : D4) (m : ℕ) : 0 ≤ decay S x.val m := by
    unfold decay
    positivity
  have hfinite (F : Finset D4) : (∑ x ∈ F, w x) ≤ B * S^4 :=
    hweight S hS F
  have hw : Summable w :=
    summable_of_sum_le (fun x => hd x 8) (c := B * S^4) hfinite
  have htotal : (∑' x : D4, w x) ≤ B * S^4 := by
    have hlim : Tendsto (fun F : Finset D4 => ∑ x ∈ F, w x)
        atTop (𝓝 (∑' x : D4, w x)) := hw.hasSum
    exact le_of_tendsto hlim (Eventually.of_forall hfinite)
  let A : ℝ := 20000000 * e * ((N : ℝ)+1) * S
  have hpoint (x : D4) : pointError D S x ≤ A^2 * w x := by
    let r : ℝ := 1 + ‖x.val‖ / S
    have hr : 0 < r := by
      unfold r
      positivity
    have hu : ‖D.u x‖ ≤ A * r^2 := displacement_growth D he j hj x
    change ‖D.u x‖^2 * (r^12)⁻¹ ≤ A^2 * (r^8)⁻¹
    calc
      ‖D.u x‖^2 * (r^12)⁻¹ ≤ (A * r^2)^2 * (r^12)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity)
      _ = A^2 * (r^8)⁻¹ := by
        have hpow : r^12 = r^8 * (r^2)^2 := by ring
        rw [mul_pow, hpow, mul_inv_rev, mul_assoc,
          mul_inv_cancel_left₀ (by positivity)]
  have herr0 (x : D4) : 0 ≤ pointError D S x :=
    mul_nonneg (sq_nonneg ‖D.u x‖) (hd x 12)
  have herr : Summable (pointError D S) :=
    Summable.of_nonneg_of_le herr0 hpoint (hw.mul_left (A^2))
  refine ⟨herr, ?_, ?_⟩
  · calc
      (∑' x : D4, pointError D S x) ≤ ∑' x : D4, A^2 * w x :=
        herr.tsum_le_tsum hpoint (hw.mul_left (A^2))
      _ = A^2 * (∑' x : D4, w x) := tsum_mul_left
      _ ≤ A^2 * (B * S^4) :=
        mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
      _ = (20000000 : ℝ)^2 * B * e^2 * ((N : ℝ)+1)^2 * S^6 := by
        unfold A
        ring
  · refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg (norm_nonneg (D.u x)) (hd x 12))
      (fun x => ?_) (herr.add hw)
    have ht : ‖D.u x‖ ≤ ‖D.u x‖^2 + 1 := by
      nlinarith only [sq_nonneg (‖D.u x‖ - 1), sq_nonneg ‖D.u x‖]
    have hdec : decay S x.val 12 ≤ w x := by
      have hr : 1 ≤ 1 + ‖x.val‖ / S :=
        le_add_of_nonneg_right (by positivity)
      unfold w decay
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hr (by norm_num : 8 ≤ 12))
    calc
      ‖D.u x‖ * decay S x.val 12 ≤ (‖D.u x‖^2 + 1) * decay S x.val 12 :=
        mul_le_mul_of_nonneg_right ht (hd x 12)
      _ = pointError D S x + decay S x.val 12 := by
        rw [pointError, add_mul, one_mul]
      _ ≤ pointError D S x + w x := add_le_add le_rfl hdec

end BallRigidity

end

end
