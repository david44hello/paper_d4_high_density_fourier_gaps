-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData
public import BallRigidity.BandDecay
public import BallRigidity.Growth
public import BallRigidity.Weight

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem last_cut_weight {t : ℝ} (ht : 1 ≤ t) :
    t^2 * (t^12)⁻¹ ≤ (t^8)⁻¹ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ ht (by norm_num : 2 + 8 ≤ 12)

set_option maxHeartbeats 600000 in
theorem last_cut : ∃ B : ℝ, 0 < B ∧
    ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N), 0 ≤ e →
    ∀ {C : ℝ} {ψ : Probe4} {j : ℕ}, j ≤ 2*N → 0 < C → ScaledDecay ψ C →
    let S := (2:ℝ)^j
    Summable (sumTerm D D.root.val ψ S D.root.val) ∧
    |∑' x, sumTerm D D.root.val ψ S D.root.val x| ≤ B * C * e * ((N:ℝ)+1) := by
  obtain ⟨K, hK, hweight⟩ := weight_sum
  refine ⟨2 * 20000000 * 10^9 * K, by positivity, ?_⟩
  intro e δ f N D he C ψ j hj hC hψ S
  have hs : 1 ≤ S := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hr : ‖D.root.val‖ ≤ 2 := by
    have hsq : ‖D.root.val‖^2 = 2 := by
      simpa using (mem_d4Shell_iff.mp D.root.property).2
    nlinarith only [hsq, sq_nonneg (‖D.root.val‖ - 1)]
  have hdec := band_decay hC hs hψ hr
  let A : ℝ := 20000000 * e * ((N : ℝ)+1) * S
  let P : ℝ := 10^9 * C / S^5
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hP : 0 ≤ P := by
    unfold P
    positivity
  let g : D4 → ℝ := sumTerm D D.root.val ψ S D.root.val
  have hpoint (x : D4) :
      ‖g x‖ ≤ 2 * A * P * decay S x.val 8 := by
    let t : ℝ := 1 + ‖x.val‖ / S
    have ht : 1 ≤ t := by
      unfold t
      exact le_add_of_nonneg_right (by positivity)
    have hu : ‖D.u x‖ ≤ A * t^2 :=
      displacement_growth D he j hj x
    have hi : |⟪D.root.val, D.u x⟫_ℝ| ≤ 2 * (A * t^2) :=
      (abs_real_inner_le_norm D.root.val (D.u x)).trans
        (mul_le_mul hr hu (norm_nonneg _) (by norm_num))
    have hd : |deltaAt ψ S D.root.val x.val| ≤ P * (t^12)⁻¹ := by
      unfold deltaAt
      exact (Complex.abs_re_le_norm _).trans (hdec x.val).1
    unfold g sumTerm
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ 2 * (A * t^2) * (P * (t^12)⁻¹) :=
        mul_le_mul hi hd (abs_nonneg _) (by positivity)
      _ = 2 * A * P * (t^2 * (t^12)⁻¹) := by ring
      _ ≤ 2 * A * P * (t^8)⁻¹ :=
        mul_le_mul_of_nonneg_left (last_cut_weight ht) (by positivity)
  have hfinite (F : Finset D4) :
      (∑ x ∈ F, ‖g x‖) ≤
        2 * 20000000 * 10^9 * K * C * e * ((N : ℝ)+1) := by
    calc
      (∑ x ∈ F, ‖g x‖) ≤ ∑ x ∈ F, 2 * A * P * decay S x.val 8 :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = 2 * A * P * (∑ x ∈ F, decay S x.val 8) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * A * P * (K * S^4) :=
        mul_le_mul_of_nonneg_left (hweight S hs F) (by positivity)
      _ = _ := by
        unfold A P
        rw [← mul_div_assoc, div_mul_eq_mul_div,
          div_eq_iff (pow_ne_zero 5 hS.ne')]
        ring
  have hg : Summable g :=
    Summable.of_norm (summable_of_sum_le (fun x => norm_nonneg (g x)) hfinite)
  refine ⟨hg, ?_⟩
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto hg.hasSum.norm ?_
  exact Eventually.of_forall fun F => (norm_sum_le _ _).trans (hfinite F)

end BallRigidity

end

end
