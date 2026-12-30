-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

theorem line_sum (W : MatchedWindow X c R η) (θ : Probe4) {B : ℝ} (hb : 0 ≤ B)
    (hr : 32 ≤ R)
    (step : ∀ p w : E4, dist p c < R/2 → ‖w‖ ≤ 1 →
       |W.field θ (p+w) w - W.field θ p w| ≤ B)
    (a b : E4) (ha : dist a c < R/2) (hb' : dist b c < R/2) :
    |W.field θ b (b-a) - W.field θ a (b-a)| ≤ 4*R^2*B := by
  let m : ℕ := Nat.ceil R
  have hR : 0 < R := by linarith only [hr]
  have hRm : R ≤ (m : ℝ) := Nat.le_ceil R
  have hm : 0 < (m : ℝ) := hR.trans_le hRm
  have hmR : (m : ℝ) ≤ 2*R := by
    have h : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    linarith only [h, hr]
  let w : E4 := (m : ℝ)⁻¹ • (b-a)
  have hw : ‖w‖ ≤ 1 := by
    have hd : ‖b-a‖ ≤ (m : ℝ) := by
      rw [← dist_eq_norm]
      linarith only [ha, hb', hRm, dist_triangle b c a, dist_comm c a]
    rw [show w = (m : ℝ)⁻¹ • (b-a) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hm.le), ← div_eq_inv_mul]
    exact div_le_one_of_le₀ hd hm.le
  let p : ℕ → E4 := fun i => a + ((i : ℝ) / (m : ℝ)) • (b-a)
  have hp0 : p 0 = a := by simp [p]
  have hpm : p m = b := by
    dsimp only [p]
    rw [div_self hm.ne', one_smul]
    abel
  have hpstep (i : ℕ) : p (i+1) = p i + w := by
    dsimp only [p, w]
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div, add_smul, add_assoc]
  have hp (i : ℕ) (hi : i < m) : dist (p i) c < R/2 := by
    let t : ℝ := (i : ℝ) / (m : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg i) hm.le
    have ht1 : t ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr hi.le) hm.le
    have hpi : p i = (1-t) • a + t • b := by
      change a + t • (b-a) = _
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hpi]
    exact Metric.mem_ball.mp
      ((convex_ball c (R/2)) (Metric.mem_ball.mpr ha) (Metric.mem_ball.mpr hb')
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))
  have htel : W.field θ b w - W.field θ a w =
      ∑ i ∈ Finset.range m, (W.field θ (p (i+1)) w - W.field θ (p i) w) := by
    rw [Finset.sum_range_sub (fun i => W.field θ (p i) w), hpm, hp0]
  have hsum : |W.field θ b w - W.field θ a w| ≤ (m : ℝ)*B := by
    rw [htel]
    calc
      _ ≤ ∑ i ∈ Finset.range m, |W.field θ (p (i+1)) w - W.field θ (p i) w| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range m, B := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hpstep]
        exact step (p i) w (hp i (Finset.mem_range.mp hi)) hw
      _ = (m : ℝ)*B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmw : (m : ℝ) • w = b-a := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hfield (y : E4) : W.field θ y (b-a) = (m : ℝ) * W.field θ y w := by
    rw [← hmw]
    simp only [field, real_inner_smul_left, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  rw [hfield b, hfield a, ← mul_sub, abs_mul, abs_of_pos hm]
  calc
    _ ≤ (m : ℝ) * ((m : ℝ)*B) := mul_le_mul_of_nonneg_left hsum hm.le
    _ = (m : ℝ)^2*B := by rw [sq, mul_assoc]
    _ ≤ (2*R)^2*B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hmR 2) hb
    _ = 4*R^2*B := by ring

end MatchedWindow

end BallRigidity
