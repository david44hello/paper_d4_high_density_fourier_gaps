-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

namespace Fixed

variable {X : Config} {n : E4}

/-- Outside the doubled ball, passing to the doubled scale absorbs
at least half the weight. -/
private theorem weight_double_far {s : ℝ} (hs : 0 < s) {x : E4}
    (hx : 2 * s ≤ ‖x‖) :
    spatialWeight s x ≤ spatialWeight (2 * s) x * (1 / 2) := by
  have hratio : 2 ≤ ‖x‖ / s := (le_div_iff₀ hs).mpr hx
  have hbase : (3 / 2 : ℝ) * (1 + ‖x‖ / (2 * s)) ≤ 1 + ‖x‖ / s := by
    rw [mul_comm (2 : ℝ) s, ← div_div]
    linarith only [hratio]
  have hpow : 32 * (1 + ‖x‖ / (2 * s)) ^ 12 ≤ (1 + ‖x‖ / s) ^ 12 := by
    calc
      _ ≤ (3 / 2 : ℝ) ^ 12 * (1 + ‖x‖ / (2 * s)) ^ 12 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase 12
  calc
    spatialWeight s x ≤ (s ^ 4)⁻¹ * (decay (2 * s) x 12 * (32 : ℝ)⁻¹) := by
      rw [spatialWeight]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold decay
      rw [← mul_inv_rev]
      exact inv_anti₀ (by positivity) hpow
    _ = spatialWeight (2 * s) x * (1 / 2) := by
      rw [spatialWeight, mul_pow, mul_inv_rev]
      ring

/-- A fourth-power ball bound controls the weighted mass uniformly
in the number of dyadic scales needed to cover the finite set. -/
private theorem weighted_dyadic {ι : Type} (z : ι → E4) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hball : ∀ r : ℝ, R ≤ r → ∀ F : Finset ι, (∀ i ∈ F, ‖z i‖ ≤ r) →
      (∑ i ∈ F, a i) ≤ A * r ^ 4)
    (j : ℕ) :
    ∀ s : ℝ, R ≤ s → ∀ F : Finset ι, (∀ i ∈ F, ‖z i‖ ≤ (2 : ℝ) ^ j * s) →
      (∑ i ∈ F, a i * spatialWeight s (z i)) ≤ 32 * A := by
  have hnear (s : ℝ) (hs : R ≤ s) (F : Finset ι)
      (hF : ∀ i ∈ F, ‖z i‖ ≤ 2 * s) :
      (∑ i ∈ F, a i * spatialWeight s (z i)) ≤ 16 * A := by
    have hs0 : 0 < s := hR.trans_le hs
    have hw (x : E4) : spatialWeight s x ≤ (s ^ 4)⁻¹ := by
      unfold spatialWeight decay
      refine mul_le_of_le_one_right (by positivity) ?_
      exact inv_le_one_of_one_le₀
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    calc
      _ ≤ ∑ i ∈ F, a i * (s ^ 4)⁻¹ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw (z i)) (ha i)
      _ = (∑ i ∈ F, a i) * (s ^ 4)⁻¹ := by
        rw [Finset.sum_mul]
      _ ≤ A * (2 * s) ^ 4 * (s ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (hball (2 * s) (by linarith only [hs, hs0]) F hF) (by positivity)
      _ = 16 * A := by
        field_simp <;> ring
  induction j with
  | zero =>
    intro s hs F hF
    have hs0 : 0 < s := hR.trans_le hs
    simp only [pow_zero, one_mul] at hF
    refine (hnear s hs F ?_).trans (by linarith only [hA])
    intro i hi
    exact (hF i hi).trans (by linarith only [hs0])
  | succ j ih =>
    intro s hs F hF
    have hs0 : 0 < s := hR.trans_le hs
    let p (i : ι) : Prop := ‖z i‖ ≤ 2 * s
    let T := F.filter fun i => ¬ p i
    have hT : ∀ i ∈ T, ‖z i‖ ≤ (2 : ℝ) ^ j * (2 * s) := by
      intro i hi
      rw [← mul_assoc, ← pow_succ]
      exact hF i (Finset.mem_filter.mp hi).1
    have hlarge := ih (2 * s) (by linarith only [hs, hs0]) T hT
    have htail : (∑ i ∈ T, a i * spatialWeight s (z i)) ≤ 16 * A := by
      calc
        _ ≤ ∑ i ∈ T, a i * spatialWeight (2 * s) (z i) * (1 / 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hn : ¬ ‖z i‖ ≤ 2 * s := (Finset.mem_filter.mp hi).2
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (weight_double_far hs0 (not_le.mp hn).le) (ha i)
        _ = (∑ i ∈ T, a i * spatialWeight (2 * s) (z i)) * (1 / 2) := by
          rw [Finset.sum_mul]
        _ ≤ 32 * A * (1 / 2) :=
          mul_le_mul_of_nonneg_right hlarge (by norm_num)
        _ = 16 * A := by ring
    have hinner := hnear s hs (F.filter p) (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [← Finset.sum_filter_add_sum_filter_not F p
      (fun i => a i * spatialWeight s (z i))]
    exact (add_le_add hinner htail).trans_eq (by ring)

theorem weighted_of_ball (D : Fixed X n) {m : ℕ} (h : D.BallDecay m) :
    D.WeightedDecay m := by
  obtain ⟨C, hC, hball⟩ := h
  refine ⟨32 * C, by positivity, ?_⟩
  filter_upwards [hball] with k hk
  intro y hy s hs F
  have hs0 : 0 < s := (bigScale_pos k).trans_le hs
  have hcover : ∀ᶠ j : ℕ in atTop, ∀ i ∈ F, ‖X.pos i - y‖ / s ≤ unitScale j := by
    refine (Filter.eventually_all_finset F).mpr ?_
    intro i _
    exact unitScale_top.eventually (eventually_ge_atTop (‖X.pos i - y‖ / s))
  obtain ⟨j, hj⟩ := hcover.exists
  have hA : 0 ≤ C / (unitScale k) ^ m :=
    div_nonneg hC.le (pow_pos (unitScale_pos k) m).le
  rw [mul_div_assoc]
  exact weighted_dyadic (fun i : X.Site => X.pos i - y)
    (fun i => ‖D.u i‖ ^ 2) (fun i => sq_nonneg ‖D.u i‖)
    (bigScale_pos k) hA (hk y hy) j s hs F
    (fun i hi => (div_le_iff₀ hs0).mp (hj i hi))

end Fixed

end BallRigidity

end

end
