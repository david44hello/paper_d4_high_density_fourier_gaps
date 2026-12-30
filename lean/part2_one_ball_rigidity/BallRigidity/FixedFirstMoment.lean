-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace Fixed

variable {X : Config} {n : E4}

theorem terminal_moment (D : Fixed X n) {b : ℕ} (hb : D.WeightedDecay b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ o : X.Site, 4*bigScale k ≤ ⟪X.pos o,n⟫_ℝ →
      ∀ F : Finset X.Site, (D.sample F o).firstMoment ((2:ℝ)^(128*k)) ≤ C/(unitScale k)^b := by
  obtain ⟨A, hA, hdec⟩ := hb
  obtain ⟨B, hB, hmass⟩ := weight_bound
  obtain ⟨K, hK⟩ := eventually_atTop.mp hdec
  refine ⟨A+B, add_pos hA hB, eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk o ho F
  have hy : 0 ≤ ⟪(D.label o).val,n⟫_ℝ := by
    have hi := real_inner_le_norm (X.pos o - (D.label o).val) n
    rw [inner_sub_left, D.unit, mul_one] at hi
    have hu : ‖X.pos o - (D.label o).val‖ ≤ 1 := D.u_le o
    linarith only [hi, hu, ho, bigScale_one k]
  let t := (unitScale k)^b
  have ht : 0 < t := pow_pos (unitScale_pos k) b
  have hpow : (unitScale (2*k))^b = t^2 := by
    unfold t unitScale
    rw [two_mul, pow_add, mul_pow, pow_two]
  have hs : (2:ℝ)^(128*k) = bigScale (2*k) := by
    unfold bigScale unitScale
    rw [← pow_mul, show 2*k*64 = 128*k by omega]
  let w (i : X.Site) := spatialWeight (bigScale (2*k)) (X.pos i - (D.label o).val)
  have he : (∑ i ∈ F, ‖D.u i‖^2 * w i) * t^2 ≤ A := by
    rw [← le_div_iff₀ (pow_pos ht 2), ← hpow]
    exact hK (2*k) (by omega) (D.label o).val hy (bigScale (2*k)) le_rfl F
  have hw : (∑ i ∈ F, w i) ≤ B :=
    hmass X D.gap (D.label o).val (bigScale (2*k)) (bigScale_one (2*k)) F
  have hpoint (x : ℝ) : x ≤ x^2 + 1 := by
    nlinarith only [sq_nonneg (x - 1), sq_nonneg x]
  rw [hs, le_div_iff₀ ht]
  simp only [Sample.firstMoment, sample_u]
  change (∑ i ∈ F, ‖D.u i‖ * w i) * t ≤ A + B
  refine le_trans ?_ (add_le_add he hw)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw0 : 0 ≤ w i := weight_nonneg (bigScale_pos (2*k)) _
  calc
    ‖D.u i‖ * w i * t = (‖D.u i‖ * t) * w i := mul_right_comm _ _ _
    _ ≤ ((‖D.u i‖ * t)^2 + 1) * w i :=
      mul_le_mul_of_nonneg_right (hpoint _) hw0
    _ = ‖D.u i‖^2 * w i * t^2 + w i := by ring

end Fixed

end BallRigidity

end

end
