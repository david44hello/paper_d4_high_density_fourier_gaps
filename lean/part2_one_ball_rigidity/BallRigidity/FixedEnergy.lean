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

theorem sample_energy (D : Fixed X n) {m b : ℕ} (h : D.PointDecay m)
    (hb : D.WeightedDecay b) (hle : b ≤ 2*m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ o : X.Site, 4*bigScale k ≤ ⟪X.pos o,n⟫_ℝ →
    ∀ s : ℝ, 1 ≤ s → ∀ F : Finset X.Site,
      (D.sample F o).energy s ≤ C/(unitScale k)^b := by
  obtain ⟨A, hA, hp⟩ := h
  obtain ⟨B, hB, hw⟩ := hb
  obtain ⟨W, hW, hsum⟩ := weight_bound
  refine ⟨A^2 * W + 33^12 * B, by positivity, ?_⟩
  filter_upwards [hp, hw] with k hk hbk
  intro o ho s hs F
  let y : E4 := (D.label o).val
  have hR := bigScale_pos k
  have hU := unitScale_pos k
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hy : 2 * bigScale k ≤ ⟪y,n⟫_ℝ := by
    have hd : ‖X.pos o - y‖ ≤ 1 := D.u_le o
    have hi := real_inner_le_norm (X.pos o - y) n
    rw [inner_sub_left, D.unit, mul_one] at hi
    linarith only [ho, hd, hi, bigScale_one k]
  have hy0 : 0 ≤ ⟪y,n⟫_ℝ := by linarith only [hy, hR]
  simp only [Sample.energy, sample_u]
  change (∑ i ∈ F, ‖D.u i‖^2 * spatialWeight s (X.pos i - y)) ≤ _
  by_cases hlarge : bigScale k ≤ s
  · refine (hbk y hy0 s hlarge F).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_mul_of_one_le_left hB.le (by norm_num : (1 : ℝ) ≤ 33^12)).trans
      (le_add_of_nonneg_left (by positivity))
  have hsmall : s ≤ bigScale k := (not_le.mp hlarge).le
  have hratio : (s / bigScale k)^8 ≤ 1 :=
    pow_le_one₀ (div_nonneg hs0.le hR.le) ((div_le_one hR).mpr hsmall)
  have hpow : (A / (unitScale k)^m)^2 ≤ A^2 / (unitScale k)^b := by
    rw [div_pow, ← pow_mul, Nat.mul_comm m 2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hU b)
      (pow_le_pow_right₀ (unitScale_one k) hle)
  have hterm (i : X.Site) (_hi : i ∈ F) :
      ‖D.u i‖^2 * spatialWeight s (X.pos i - y) ≤
        A^2 / (unitScale k)^b * spatialWeight s (X.pos i - y) +
        33^12 * (‖D.u i‖^2 * spatialWeight (bigScale k) (X.pos i - y)) := by
    have hws := weight_nonneg hs0 (X.pos i - y)
    have hwR := weight_nonneg hR (X.pos i - y)
    rcases lt_or_ge ‖X.pos i - y‖ (bigScale k) with hnear | hfar
    · have hi : bigScale k ≤ ⟪X.pos i,n⟫_ℝ := by
        have hproj := real_inner_le_norm (y - X.pos i) n
        rw [inner_sub_left, D.unit, mul_one, norm_sub_rev y (X.pos i)] at hproj
        linarith only [hy, hproj, hnear]
      have hi2 := (pow_le_pow_left₀ (norm_nonneg _) (hk i hi) 2).trans hpow
      exact (mul_le_mul_of_nonneg_right hi2 hws).trans
        (le_add_of_nonneg_right (by positivity))
    · have hd : bigScale k / 32 ≤ ‖X.pos i - y‖ := by
        linarith only [hR, hfar]
      have hout : spatialWeight s (X.pos i - y) ≤
          33^12 * spatialWeight (bigScale k) (X.pos i - y) :=
        (outside_weight hs0 hR hd).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) hratio) hwR)
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [mul_left_comm ((33 : ℝ)^12)]
      exact mul_le_mul_of_nonneg_left hout (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ A^2 / (unitScale k)^b * W + 33^12 * (B / (unitScale k)^b) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hsum X D.gap y s hs F) (by positivity))
        (mul_le_mul_of_nonneg_left (hbk y hy0 (bigScale k) le_rfl F) (by positivity))
    _ = _ := by rw [add_div, div_mul_eq_mul_div, ← mul_div_assoc]

end Fixed

end BallRigidity

end

end
