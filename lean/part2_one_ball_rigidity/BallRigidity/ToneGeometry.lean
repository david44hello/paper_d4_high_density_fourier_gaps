-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem dual_cone {n v : E4} (hn : ‖n‖ = 1) (hv : ‖v‖ = 1)
    (hd : ⟪v,n⟫_ℝ < 0) {C : ℝ} (hc : 0 < C) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {P R s : ℝ}, 0 < P → 0 < R → a/P < s → s < b*R →
    ∀ k : E4, ‖k - (s/R) • n‖ ≤ C/(P*R) → ‖k‖ < 1 ∧ ‖k+v‖ < 1 ∧ k ≠ 0 := by
  let ε : ℝ := min (1/2) (-⟪v,n⟫_ℝ / 2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos (neg_pos.mpr hd))
  have hε₁ : ε ≤ 1/2 := min_le_left _ _
  have hε₂ : ε ≤ -⟪v,n⟫_ℝ / 2 := min_le_right _ _
  refine ⟨C / ε, ε / 2, div_pos hc hε, half_pos hε, ?_⟩
  intro P R s hP hR hs hsR k hk
  have hs0 : 0 < s := (div_pos (div_pos hc hε) hP).trans hs
  let t : ℝ := s / R
  have ht : 0 < t := div_pos hs0 hR
  have htε : t < ε / 2 := (div_lt_iff₀ hR).mpr hsR
  have herr : ‖k - t • n‖ ≤ ε * t := by
    have hC : C < s * P * ε :=
      (div_lt_iff₀ hε).mp ((div_lt_iff₀ hP).mp hs)
    refine hk.trans ?_
    change C / (P * R) ≤ ε * (s / R)
    rw [← div_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hR.le
    apply (div_le_iff₀ hP).mpr
    linarith only [hC]
  have hsize : ‖k‖ ≤ 2 * t := by
    have htri := norm_sub_norm_le k (t • n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hn, mul_one] at htri
    linarith only [htri, herr, mul_le_mul_of_nonneg_right hε₁ ht.le, ht]
  have hinner : ⟪v,k⟫_ℝ ≤ -(ε * t) := by
    have hcs := abs_real_inner_le_norm v (k - t • n)
    rw [hv, one_mul] at hcs
    have hdev := (le_abs_self _).trans (hcs.trans herr)
    rw [inner_sub_right, real_inner_smul_right] at hdev
    linarith only [hdev, mul_le_mul_of_nonneg_right hε₂ ht.le]
  have hkv : ‖k + v‖ < 1 := by
    rw [add_comm k v]
    apply (sq_lt_sq₀ (norm_nonneg (v + k)) zero_le_one).mp
    rw [norm_add_sq_real, hv, one_pow]
    linarith only [hinner, pow_le_pow_left₀ (norm_nonneg k) hsize 2,
      mul_lt_mul_of_pos_right htε ht]
  refine ⟨by linarith only [hsize, htε, hε₁], hkv, ?_⟩
  intro hk0
  rw [hk0, zero_add, hv] at hkv
  exact (lt_irrefl _) hkv

theorem plain_cone {n : E4} (hn : ‖n‖ = 1) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ s : ℝ, 0 < s → s < (1/2)*R →
    ∀ k : E4, ‖k - (s/R) • n‖ ≤ C/(P*R) → ‖k‖ < 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * C)]
    with P hP hC
  intro R hR s hs hsR k hk
  have hP0 : 0 < P := by linarith only [hc, hC]
  have hR1 : 1 ≤ R := le_trans (one_le_pow₀ hP) hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hPR : 2 * C ≤ P * R :=
    hC.trans (le_mul_of_one_le_right hP0.le hR1)
  have herr : C / (P * R) ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hP0 hR0)).mpr
    linarith only [hPR]
  have ht : s / R < 1/2 := (div_lt_iff₀ hR0).mpr hsR
  have htri := norm_sub_norm_le k ((s / R) • n)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hR0), hn, mul_one] at htri
  linarith only [htri, hk, herr, ht]

end BallRigidity

end

end
