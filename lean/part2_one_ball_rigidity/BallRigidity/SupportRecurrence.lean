-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Exceptional

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem support_recurrence {r T R : ℝ} (hr : 0 < r) (hT : 4*r < T) (hR : 16*T < R)
    {H : ℝ → ℝ} (hh : ∀ s : ℝ, T/2 ≤ s → s ≤ 2*T → H s < T/4)
    {X : Config} {e : ℝ} (hs : SupportedAt X e R H) :
    Recurs (T+2*r) r (Window X e r) := by
  have hT0 : 0 < T := by linarith only [hr, hT]
  have hR0 : 0 < R := by linarith only [hT0, hR]
  intro y
  by_cases hy : Window X e r y
  · refine ⟨y, ?_, hy⟩
    rw [dist_self]
    linarith only [hr, hT0]
  unfold Window at hy
  push Not at hy
  obtain ⟨i, hiy, hi⟩ := hy
  obtain ⟨n, hn, hsupp⟩ := hs i hi
  have hstep : ‖T • n‖ = T := by
    rw [norm_smul, Real.norm_of_nonneg hT0.le, hn, mul_one]
  refine ⟨X.pos i + T • n, ?_, ?_⟩
  · have hd := dist_triangle (X.pos i + T • n) (X.pos i) y
    have heq : dist (X.pos i + T • n) (X.pos i) = T := by
      rw [dist_eq_norm, add_sub_cancel_left, hstep]
    linarith only [hd, heq, hiy]
  intro j hj
  let v : E4 := X.pos j - X.pos i
  have hv : ‖v - T • n‖ < r := by
    rw [dist_eq_norm, sub_add_eq_sub_sub] at hj
    exact hj
  have hinner : ⟪T • n, n⟫_ℝ = T := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hproj : 3*T/4 < ⟪v, n⟫_ℝ := by
    calc
      3*T/4 < T-r := by linarith only [hT]
      _ ≤ ⟪v, n⟫_ℝ := by
        have h := real_inner_le_norm (T • n - v) n
        rw [inner_sub_left, hinner, hn, mul_one, norm_sub_rev (T • n) v] at h
        linarith only [h, hv]
  have hlo : T/2 ≤ ‖v‖ := by
    have h := real_inner_le_norm v n
    rw [hn, mul_one] at h
    linarith only [h, hproj, hT0]
  have hhi : ‖v‖ ≤ 2*T := by
    have h := norm_sub_norm_le v (T • n)
    rw [hstep] at h
    linarith only [h, hv, hT, hT0]
  have hvR : ‖v‖ < R := by linarith only [hhi, hR, hT0]
  have hji : j ≠ i := by
    intro heq
    have hz : v = 0 := by simp only [v, heq, sub_self]
    rw [hz, norm_zero] at hlo
    linarith only [hlo, hT0]
  have hquad : ‖v‖^2/R < T/4 := by
    apply (div_lt_iff₀ hR0).mpr
    calc
      ‖v‖^2 ≤ (2*T)^2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      _ = T/4 * (16*T) := by ring
      _ < T/4 * R := mul_lt_mul_of_pos_left hR (by positivity)
  by_contra hbad
  have hbound : ⟪v, n⟫_ℝ ≤ H ‖v‖ + ‖v‖^2/R :=
    hsupp j hji hbad hvR
  linarith only [hbound, hh ‖v‖ hlo hhi, hquad, hproj, hT0]

end BallRigidity

end

end
