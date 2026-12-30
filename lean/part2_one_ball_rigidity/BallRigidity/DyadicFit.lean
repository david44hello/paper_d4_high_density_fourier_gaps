-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ApproxFrame
public import Mathlib.Data.Nat.Dist

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem dyadic_triangle (x y z : E4) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- A comparison on a sphere extends by homogeneity to every vector. -/
private theorem dyadic_rescale (P Q : E4 ≃ₗᵢ[ℝ] E4) {R C : ℝ}
    (hR : 0 < R)
    (h : ∀ u : E4, ‖u‖ = R → ‖P u - Q u‖ ≤ C * R)
    (v : E4) :
    ‖P v - Q v‖ ≤ C * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := R / ‖v‖
  have ht : 0 < t := div_pos hR hv'
  have htv : t * ‖v‖ = R := div_mul_cancel₀ R hv'.ne'
  have hu : ‖t • v‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, htv]
  have hb := h (t • v) hu
  rw [map_smul, map_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht.le] at hb
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm t C, htv]
  exact hb

/-- Telescope a uniform bound on consecutive differences in either direction. -/
private theorem dyadic_chain (f : ℕ → E4) {C : ℝ}
    (h : ∀ k : ℕ, ‖f k - f (k + 1)‖ ≤ C) (j N : ℕ) :
    ‖f j - f N‖ ≤ C * ((Nat.dist j N : ℕ) : ℝ) := by
  have forward (i d : ℕ) : ‖f i - f (i + d)‖ ≤ C * (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Nat.cast_succ, mul_add, mul_one]
      exact (dyadic_triangle (f i) (f (i + d)) (f (i + d + 1))).trans
        (add_le_add ih (h (i + d)))
  rcases le_total j N with hj | hj
  · have heq : j + Nat.dist j N = N := by
      unfold Nat.dist
      omega
    simpa only [heq] using forward j (Nat.dist j N)
  · have heq : N + Nat.dist j N = j := by
      unfold Nat.dist
      omega
    rw [norm_sub_rev]
    simpa only [heq] using forward N (Nat.dist j N)

/-- A single frame fitted at radius `2^N` controls the displacement on
every dyadic ball, with a loss linear in the distance between the indices. -/
theorem dyadic_fit (Y : E4 → E4) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/1000000)
    (hd : ∀ x y, |‖Y x - Y y‖ - ‖x-y‖| ≤ ε * ‖x-y‖)
    (a : E4) (N : ℕ) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ j : ℕ, ∀ x : E4, ‖x-a‖ ≤ (2:ℝ)^j →
      ‖Y x - Y a - O (x-a)‖ ≤ 8000 * ε * (2:ℝ)^j * (1 + ((Nat.dist j N : ℕ) : ℝ)) := by
  have hfit (k : ℕ) :=
    approximate_frame Y he he' hd a ((2 : ℝ)^k) (by positivity)
  choose O hO using hfit
  have hadj (k : ℕ) (v : E4) :
      ‖O k v - O (k + 1) v‖ ≤ 6000 * ε * ‖v‖ := by
    refine dyadic_rescale (O k) (O (k + 1))
      (R := (2 : ℝ)^k) (C := 6000 * ε) (by positivity) ?_ v
    intro u hu
    have hu' : ‖a + u - a‖ = (2 : ℝ)^k := by
      rw [add_sub_cancel_left, hu]
    have hR : (2 : ℝ)^k ≤ (2 : ℝ)^(k + 1) := by
      rw [pow_succ]
      linarith only [show 0 < (2 : ℝ)^k by positivity]
    have h₁ := hO k (a + u) hu'.le
    have h₂ := hO (k + 1) (a + u) (hu'.le.trans hR)
    rw [add_sub_cancel_left, norm_sub_rev] at h₁
    rw [add_sub_cancel_left, pow_succ] at h₂
    refine (dyadic_triangle (O k u) (Y (a + u) - Y a) (O (k + 1) u)).trans ?_
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  refine ⟨O N, ?_⟩
  intro j x hx
  have hbase : ‖Y x - Y a - O j (x - a)‖ ≤ 8000 * ε * (2 : ℝ)^j := by
    exact (hO j x hx).trans
      (mul_le_mul_of_nonneg_right
        (show 2000 * ε ≤ 8000 * ε by linarith only [he]) (by positivity))
  have hstep (k : ℕ) :
      ‖O k (x - a) - O (k + 1) (x - a)‖ ≤ 8000 * ε * (2 : ℝ)^j := by
    exact (hadj k (x - a)).trans
      (mul_le_mul (show 6000 * ε ≤ 8000 * ε by linarith only [he])
        hx (norm_nonneg _) (by positivity))
  have hgap := dyadic_chain (fun k => O k (x - a)) hstep j N
  rw [mul_add, mul_one]
  exact (dyadic_triangle (Y x - Y a) (O j (x - a)) (O N (x - a))).trans
    (add_le_add hbase hgap)

end BallRigidity
