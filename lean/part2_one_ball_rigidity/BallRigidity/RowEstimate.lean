-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem row_estimate {X : Config} (hs : Separated X 0) {e a C : ℝ} (he : 0 < e)
    (ha : 1 ≤ a) (i : X.Site) (F : Finset X.Site) (hi : i ∉ F)
    (hcount : ∀ G : Finset X.Site, i ∉ G →
      (∀ j ∈ G, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e) → G.card ≤ 24)
    (hrow : ∀ G : Finset X.Site,
      (∑ j ∈ G, Real.exp (-(dist (X.pos i) (X.pos j)) ^ 2)) ≤ C) :
    (∑ j ∈ F, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) ≤
      (24 - (if RegularAt X e i then 0 else 1)) * Real.exp (-2 * a) +
      C * Real.exp (-(a - 1) * (2 + e)) := by
  have hmin (j : X.Site) (hj : j ≠ i) :
      2 ≤ dist (X.pos i) (X.pos j) ^ 2 := by
    have hd : √2 ≤ dist (X.pos i) (X.pos j) := by
      simpa only [sub_zero] using hs i j hj.symm
    exact (Real.sqrt_le_iff.mp hd).2
  let p (j : X.Site) : Prop := dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e
  let N := F.filter p
  let T := F.filter (fun j => ¬ p j)
  have hNi : i ∉ N := fun h => hi (Finset.mem_filter.mp h).1
  have hN : ∀ j ∈ N, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e :=
    fun j hj => (Finset.mem_filter.mp hj).2
  have hc := hcount N hNi hN
  have hcard : (N.card : ℝ) ≤ 24 - (if RegularAt X e i then 0 else 1) := by
    by_cases hr : RegularAt X e i
    · rw [ite_eq_left hr, sub_zero]
      exact_mod_cast hc
    · have hne : N.card ≠ 24 := by
        intro h
        exact hr ⟨fun j hj => (sub_le_self 2 he.le).trans (hmin j hj),
          N, h, hNi, hN⟩
      have h23 : N.card ≤ 23 := by omega
      rw [ite_eq_right hr, show (24 : ℝ) - 1 = 23 by norm_num]
      exact_mod_cast h23
  rw [← Finset.sum_filter_add_sum_filter_not F p
    (fun j => Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2))]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _j ∈ N, Real.exp (-2 * a) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hji : j ≠ i := fun h => hNi (h ▸ hj)
        rw [norm_sub_rev, ← dist_eq_norm, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left (hmin j hji) (zero_le_one.trans ha)]
      _ = (N.card : ℝ) * Real.exp (-2 * a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow T) (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro j hj
    have hd : ¬ dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e :=
      (Finset.mem_filter.mp hj).2
    rw [norm_sub_rev, ← dist_eq_norm, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (not_le.mp hd).le (sub_nonneg.mpr ha)]

end BallRigidity
