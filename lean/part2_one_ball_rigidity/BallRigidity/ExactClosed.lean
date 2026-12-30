-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem regularAt_closed {X : Config} {i : X.Site} {e : ℝ}
    (h : ∀ f : ℝ, e < f → RegularAt X f i) : RegularAt X e i := by
  constructor
  · intro j hji
    refine le_of_not_gt fun hj => ?_
    obtain ⟨f, hef, hf⟩ := exists_between
      (show e < 2 - dist (X.pos i) (X.pos j) ^ 2 by linarith only [hj])
    linarith only [hf, (h f hef).1 j hji]
  · let d (j : X.Site) : ℝ := dist (X.pos i) (X.pos j) ^ 2
    let S : Set X.Site := {j | 2 + e < d j ∧ d j ≤ 2 + (e + 1)}
    have hS : S.Finite := by
      refine ((X.translate (-(X.pos i))).finite (Real.sqrt (2 + (e + 1)) + 1)).subset ?_
      intro j hj
      change ‖X.pos j + -(X.pos i)‖ < Real.sqrt (2 + (e + 1)) + 1
      rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm]
      have hd : dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + (e + 1) := hj.2
      exact (Real.le_sqrt_of_sq_le hd).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hgap : ∃ f : ℝ, e < f ∧ ∀ j : X.Site, d j ≤ 2 + f → d j ≤ 2 + e := by
      by_cases hne : S.Nonempty
      · obtain ⟨k, hk, hmin⟩ := Set.exists_min_image S d hS hne
        obtain ⟨b, hb, hbk⟩ := exists_between hk.1
        refine ⟨b - 2, by linarith only [hb], ?_⟩
        intro j hj
        refine le_of_not_gt fun hje => ?_
        have hjk : d j < d k := by linarith only [hj, hbk]
        exact (not_lt_of_ge (hmin j ⟨hje, hjk.le.trans hk.2⟩)) hjk
      · refine ⟨e + 1, lt_add_of_pos_right _ zero_lt_one, ?_⟩
        intro j hj
        exact le_of_not_gt fun hje => hne ⟨j, hje, hj⟩
    obtain ⟨f, hef, hf⟩ := hgap
    obtain ⟨F, hc, hi, hmax⟩ := (h f hef).2
    exact ⟨F, hc, hi, fun j hj => hf j (hmax j hj)⟩

theorem regular_closed {X : Config} {e : ℝ}
    (h : ∀ f : ℝ, e < f → Regular X f) : Regular X e := by
  intro i
  exact regularAt_closed (fun f hef => h f hef i)

end BallRigidity
