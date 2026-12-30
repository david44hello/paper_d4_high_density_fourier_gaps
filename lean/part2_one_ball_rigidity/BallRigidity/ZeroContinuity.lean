-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Passage
public import BallRigidity.ExactClosed

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem site_limit {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (i : Y.Site) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, Window (X n) e a (Y.pos i)) : RegularAt Y e i := by
  apply regularAt_closed
  intro f hef
  let ε := min a (min (1 / 4 : ℝ) ((f - e) / 12))
  have hε : 0 < ε := lt_min ha (lt_min (by norm_num) (by linarith))
  have hεa : ε ≤ a := min_le_left _ _
  have hεb : ε ≤ min (1 / 4 : ℝ) ((f - e) / 12) := min_le_right _ _
  have hε1 : ε ≤ 1 / 4 := hεb.trans (min_le_left _ _)
  have hε2 : ε ≤ (f - e) / 12 := hεb.trans (min_le_right _ _)
  let R := a + ‖Y.pos i‖
  obtain ⟨n, hn, A, B, g, hA, hB, hg⟩ :=
    (h.and (window_match hv (R + 4) ε hε)).exists
  let j : A := ⟨i, hA i (by unfold R; linarith only [ha])⟩
  have hm : dist ((X n).pos (g j).val) (Y.pos i) < ε :=
    (dist_comm ..).trans_lt (hg j)
  have hd : dist ((X n).pos (g j).val) (Y.pos i) < a := hm.trans_le hεa
  have hi' : ‖(X n).pos (g j).val‖ < R := by
    have ht := dist_triangle ((X n).pos (g j).val) (Y.pos i) 0
    rw [dist_zero_right, dist_zero_right] at ht
    unfold R
    linarith only [ht, hd]
  have hg' (k : B) : dist ((X n).pos k.val) (Y.pos (g.symm k).val) < ε := by
    rw [dist_comm]
    simpa only [Equiv.apply_symm_apply] using hg (g.symm k)
  have hreg := regular_transport (r := R) he he1 hε hε1 hB hA g.symm hg'
    (g j) hi' (hn _ hd)
  rw [Equiv.symm_apply_apply] at hreg
  exact hreg.mono (by linarith only [hε2])

theorem global_limit {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (h : ∀ R : ℝ, ∀ᶠ n in atTop, Window (X n) e R 0) : Regular Y e := by
  intro i
  refine site_limit hv he he1 i (a := 1) zero_lt_one ?_
  filter_upwards [h (dist (Y.pos i) 0 + 1)] with n hn
  exact hn.weaken le_rfl le_rfl

end BallRigidity
