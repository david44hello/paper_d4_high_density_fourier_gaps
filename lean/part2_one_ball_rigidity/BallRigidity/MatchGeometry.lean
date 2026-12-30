-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.LocalMatch
public import BallRigidity.LatticeDistance

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Compare two lattices on a window, including lattice labels without
sites. There is no choice of orientation in this predicate. -/
def Tracks (g h : E4 ≃ᵢ E4) (x : E4) (R η : ℝ) : Prop :=
  ∀ u : D4, dist (g u.val) x < R → ∃ v : D4, dist (g u.val) (h v.val) ≤ η

theorem fits_tracks {X : Config} {g h : E4 ≃ᵢ E4} {x : E4} {R a b : ℝ}
    (ha : 0 ≤ a) (hg : Fits X g x R a) (hh : Fits X h x R b) :
    Tracks g h x (R-a) (a+b) := by
  intro u hu
  obtain ⟨i, hi⟩ := hg.2 u (by linarith)
  obtain ⟨v, hv⟩ := hh.1 i (by linarith [dist_triangle (X.pos i) (g u.val) x])
  exact ⟨v, by linarith [dist_triangle (g u.val) (X.pos i) (h v.val), dist_comm (X.pos i) (g u.val)]⟩

theorem fit_restrict {X : Config} {g : E4 ≃ᵢ E4} {x y : E4} {R r a b : ℝ}
    (h : Fits X g x R a) (hr : dist y x + r ≤ R) (ha : a ≤ b) : Fits X g y r b := by
  constructor
  · intro i hi
    obtain ⟨v, hv⟩ := h.1 i (by linarith [dist_triangle (X.pos i) y x])
    exact ⟨v, hv.trans_le ha⟩
  · intro v hv
    obtain ⟨i, hi⟩ := h.2 v (by linarith [dist_triangle (g v.val) y x])
    exact ⟨i, hi.trans_le ha⟩

theorem lattice_round (g : E4 ≃ᵢ E4) (x : E4) :
    ∃ v : D4, dist (g v.val) x ≤ 1 := by
  obtain ⟨v, hv⟩ := exists_d4_dist_sq_le_one (g.symm x)
  refine ⟨v, ?_⟩
  rw [dist_comm, ← g.symm.dist_eq, g.symm_apply_apply, dist_eq_norm]
  nlinarith [norm_nonneg (g.symm x - v.val)]

end BallRigidity
