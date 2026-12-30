-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Reconstruct
public import BallRigidity.ZeroContinuity

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Any fixed tolerance is attained sufficiently deep inside a regular
region. The radius depends on the desired tolerance, uniformly in X. -/
theorem interior_improvement {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hl : LocalLaw e)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (X : Config) (x : E4), X.UnitGap →
      Window X e R x → Window X ε r x := by
  by_contra! h
  choose X x hu hw hn using fun n : ℕ => h ((n:ℝ) + 1) (by positivity)
  let Y : ℕ → Config := fun n => (X n).translate (-x n)
  have hg (n : ℕ) : Gap (Y n) 0 := ((gap_zero _).mpr (hu n)).translate _
  obtain ⟨s, Z, hs, hv, _, hz⟩ := gap_limit (δ := fun _ => 0) hg tendsto_const_nhds
  have hr : Regular Z e := by
    apply global_limit hv he.le he1
    intro M
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).eventually
      (eventually_ge_atTop M)] with n hM
    change M ≤ (s n : ℝ) at hM
    have hw' := (Window.translate_iff _ (-x (s n)) _ _ _).mpr (hw (s n))
    rw [add_neg_cancel] at hw'
    exact hw'.weaken le_rfl (by rw [dist_self]; linarith)
  have hrig := hl.1 Z hr ((gap_zero Z).mpr hz)
  obtain ⟨n, hn'⟩ := (rigid_window hv hrig hε r).exists
  apply hn (s n)
  apply (Window.translate_iff _ (-x (s n)) _ _ _).mp
  rw [add_neg_cancel]
  exact hn'

/-- The geometric regularity predicate in the open half-space. -/
def Forward (X : Config) (v : E4) (e : ℝ) : Prop :=
  ∀ i : X.Site, 0 < ⟪X.pos i,v⟫_ℝ → RegularAt X e i

theorem Forward.window {X : Config} {v : E4} {e : ℝ} (h : Forward X v e) (hv : ‖v‖ = 1)
    {x : E4} {r : ℝ} (hx : r ≤ ⟪x,v⟫_ℝ) : Window X e r x := by
  intro i hi
  apply h
  have hb := real_inner_le_norm (x - X.pos i) v
  rw [inner_sub_left, hv, mul_one, ← dist_eq_norm, dist_comm] at hb
  linarith

/-- Error tends to zero uniformly as normal distance grows. -/
theorem forward_limit {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hl : LocalLaw e)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ (X : Config) (v : E4),
      X.UnitGap → ‖v‖ = 1 → Forward X v e →
      ∀ i : X.Site, R ≤ ⟪X.pos i,v⟫_ℝ → RegularAt X ε i := by
  obtain ⟨R, hr, h⟩ := interior_improvement he he1 hl hε 1
  refine ⟨R, hr, fun X v hu hv hw i hi => ?_⟩
  exact h X _ hu (hw.window hv hi) i (by simp)

end BallRigidity
