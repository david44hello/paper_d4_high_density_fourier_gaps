-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MaxEdge
public import BallRigidity.ChartMetric
public import BallRigidity.DyadicFit
public import BallRigidity.GapRotate
public import BallRigidity.GapShift

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A near-maximal edge based at the origin. The identity frame
satisfies the indicated fit bounds. -/
structure Normalized (e δ f : ℝ) (N : ℕ) where
  X : Config
  label : D4 ≃ X.Site
  gap : Gap X δ
  root : ↥(d4Shell 1)
  vertex : D4
  vertex_eq : vertex.val = root.val
  near : f < |‖X.pos (label vertex)‖^2 - 2|
  base : ∀ x : D4, x.val = 0 → X.pos (label x) = 0
  metric : ∀ x y : D4,
    |‖X.pos (label x) - X.pos (label y)‖ - ‖x.val-y.val‖| ≤ 336*e*‖x.val-y.val‖
  fit : ∀ j : ℕ, ∀ x : D4, ‖x.val‖ ≤ (2:ℝ)^j →
    ‖X.pos (label x) - x.val‖ ≤ 8000*(336*e)*(2:ℝ)^j * (1+(Nat.dist j N : ℝ))

def latticeAdd (x : D4) : D4 ≃ D4 where
  toFun y := ⟨x.val + y.val, d4_add_mem x.property y.property⟩
  invFun y := ⟨y.val - x.val, d4_sub_mem y.property x.property⟩
  left_inv y := Subtype.ext (add_sub_cancel_left x.val y.val)
  right_inv y := Subtype.ext (add_sub_cancel x.val y.val)

theorem normalize (hk : Kissing) :
    ∃ a : ℝ, 0 < a ∧ ∀ (e δ f : ℝ) (X : Config), 0 < e → e ≤ a → 0 ≤ f → f < e →
      HasError X e → Gap X δ → ∀ N, Nonempty (Normalized e δ f N) := by
  obtain ⟨a, ha, _, chart⟩ := global_chart hk (η := 1) zero_lt_one
  refine ⟨min a (1/1000000000), lt_min ha (by norm_num), ?_⟩
  intro e δ f X he hea hf hfe herr hg N
  obtain ⟨hea, he'⟩ := le_min_iff.mp hea
  have hne : Nonempty X.Site := by
    by_contra hn
    exact herr.2 f hfe (fun i => False.elim (hn ⟨i⟩))
  obtain ⟨ch, hs, F, hF⟩ := chart e he.le hea X hne herr.1
  have hd := chart_metric ch hF hs he.le (by linarith)
  obtain ⟨p, r, hnear, _⟩ := near_edge herr he (by linarith) hf hfe ch
  obtain ⟨O, hO⟩ := dyadic_fit ch.map (ε := 336*e) (by positivity) (by linarith) hd p.val N
  obtain ⟨φ, hφ⟩ := edge_chart_equiv herr.1 (by linarith) ch
  let Z := X.translate (-ch.map p.val)
  let Y : Config := {
    Site := Z.Site
    pos := fun i => O.symm (Z.pos i)
    finite := by
      intro d
      simp only [LinearIsometryEquiv.norm_map]
      exact Z.finite d }
  have hgap : Gap Y δ :=
    gap_rotate (hg.translate (-ch.map p.val)) O.symm (Equiv.refl _) (fun _ => rfl)
  let L : D4 ≃ Y.Site := (latticeAdd p).trans φ
  have hp (x : D4) : Y.pos (L x) = O.symm (ch.map (p.val+x.val) - ch.map p.val) := by
    change O.symm (X.pos (φ (latticeAdd p x)) + -ch.map p.val) = _
    rw [hφ, ← sub_eq_add_neg]
    rfl
  let w : D4 := ⟨r.val, (mem_d4Shell_iff.mp r.property).1⟩
  refine ⟨Y, L, hgap, r, w, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hp, LinearIsometryEquiv.norm_map]
    exact hnear
  · intro x hx
    rw [hp, hx, add_zero, sub_self, map_zero]
  · intro x y
    rw [hp, hp, ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
    simpa only [add_sub_add_left_eq_sub] using hd (p.val+x.val) (p.val+y.val)
  · intro j x hx
    rw [hp, ← O.norm_map (O.symm _ - x.val), map_sub, O.apply_symm_apply]
    simpa only [add_sub_cancel_left] using hO j (p.val+x.val) (by simpa using hx)

end BallRigidity
