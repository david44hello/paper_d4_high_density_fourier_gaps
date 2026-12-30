-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Straighten

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Local labels for a ball in the standard checkerboard frame. A uniform
buffer allows tests at all centers within five eighths of the radius. -/
structure MatchedWindow (X : Config) (c : E4) (R η : ℝ) where
  labels : Finset D4
  site : D4 → X.Site
  injective : Set.InjOn site (labels : Set D4)
  close : ∀ x ∈ labels, dist (X.pos (site x)) x.val ≤ η
  label_mem : ∀ x : D4, x ∈ labels ↔ dist x.val c < 3*R/4
  covered : ∀ i : X.Site, dist (X.pos i) c < 11*R/16 → i ∈ labels.image site

namespace MatchedWindow

variable {X : Config} {c : E4} {R η : ℝ}

def z (W : MatchedWindow X c R η) (x : D4) := X.pos (W.site x)
def u (W : MatchedWindow X c R η) (x : D4) := W.z x - x.val

theorem u_le (W : MatchedWindow X c R η) (x : D4) (hx : x ∈ W.labels) : ‖W.u x‖ ≤ η := by
  rw [u, ← dist_eq_norm]
  exact W.close x hx

theorem exists_match (hR : 32 ≤ R) (hη : 0 < η) (hs : η ≤ 1/8)
    (hw : Window X 1 R c) (hf : Fits X (IsometryEquiv.refl E4) c R η) :
    Nonempty (MatchedWindow X c R η) := by
  obtain ⟨w, hw'⟩ := lattice_round (IsometryEquiv.refl E4) c
  change dist w.val c ≤ 1 at hw'
  obtain ⟨i₀, _⟩ := hf.2 w (by change dist w.val c < R; linarith)
  let U := {x : D4 | dist x.val c < 3*R/4}
  have hu : U.Finite := by
    refine ((checkerboard.translate (-c)).finite (3*R/4)).subset ?_
    intro x hx
    change ‖x.val + -c‖ < 3*R/4
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact hx
  let L := hu.toFinset
  have mem (x : D4) : x ∈ L ↔ dist x.val c < 3*R/4 := Set.Finite.mem_toFinset _
  have ex (x : D4) : ∃ i : X.Site, x ∈ L → dist (X.pos i) x.val < η := by
    by_cases hx : x ∈ L
    · obtain ⟨i, hi⟩ := hf.2 x (by change dist x.val c < R; linarith [(mem x).mp hx])
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => (hx h).elim⟩
  choose p hp using ex
  refine ⟨L, p, ?_, fun x hx => (hp x hx).le, mem, ?_⟩
  · intro x hx y hy h
    have hx' := hp x hx
    have hy' := hp y hy
    rw [h] at hx'
    have hd : dist x.val y.val < 1 := by
      linarith [dist_triangle x.val (X.pos (p y)) y.val, dist_comm (X.pos (p y)) x.val]
    by_contra hn
    have hl := (rigid_regular checkerboard_rigid x).1 y (Ne.symm hn)
    change 2 - 0 ≤ dist x.val y.val ^ 2 at hl
    nlinarith [dist_nonneg (x := x.val) (y := y.val)]
  · intro i hi
    obtain ⟨x,hx⟩ := hf.1 i (by linarith)
    change dist (X.pos i) x.val < η at hx
    have hm := (mem x).mpr (by linarith [dist_triangle x.val (X.pos i) c, dist_comm x.val (X.pos i)])
    refine Finset.mem_image.mpr ⟨x, hm, ?_⟩
    by_contra hn
    have hl := (hw i (by linarith)).1 (p x) hn
    have hd : dist (X.pos i) (X.pos (p x)) < 1 := by
      linarith [hp x hm, dist_triangle (X.pos i) x.val (X.pos (p x)),
        dist_comm x.val (X.pos (p x))]
    nlinarith [dist_nonneg (x := X.pos i) (y := X.pos (p x))]

end MatchedWindow

/-- The positional estimate sought on the larger window, prior to the
finite-dimensional fit on the smaller ball. -/
def SquaredControl : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ {X : Config} {c : E4}
    (W : MatchedWindow X c (spatial k) (tolerance k)), X.UnitGap →
    ∀ a b : D4, dist a.val c < spatial k / 2 → dist b.val c < spatial k / 2 →
      |‖W.z b - W.z a‖^2 - ‖b.val-a.val‖^2| ≤ B * (2:ℝ)^(11*k)

end BallRigidity
