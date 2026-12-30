-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ExtendMatch

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- All centers at or above depth d have a match at the specified scale. -/
def MatchesFrom (X : Config) (n : E4) (d R η : ℝ) : Prop :=
  ∀ x : E4, d ≤ ⟪x,n⟫_ℝ → ∃ g, Fits X g x R η

theorem overlap_tracks {X : Config} {g h : E4 ≃ᵢ E4} {x y : E4} {R a : ℝ}
    (hg : Fits X g x R a) (hh : Fits X h y R a)
    (hR : 16 ≤ R) (ha : 0 < a) (ha' : a ≤ R/1000) (hd : dist y x ≤ R/2) :
    Tracks g h x (3*R) (1500*a) := by
  have h1 := fit_restrict hg (y := x) (r := R/2) (by simp; linarith) le_rfl
  have h2 := fit_restrict hh (y := x) (r := R/2) (by rw [dist_comm]; linarith) le_rfl
  have ht := fits_tracks ha.le h1 h2
  have h3 := ht.twice (by linarith)
  have h4 := h3.twice (by linarith)
  have h5 := h4.twice (by linarith)
  intro u hu
  obtain ⟨w, hw⟩ := h5 u (by linarith)
  exact ⟨w, by linarith⟩

/-- Cover a larger ball by moving one third of the way to a tested point.
The loss of accuracy is uniform in the ball radius. -/
theorem extend_fit {X : Config} {g : E4 ≃ᵢ E4} {x : E4} {R a : ℝ}
    (hg : Fits X g x R a)
    (hnear : ∀ y : E4, dist y x ≤ R/2 → ∃ h, Fits X h y R a)
    (hR : 16 ≤ R) (ha : 0 < a) (ha' : a ≤ R/10000) :
    Fits X g x (5*R/4) (1501*a) := by
  have mid (p : E4) (hp : dist p x < 5*R/4) :
      ∃ y : E4, dist y x ≤ R/2 ∧ dist p y < 5*R/6 := by
    let y := x + (1/3:ℝ) • (p-x)
    have hy : dist y x = (1/3:ℝ)*dist p x := by
      rw [dist_eq_norm, dist_eq_norm, show y-x = _ from add_sub_cancel_left _ _,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hp' : dist p y = (2/3:ℝ)*dist p x := by
      rw [dist_eq_norm, dist_eq_norm, show p-y = (2/3:ℝ) • (p-x) by unfold y; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact ⟨y, by linarith, by linarith⟩
  constructor
  · intro i hi
    obtain ⟨y, hy, hpy⟩ := mid _ hi
    obtain ⟨h, hh⟩ := hnear y hy
    obtain ⟨u, hu⟩ := hh.1 i (by linarith)
    have ht := overlap_tracks hh hg hR ha (by linarith) (by rwa [dist_comm])
    obtain ⟨w, hw⟩ := ht u (by
      linarith [dist_triangle (h u.val) (X.pos i) y, dist_comm (X.pos i) (h u.val)])
    exact ⟨w, by linarith [dist_triangle (X.pos i) (h u.val) (g w.val)]⟩
  · intro u hu
    obtain ⟨y, hy, hpy⟩ := mid _ hu
    obtain ⟨h, hh⟩ := hnear y hy
    obtain ⟨w, hw⟩ := overlap_tracks hg hh hR ha (by linarith) hy u (by linarith)
    have hw' := dist_comm (g u.val) (h w.val)
    obtain ⟨i, hi⟩ := hh.2 w (by linarith [dist_triangle (h w.val) (g u.val) y])
    exact ⟨i, by linarith [dist_triangle (X.pos i) (h w.val) (g u.val)]⟩

theorem MatchesFrom.extend {X : Config} {n : E4} {d R a : ℝ} (hv : ‖n‖ = 1)
    (h : MatchesFrom X n d R a) (hR : 16 ≤ R) (ha : 0 < a) (ha' : a ≤ R/10000) :
    MatchesFrom X n (d+R) (5*R/4) (1501*a) := by
  intro x hx
  obtain ⟨g, hg⟩ := h x (by linarith)
  refine ⟨g, extend_fit hg ?_ hR ha ha'⟩
  intro y hy
  apply h
  have hb := real_inner_le_norm (x-y) n
  rw [inner_sub_left, hv, mul_one, ← dist_eq_norm, dist_comm] at hb
  linarith

end BallRigidity
