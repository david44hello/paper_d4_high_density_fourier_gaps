-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Passage
public import BallRigidity.NearReduction
public import BallRigidity.Escape
public import BallRigidity.GapLimit

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Any marked limit meets one of the two exact local hypotheses.
The distinction between the two tests may change with n. -/
theorem marked_limit {X : ℕ → Config} {Y : Config} {e r b R : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hb : 0 < b)
    (h1 : OneBall e r) (h2 : OneSep b R)
    (hv : Config.Vague X Y) (ht : Y.TranslationBounded) (hu : Y.UnitGap)
    (h : ∀ n, ∃ x, ‖x‖ ≤ 1 ∧ Tested (X n) e r b R x) : Y.Rigid := by
  choose x hx htest using h
  by_cases hw : ∃ᶠ n in atTop, Window (X n) (e/4) (radius r R) (x n)
  · obtain ⟨s, hs, hw⟩ := extraction_of_frequently_atTop hw
    refine h1 Y ht hu ⟨0, window_limit (hv.comp hs.tendsto_atTop) (e := e/4)
      (by positivity) (by linarith) (by linarith) ?_⟩
    refine Eventually.of_forall fun n => (hw n).weaken le_rfl ?_
    rw [dist_zero_left, radius]
    linarith [hx (s n), le_max_left r R]
  · refine h2 Y ht hu ⟨0, sep_limit hv (b := b/4) (by linarith) ?_⟩
    filter_upwards [not_frequently.mp hw] with n hn
    refine ((htest n).resolve_left hn).weaken le_rfl ?_
    rw [dist_zero_left, radius]
    linarith [hx n, le_max_right r R]

/-- Recenter at the nearest site violating half the tolerance. The small
loss in passing to the limit is covered by the remaining half. -/
theorem no_escape {e r : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r)
    (h1 : OneBall e r) {X : ℕ → Config} {δ : ℕ → ℝ}
    (hg : ∀ n, Gap (X n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (hw : ∀ R : ℝ, ∀ᶠ n in atTop, Window (X n) (e/2) R 0) :
    ∃ n, Regular (X n) (e/2) := by
  by_contra! h
  choose i hi hmin using fun n => nearest_bad (h n) 0
  let w : ℕ → E4 := fun n => -(X n).pos (i n)
  have hw' : Tendsto (fun n => ‖w n‖) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hw M] with n hn
    rw [show w n = -(X n).pos (i n) from rfl, norm_neg, ← dist_zero_right]
    exact le_of_not_gt (fun hlt => hi n (hn _ hlt))
  obtain ⟨s, hsV, hs, _, hinside⟩ := interior_ball hw'
  let Z : ℕ → Config := fun n => (X (s n)).translate (w (s n))
  have hgap : ∀ n, Gap (Z n) (δ (s n)) := fun n => (hg _).translate _
  obtain ⟨u, Y, hu, hv, ht, hunit⟩ :=
    gap_limit (δ := δ ∘ s) hgap (hδ.comp hs.tendsto_atTop)
  have hrig : Y.Rigid := by
    refine h1 Y ht hunit ⟨(r+2) • hsV, window_limit hv (e := e/2)
      (by positivity) (by linarith) (by linarith) ?_⟩
    filter_upwards [hu.tendsto_atTop.eventually (hinside r hr)] with k hk
    let m := s (u k)
    have hwz := (Window.translate_iff (X m) (w m) _ _ _).mpr (hmin m)
    rw [zero_add, dist_zero_right] at hwz
    refine hwz.weaken le_rfl ?_
    change dist ((r+2) • hsV) (w m) + (r+1/2) ≤ ‖(X m).pos (i m)‖
    change dist ((r+2) • hsV) (w m) + (r+1) ≤ ‖w m‖ at hk
    rw [show ‖w m‖ = ‖(X m).pos (i m)‖ by exact norm_neg _] at hk
    linarith
  obtain ⟨k, hk⟩ := (rigid_window hv hrig (show 0 < e/2 by positivity) 1).exists
  let m := s (u k)
  apply hi m
  apply (RegularAt.translate_iff (X m) (w m) _ _).mp
  apply hk
  change dist ((X m).pos (i m) + -(X m).pos (i m)) 0 < 1
  simp

/-- Part V, near-unit gaps. The hypothesis is one ball, without any
periodicity, recurrence or energy condition. -/
theorem near_of_one_ball {e r b R : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r)
    (hb : 0 < b) (hl : LocalLaw e) (h1 : OneBall e r) (h2 : OneSep b R) :
    NearLaw e r b R := by
  refine ⟨near_of_eventual hl ?_, sharp_single he hl⟩
  intro X δ hδ hx hg
  choose x hw using fun n => (hx n).2
  let W : ℕ → Config := fun n => (X n).translate (-x n)
  have hwg (n : ℕ) : Gap (W n) (δ n) := (hg n).translate _
  obtain ⟨s, Y, hs, hv, ht, hu⟩ := gap_limit hwg hδ
  have hrig := marked_limit he he1 hb h1 h2 hv ht hu (by
    intro n
    refine ⟨0, by simp, ?_⟩
    have hm := (Tested.translate_iff _ (-x (s n)) _ _ _ _ _).mpr (hw (s n))
    rw [add_neg_cancel] at hm
    exact hm)
  obtain ⟨n, hn⟩ := no_escape he he1 hr h1 (X := W ∘ s) (δ := δ ∘ s)
    (fun n => hwg (s n)) (hδ.comp hs.tendsto_atTop)
    (rigid_window hv hrig (show 0 < e/2 by positivity))
  refine ⟨s n, fun i => ?_⟩
  exact ((RegularAt.translate_iff (X (s n)) (-x (s n)) _ i).mp (hn i)).mono (by linarith)

end BallRigidity
