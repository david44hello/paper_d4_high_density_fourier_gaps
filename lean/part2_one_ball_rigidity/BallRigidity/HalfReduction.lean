-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Limits
public import BallRigidity.Near
public import BallRigidity.ZeroContinuity
public import BallRigidity.HalfInterior

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Part II. Translate a nearest exceptional occurrence to zero and take
a subsequence along which the directions to the old centers converge. -/
theorem one_ball_of_half {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hglobal : ∀ X : Config, Regular X e → Gap X 0 → X.Rigid) (hhalf : HalfSpace e) :
    ∃ r : ℝ, 0 < r ∧ OneBall e r := by
  by_contra h
  have bad (n : ℕ) : ∃ (X : Config) (x : E4) (i : X.Site),
      Gap X 0 ∧ (n:ℝ)+1 ≤ dist (X.pos i) x ∧
      ¬ RegularAt X e i ∧ Window X e (dist (X.pos i) x) x := by
    have hno : ¬ OneBall e (n+1) := fun H => h ⟨_, by positivity, H⟩
    unfold OneBall at hno
    push Not at hno
    obtain ⟨X, _, hu, ⟨x, hw⟩, hnr⟩ := hno
    have hg := (gap_zero X).mpr hu
    obtain ⟨i, hi, hw'⟩ := nearest_bad (fun reg => hnr (hglobal X reg hg)) x
    exact ⟨X, x, i, hg, le_of_not_gt (fun hd => hi (hw i hd)), hi, hw'⟩
  choose X x i hg hdist hb hw using bad
  let t : ℕ → E4 := fun n => -(X n).pos (i n)
  let w : ℕ → E4 := fun n => x n + t n
  let Z : ℕ → Config := fun n => (X n).translate (t n)
  have hwlen (n : ℕ) : ‖w n‖ = dist ((X n).pos (i n)) (x n) := by
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg]
  have hlarge : Tendsto (fun n => ‖w n‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    rw [hwlen]
    exact (le_add_of_nonneg_right zero_le_one).trans (hdist n)
  obtain ⟨s, v, hs, hv, hcone⟩ := half_interior hlarge
  obtain ⟨u, Y, hu, hlim, ht, hunit⟩ := gap_limit (X := Z ∘ s) (δ := fun _ => 0)
    (fun n => (hg (s n)).translate _) tendsto_const_nhds
  have hrig : Y.Rigid := by
    apply hhalf Y ht hunit v hv
    intro j hj
    obtain ⟨a, ha, hin⟩ := hcone (Y.pos j) hj
    apply site_limit hlim he.le he1 j ha
    filter_upwards [hu.tendsto_atTop.eventually hin] with n hn
    let k := s (u n)
    have hh := (Window.translate_iff (X k) (t k) _ _ _).mpr (hw k)
    apply hh.weaken le_rfl
    rw [← hwlen]
    exact hn
  obtain ⟨n, hn⟩ := (rigid_window hlim hrig he 1).exists
  let m := s (u n)
  apply hb m
  apply (RegularAt.translate_iff (X m) (t m) _ _).mp
  apply hn
  change dist ((X m).pos (i m) + -(X m).pos (i m)) 0 < 1
  simp

end BallRigidity
