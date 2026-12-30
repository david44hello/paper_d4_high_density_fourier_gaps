-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics
public import BallRigidity.Transport
public import BallRigidity.WindowMatch
public import BallRigidity.RigidShell
public import FourierGaps.Limits

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A uniform error margin absorbs the distortion of all 24 distances
simultaneously. The two matching regions can contain repeated positions. -/
theorem window_limit {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    {x : E4} {r e f : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hef : e < f)
    (hw : ∀ᶠ n in atTop, Window (X n) e (r+1/2) x) : Window Y f r x := by
  let ε := min (1/4 : ℝ) ((f-e)/12)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ (f-e)/12 := min_le_right _ _
  let R := r + ‖x‖ + 1
  obtain ⟨n, hn, A, B, g, hA, hB, hg⟩ :=
    (hw.and (window_match hv (R+4) ε hε)).exists
  intro i hi
  have hb : ‖Y.pos i‖ ≤ dist (Y.pos i) x + ‖x‖ := by
    simpa using dist_triangle (Y.pos i) x 0
  let j : A := ⟨i, hA i (by unfold R; linarith)⟩
  have hm : dist ((X n).pos (g j).val) (Y.pos i) < ε := (dist_comm ..).trans_lt (hg j)
  have hd : dist ((X n).pos (g j).val) x < r+1/2 := by
    linarith only [dist_triangle ((X n).pos (g j).val) (Y.pos i) x, hm, hi, hε1]
  have hi' : ‖(X n).pos (g j).val‖ < R := by
    have ht := dist_triangle ((X n).pos (g j).val) x 0
    rw [dist_zero_right, dist_zero_right] at ht
    unfold R
    linarith
  have hg' (k : B) : dist ((X n).pos k.val) (Y.pos (g.symm k).val) < ε := by
    rw [dist_comm]
    simpa only [Equiv.apply_symm_apply] using hg (g.symm k)
  have hreg := regular_transport (r := R) he he1 hε hε1 hB hA g.symm hg' (g j) hi' (hn _ hd)
  rw [Equiv.symm_apply_apply] at hreg
  exact hreg.mono (by linarith)

theorem sep_limit {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    {x : E4} {r b c : ℝ} (hbc : b < c)
    (hw : ∀ᶠ n in atTop, SepWindow (X n) b (r+1/2) x) : SepWindow Y c r x := by
  let ε := min (1/4 : ℝ) ((c-b)/2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ (c-b)/2 := min_le_right _ _
  obtain ⟨n, hn, A, B, g, hA, _, hg⟩ :=
    (hw.and (window_match hv (r+‖x‖) ε hε)).exists
  have hin (i : Y.Site) (hi : dist (Y.pos i) x < r) : i ∈ A := by
    apply hA
    have ht := dist_triangle (Y.pos i) x 0
    simp only [dist_zero_right] at ht
    linarith
  have hmem (k : A) (hk : dist (Y.pos k.val) x < r) :
      dist ((X n).pos (g k).val) x < r + 1/2 := by
    have hm := hg k
    rw [dist_comm] at hm
    linarith only [hm, hk, hε1, dist_triangle ((X n).pos (g k).val) (Y.pos k.val) x]
  intro i j hij hi hj
  let u : A := ⟨i, hin i hi⟩
  let v : A := ⟨j, hin j hj⟩
  have hne : (g u).val ≠ (g v).val :=
    fun h => hij (congrArg Subtype.val (g.injective (Subtype.ext h)))
  have hd := hn _ _ hne (hmem u hi) (hmem v hj)
  have hu := hg u
  rw [dist_comm] at hu
  change √2 - c ≤ dist (Y.pos u.val) (Y.pos v.val)
  linarith only [hd, hu, hg v, hε2, dist_triangle ((X n).pos (g u).val)
    (Y.pos u.val) ((X n).pos (g v).val), dist_triangle (Y.pos u.val) (Y.pos v.val)
    ((X n).pos (g v).val)]

/-- The converse direction is used only at rigid limits. -/
theorem rigid_window {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    (hr : Y.Rigid) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∀ᶠ n in atTop, Window (X n) e r 0 := by
  let ε := min (1/4 : ℝ) (e/12)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ e/12 := min_le_right _ _
  filter_upwards [window_match hv (r + 1 + 4) ε hε] with n hn
  obtain ⟨A, B, g, hA, hB, hg⟩ := hn
  intro i hi
  rw [dist_zero_right] at hi
  let j : B := ⟨i, hB i (by linarith)⟩
  have hpos := hg (g.symm j)
  rw [Equiv.apply_symm_apply] at hpos
  change dist (Y.pos (g.symm j).val) ((X n).pos i) < ε at hpos
  have hin : ‖Y.pos (g.symm j).val‖ < r + 1 := by
    have ht := dist_triangle (Y.pos (g.symm j).val) ((X n).pos i) 0
    simp only [dist_zero_right] at ht
    linarith
  have hreg := regular_transport (r := r+1) le_rfl zero_le_one hε hε1 hA hB g hg
    (g.symm j) hin (rigid_regular hr _)
  rw [Equiv.apply_symm_apply] at hreg
  exact hreg.mono (by linarith)

end BallRigidity
