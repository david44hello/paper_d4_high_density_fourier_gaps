-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Near
public import BallRigidity.LocalCopyShift
public import BallRigidity.ObsShift
public import FourierGaps.Matching

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- At small discrepancy the underlying undilated window acquires the
strong local test, while the periodic copy passes the companion cube test.
This also controls collar copies, with d close to one. -/
def DetectAt (φ : ℕ → Probe) (m : ℕ) (θ e r b R : ℝ) : Prop :=
  ∀ (X Y : Config) (d : ℝ), Y.Periodic → Y.HalfDensity →
    |d - 1| ≤ step m → LocalCopy X Y d (m+1) → observed φ m Y < step m →
    (∃ x, ‖x‖ ≤ 1 ∧ Tested X e r b R x) → Y.Good θ ∧ Tested X e r b R 0

theorem finite_detection {e r b R K θ : ℝ} {φ : ℕ → Probe}
    (he : 0 < e) (he1 : e ≤ 1) (hb : 0 < b)
    (h1 : OneBall e r) (h2 : OneSep b R) (hθ : 0 < θ) (hd : Detecting φ K) :
    ∃ m : ℕ, DetectAt φ m θ e r b R := by
  by_contra h
  have bad (m : ℕ) : ∃ (X Y : Config) (d : ℝ), Y.Periodic ∧ Y.HalfDensity ∧
      |d - 1| ≤ step m ∧ LocalCopy X Y d (m+1) ∧ observed φ m Y < step m ∧
      (∃ x, ‖x‖ ≤ 1 ∧ Tested X e r b R x) ∧ ¬ (Y.Good θ ∧ Tested X e r b R 0) := by
    have hn : ¬ DetectAt φ m θ e r b R := fun H => h ⟨m, H⟩
    unfold DetectAt at hn
    simp only [not_forall] at hn
    obtain ⟨X, Y, d, p, a, c, l, o, w, bad⟩ := hn
    exact ⟨X, Y, d, p, a, c, l, o, w, bad⟩
  choose X Y d hp hy hd' hl ho hw hn using bad
  obtain ⟨s, Z, hs, hv, ht, hu⟩ := hd.2 Y hp hy ho
  have hdl : Tendsto d atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [step_zero.eventually (gt_mem_nhds hε)] with n hεn
    rw [Real.dist_eq]
    exact (hd' n).trans_lt hεn
  have hrl : Tendsto (fun n => (s n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)
  have hx : Config.Vague (X ∘ s) Z :=
    undo_dilation hv (hdl.comp hs.tendsto_atTop) hrl (fun n => hl (s n))
  have hrig := marked_limit he he1 hb h1 h2 hx ht hu (fun n => hw (s n))
  obtain ⟨n, hgood, hwin⟩ := ((good_of_rigid_limit hv hrig hθ).and
    (rigid_window hx hrig (show 0 < e/4 by positivity) (radius r R))).exists
  exact hn (s n) ⟨hgood, Or.inl hwin⟩

/-- Move a marked center to the origin in steps of length at most one. -/
theorem walk_to_zero {U : E4 → Prop} {M : ℝ}
    (hw : ∃ x, ‖x‖ ≤ M ∧ U x)
    (hs : ∀ z, ‖z‖ ≤ M → (∃ x, dist x z ≤ 1 ∧ U x) → U z) : U 0 := by
  obtain ⟨x, hx, hu⟩ := hw
  have hM := (norm_nonneg x).trans hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  suffices ∀ k : ℕ, ∀ y : E4, ‖y‖ ≤ M → ‖y‖ ≤ (k : ℝ) → U y → U 0 from
    this n x hx hn.le hu
  intro k
  induction k with
  | zero =>
    intro y _ hy h
    have : y = 0 := norm_le_zero_iff.mp (by simpa using hy)
    rwa [this] at h
  | succ k ih =>
    intro y hy hk h
    by_cases hsmall : ‖y‖ ≤ 1
    · exact hs 0 (by simpa) ⟨y, by simpa using hsmall, h⟩
    let u := ‖y‖⁻¹ • y
    have hpos : 0 < ‖y‖ := by linarith
    have hunit : ‖u‖ = 1 := by
      simp [u, norm_smul, hpos.ne']
    have hlen : ‖y - u‖ = ‖y‖ - 1 := by
      have hid : y - u = (‖y‖ - 1) • u := by
        rw [sub_smul, one_smul, show ‖y‖ • u = y by
          simp [u, smul_smul, hpos.ne']]
      rw [hid, norm_smul, hunit, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hm : ‖y - u‖ ≤ M := by linarith
    rw [Nat.cast_succ] at hk
    exact ih (y-u) hm (by linarith) (hs _ hm ⟨y, by rw [dist_eq_norm, sub_sub_cancel, hunit], h⟩)

end BallRigidity
