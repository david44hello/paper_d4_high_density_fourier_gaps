-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics
public import FourierGaps.Limits

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem nearest_bad {X : Config} {e : ℝ} (h : ¬ Regular X e) (x : E4) :
    ∃ i : X.Site, ¬ RegularAt X e i ∧ Window X e (dist (X.pos i) x) x := by
  unfold Regular at h
  obtain ⟨a, ha⟩ := not_forall.mp h
  let R := dist (X.pos a) x + 1
  let S : Set X.Site := {i | ¬ RegularAt X e i ∧ dist (X.pos i) x < R}
  have hS : S.Finite := by
    refine ((X.translate (-x)).finite R).subset ?_
    intro i hi
    change ‖X.pos i + -x‖ < R
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact hi.2
  have hne : S.Nonempty := ⟨a, ha, lt_add_of_pos_right _ zero_lt_one⟩
  obtain ⟨i, hi, hmin⟩ :=
    Set.exists_min_image S (fun j => dist (X.pos j) x) hS hne
  refine ⟨i, hi.1, ?_⟩
  intro j hj
  by_contra hbad
  exact (not_lt_of_ge (hmin j ⟨hbad, hj.trans hi.2⟩)) hj

theorem interior_ball {w : ℕ → E4} (h : Tendsto (fun n => ‖w n‖) atTop atTop) :
    ∃ (s : ℕ → ℕ) (v : E4), StrictMono s ∧ ‖v‖ = 1 ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, dist ((r+2) • v) (w (s n)) + (r+1) ≤ ‖w (s n)‖ := by
  let u (n : ℕ) : E4 := ‖w n‖⁻¹ • w n
  have hu (n : ℕ) (hn : 0 < ‖w n‖) : ‖u n‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hunit : ∀ᶠ n in atTop, u n ∈ Metric.sphere (0 : E4) 1 := by
    filter_upwards [h.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    rw [Metric.mem_sphere, dist_zero_right]
    exact hu n hn
  obtain ⟨v, hv, s, hs, hlim⟩ :=
    (isCompact_sphere (0 : E4) 1).tendsto_subseq' hunit.frequently
  rw [Metric.mem_sphere, dist_zero_right] at hv
  refine ⟨s, v, hs, hv, ?_⟩
  intro r hr
  have hscaled : Tendsto (fun n => (r + 2) • u (s n)) atTop (𝓝 ((r + 2) • v)) :=
    hlim.const_smul (r + 2)
  filter_upwards [(h.comp hs.tendsto_atTop).eventually (eventually_ge_atTop (r + 2)),
    Metric.tendsto_nhds.mp hscaled 1 zero_lt_one] with n hn hclose
  change r + 2 ≤ ‖w (s n)‖ at hn
  have hpos : 0 < ‖w (s n)‖ := by linarith
  have hw : ‖w (s n)‖ • u (s n) = w (s n) := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hd : dist (w (s n)) ((r + 2) • u (s n)) = ‖w (s n)‖ - (r + 2) := by
    calc
      _ = dist (‖w (s n)‖ • u (s n)) ((r + 2) • u (s n)) := by rw [hw]
      _ = _ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hn), hu (s n) hpos, mul_one]
  have htri := dist_triangle (w (s n)) ((r + 2) • u (s n)) ((r + 2) • v)
  rw [hd] at htri
  rw [dist_comm]
  linarith only [htri, hclose]

end BallRigidity
