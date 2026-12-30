-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PhaseLoss

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem le_latticeDist_iff (x : E4) (r : ℝ) :
    r ≤ latticeDist x ↔ ∀ y ∈ D4, r ≤ ‖x - y‖ := by
  have hne : D4.Nonempty := ⟨0, d4_zero_mem⟩
  unfold latticeDist
  constructor
  · intro h y hy
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge h) ((Metric.infDist_lt_iff hne).mpr
      ⟨y, hy, by rwa [dist_eq_norm]⟩)
  · intro h
    apply le_of_not_gt
    intro hlt
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hlt
    rw [dist_eq_norm] at hxy
    exact (not_lt_of_ge (h y hy)) hxy

private theorem latticeDist_le_norm (x y : E4) (hy : y ∈ D4) :
    latticeDist x ≤ ‖x - y‖ :=
  (le_latticeDist_iff x (latticeDist x)).mp le_rfl y hy

theorem lattice_nearest (x : E4) :
    ∃ p : D4, latticeDist x = ‖x - p.val‖ ∧ ‖x - p.val‖ ≤ 1 := by
  obtain ⟨w, hw2⟩ := exists_d4_dist_sq_le_one x
  have hw : ‖x - w.val‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    simpa only [one_pow] using hw2
  let W : Finset D4 := checkerboard.window (‖x‖ + 2)
  have hmem (q : D4) (hq : ‖x - q.val‖ ≤ 1) : q ∈ W := by
    apply (Config.mem_window (X := checkerboard) (i := q)
      (r := ‖x‖ + 2)).mpr
    change ‖q.val‖ < ‖x‖ + 2
    have ht := norm_le_norm_sub_add q.val x
    rw [norm_sub_rev q.val x] at ht
    linarith only [ht, hq]
  have hwW : w ∈ W := hmem w hw
  obtain ⟨p, _, hmin⟩ :=
    Finset.exists_min_image W (fun q : D4 => ‖x - q.val‖) ⟨w, hwW⟩
  have hp : ‖x - p.val‖ ≤ 1 := (hmin w hwW).trans hw
  refine ⟨p, le_antisymm (latticeDist_le_norm x p.val p.property) ?_, hp⟩
  apply (le_latticeDist_iff x ‖x - p.val‖).mpr
  intro y hy
  rcases le_total ‖x - y‖ 1 with h | h
  · exact hmin ⟨y, hy⟩ (hmem ⟨y, hy⟩ h)
  · exact hp.trans h

theorem lattice_zero {x : E4} : latticeDist x = 0 ↔ x ∈ D4 := by
  obtain ⟨p, hp, _⟩ := lattice_nearest x
  constructor
  · intro h
    rw [hp, norm_eq_zero, sub_eq_zero] at h
    rw [h]
    exact p.property
  · intro hx
    apply le_antisymm
    · simpa only [sub_self, norm_zero] using latticeDist_le_norm x x hx
    · rw [hp]
      exact norm_nonneg _

theorem lattice_shift (x : E4) (v : D4) :
    latticeDist (x + v.val) = latticeDist x := by
  apply le_antisymm
  · apply (le_latticeDist_iff x (latticeDist (x + v.val))).mpr
    intro y hy
    simpa only [add_sub_add_right_eq_sub] using
      latticeDist_le_norm (x + v.val) (y + v.val) (d4_add_mem hy v.property)
  · apply (le_latticeDist_iff (x + v.val) (latticeDist x)).mpr
    intro y hy
    rw [show x + v.val - y = x - (y - v.val) by abel]
    exact latticeDist_le_norm x (y - v.val) (d4_sub_mem hy v.property)

theorem lattice_le (x : E4) : latticeDist x ≤ 1 := by
  obtain ⟨p, hp, hp1⟩ := lattice_nearest x
  rw [hp]
  exact hp1

end BallRigidity
