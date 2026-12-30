-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Coordinates
public import Projected.Horizontal
public import Mathlib.Topology.Instances.Int

/-!
# Isolating horizontal frequencies
Version 1.00. Small products of smooth tests select at most the prescribed dual point.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

variable {a b u : Pair} {w y : E4} {r : ℝ}

private theorem eventually_eq_of_int (t : ℝ) :
    ∀ᶠ x in 𝓝 t, (∃ m : ℤ, x = (m : ℝ)) → x = t := by
  have hc := Int.isClosedEmbedding_coe_real.isClosedMap
    {m : ℤ | (m : ℝ) ≠ t} (isClosed_discrete _)
  have ht : t ∈ (((↑) : ℤ → ℝ) '' {m : ℤ | (m : ℝ) ≠ t})ᶜ := by
    rintro ⟨m, hm, hmt⟩
    exact hm hmt
  filter_upwards [hc.isOpen_compl.mem_nhds ht] with x hx
  rintro ⟨m, rfl⟩
  exact by_contra fun h => hx ⟨m, h, rfl⟩

/-- A horizontal center need not itself belong to the reciprocal lattice. -/
theorem planeDual_isolate (ha : LinearIndependent ℝ a) (hb : InPlane a b)
    (hy : horizontal a y) :
    ∃ ε > 0, ∀ w ∈ planeDual a b, ‖w - y‖ < ε → w = y := by
  have hlocal : ∀ᶠ w in 𝓝 y, ∀ k,
      (∃ m : ℤ, ⟪w, b k⟫_ℝ = (m : ℝ)) → ⟪w, b k⟫_ℝ = ⟪y, b k⟫_ℝ := by
    refine eventually_all.mpr fun k => ?_
    have hc : Continuous (fun w : E4 => ⟪w, b k⟫_ℝ) := continuous_id.inner continuous_const
    exact hc.continuousAt.eventually (eventually_eq_of_int _)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hlocal
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  have heq (k) := hnear (show dist w y < ε by rwa [dist_eq_norm]) k (hw.2 k)
  have hm := (horizontal_span ha hb.1 hb.2 (w - y)).mp
    (fun i => by rw [inner_sub_right, hw.1 i, hy i, sub_self])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nth_rw 2 [← hc]
  rw [inner_sum]
  simp [real_inner_smul_right, inner_sub_left, heq]

private theorem exists_test_window (t : ℝ) (hr : 0 < r) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Set.Ioo (t - r) (t + r) ∧
      (∀ x, ‖g x‖ ≤ 1) ∧ g t = 1 := by
  let f : ContDiffBump t :=
    ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ f) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff), hc, ?_, ?_, ?_⟩
  · rw [← Real.ball_eq_Ioo]
    exact (tsupport_comp_subset Complex.ofReal_zero f).trans
      (f.tsupport_eq.subset.trans (Metric.closedBall_subset_ball (half_lt_self hr)))
  · intro x
    change ‖(f x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
    exact f.le_one
  · change (f t : ℂ) = 1
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), Complex.ofReal_one]

/-- A nonzero product places the horizontal vector within twice the coordinate radius. -/
theorem Axes.norm_sub_lt_of_test_ne_zero (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hy : horizontal a y) (hw : horizontal a w) {g h : Test}
    (hg : tsupport g ⊆ Set.Ioo (hcoords u y 0 - r) (hcoords u y 0 + r))
    (hh : tsupport h ⊆ Set.Ioo (hcoords u y 1 - r) (hcoords u y 1 + r))
    (hne : g (hcoords u w 0) * h (hcoords u w 1) ≠ 0) :
    ‖w - y‖ < 2 * r := by
  rw [← Real.ball_eq_Ioo] at hg hh
  have h₀ := Metric.mem_ball.mp (hg (subset_tsupport g (left_ne_zero_of_mul hne)))
  have h₁ := Metric.mem_ball.mp (hh (subset_tsupport h (right_ne_zero_of_mul hne)))
  have hd : horizontal a (w - y) := fun i => by
    rw [inner_sub_right, hw i, hy i, sub_self]
  rw [hu.eq_sum_hcoords ha hd, Fin.sum_univ_two, two_mul]
  apply lt_of_le_of_lt (norm_add_le _ _)
  simpa only [norm_smul, hu.1.norm_eq_one, mul_one, hcoords, inner_sub_right, dist_eq_norm]
    using add_lt_add h₀ h₁

/-- Compact coordinate windows of height one centered at a horizontal frequency. -/
theorem exists_hcoords_tests (ha : LinearIndependent ℝ a) (hu : Axes a u)
    (hy : horizontal a y) (hr : 0 < r) :
    ∃ g h : Test, HasCompactSupport g ∧ HasCompactSupport h ∧
      tsupport g ⊆ Set.Ioo (hcoords u y 0 - r) (hcoords u y 0 + r) ∧
      tsupport h ⊆ Set.Ioo (hcoords u y 1 - r) (hcoords u y 1 + r) ∧
      (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, ‖h x‖ ≤ 1) ∧
      g (hcoords u y 0) = 1 ∧ h (hcoords u y 1) = 1 ∧
      ∀ w, horizontal a w → g (hcoords u w 0) * h (hcoords u w 1) ≠ 0 → ‖w - y‖ < 2 * r := by
  obtain ⟨g, hgc, hgs, hgn, hgy⟩ := exists_test_window (hcoords u y 0) hr
  obtain ⟨h, hhc, hhs, hhn, hhy⟩ := exists_test_window (hcoords u y 1) hr
  exact ⟨g, h, hgc, hhc, hgs, hhs, hgn, hhn, hgy, hhy,
    fun _ hw => hu.norm_sub_lt_of_test_ne_zero ha hy hw hgs hhs⟩

end Projected
