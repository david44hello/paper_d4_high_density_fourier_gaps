-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.LocalFactor

/-!
# The common reciprocal atom
Version 1.00. At the selected normal, all product tests in one open
rectangle have their exact point-evaluation formula on every plane.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Classical Topology

set_option autoImplicit false

namespace Mixed

variable {X : Config} (D : Mixed X) {ν : E4} {u : Pair}

theorem normal_window_exists (hu : Axes D.a u) (hν : horizontal D.a ν)
    (hp : 0 < ‖ν‖) (hb : ‖ν‖^2 < 0.537) :
    ∃ r > 0, ∀ g h, InWindow (hcoords u ν 0) r g → InWindow (hcoords u ν 1) r h →
      LocalSignal D ν (dualSample u g h) (D.eval u 0 g h) := by
  let ε := min (min ‖ν‖ 0.25) (Real.sqrt 0.537 - ‖ν‖)
  have he : 0 < ε := lt_min (lt_min hp (by norm_num))
    (sub_pos.mpr ((Real.lt_sqrt hp.le).mpr hb))
  have hlo : ε ≤ ‖ν‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hhi : ‖ν‖ + ε ≤ Real.sqrt 0.537 := by
    have h : ε ≤ Real.sqrt 0.537 - ‖ν‖ := min_le_right _ _
    linarith only [h]
  have hm : (2*ε)^2 ≤ D.M := by
    have h : ε ≤ 0.25 := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith [D.data.low]
  have ho : IsOpen {x : ℝ × ℝ | dist (synth u x.1 x.2) ν < ε} :=
    isOpen_lt (by unfold synth; fun_prop) continuous_const
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho (hcoords u ν 0,hcoords u ν 1)
    (by simpa only [Set.mem_ofPred_eq, hu.coords_synth D.ha hν, dist_self] using he)
  rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo] at hsub
  refine ⟨r,hr,?_⟩
  intro g h hg hh
  have hn : NearTest u ν ε g h :=
    ⟨hg.1,hh.1,fun s hs t ht => @hsub (s,t) ⟨hg.2 hs,hh.2 ht⟩⟩
  refine ⟨D.eval_bound hu 0 g h,D.eval_gap hu 0 hg.1 hh.1 (hn.disk hu hhi) (hn.zero hlo),?_⟩
  exact Metric.eventually_nhds_iff.mpr ⟨ε,he,fun _ hw z c ha hphase => D.eval_at hu hn ha hw hm hphase⟩

theorem common_atom (hs : D.Short) (hu : Axes D.a u) (hν : horizontal D.a ν)
    (hp : 0 < ‖ν‖) (hb : ‖ν‖^2 < 0.537) (hd : Detects D ν) :
    ∃ (A : Label → ℂ) (r : ℝ), 0 < r ∧ ArcBox A ∧ (∀ z, ‖A z‖ = 1) ∧
      ∀ g h : Test, HasCompactSupport g → HasCompactSupport h →
        tsupport g ⊆ Set.Ioo (hcoords u ν 0 - r) (hcoords u ν 0 + r) →
        tsupport h ⊆ Set.Ioo (hcoords u ν 1 - r) (hcoords u ν 1 + r) →
        ∀ z, D.eval u 0 g h z = dualSample u g h ν * A z := by
  obtain ⟨r,hr,hl⟩ := D.normal_window_exists hu hν hp hb
  obtain ⟨A,ha,hunit,he⟩ := evaluate_window hs hd hr hl
  exact ⟨A,r,hr,ha,hunit,fun g h hg hh hgs hhs => he g h ⟨hg,hgs⟩ ⟨hh,hhs⟩⟩

end Mixed

end Projected
