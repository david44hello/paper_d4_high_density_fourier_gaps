-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchGeometry

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem tracks_iff_latticeDist {g h : E4 ≃ᵢ E4} {x : E4} {R a : ℝ} :
    Tracks g h x R a ↔
      ∀ u : D4, dist (g u.val) x < R → latticeDist (h.symm (g u.val)) ≤ a := by
  constructor
  · intro ht u hu
    obtain ⟨v, hv⟩ := ht u hu
    rw [← h.symm.dist_eq, h.symm_apply_apply] at hv
    have hne : D4.Nonempty := ⟨v.val, v.property⟩
    unfold latticeDist
    apply le_of_not_gt
    intro hlt
    apply lt_irrefl (Metric.infDist (h.symm (g u.val)) D4)
    exact (Metric.infDist_lt_iff hne).mpr ⟨v.val, v.property, hv.trans_lt hlt⟩
  · intro hd u hu
    obtain ⟨v, hv, _⟩ := lattice_nearest (h.symm (g u.val))
    refine ⟨v, ?_⟩
    rw [← h.symm.dist_eq, h.symm_apply_apply, dist_eq_norm, ← hv]
    exact hd u hu

theorem tracks_limit {g : ℕ → E4 ≃ᵢ E4} {h q : E4 ≃ᵢ E4} {x : E4} {R a : ℝ}
    (hg : ∀ p, Tendsto (fun j => g j p) atTop (𝓝 (h p)))
    (hi : ∀ p, Tendsto (fun j => (g j).symm p) atTop (𝓝 (h.symm p)))
    (hf : ∀ᶠ j in atTop, Tracks q (g j) x R a ∧ Tracks (g j) q x R a) :
    Tracks q h x R a ∧ Tracks h q x R a := by
  have hc : Continuous latticeDist := Metric.continuous_infDist_pt D4
  constructor
  · apply tracks_iff_latticeDist.mpr
    intro u hu
    have ht : Tendsto (fun j => latticeDist ((g j).symm (q u.val))) atTop
        (𝓝 (latticeDist (h.symm (q u.val)))) :=
      (hc.tendsto (h.symm (q u.val))).comp (hi (q u.val))
    refine le_of_tendsto ht ?_
    filter_upwards [hf] with j hj
    exact tracks_iff_latticeDist.mp hj.1 u hu
  · apply tracks_iff_latticeDist.mpr
    intro u hu
    have hw : ∀ᶠ j in atTop, dist (g j u.val) x < R :=
      ((hg u.val).dist (tendsto_const_nhds (x := x))).eventually (gt_mem_nhds hu)
    have hq : Continuous (fun p : E4 => latticeDist (q.symm p)) :=
      hc.comp q.symm.isometry.continuous
    have ht : Tendsto (fun j => latticeDist (q.symm (g j u.val))) atTop
        (𝓝 (latticeDist (q.symm (h u.val)))) :=
      (hq.tendsto (h u.val)).comp (hg u.val)
    refine le_of_tendsto ht ?_
    filter_upwards [hf, hw] with j hj hju
    exact tracks_iff_latticeDist.mp hj.2 u hju

theorem normalize_motion (g : E4 ≃ᵢ E4) :
    ∃ h : E4 ≃ᵢ E4, ‖h 0‖ ≤ 1 ∧
      (∀ u : D4, ∃ v : D4, g u.val = h v.val) ∧ ∀ v : D4, ∃ u : D4, h v.val = g u.val := by
  obtain ⟨w, hw⟩ := lattice_round g 0
  refine ⟨(IsometryEquiv.addRight w.val).trans g, ?_, ?_, ?_⟩
  · change ‖g (0 + w.val)‖ ≤ 1
    rw [zero_add]
    rwa [dist_zero_right] at hw
  · intro u
    refine ⟨⟨u.val - w.val, d4_sub_mem u.property w.property⟩, ?_⟩
    change g u.val = g (u.val - w.val + w.val)
    rw [sub_add_cancel]
  · intro v
    exact ⟨⟨v.val + w.val, d4_add_mem v.property w.property⟩, rfl⟩

end BallRigidity
