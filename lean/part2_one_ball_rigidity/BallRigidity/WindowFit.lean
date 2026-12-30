-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchedWindow

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem MatchedWindow.small_fit {X : Config} {c : E4} {R η q : ℝ} (W : MatchedWindow X c R η)
    (hR : 64 ≤ R) (he : η ≤ 1) (hq : q ≤ 1)
    (o : D4) (ho : dist o.val c ≤ 1) (g : E4 ≃ᵢ E4)
    (h : ∀ x : D4, dist x.val o.val ≤ R/4 → dist (W.z x) (g x.val) < q) :
    Fits X g c (R/8) q := by
  constructor
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (W.covered i (by linarith only [hi, hR]))
    have hxc : dist x.val c ≤ R/8 + 1 := by
      linarith only [hi, he, W.close x hx, dist_comm x.val (X.pos (W.site x)),
        dist_triangle x.val (X.pos (W.site x)) c]
    refine ⟨x, h x ?_⟩
    linarith only [hxc, ho, hR, dist_triangle x.val c o.val, dist_comm c o.val]
  · intro x hx
    have hom : o ∈ W.labels := (W.label_mem o).mpr (by linarith only [ho, hR])
    have hzo : dist (W.z o) o.val ≤ η := W.close o hom
    have hgo := h o (by rw [dist_self]; linarith only [hR])
    have hzc : dist (W.z o) c ≤ 2 := by
      linarith only [hzo, he, ho, dist_triangle (W.z o) o.val c]
    have hcg : dist c (g o.val) ≤ 3 := by
      linarith only [hzc, hgo, hq, dist_comm c (W.z o),
        dist_triangle c (W.z o) (g o.val)]
    refine ⟨W.site x, h x ?_⟩
    rw [← g.dist_eq x.val o.val]
    linarith only [hx, hcg, hR, dist_triangle (g x.val) c (g o.val)]

end BallRigidity
