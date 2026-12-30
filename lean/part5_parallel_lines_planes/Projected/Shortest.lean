-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FrameMinimum
public import FourierGaps.MinPartner

/-!
# Successive shortest vectors
Version 1.00. Choose a shortest lattice vector and complete it to a basis
whose second vector has shortest nonzero orthogonal projection.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped Matrix

private theorem shortest_vector {b : Frame} (hi : LinearIndependent ℝ b)
    (hm : MinLength (Set.range (shift b)) 1) :
    ∃ x ∈ Set.range (shift b), MinLength (Set.range (shift b)) ‖x‖ := by
  have hsep (n : Fin 3 → ℤ) (hn : n ≠ 0) : 1 ≤ ‖shift b n‖ := by
    apply hm.2 _ (Set.mem_range_self n)
    intro he
    exact hn (PeriodOrbits.shift_injective b hi (by rw [he]; simp [shift]))
  -- The first column bounds the search radius and witnesses nonemptiness.
  let S := {v ∈ Set.range (shift b) | v ≠ 0 ∧ ‖v‖ ≤ ‖b 0‖}
  have hfin : S.Finite := by
    refine (LayerFrame.separated_finite hm.1 hsep ‖b 0‖).subset ?_
    intro v hv
    exact ⟨hv.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv.2.2⟩
  have hne : S.Nonempty := ⟨b 0, LayerFrame.mem b 0, hi.ne_zero 0, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S (fun v => ‖v‖) hfin hne
  refine ⟨x, hx.1, norm_pos_iff.mpr hx.2.1, fun v hv hv0 => ?_⟩
  rcases le_total ‖v‖ ‖b 0‖ with h | h
  · exact hmin v ⟨hv, hv0, h⟩
  · exact hx.2.2.trans h

/-- Choose the first two columns by successive minimization in the lattice
and in its orthogonal projection off the first column. -/
theorem shortest_basis {b : Frame} (hi : LinearIndependent ℝ b)
    (hm : MinLength (Set.range (shift b)) 1) :
    ∃ x y z : E4, LayerFrame.Same b ![x,y,z] ∧
      MinLength (Set.range (shift b)) ‖x‖ ∧ shadow x y ≠ 0 ∧
      ∀ w ∈ Set.range (shift b), shadow x w ≠ 0 → ‖shadow x y‖ ≤ ‖shadow x w‖ := by
  obtain ⟨x, hx, hmin⟩ := shortest_vector hi hm
  obtain ⟨y, hy, hy0, _, hleast, _⟩ := frame_minimum hi hx hmin
  obtain ⟨z, hsame, _⟩ := frame_partner hi hx hmin hy hy0 (by
    intro w hw hw0
    apply (hleast w hw hw0).trans_lt
    rw [two_mul]
    exact lt_add_of_pos_right _ (norm_pos_iff.mpr hw0))
  exact ⟨x, y, z, hsame, hmin, hy0, hleast⟩

end Projected
end
end
