-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Mixed
public import Projected.GridEndpoint
public import Projected.SwapGrid

/-!
# Classification of each fiber at the two closed endpoints
Version 1.00. Alternating quarter-turn pairs are reindexed with the two axes exchanged.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem endpoint_grid : EndpointGrid := by
  intro X S a u τ f hu hg hf ht
  unfold Twins at ht
  choose t r hr using ht
  have hk : 0 < threshold := zero_lt_one.trans_le one_le_threshold
  have hb : ∀ j : ℤ, TwinBases (((1/2)/threshold)/2)
      (fun i : {i : S // f i = j} => ⟪u 0,X.pos i.val.val⟫_ℝ) (t j) (r j) := hr
  rcases hg.grid_endpoint hu rfl rfl hf hb with h|h
  · have hsq : 1/2 ≤ threshold^2 ∧ threshold^2 ≤ 4*(1/2) := by
      rw [threshold_sq]
      constructor <;> linarith [maximumD_bounds.1,maximumD_bounds.2]
    exact rows_of_combs hu hk (by norm_num : (0:ℝ)<1/2) hsq.1 hsq.2 f hf
      (fun j => comb_of_opposite_twins (by positivity) (hb j) (h j))
  · exact rows_of_alternating_twins hu rfl rfl f hf t r hb h

namespace Mixed
variable {X : Config} (D : Mixed X)

theorem fiber_rows (z : Label) (h : ¬ Bravais X (D.fiber z) D.a) :
    Nonempty (FiberRows X (D.fiber z) D.a D.q D.M) :=
  D.rows endpoint_grid z h

theorem fiber_cases (z : Label) :
    Bravais X (D.fiber z) D.a ∨
    ∃ G : FiberRows X (D.fiber z) D.a D.q D.M,
      G.k^2 < 0.536 ∧ 0.466 < G.α^2 ∧ G.α^2 ≤ 1/2 := by
  by_cases h : Bravais X (D.fiber z) D.a
  · exact Or.inl h
  obtain ⟨G⟩ := D.fiber_rows z h
  obtain ⟨ha,hb,hc⟩ := G.length_bounds D.ha (D.flat z) h (D.disk z) D.data
  exact Or.inr ⟨G,ha.trans_lt hb,hc⟩

end Mixed
end Projected
