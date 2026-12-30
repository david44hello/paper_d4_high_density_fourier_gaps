-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection
public import Projected.RankGeometry

/-!
# Half-integral shell coordinates and the three Gram–Schmidt steps
Version 1.00. Express displacements from a half-lattice point in the coordinates of the rank tests.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

theorem shell_coords {b : Frame} {x : E4}
    (h2 : (2 : ℝ) • x ∈ Set.range (shift b)) :
    ∃ s : Fin 3 → ℝ, (∀ i, ∃ k : ℤ, 2 * s i = k) ∧
      ∀ m : Fin 3 → ℤ, Rank.vector b s m = x - shift b m := by
  obtain ⟨n, he⟩ := h2
  let s := fun i => (n i : ℝ) / 2
  refine ⟨s, fun i => ⟨n i, mul_div_cancel₀ _ two_ne_zero⟩, ?_⟩
  have hs : ∑ i, s i • b i = x := by
    calc
      _ = (2 : ℝ)⁻¹ • shift b n := by
        simp only [s, shift, Finset.smul_sum, smul_smul, div_eq_inv_mul]
      _ = x := by rw [he, inv_smul_smul₀ two_ne_zero]
  intro m
  simp only [Rank.vector, sub_smul, Finset.sum_sub_distrib, hs, shift]

theorem shell_steps {a b c : E4} (hi : LinearIndependent ℝ ![a,b,c]) :
    Rank.Steps 3 ![a,b,c] ![‖a‖^2, ‖shadow a b‖^2, ‖orthThird a b c‖^2] := by
  have ha : a ≠ 0 := hi.ne_zero 0
  have hb : shadow a b ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) = 0 := Fintype.linearIndependent_iff.mp hi
      ![-(⟪a,b⟫_ℝ / ‖a‖^2), 1, 0]
      (by simpa [Fin.sum_univ_three, shadow, sub_eq_add_neg, add_comm] using h) 1
    exact one_ne_zero h1
  have hc : orthThird a b c ≠ 0 := by
    intro h
    have hpos := sq_pos_of_pos (LayerFrame.covol_pos hi)
    rw [← lengths_product hi ha hb, h] at hpos
    simp at hpos
  exact ⟨ha, rfl, hb, rfl, hc, rfl, trivial⟩

end Projected
