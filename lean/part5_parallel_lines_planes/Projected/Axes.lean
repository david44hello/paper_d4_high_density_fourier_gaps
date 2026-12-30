-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar

/-!
# Orthonormal axes in the horizontal plane
Version 1.00. Extend a prescribed horizontal unit vector to an orthonormal pair.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

private abbrev horizontalSpace (a : Pair) : Submodule ℝ E4 :=
  (Submodule.span ℝ (Set.range a)).orthogonal

private theorem mem_horizontalSpace {a : Pair} {v : E4} :
    v ∈ horizontalSpace a ↔ horizontal a v := by
  rw [horizontalSpace, Submodule.span_range_eq_iSup, ← Submodule.iInf_orthogonal]
  simp only [Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right, horizontal]

private theorem horizontal_finrank {a : Pair} (ha : LinearIndependent ℝ a) :
    Module.finrank ℝ (horizontalSpace a) = 2 := by
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_eq_card ha, Fintype.card_fin, finrank_euclideanSpace_fin]

private theorem axes_of_basis {a : Pair} (b : OrthonormalBasis (Fin 2) ℝ (horizontalSpace a)) :
    Axes a (fun i => (b i : E4)) :=
  ⟨b.orthonormal.comp_linearIsometry (horizontalSpace a).subtypeₗᵢ,
    fun i => mem_horizontalSpace.mp (b i).property⟩

theorem axes_exists {a : Pair} (ha : LinearIndependent ℝ a) :
    ∃ u : Pair, Axes a u := by
  let b := (stdOrthonormalBasis ℝ (horizontalSpace a)).reindex (finCongr (horizontal_finrank ha))
  exact ⟨_, axes_of_basis b⟩

theorem axes_first {a : Pair} (ha : LinearIndependent ℝ a) {v : E4}
    (hv : horizontal a v) (hn : ‖v‖ = 1) : ∃ u : Pair, Axes a u ∧ u 0 = v := by
  let w : horizontalSpace a := ⟨v, mem_horizontalSpace.mpr hv⟩
  have hw : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict (fun _ => w)) :=
    orthonormal_subsingleton_iff.mpr fun _ => hn
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by rw [horizontal_finrank ha, Fintype.card_fin])
  exact ⟨_, axes_of_basis b, congrArg Subtype.val (hb 0 rfl)⟩

theorem Axes.area_eq_one {a u : Pair} (hu : Axes a u) : area u = 1 := by
  simp [area, hu.1.norm_eq_one, hu.1.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

end Projected
