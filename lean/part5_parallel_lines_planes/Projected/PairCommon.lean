-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Axes
public import Projected.Common
public import Projected.Coordinates

/-!
# A common lattice in the horizontal plane
Version 1.00. Transfer the determinant argument of Part II, Section 4 to horizontal pairs in E4.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

/-- The coordinates of the shifts form the integer span of the two columns. -/
theorem hcoords_image_range_shift₂ (u b : Pair) :
    hcoords u '' Set.range (shift₂ b) =
      (Common.zspan (hcoords u (b 0)) (hcoords u (b 1)) : Set Common.Vec2) := by
  have h (z : Label) : hcoords u (shift₂ b z) =
      z.1 • hcoords u (b 0) + z.2 • hcoords u (b 1) := by
    rw [hcoords_shift₂]
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planeMatrix, hcoords,
      zsmul_eq_mul, mul_comm]
  ext x
  simp only [← Set.range_comp', Set.mem_range, Prod.exists, h, SetLike.mem_coe,
    Common.mem_zspan_iff]

/-- If any two generators occur together somewhere, equal positive areas
force all the horizontal lattices to agree. -/
theorem pair_common_lattice {I : Type*} {a : Pair} {d : I → Pair} {D : ℝ}
    (ha : LinearIndependent ℝ a) (hd : ∀ i, InPlane a (d i))
    (hD : 0 < D) (harea : ∀ i, area (d i) = D)
    (hpairs : ∀ i j (k l : Fin 2), ∃ w : I,
      d i k ∈ Set.range (shift₂ (d w)) ∧ d j l ∈ Set.range (shift₂ (d w)))
    (i j : I) : Set.range (shift₂ (d i)) = Set.range (shift₂ (d j)) := by
  obtain ⟨u, hu⟩ := axes_exists ha
  let p := fun t => hcoords u (d t 0)
  let q := fun t => hcoords u (d t 1)
  have hvol (t : I) : |Common.det2 (p t) (q t)| = D := by
    rw [← harea t, ← hu.abs_det_planeMatrix ha (hd t).2, Matrix.det_fin_two]
    simp [Common.det2, p, q, hcoords, planeMatrix, mul_comm]
  have hlabel {x : Common.Vec2} (hx : x ∈ Common.basisLabels p q) :
      ∃ t k, hcoords u (d t k) = x := by
    obtain ⟨t, hx⟩ := hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact ⟨t, 0, h.symm⟩
    · exact ⟨t, 1, (Set.mem_singleton_iff.mp h).symm⟩
  have hmem {x : E4} {w : I} (hx : x ∈ Set.range (shift₂ (d w))) :
      hcoords u x ∈ Common.zspan (p w) (q w) := by
    have hm := Set.mem_image_of_mem (hcoords u) hx
    rw [hcoords_image_range_shift₂] at hm
    exact hm
  have hinter : Common.PairIntersections p q := by
    intro x hx y hy
    obtain ⟨s, k, rfl⟩ := hlabel hx
    obtain ⟨t, l, rfl⟩ := hlabel hy
    obtain ⟨w, hs, ht⟩ := hpairs s t k l
    exact ⟨w, hmem hs, hmem ht⟩
  have hor (t : I) : Set.range (shift₂ (d t)) ⊆ {x | horizontal a x} := by
    rintro _ ⟨z, rfl⟩ k
    simp [shift₂, inner_add_right, real_inner_smul_right, (hd t).2 0 k, (hd t).2 1 k]
  apply ((hu.hcoords_injOn ha).image_eq_image_iff (hor i) (hor j)).mp
  rw [hcoords_image_range_shift₂, hcoords_image_range_shift₂]
  exact congrArg SetLike.coe (Common.common_lattice_of_covolume hD hvol hinter i j)

end Projected
