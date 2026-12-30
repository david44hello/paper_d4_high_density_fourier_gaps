-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Annular.EvenTest

/-!
# The even-distance reduction for a unit gap

The external input is the four-dimensional Hermite bound with its equality case.
The low-pass test constructed in `Annular.EvenTest` yields both the packing bound
and the exclusion of missing occurrences. No density or translation boundedness
hypothesis is needed in the final implication.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps Real

namespace EvenDistances

variable {X : Config}

/-- The generated lattice attains the bound, so is an orthogonal image of
the checkerboard. This step concerns only the containing lattice. -/
theorem lattice_eq (h : EvenDistances X) (hG : HermiteFour) (hp : PackingBound X)
    (o : X.Site) : ZLattice.covolume (siteSpan X o) = 2 ∧
      ∃ A : V ≃ₗᵢ[ℝ] V, (siteSpan X o : Set V) = A '' D4 := by
  let := h.discrete o
  let := h.isZLattice o hp
  have hmin : ∀ x ∈ siteSpan X o, x ≠ (0 : V) → 1 * √2 ≤ ‖x‖ := by
    intro x hx hn
    rw [one_mul]
    exact h.minimum o hx hn
  have hbound := hG (siteSpan X o) 1 one_pos hmin
  simp only [one_pow, mul_one, one_smul] at hbound
  have he := le_antisymm (h.covolume_le o hp) hbound.1
  exact ⟨he, hbound.2 he⟩

theorem lattice_eq_of_halfDensity (h : EvenDistances X) (hG : HermiteFour)
    (hd : X.HalfDensity) (o : X.Site) :
    ZLattice.covolume (siteSpan X o) = 2 ∧
      ∃ A : V ≃ₗᵢ[ℝ] V, (siteSpan X o : Set V) = A '' D4 :=
  h.lattice_eq hG (packingBound_of_halfDensity hd) o

/-- A unit-gap configuration with positive even squared distances is rigid.
The reference gap is the proved Poisson summation consequence `checkerboard_gap`. -/
theorem rigid (h : EvenDistances X) (hG : HermiteFour) (hl : LowPassExists)
    (hg : X.UnitGap) : X.Rigid := by
  obtain ⟨f, hf⟩ := hl
  obtain ⟨o⟩ := hf.nonempty hg
  obtain ⟨_, A, hA⟩ := h.lattice_eq hG (hf.packingBound hg) o
  have hex (i : X.Site) : ∃ v : D4, X.pos i = A v + X.pos o := by
    have hi : X.pos i - X.pos o ∈ A '' D4 := hA ▸ sub_base_mem o i
    obtain ⟨v, hv, he⟩ := hi
    exact ⟨⟨v, hv⟩, by rw [← sub_eq_iff_eq_add, ← he]⟩
  choose e he using hex
  have hinj : Function.Injective e := by
    intro i j hij
    exact h.injective (by rw [he i, he j, hij])
  have hsurj : Function.Surjective e := hf.no_holes hg checkerboard_gap A (X.pos o) e hinj he
  exact ⟨A.toIsometryEquiv.trans (IsometryEquiv.addRight (X.pos o)),
    Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

/-- Only the four-dimensional lattice bound and its equality case remain as input. -/
theorem rigid_of_unitGap (h : EvenDistances X) (hG : HermiteFour) (hg : X.UnitGap) :
    X.Rigid :=
  h.rigid hG lowPassExists hg

end EvenDistances
end Annular
