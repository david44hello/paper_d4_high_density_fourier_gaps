-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.ColoringFractional
public import Annular.ColoringKernel
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Vector colorings of the translation graph

The four colors map to the vertices of a regular tetrahedron. Restricting these
vectors to finite sets requires no hypothesis on the measurability of the coloring.
The imported results also treat finite fractional covers and kernels of admissible
weights vanishing on the shifts.
-/

@[expose] public section
noncomputable section

namespace Annular

open MeasureTheory
open scoped Classical InnerProductSpace

/-- Finite Gram tests only need the inner product identities of the assignment. -/
theorem finiteGram_of_inner {A : Set V} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : V → H)
    (hn : ∀ x, ‖u x‖ = 1) (hl : ∀ x y, -(1 / 3 : ℝ) ≤ ⟪u x, u y⟫_ℝ)
    (he : ∀ x y, Edge A x y → ⟪u x, u y⟫_ℝ = -(1 / 3 : ℝ)) : FiniteGram A := by
  intro B _
  let v (i : B) := u i
  refine ⟨Matrix.gram ℝ v, ⟨Matrix.posSemidef_gram ℝ v, ?_, fun i j => hl i j⟩,
    fun i j => he i j⟩
  intro i
  simp [v, hn]

theorem Vectors.finiteGram {A : Set V} (h : Vectors A) : FiniteGram A := by
  obtain ⟨H, _, _, _, _, u, _, hn, hl, he⟩ := h
  exact finiteGram_of_inner u hn hl he

namespace Tetrahedron

/-- The centered coordinate vectors, scaled to unit norm. -/
def vertex (i : Fin 4) : V :=
  (Real.sqrt 12)⁻¹ • WithLp.toLp 2 (fun j => (if j = i then (4 : ℝ) else 0) - 1)

theorem inner_vertex (i j : Fin 4) :
    ⟪vertex i, vertex j⟫_ℝ = if i = j then 1 else -(1 / 3 : ℝ) := by
  rw [vertex, vertex, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_toLp_toLp, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [dotProduct, Pi.star_apply, star_trivial, sub_mul, mul_sub,
    Finset.sum_sub_distrib, one_mul, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hij : j = i
  · subst j
    norm_num
  · norm_num [hij, Ne.symm hij]

theorem norm_vertex (i : Fin 4) : ‖vertex i‖ = 1 := by
  have h := inner_vertex i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  nlinarith [norm_nonneg (vertex i)]

theorem lower (i j : Fin 4) : -(1 / 3 : ℝ) ≤ ⟪vertex i, vertex j⟫_ℝ := by
  rw [inner_vertex]
  split <;> norm_num

end Tetrahedron

open Tetrahedron

/-- No measurability is needed to restrict a proper coloring to finite vertex sets. -/
theorem finiteGram_of_four_coloring {A : Set V} (c : V → Fin 4)
    (hp : ∀ x y, Edge A x y → c x ≠ c y) : FiniteGram A :=
  finiteGram_of_inner (vertex ∘ c) (fun x => norm_vertex (c x)) (fun x y => lower (c x) (c y))
    fun x y h => (inner_vertex _ _).trans (ite_eq_right (hp x y h))

/-- The tetrahedral assignment of a Lebesgue-measurable proper coloring is Lebesgue measurable. -/
theorem vectors_of_four_coloring {A : Set V} (c : V → Fin 4) (hc : AEMeasurable c volume)
    (hp : ∀ x y, Edge A x y → c x ≠ c y) : Vectors A := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, vertex ∘ c, ?_,
    fun x => norm_vertex (c x), fun x y => lower (c x) (c y),
    fun x y h => (inner_vertex _ _).trans (ite_eq_right (hp x y h))⟩
  exact ((measurable_of_finite vertex).comp_aemeasurable hc).aestronglyMeasurable

/-- A proper four-coloring suffices. On countable shift sets it may be arbitrary
as a function of the vertex. -/
theorem four_colorable {A : Set V} (c : V → Fin 4) (hc : AEMeasurable c volume ∨ A.Countable)
    (hp : ∀ x y, Edge A x y → c x ≠ c y) : Colorable A := by
  rcases hc with hm | ha
  · exact Or.inl (vectors_of_four_coloring c hm hp)
  · exact Or.inr ⟨ha, finiteGram_of_four_coloring c hp⟩

end Annular
