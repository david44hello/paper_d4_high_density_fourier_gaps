-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import FourierGaps.CommonBasis
public import FourierGaps.LayerNormal

/-!
# From affine rows of planar fibers to parallel Bravais layers
Version 1.00. Part III, Sections 5–7. Compute the row covolume and preserve occurrence labels
when applying the classification of varying layers.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

/-- On row `j` the planar basis is fixed and the offset advances by `s j` at each
step of length `d j`. The origins `p j` include the arbitrary heights and shifts.
The equivalence counts every occurrence, even when rows coincide. For positive `u`
the volume condition already forces positive steps and full rank. -/
def AffineRows (X : Config) (u : ℝ) : Prop :=
  ∃ (a : Pair) (I : Type) (p : I → E4) (d : I → ℝ) (s : I → E4) (b : I → Pair)
    (e : I × ℤ × Label ≃ X.Site),
    Orthonormal ℝ a ∧ (∀ j, horizontal a (s j)) ∧ (∀ j k, horizontal a (b j k)) ∧
    (∀ j, d j * area (b j) = 2 * u) ∧
    ∀ j (i : ℤ) z, X.pos (e (j, i, z)) =
      p j + ((i : ℝ) * d j) • a 0 + (i : ℝ) • s j + shift₂ (b j) z

/-- The step between successive fiber origins followed by the two planar generators. -/
def rowFrame (a : Pair) (d : ℝ) (s : E4) (b : Pair) : Frame :=
  ![d • a 0 + s, b 0, b 1]

variable {a b : Pair} {s : E4} {d u : ℝ} {X : Config}

/-- Assemble the occurrence equivalence from separate parametrizations of the fibers
of a labeling map. No injectivity of `X.pos` or distinctness of heights is needed. -/
theorem AffineRows.of_fibers {I : Type} (f : X.Site → I × ℤ) {p : I → E4}
    {d : I → ℝ} {s : I → E4} {b : I → Pair} (ha : Orthonormal ℝ a)
    (hs : ∀ j, horizontal a (s j)) (hb : ∀ j k, horizontal a (b j k))
    (hvol : ∀ j, d j * area (b j) = 2 * u)
    (hf : ∀ j (i : ℤ), ∃ e : Label ≃ {x | f x = (j, i)}, ∀ z,
      X.pos (e z).val = p j + ((i : ℝ) * d j) • a 0 + (i : ℝ) • s j + shift₂ (b j) z) :
    AffineRows X u := by
  choose e he using hf
  let labels : (Σ t : I × ℤ, {x // f x = t}) ≃ (I × ℤ) × Label :=
    Equiv.sigmaEquivProdOfEquiv (fun t => (e t.1 t.2).symm)
  let sites := ((Equiv.prodAssoc I ℤ Label).symm.trans labels.symm).trans (Equiv.sigmaFiberEquiv f)
  exact ⟨a, I, p, d, s, b, sites, ha, hs, hb, hvol, fun j i z => he j i z⟩

-- An independent triple would force the two perpendicular hyperplanes to coincide.
private theorem horizontal_gram_det_eq_zero (ha : Orthonormal ℝ a)
    {c : Frame} (hc : ∀ i, horizontal a (c i)) : (Matrix.gram ℝ c).det = 0 := by
  by_contra h
  have hi := Matrix.linearIndependent_of_det_gram_ne_zero h
  have hspan (k : Fin 2) :=
    frame_span_eq_of_normal hi (ha.norm_eq_one k) (fun i => hc i k)
  have hm : a 0 ∈ {x : E4 | ⟪a 0, x⟫_ℝ = 0} := by
    rw [← hspan 0, hspan 1]
    exact ha.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  change ⟪a 0, a 0⟫_ℝ = 0 at hm
  simp [ha.norm_eq_one] at hm

/-- The horizontal shear contributes only a vanishing three-dimensional Gram determinant. -/
theorem rowFrame_covol (ha : Orthonormal ℝ a) (hs : horizontal a s)
    (hb : ∀ k, horizontal a (b k)) (d : ℝ) :
    covol (rowFrame a d s b) = |d * area b| := by
  have hz : (Matrix.gram ℝ ![s, b 0, b 1]).det = 0 := by
    apply horizontal_gram_det_eq_zero ha
    intro i
    fin_cases i
    · exact hs
    · exact hb 0
    · exact hb 1
  have hdet : (Matrix.gram ℝ (rowFrame a d s b)).det =
      d ^ 2 * (‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫_ℝ ^ 2) +
        (Matrix.gram ℝ ![s, b 0, b 1]).det := by
    simp only [rowFrame, Matrix.det_fin_three, Matrix.gram_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_comm (a 0) s, real_inner_comm (a 0) (b 0),
      real_inner_comm (a 0) (b 1), real_inner_comm (b 0) (b 1), hs 0, hb 0 0, hb 1 0,
      real_inner_self_eq_norm_sq, ha.norm_eq_one]
    ring
  change Real.sqrt (Matrix.gram ℝ (rowFrame a d s b)).det = _
  rw [hdet, hz, add_zero, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ area b from Real.sqrt_nonneg _)]
  rfl

/-- All rows span the same hyperplane perpendicular to the height direction. -/
theorem rowFrame_span (ha : Orthonormal ℝ a) (hs : horizontal a s)
    (hb : ∀ k, horizontal a (b k)) (hi : LinearIndependent ℝ (rowFrame a d s b)) :
    (↑(Submodule.span ℝ (Set.range (rowFrame a d s b))) : Set E4) =
      {x : E4 | ⟪a 1, x⟫_ℝ = 0} := by
  apply frame_span_eq_of_normal hi (ha.norm_eq_one 1)
  intro i
  fin_cases i
  · change ⟪a 1, d • a 0 + s⟫_ℝ = 0
    rw [inner_add_right, real_inner_smul_right, ha.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
      hs 1, mul_zero, add_zero]
  · exact hb 0 1
  · exact hb 1 1

theorem rowFrame_shift (a : Pair) (d : ℝ) (s : E4) (b : Pair) (n : Fin 3 → ℤ) :
    shift (rowFrame a d s b) n = ((n 0 : ℝ) * d) • a 0 +
      (n 0 : ℝ) • s + shift₂ b (n 1, n 2) := by
  simp [shift, rowFrame, Fin.sum_univ_three, smul_add, mul_smul, shift₂, add_assoc]

private def rowCoordinates : (Fin 3 → ℤ) ≃ ℤ × Label where
  toFun n := (n 0, n 1, n 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv n := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Group each row into one rank-three layer. Bases and heights may vary with the row. -/
theorem AffineRows.layers (h : AffineRows X u) (hu : 0 < u) : Layers X u := by
  obtain ⟨a, I, p, d, s, b, e, ha, hs, hb, hvol, hpos⟩ := h
  let c (j : I) := rowFrame a (d j) (s j) (b j)
  have hc (j : I) : covol (c j) = 2 * u := by
    unfold c
    rw [rowFrame_covol ha (hs j) (hb j), hvol j,
      abs_of_pos (by positivity : 0 < 2 * u)]
  have hi (j : I) : LinearIndependent ℝ (c j) :=
    LayerFrame.independent (by rw [hc j]; positivity)
  have hspan (j : I) := rowFrame_span ha (hs j) (hb j) (hi j)
  refine ⟨I, p, c, (Equiv.prodCongr (Equiv.refl I) rowCoordinates).trans e,
    fun j => ⟨hi j, hc j⟩, fun j k => SetLike.coe_injective ((hspan j).trans (hspan k).symm), ?_⟩
  intro j n
  change X.pos (e (j, n 0, n 1, n 2)) = p j + shift (rowFrame a (d j) (s j) (b j)) n
  simp only [hpos, rowFrame_shift, add_assoc]

/-- The unit-gap classification for rows with affine fiber offsets and common covolume. -/
theorem AffineRows.rigid (h : AffineRows X u) (hu : 0 < u) (hu' : u < 2)
    (ht : X.TranslationBounded) (hg : X.UnitGap) : X.Rigid :=
  FourierGaps.varying_classification X u hu hu' (h.layers hu) ht hg

end Projected
