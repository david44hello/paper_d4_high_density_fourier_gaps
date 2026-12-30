-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Comparison
public import Projected.PairBasis
public import Projected.Planar
public import FourierGaps.Orientation

/-!
# Planar Bravais fibers with affine offsets
Version 1.00. Subtracting the linear offsets from the horizontal reciprocal
pair turns the two labels of each occurrence into four dual coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

private def correctedPair (a b : Pair) (C : Fin 2 → Fin 2 → ℝ) : Pair :=
  fun i => b i - C i 0 • a 0 - C i 1 • a 1

private theorem correctedPair_det (a b : Pair) (C : Fin 2 → Fin 2 → ℝ) :
    (latticeMatrix (pairFrame a (correctedPair a b C))).det =
      (latticeMatrix (pairFrame a b)).det := by
  have shear (y : E4) (i : Fin 2) :
      orient (a 0) (a 1) y (correctedPair a b C i) = orient (a 0) (a 1) y (b i) := by
    have hzero : orient (a 0) (a 1) y (a 0) = 0 :=
      Matrix.det_zero_of_column_eq (show (0 : Fin 4) ≠ 3 by decide) (fun _ => rfl)
    rw [correctedPair, orient_sub, orient_sub, orient_smul, orient_smul, hzero, orient_x,
      mul_zero, mul_zero, sub_zero, sub_zero]
  change orient (a 0) (a 1) (correctedPair a b C 0) (correctedPair a b C 1) =
    orient (a 0) (a 1) (b 0) (b 1)
  rw [shear, orient_swap, shear, ← orient_swap]

private def planeLabels : (Fin 4 → ℤ) ≃ Label × Label where
  toFun m := ((m 0, m 1), (m 2, m 3))
  invFun t := ![t.1.1, t.1.2, t.2.1, t.2.2]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem single_of_pairings {X : Config} {d : Basis4} {p₀ : E4}
    (hi : LinearIndependent ℝ d) (hv : vol4 d = 1 / 2) (e : (Fin 4 → ℤ) ≃ X.Site)
    (he : ∀ m i, ⟪X.pos (e m) - p₀, d i⟫_ℝ = (m i : ℝ)) : Single X := by
  refine ⟨?_, d, p₀, hi, hv.le, ?_⟩
  · intro s t h
    obtain ⟨m, rfl⟩ := e.surjective s
    obtain ⟨n, rfl⟩ := e.surjective t
    apply congrArg e
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [← he, ← he, h]
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨m, rfl⟩ := e.surjective s
      exact ⟨X.pos (e m) - p₀, fun i => ⟨m i, he m i⟩, add_sub_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      change ∀ i, ∃ n : ℤ, ⟪y, d i⟫_ℝ = (n : ℝ) at hy
      choose m hm using hy
      refine ⟨e m, ?_⟩
      change X.pos (e m) = p₀ + y
      rw [add_comm, ← sub_eq_iff_eq_add]
      apply (latticeTransposeEquiv d hi).injective
      ext i
      rw [latticeTransposeEquiv_apply, latticeTransposeEquiv_apply, he, hm]

/-- When each planar fiber is indexed without repetitions and its two reciprocal
offsets are affine in the transverse label, the sites form a single translated
dual lattice. The constant offsets are absorbed into the origin `p₀`. -/
theorem single_of_affine_plane {X : Config} {a b : Pair} {p : E4} {f : X.Site → Label}
    (ha : LinearIndependent ℝ a) (hb : LinearIndependent ℝ b)
    (hor : ∀ i, horizontal a (b i)) (hd : area a * area b = 1 / 2)
    (hf : Coordinates X a p f) (p₀ : E4) (hp₀ : horizontal a (p₀ - p))
    (C : Fin 2 → Fin 2 → ℝ)
    (layers : ∀ z : Label, ∃ e : Label ≃ {i // f i = z}, ∀ n,
      ⟪b 0, X.pos (e n).val - p₀⟫_ℝ = (n.1 : ℝ) + C 0 0 * (z.1 : ℝ) + C 0 1 * (z.2 : ℝ) ∧
      ⟪b 1, X.pos (e n).val - p₀⟫_ℝ = (n.2 : ℝ) + C 1 0 * (z.1 : ℝ) + C 1 1 * (z.2 : ℝ)) :
    Single X := by
  let d := pairFrame a (correctedPair a b C)
  obtain ⟨hi, hv⟩ := pair_volume ha hb hor
  have hdet : (latticeMatrix d).det ≠ 0 :=
    (correctedPair_det a b C).trans_ne (latticeMatrix_det_ne_zero _ hi)
  have hdi : LinearIndependent ℝ d := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hdv : vol4 d = 1 / 2 := by
    rw [show vol4 d = vol4 (pairFrame a b) from congrArg abs (correctedPair_det a b C), hv, hd]
  choose e he using layers
  let labels : (Σ z, {i // f i = z}) ≃ Label × Label :=
    Equiv.sigmaEquivProdOfEquiv fun z => (e z).symm
  apply single_of_pairings (p₀ := p₀) hdi hdv
    (planeLabels.trans (labels.symm.trans (Equiv.sigmaFiberEquiv f)))
  intro m i
  let z : Label := (m 0, m 1)
  let n : Label := (m 2, m 3)
  let x := X.pos (e z n).val
  have ht (k : Fin 2) : ⟪a k, x - p₀⟫_ℝ = ⟪a k, x - p⟫_ℝ := by
    rw [← sub_sub_sub_cancel_right x p₀ p, inner_sub_right, hp₀, sub_zero]
  have hcoord := hf (e z n).val
  rw [(e z n).property] at hcoord
  have h₀ : ⟪a 0, x - p₀⟫_ℝ = (z.1 : ℝ) := (ht 0).trans hcoord.1
  have h₁ : ⟪a 1, x - p₀⟫_ℝ = (z.2 : ℝ) := (ht 1).trans hcoord.2
  rw [real_inner_comm]
  change ⟪d i, x - p₀⟫_ℝ = _
  fin_cases i
  · exact h₀
  · exact h₁
  · change ⟪correctedPair a b C 0, x - p₀⟫_ℝ = (n.1 : ℝ)
    rw [correctedPair, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h₀, h₁, (he z n).1]
    ring
  · change ⟪correctedPair a b C 1, x - p₀⟫_ℝ = (n.2 : ℝ)
    rw [correctedPair, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, h₀, h₁, (he z n).2]
    ring

end Projected
