-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal splitting of eight-space

The first four coordinates are horizontal and the last four vertical. The
ordinary product carries the maximum norm, so we pass through the Euclidean
product to identify its product volume with volume on `W`.
-/

@[expose] public section
noncomputable section

namespace Annular

open MeasureTheory
open scoped InnerProductSpace

/-- Concatenation, with the Euclidean norm on the pair of blocks. -/
def joinBlocksIsometry : WithLp 2 (V × V) ≃ₗᵢ[ℝ] W :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin 4 ⊕ Fin 4 => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- Concatenation as a continuous linear equivalence on the ordinary product. -/
def joinBlocksEquiv : (V × V) ≃L[ℝ] W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.trans
    joinBlocksIsometry.toContinuousLinearEquiv

/-- The linear map from horizontal and vertical coordinates to eight-space. -/
def joinBlocks : (V × V) →ₗ[ℝ] W := joinBlocksEquiv.toLinearEquiv.toLinearMap

theorem joinBlocks_apply (p : V × V) :
    joinBlocks p = joinBlocksIsometry (WithLp.toLp 2 p) := rfl

@[simp] theorem joinBlocks_castAdd (p : V × V) (i : Fin 4) :
    joinBlocks p (Fin.castAdd 4 i) = p.1 i := by
  change Sum.elim (⇑p.1) (⇑p.2) (finSumFinEquiv.symm (Fin.castAdd 4 i)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem joinBlocks_natAdd (p : V × V) (i : Fin 4) :
    joinBlocks p (Fin.natAdd 4 i) = p.2 i := by
  change Sum.elim (⇑p.1) (⇑p.2) (finSumFinEquiv.symm (Fin.natAdd 4 i)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem joinBlocks_bijective : Function.Bijective joinBlocks :=
  joinBlocksEquiv.bijective

theorem norm_sq_joinBlocks (p : V × V) :
    ‖joinBlocks p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [joinBlocks_apply, LinearIsometryEquiv.norm_map]
  exact WithLp.prod_norm_sq_eq_of_L2 _

theorem inner_joinBlocks (p q : V × V) :
    ⟪joinBlocks p, joinBlocks q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  rw [joinBlocks_apply, joinBlocks_apply, LinearIsometryEquiv.inner_map_map]
  rfl

theorem measurePreserving_joinBlocks : MeasurePreserving joinBlocks volume volume :=
  joinBlocksIsometry.measurePreserving.comp (WithLp.volume_preserving_toLp V V)

theorem map_joinBlocks_volume : (volume : Measure (V × V)).map joinBlocks = volume :=
  measurePreserving_joinBlocks.map_eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_joinBlocks (f : W → E) :
    (∫ p : V × V, f (joinBlocks p)) = ∫ z : W, f z :=
  measurePreserving_joinBlocks.integral_comp
    joinBlocksEquiv.toHomeomorph.measurableEmbedding f

/-- Compute an integral over eight-space by integrating vertically first. -/
theorem integral_eq_iterated_joinBlocks {f : W → E} (hf : Integrable f) :
    (∫ z, f z) = ∫ x : V, ∫ y : V, f (joinBlocks (x, y)) := by
  rw [← integral_joinBlocks f]
  exact integral_prod (f ∘ joinBlocks)
    (measurePreserving_joinBlocks.integrable_comp_of_integrable hf)

end Annular
