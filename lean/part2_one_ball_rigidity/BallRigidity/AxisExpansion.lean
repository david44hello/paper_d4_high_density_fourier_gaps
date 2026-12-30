-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellFit
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped InnerProductSpace Matrix Topology Classical

theorem axis_expansion (t : Fin 3) (z : E4) :
    ‖∑ i : Fin 4, ⟪z, orbitAxis t i⟫_ℝ • gridBasis i‖ = ‖z‖ := by
  let R := (orbitAxisMat t)ᵀ
  have hR : Rᵀ * R = 1 := by
    simpa only [R, Matrix.transpose_transpose] using (orbitAxisMat_orth t).2.1
  have hcoord (i : Fin 4) :
      ⟪z, orbitAxis t i⟫_ℝ = (R.toEuclideanLin z) i := by
    rw [toEuclideanLin_apply_coord, EuclideanSpace.inner_eq_star_dotProduct]
    simp [R, orbitAxisMat, dotProduct, mul_comm]
  have hsq : ‖R.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (R *ᵥ z.ofLp) (R *ᵥ z.ofLp) = dotProduct z.ofLp z.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  simp_rw [hcoord]
  rw [gridBasis_sum, ← Real.sqrt_sq (norm_nonneg (R.toEuclideanLin z)),
    hsq, Real.sqrt_sq (norm_nonneg z)]

theorem cell_decomp (f : E4 → E4) (v : E4) (t : Fin 3) (x : E4)
    (O : E4 ≃ₗᵢ[ℝ] E4) :
    let z := x - (v + orbitCenter t)
    let m := cellMean f v t
    cellInterp f v t x - (m + O (∑ i : Fin 4, ⟪z, orbitAxis t i⟫_ℝ • gridBasis i)) =
      ∑ i : Fin 4,
        (max ⟪z, orbitAxis t i⟫_ℝ 0 • (f (v + orbitVertex t i true) - m - O (gridBasis i)) +
         max (-⟪z, orbitAxis t i⟫_ℝ) 0 • (f (v + orbitVertex t i false) - m + O (gridBasis i))) := by
  have hmax (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right ha, max_eq_left (by linarith), zero_sub, neg_neg]
  have hterm (a : ℝ) (p q u : E4) :
      (max a 0 • p + max (-a) 0 • q) - a • u =
        max a 0 • (p - u) + max (-a) 0 • (q + u) := by
    have hu : a • u = max a 0 • u - max (-a) 0 • u := by
      rw [← sub_smul, hmax]
    rw [hu, smul_sub, smul_add]
    abel
  dsimp only [cellInterp]
  rw [add_sub_add_left_eq_sub, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact hterm _ _ _ _

end BallRigidity
