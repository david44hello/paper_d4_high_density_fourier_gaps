-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData
public import FourierGaps.Grid

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem tensor_apply_basis (L : E4 →L[ℝ] ℝ) (u : E4) :
    (∑ i : Fin 4, u i * L (gridBasis i)) = L u := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fun w : E4 => L w) (gridBasis_sum u)

private theorem tensor_point_quad (u v : E4) (L : E4 →L[ℝ] ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      v i * (u i * L (gridBasis j) + u j * L (gridBasis i)) * v j) =
      2 * (⟪v, u⟫_ℝ * L v) := by
  have hinner : ⟪v, u⟫_ℝ = ∑ i : Fin 4, v i * u i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  calc
    _ = ⟪v, u⟫_ℝ * L v + L v * ⟪v, u⟫_ℝ := by
      rw [hinner, ← tensor_apply_basis L v]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by ring

theorem tensor_average {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (θ : Probe4)
    (hs : Summable (fun x : D4 => ‖D.u x‖ * ‖grad θ x.val‖)) :
    ∃ A : Tensor, A.IsSymm ∧ A.trace = trAvg D θ ∧ ∀ v : E4, quad A v = avg D θ v := by
  let B (i j : Fin 4) (x : D4) : ℝ :=
    D.u x i * grad θ x.val (gridBasis j)
  have hB (i j : Fin 4) : Summable (B i j) := by
    refine Summable.of_norm_bounded (hs.mul_right ‖gridBasis j‖) ?_
    intro x
    change ‖D.u x i * grad θ x.val (gridBasis j)‖ ≤
      ‖D.u x‖ * ‖grad θ x.val‖ * ‖gridBasis j‖
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (PiLp.norm_apply_le (D.u x) i)
      ((grad θ x.val).le_opNorm (gridBasis j)) (norm_nonneg _) (norm_nonneg _)
  let S (i j : Fin 4) (x : D4) : ℝ := B i j x + B j i x
  have hS (i j : Fin 4) : Summable (S i j) :=
    (hB i j).add (hB j i)
  let A : Tensor := Matrix.of fun i j => -(∑' x : D4, S i j x)
  refine ⟨A, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm
    ext i j
    change -(∑' x : D4, S j i x) = -(∑' x : D4, S i j x)
    apply congrArg (fun t : ℝ => -t)
    exact tsum_congr fun x => add_comm (B j i x) (B i j x)
  · change (∑ i : Fin 4, -(∑' x : D4, S i i x)) =
      -2 * ∑' x : D4, grad θ x.val (D.u x)
    rw [Finset.sum_neg_distrib, neg_mul]
    apply congrArg (fun t : ℝ => -t)
    rw [← Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun i => S i i) (fun i _ => hS i i), ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [S, B, Finset.sum_add_distrib, tensor_apply_basis, two_mul]
  · intro v
    let q (i j : Fin 4) (x : D4) : ℝ := v i * S i j x * v j
    have hq (i j : Fin 4) : Summable (q i j) :=
      ((hS i j).mul_left (v i)).mul_right (v j)
    have hrow (i : Fin 4) : Summable (fun x : D4 => ∑ j : Fin 4, q i j x) :=
      summable_sum (s := Finset.univ) (f := q i) (fun j _ => hq i j)
    calc
      quad A v = -(∑ i : Fin 4, ∑ j : Fin 4, ∑' x : D4, q i j x) := by
        simp only [quad, A, Matrix.of_apply, q, tsum_mul_right, tsum_mul_left,
          mul_neg, neg_mul, Finset.sum_neg_distrib]
      _ = -(∑' x : D4, ∑ i : Fin 4, ∑ j : Fin 4, q i j x) := by
        apply congrArg (fun t : ℝ => -t)
        symm
        rw [Summable.tsum_finsetSum
          (f := fun i x => ∑ j : Fin 4, q i j x)
          (s := Finset.univ) (fun i _ => hrow i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Summable.tsum_finsetSum (f := q i) (s := Finset.univ)
          (fun j _ => hq i j)
      _ = avg D θ v := by
        rw [avg, neg_mul, ← tsum_mul_left]
        apply congrArg (fun t : ℝ => -t)
        refine tsum_congr fun x => ?_
        exact tensor_point_quad (D.u x) v (grad θ x.val)

end BallRigidity
