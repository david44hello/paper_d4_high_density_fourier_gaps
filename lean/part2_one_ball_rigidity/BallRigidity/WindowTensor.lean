-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData
public import BallRigidity.TensorAverage

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

private theorem window_apply_basis (L : E4 →L[ℝ] ℝ) (u : E4) :
    (∑ i : Fin 4, u i * L (gridBasis i)) = L u := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fun w : E4 => L w) (gridBasis_sum u)

private theorem window_point_quad (u v : E4) (L : E4 →L[ℝ] ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      v i * (u i * L (gridBasis j) + u j * L (gridBasis i)) * v j) =
      2 * (⟪v, u⟫_ℝ * L v) := by
  have hinner : ⟪v, u⟫_ℝ = ∑ i : Fin 4, v i * u i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  calc
    _ = ⟪v, u⟫_ℝ * L v + L v * ⟪v, u⟫_ℝ := by
      rw [hinner, ← window_apply_basis L v]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by ring

theorem window_tensor (W : MatchedWindow X c R η) (θ : Probe4) (y : E4) :
    ∃ A : Tensor, A.IsSymm ∧ A.trace = W.divergence θ y ∧
      ∀ v : E4, quad A v = W.strain θ y v := by
  let B (i j : Fin 4) (x : D4) : ℝ :=
    W.u x i * grad θ (W.z x - y) (gridBasis j)
  let T (i j : Fin 4) (x : D4) : ℝ := B i j x + B j i x
  let A : Tensor := Matrix.of fun i j => -(∑ x ∈ W.labels, T i j x)
  refine ⟨A, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm
    ext i j
    change -(∑ x ∈ W.labels, T j i x) = -(∑ x ∈ W.labels, T i j x)
    apply congrArg (fun t : ℝ => -t)
    exact Finset.sum_congr rfl fun x _ => add_comm (B j i x) (B i j x)
  · change (∑ i : Fin 4, -(∑ x ∈ W.labels, T i i x)) =
      -2 * ∑ x ∈ W.labels, grad θ (W.z x - y) (W.u x)
    rw [Finset.sum_neg_distrib, neg_mul]
    apply congrArg (fun t : ℝ => -t)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [T, B, Finset.sum_add_distrib, window_apply_basis, two_mul]
  · intro v
    let q (i j : Fin 4) (x : D4) : ℝ := v i * T i j x * v j
    calc
      quad A v = -(∑ i : Fin 4, ∑ j : Fin 4, ∑ x ∈ W.labels, q i j x) := by
        simp only [quad, A, Matrix.of_apply, q, Finset.mul_sum, Finset.sum_mul,
          mul_neg, neg_mul, Finset.sum_neg_distrib]
      _ = -(∑ x ∈ W.labels, ∑ i : Fin 4, ∑ j : Fin 4, q i j x) := by
        apply congrArg (fun t : ℝ => -t)
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      _ = W.strain θ y v := by
        rw [strain, neg_mul, Finset.mul_sum]
        apply congrArg (fun t : ℝ => -t)
        refine Finset.sum_congr rfl fun x _ => ?_
        exact window_point_quad (W.u x) v (grad θ (W.z x - y))

end MatchedWindow

end BallRigidity
