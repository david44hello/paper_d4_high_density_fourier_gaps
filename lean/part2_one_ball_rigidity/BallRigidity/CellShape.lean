-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellFit
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem cell_shape {e η : ℝ} {P : Set E4} (ch : ConcreteChart e η P) (he : 0 ≤ e)
    (he' : e ≤ 1/50000) {v : E4} (hv : v ∈ D4) (t : Fin 3) :
    ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (p : E4), ∀ i (σ : Bool),
      ‖ch.map (v + orbitVertex t i σ) -
        (p + (if σ then (1:ℝ) else -1) • O (gridBasis i))‖ ≤ 21 * e := by
  let x : Fin 4 → Bool → E4 := fun i σ => v + orbitVertex t i σ
  refine FourierGaps.fit_cell he he' (fun i σ => ch.map (x i σ)) ?_ ?_
  · intro i
    have hdiff : x i true - x i false =
        (orbitVertex t i true - orbitCenter t) -
          (orbitVertex t i false - orbitCenter t) := by
      unfold x
      abel
    have hlen : ‖x i true - x i false‖ = 2 := by
      rw [hdiff, orbitVertex_sub_center, orbitVertex_sub_center, ← sub_smul,
        norm_smul, Real.norm_eq_abs, (orbitAxis_orthonormal t).1 i]
      norm_num
    have hlo := ch.inv_lip (x i true) (x i false)
    have hhi := lipschitzWith_iff_norm_sub_le.mp ch.lip (x i true) (x i false)
    have hcoe : ((11 / 10 : NNReal) : ℝ) = 11 / 10 := by norm_num
    rw [hlen] at hlo
    rw [hcoe, hlen] at hhi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    constructor <;> linarith only [hlo, hhi]
  · intro i j hij σ τ
    have hr := orbitVertex_diff_mem_root t hij σ τ
    have hi : x i σ ∈ D4 := d4_add_mem hv (orbitVertex_mem_D4 t i σ)
    have hbase := d4_sub_mem hi (mem_d4Shell_iff.mp hr).1
    have hj : x i σ - (orbitVertex t i σ - orbitVertex t j τ) = x j τ := by
      unfold x
      abel
    have hedge := ch.root_edge_bound _ hbase _ hr
    rw [sub_add_cancel, hj] at hedge
    exact hedge

end BallRigidity
