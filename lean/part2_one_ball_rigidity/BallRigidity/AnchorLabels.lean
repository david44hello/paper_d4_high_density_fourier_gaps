-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchedWindow
public import FourierGaps.Grid

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem anchor_labels (o : D4) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : Fin 4 → Bool → D4, ∀ i (σ : Bool),
      (a i σ).val - o.val = (spatial k / 4) • ((if σ then (1:ℝ) else -1) • gridBasis i) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, spatial k / 4 = (n : ℝ) + (n : ℝ) := by
    refine ⟨(2 : ℤ) ^ (16 * k - 3), ?_⟩
    unfold spatial
    conv_lhs => rw [show 16 * k = 16 * k - 3 + 3 by omega, pow_add]
    push_cast
    ring
  obtain ⟨z, hz, he⟩ := o.property
  have hmem (i : Fin 4) (σ : Bool) :
      o.val + (spatial k / 4) • ((if σ then (1:ℝ) else -1) • gridBasis i) ∈ D4 := by
    let m : ℤ := if σ then n else -n
    have hm : spatial k / 4 * (if σ then (1:ℝ) else -1) =
        ((m + m : ℤ) : ℝ) := by
      rw [hn]
      cases σ <;> simp [m] <;> ring
    rw [smul_smul, hm]
    refine ⟨fun j => z j + (if j = i then m + m else 0), ?_, ?_⟩
    · intro j
      rw [PiLp.add_apply, hz j, Int.cast_add, PiLp.smul_apply, smul_eq_mul]
      by_cases h : j = i <;> simp [gridBasis, Matrix.one_apply, h]
    · rw [Finset.sum_add_distrib]
      apply he.add
      exact ⟨m, by simp⟩
  refine ⟨fun i σ => ⟨_, hmem i σ⟩, ?_⟩
  intro i σ
  exact add_sub_cancel_left _ _

theorem anchor_norm (i : Fin 4) (σ : Bool) :
    ‖(if σ then (1:ℝ) else -1) • gridBasis i‖ = 1 := by
  have hsq : ‖gridBasis i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [gridBasis, Matrix.one_apply]
  rw [norm_smul, ← Real.sqrt_sq (norm_nonneg (gridBasis i)), hsq, Real.sqrt_one]
  cases σ <;> simp

end BallRigidity
