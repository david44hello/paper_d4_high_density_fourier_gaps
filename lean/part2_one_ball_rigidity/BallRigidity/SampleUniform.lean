-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleDecay
public import FourierGaps.Grid

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem uniform_directions {φ θ : Probe4} (h : ∀ w, Controlled φ θ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (P : Sample ι) {s E t : ℝ} {ψ : Probe4},
    1 ≤ s → 0 ≤ E → P.Good s E → 0 < t → t ≤ 1 → modified θ φ ψ t →
      ∀ v : E4, ‖v‖ ≤ 1 → |P.eval ψ s v| ≤ C * E := by
  have hb (i : Fin 4) : Controlled φ θ (gridBasis i) := h (gridBasis i)
  unfold Controlled at hb
  choose C hC hbound using hb
  refine ⟨∑ i : Fin 4, C i, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, ?_⟩
  intro ι P s E t ψ hs hE hP ht ht1 hm v hv
  have heval : P.eval ψ s v = ∑ i : Fin 4, v i * P.eval ψ s (gridBasis i) := by
    conv_lhs => rw [← gridBasis_sum v]
    simp only [eval, sum_inner, real_inner_smul_left, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [heval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : |v i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans hv
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans
    (hbound i P hs hE hP ht ht1 hm)

end Sample

end BallRigidity

end

end
