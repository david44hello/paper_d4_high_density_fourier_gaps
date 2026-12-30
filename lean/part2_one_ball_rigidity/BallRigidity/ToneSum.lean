-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem tone_norm (n : E4) (Q : E4 → ℝ) (P R s : ℝ) (z : E4) :
    ‖tone n Q P R s z‖ = |Q (loc P R z)| := by
  rw [tone, norm_mul, waveFactor_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem tone_sum {ι : Type} [Countable ι] (n : E4) {A : ℝ → ℂ} (ha : rapid A)
    (Q : E4 → ℝ) (P R : ℝ) (z : ι → E4) (b : ι → ℂ)
    (hs : Summable fun i => ‖b i‖ * |Q (loc P R (z i))|) :
    HasSum (fun i => b i * packet n A Q P R (z i))
      (∫ s in Set.Ioi (0:ℝ), A s * ∑' i, b i * tone n Q P R s (z i)) := by
  let F (i : ι) (s : ℝ) : ℂ := A s * (b i * tone n Q P R s (z i))
  have hpacket : (fun i => b i * packet n A Q P R (z i)) =
      (fun i => ∫ s in Set.Ioi (0 : ℝ), F i s) := by
    funext i
    rw [packet, superpose, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only [F, tone]
    ac_rfl
  rw [hpacket]
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F)
    (f := fun s => A s * ∑' i, b i * tone n Q P R s (z i))
    (fun i s => ‖A s‖ * (‖b i‖ * |Q (loc P R (z i))|)) ?_ ?_ ?_ ?_ ?_
  · intro i
    have ht : Continuous (fun s : ℝ => b i * tone n Q P R s (z i)) := by
      unfold tone waveFactor
      fun_prop
    exact (ha.1.mul ht).aestronglyMeasurable
  · intro i
    refine Eventually.of_forall fun s => ?_
    simp only [F, norm_mul, tone_norm, le_refl]
  · exact Eventually.of_forall fun s => hs.mul_left ‖A s‖
  · have hA : Integrable A (volume.restrict (Set.Ioi 0)) := ha.2.1
    simp only [tsum_mul_left]
    exact hA.norm.mul_const _
  · refine Eventually.of_forall fun s => ?_
    have ht : Summable (fun i => b i * tone n Q P R s (z i)) := by
      apply Summable.of_norm
      simpa only [norm_mul, tone_norm] using hs
    exact ht.hasSum.mul_left (A s)

end BallRigidity

end

end
