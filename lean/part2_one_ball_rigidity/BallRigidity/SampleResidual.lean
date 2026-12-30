-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleDecay
public import BallRigidity.SampleZero

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem good_of_tail {ι : Type} (P : Sample ι) {s E : ℝ} (hs : 1 ≤ s) (he : P.energy s ≤ E)
    (X : Config) (hu : X.UnitGap) (y : E4) (p : ι → X.Site)
    (hz : ∀ x ∈ P.F, P.z x = X.pos (p x) - y)
    (ht : ∀ (f : X.Site → ℂ) (A : ℝ), 0 ≤ A →
      (∀ i, ‖f i‖ ≤ A * spatialWeight s (X.pos i-y)) →
      Summable f ∧ ‖(∑' i, f i) - ∑ x ∈ P.F, f (p x)‖ ≤ A*E) :
    P.Good s E := by
  refine ⟨he, ?_⟩
  intro a v θ ha hb D hD hd
  let g (z : E4) : ℂ :=
    (phase v z - 1) * (((s^4 : ℝ)⁻¹ : ℂ) * (𝓕 θ) (s⁻¹ • z))
  have hg : Gap (X.translate (-y)) 0 := ((gap_zero X).mpr hu).translate (-y)
  have hsum : HasSum (fun i : X.Site => g (X.pos i - y)) 0 := by
    simp only [sub_eq_add_neg]
    exact band_sum ha hs hb hg
  have hbound (z : E4) : ‖g z‖ ≤ 2 * D * spatialWeight s z := by
    have hp : ‖phase v z - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [phase_norm, norm_one]
      norm_num
    unfold g
    rw [norm_mul, mul_assoc (2 : ℝ) D]
    exact mul_le_mul hp (decay_bound hs hd z) (norm_nonneg _) (by norm_num)
  have htail := (ht (fun i => g (X.pos i - y)) (2 * D) (by positivity)
    (fun i => hbound (X.pos i - y))).2
  have hfin : (∑ x ∈ P.F, g (P.z x)) = ∑ x ∈ P.F, g (X.pos (p x) - y) :=
    Finset.sum_congr rfl fun x hx => congrArg g (hz x hx)
  rw [hsum.tsum_eq, zero_sub, norm_neg, ← hfin] at htail
  exact htail

end Sample

end BallRigidity

end

end
