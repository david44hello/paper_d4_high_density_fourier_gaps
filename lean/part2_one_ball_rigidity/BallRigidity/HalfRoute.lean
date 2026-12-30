-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Alignment
public import BallRigidity.Reconstruct

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Fixed-frame form of the half-space problem. The regularity threshold is
one after passage to the smaller tolerance in the alignment argument. -/
def AlignedRigidity : Prop :=
  ∀ (X : Config) (n : E4) (g : E4 ≃ᵢ E4), X.TranslationBounded → X.UnitGap →
    ‖n‖ = 1 → Forward X n 1 → Aligned X n g → X.Rigid

theorem half_from_alignment (hk : DLMK_Kissing24) (hi : Improves) (ha : AlignedRigidity) :
    ∃ e : ℝ, 0 < e ∧ HalfSpace e := by
  obtain ⟨e, he, he1, hl⟩ := sharp_local hk
  refine ⟨e, he, ?_⟩
  intro X ht hu v hv hw
  obtain ⟨g, hg⟩ := aligned_of_improvement hi he he1 hl hu hv hw
  exact ha X v g ht hu hv (fun i h => (hw i h).mono he1) hg

end BallRigidity
