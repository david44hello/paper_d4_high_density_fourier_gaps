-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.WindowData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

namespace MatchedWindow

variable {X : Config} {c : E4} {R η C S D : ℝ}

theorem bounded_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Config} {c : E4} {R η : ℝ}
      (W : MatchedWindow X c R η), X.UnitGap → 1 ≤ R → W.Bounded C := by
  obtain ⟨B, hB, htails⟩ := uniform_tails
  refine ⟨B, hB, ?_⟩
  intro X c R η W hX hR
  refine ⟨?_, ?_, ?_⟩
  · intro y s hs
    obtain ⟨hsum, hmass, _⟩ := htails X hX y s hs
    have h := (hsum.sum_le_tsum (W.labels.image W.site)
      (fun i _ => weight_nonneg (zero_lt_one.trans_le hs) (X.pos i - y))).trans hmass
    rw [Finset.sum_image W.injective] at h
    exact h
  · intro y hy s hs f A hA hf
    have hfar (i : X.Site) (hi : i ∉ W.labels.image W.site) :
        R / 32 ≤ ‖X.pos i - y‖ := by
      have hout : 11 * R / 16 ≤ dist (X.pos i) c :=
        le_of_not_gt fun h => hi (W.covered i h)
      rw [← dist_eq_norm]
      linarith only [hR, hy, hout, dist_triangle (X.pos i) y c]
    have h := (htails X hX y s hs).2.2 R hR
      (W.labels.image W.site) hfar f A hA hf
    rw [Finset.sum_image W.injective] at h
    exact h
  · intro y hy s hs f A hA hf
    have hfar (x : D4) (hx : x ∉ W.labels) :
        R / 32 ≤ ‖x.val - y‖ := by
      have hout : 3 * R / 4 ≤ dist x.val c :=
        le_of_not_gt fun h => hx ((W.label_mem x).mpr h)
      rw [← dist_eq_norm]
      linarith only [hR, hy, hout, dist_triangle x.val y c]
    exact (htails checkerboard checkerboard_gap y s hs).2.2 R hR
      W.labels hfar f A hA hf

end MatchedWindow

end BallRigidity
