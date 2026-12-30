-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleWindow
public import BallRigidity.SampleResidual

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

namespace MatchedWindow

theorem atLabel_good {X : Config} {c : E4} {R η C s T : ℝ} (W : MatchedWindow X c R η)
    (hu : X.UnitGap) (hc : 0 < C) (hw : W.Bounded C) (hr : 1 ≤ R)
    (he : 0 ≤ η) (a : D4) (ha : dist a.val c < R/2)
    (hs : 1 ≤ s) (hst : s ≤ T) :
    (W.atLabel a).Good s (C*(η^2 + (T/R)^8)) ∧
      (W.atLabel a).firstMoment s ≤ C*η := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  have hdist : dist a.val c ≤ 5*R/8 := by linarith only [ha, hr]
  have hdisp (x : D4) (hx : x ∈ W.labels) : ‖(W.atLabel a).u x‖ ≤ η := by
    rw [W.atLabel_u]
    exact W.u_le x hx
  have hsum (f : D4 → ℝ) (b : ℝ) (hb : 0 ≤ b)
      (hf : ∀ x ∈ W.labels, f x ≤ b) :
      (∑ x ∈ W.labels, f x * spatialWeight s (W.z x - a.val)) ≤ C * b := by
    rw [mul_comm C b]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.mass a.val s hs) hb)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (hf x hx) (weight_nonneg hs0 _)
  have henergy : (W.atLabel a).energy s ≤ C * η^2 :=
    hsum (fun x => ‖(W.atLabel a).u x‖^2) (η^2) (sq_nonneg η)
      (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hdisp x hx) 2)
  have hpow : (s/R)^8 ≤ (T/R)^8 :=
    pow_le_pow_left₀ (div_nonneg hs0.le hr0)
      (div_le_div_of_nonneg_right hst hr0) 8
  constructor
  · refine Sample.good_of_tail (W.atLabel a) hs (henergy.trans ?_)
      X hu a.val W.site (fun _ _ => rfl) ?_
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le
    · intro f A hA hf
      obtain ⟨hfs, hft⟩ := hw.tail a.val hdist s hs f A hA hf
      refine ⟨hfs, hft.trans ?_⟩
      rw [mul_assoc A C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hpow.trans (le_add_of_nonneg_left (sq_nonneg η))) hc.le) hA
  · exact hsum (fun x => ‖(W.atLabel a).u x‖) η he hdisp

end MatchedWindow

end BallRigidity

end

end
