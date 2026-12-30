-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleWindow

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem MatchedWindow.distance_error {X : Config} {c : E4} {R η A B : ℝ}
    (W : MatchedWindow X c R η)
    (hr : 32 ≤ R) (he : η ≤ 1) (θ : Probe4)
    (recov : ∀ a : D4, dist a.val c < R / 2 →
      ∀ w : E4, ‖w‖ ≤ R → |⟪w,W.u a⟫_ℝ - W.field θ a.val w| ≤ A)
    (seg : ∀ a b : E4, dist a c < R/2 → dist b c < R/2 →
      |W.field θ b (b-a) - W.field θ a (b-a)| ≤ B)
    (a b : D4) (ha : dist a.val c < R / 2) (hb : dist b.val c < R / 2) :
    |‖W.z b - W.z a‖^2 - ‖b.val-a.val‖^2| ≤ 4*A + 2*B + 4 := by
  let w : E4 := b.val - a.val
  have hw : ‖w‖ ≤ R := by
    change ‖b.val - a.val‖ ≤ R
    rw [← dist_eq_norm]
    linarith only [ha, hb, dist_triangle_right b.val a.val c]
  have hu (x : D4) (hx : dist x.val c < R / 2) : ‖W.u x‖ ≤ 1 := by
    refine (W.u_le x ((W.label_mem x).mpr ?_)).trans he
    linarith only [hx, hr]
  have hdu : ‖W.u b - W.u a‖ ≤ 2 := by
    linarith only [norm_sub_le (W.u b) (W.u a), hu b hb, hu a ha]
  have hsq : ‖W.u b - W.u a‖^2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hdu 2
      _ = 4 := by norm_num
  have hra := abs_le.mp (recov a ha w hw)
  have hrb := abs_le.mp (recov b hb w hw)
  have hseg : |W.field θ b.val w - W.field θ a.val w| ≤ B :=
    seg a.val b.val ha hb
  have hs := abs_le.mp hseg
  have hz : W.z b - W.z a = w + (W.u b - W.u a) := by
    dsimp only [w, MatchedWindow.u]
    abel
  change |‖W.z b - W.z a‖^2 - ‖w‖^2| ≤ 4*A + 2*B + 4
  rw [hz, norm_add_sq_real, inner_sub_right]
  apply abs_le.mpr
  constructor
  · linarith only [hrb.1, hra.2, hs.1, sq_nonneg ‖W.u b - W.u a‖]
  · linarith only [hrb.2, hra.1, hs.2, hsq]

end BallRigidity
