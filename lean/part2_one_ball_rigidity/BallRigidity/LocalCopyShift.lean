-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detection

@[expose] public section
noncomputable section

namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

set_option autoImplicit false

theorem shift_copy {X Y : Config} {d R : ℝ} (h : LocalCopy X Y d R)
    (t : E4) : LocalCopy (X.translate (-t)) (Y.translate (-(d • t))) d (R - ‖d • t‖) := by
  unfold LocalCopy at h ⊢
  intro f hf hzero
  have hc : Continuous (fun x : E4 => f (x - d • t)) :=
    hf.comp (continuous_id.sub continuous_const)
  have hz : ∀ x : E4, R ≤ ‖x‖ → f (x - d • t) = 0 := by
    intro x hx
    apply hzero
    exact (sub_le_sub hx (le_refl ‖d • t‖)).trans (norm_sub_norm_le x (d • t))
  simpa only [Config.translate, sub_eq_add_neg, smul_add, smul_neg] using
    h (fun x => f (x - d • t)) hc hz

theorem translate_twice {X : Config} (v w : E4) :
    (X.translate v).translate w = X.translate (v + w) := by
  have mk_eq (p q : X.Site → E4) :
      ∀ hp hq, p = q → Config.mk X.Site p hp = Config.mk X.Site q hq := by
    intro hp hq he
    subst q
    rfl
  unfold Config.translate
  apply mk_eq
  funext i
  exact add_assoc (X.pos i) v w

theorem gap_periodic_translation {X : Config} (v : E4) (h : X.Periodic) :
    (X.translate v).Periodic :=
  FourierGaps.Config.Periodic.translate h v

end BallRigidity
