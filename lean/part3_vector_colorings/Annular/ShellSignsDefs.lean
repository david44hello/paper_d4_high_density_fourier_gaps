-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Lift

/-!
# Dilated profiles and iterated checkerboard sums

The dilation parameter acts on squared lengths. The three nontrivial
classes receive weight one third, already included in the definition of J.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality

def dilate (g : Profiles) (s : ℝ) : Profiles :=
  ⟨fun t => g.direct (s * t), fun t => s ^ (-4 : ℤ) * g.dual (t / s)⟩

/-- Summability of each row and each outer series, together with the
checkerboard identity for a single pair of profiles. -/
structure ShellSums (g : Profiles) : Prop where
  f_sum : Summable fun x : D4 => F g (‖x.val‖ ^ 2)
  j_sum : Summable fun x : other => J g (‖x.val‖ ^ 2)
  v_sum : Summable fun x : D4 => vertical g x.val
  r_sum : Summable fun x : other => remaining g x.val
  f_row : ∀ x : D4, Summable fun v : D4 => g.direct (‖x.val‖ ^ 2 + ‖v.val‖ ^ 2)
  j_row : ∀ x : other, Summable fun v : other => g.direct (‖x.val‖ ^ 2 + ‖v.val‖ ^ 2)
  v_row : ∀ x : D4, Summable fun v : D4 => g.dual (‖x.val‖ ^ 2 + ‖v.val‖ ^ 2)
  r_row : ∀ x : other, Summable fun v : other => g.dual (‖x.val‖ ^ 2 + ‖v.val‖ ^ 2)
  identity : (∑' x : D4, F g (‖x.val‖ ^ 2)) + (∑' x : other, J g (‖x.val‖ ^ 2)) =
    (∑' x : D4, vertical g x.val) + (∑' x : other, remaining g x.val) / 3

/-- The family of identities for positive dilation parameters. -/
def DilatedShellSums (g : Profiles) : Prop :=
  ∀ s : ℝ, 0 < s → ShellSums (dilate g s)

end Annular
