-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.LocalSignal
public import Projected.LocalInverse

/-!
# Evaluation of local product tests
Version 1.00. One-coordinate reciprocals identify the two factors separately.
A product identity then treats an arbitrary test in the rectangle.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Classical Topology

set_option autoImplicit false

variable {X : Config} {D : Mixed X} {ν : E4} {r : ℝ} {A : Label → ℂ} {u : Pair}

def InWindow (x r : ℝ) (g : Test) : Prop :=
  HasCompactSupport g ∧ tsupport g ⊆ Set.Ioo (x-r) (x+r)

/-- All local factors of one coordinate are evaluated at the center.
The inverse is needed only on a neighborhood of that point. -/
theorem LocalSignal.factor (h : LocalSignal D ν (fun _ => 1) A)
    (hs : D.Short) (hd : Detects D ν) {p : E4 → ℝ} (hp : Continuous p)
    (hr : 0 < r) {L : Test → Label → ℂ}
    (hl : ∀ g, InWindow (p ν) r g → LocalSignal D ν (fun w => g (p w)) (L g))
    (g : Test) (hg : InWindow (p ν) r g) :
    ∀ z, L g z = g (p ν) * A z := by
  apply (hl g hg).value h hs hd
  intro b hb
  obtain ⟨R,χ,hR,_,hsR,_,hχ,he⟩ := exists_local_inverse g (p ν) b hb hr
  refine ⟨_,_,hl R ⟨hR,hsR⟩,?_⟩
  filter_upwards [hp.continuousAt.eventually hχ] with w hw
  exact (he _).trans hw

theorem evaluate_window (hs : D.Short) (hd : Detects D ν) (hr : 0 < r)
    (hl : ∀ g h, InWindow (hcoords u ν 0) r g → InWindow (hcoords u ν 1) r h →
      LocalSignal D ν (dualSample u g h) (D.eval u 0 g h)) :
    ∃ A, ArcBox A ∧ (∀ z, ‖A z‖ = 1) ∧
      ∀ g h, InWindow (hcoords u ν 0) r g → InWindow (hcoords u ν 1) r h →
        ∀ z, D.eval u 0 g h z = dualSample u g h ν * A z := by
  let p (w : E4) := hcoords u w 0
  let q (w : E4) := hcoords u w 1
  have hp : Continuous p := continuous_const.inner continuous_id
  have hq : Continuous q := continuous_const.inner continuous_id
  obtain ⟨f,hf,hsf,he⟩ := exists_compact_plateau (p ν) hr
  obtain ⟨k,hk,hsk,he'⟩ := exists_compact_plateau (q ν) hr
  have hf' : InWindow (p ν) r f := ⟨hf,hsf⟩
  have hk' : InWindow (q ν) r k := ⟨hk,hsk⟩
  have hep : ∀ᶠ w in 𝓝 ν, f (p w) = 1 := hp.continuousAt.eventually he
  have heq : ∀ᶠ w in 𝓝 ν, k (q w) = 1 := hq.continuousAt.eventually he'
  let A := D.eval u 0 f k
  have hA : LocalSignal D ν (fun _ => 1) A := by
    apply (hl _ _ hf' hk').congr
    filter_upwards [hep,heq] with w hw hw'
    exact show f (p w) * k (q w) = 1 by rw [hw,hw',one_mul]
  have hunit := hA.unit hs hd
  have h₁ (g : Test) (hg : InWindow (p ν) r g) :
      LocalSignal D ν (fun w => g (p w)) (D.eval u 0 g k) := by
    apply (hl _ _ hg hk').congr
    filter_upwards [heq] with w hw
    exact show g (p w) * k (q w) = g (p w) by rw [hw,mul_one]
  have h₂ (g : Test) (hg : InWindow (q ν) r g) :
      LocalSignal D ν (fun w => g (q w)) (D.eval u 0 f g) := by
    apply (hl _ _ hf' hg).congr
    filter_upwards [hep] with w hw
    exact show f (p w) * g (q w) = g (q w) by rw [hw,one_mul]
  refine ⟨A,(hA.arcs hs).2,hunit,?_⟩
  intro g h hg hh z
  have he₁ := hA.factor hs hd hp hr (L := fun g => D.eval u 0 g k) h₁ g hg z
  have he₂ := hA.factor hs hd hq hr (L := D.eval u 0 f) h₂ h hh z
  have ht := (hl _ _ hg hh).product hA (h₁ g hg) (h₂ h hh) hs hd
    (Eventually.of_forall fun _ => mul_one _) z
  apply mul_right_cancel₀ (show A z ≠ 0 from norm_ne_zero_iff.mp ((hunit z).trans_ne one_ne_zero))
  change D.eval u 0 g h z * A z = g (p ν) * h (q ν) * A z * A z
  rw [ht,he₁,he₂]
  ring

end Projected
