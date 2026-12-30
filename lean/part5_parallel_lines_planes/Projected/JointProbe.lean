-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.WavePair
public import Projected.ColumnSupport
public import Projected.BravaisSupport
public import Projected.PhaseProbe

/-!
# The common normal selected by two tests
Version 1.00. The signals are both nonzero on the starting fiber.
Wherever they are both nonzero, an oriented normal is close to the starting one.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

set_option autoImplicit false

namespace Mixed
variable {X : Config} (D : Mixed X) {z : Label}

def Short : Prop :=
  (1 ≤ ‖D.a 0‖^2 ∧ ‖D.a 0‖^2 ≤ 1.02) ∧ (1 ≤ ‖D.a 1‖^2 ∧ ‖D.a 1‖^2 ≤ 1.02)

theorem probe_width (hs : D.Short) {u : Pair} (hu : Axes D.a u) {ν : E4}
    {ε : ℝ} {g h : Test} (hn : NearTest u ν ε g h) (hr : ProbeRadius ν ε) (p : E4) :
    SliceArcs 0.17 (D.eval u p g h) :=
  ((D.eval_gap hu p hn.1 hn.2.1 (hn.disk hu hr.high) (hn.zero hr.low)).aperture_635
    (D.eval_bound hu p g h) D.ha D.hu hs.1 hs.2).1

theorem detects_normal (G : FiberRows X (D.fiber z) D.a D.q D.M)
    (hb : ¬ Bravais X (D.fiber z) D.a) : Detects D G.normal := by
  intro δ hδ
  obtain ⟨t,s,ε,ht,hs,he,he',hr,hr',hcontrol⟩ :=
    G.choose_probes D.ha (D.flat z) hb (D.disk z) D.data hδ
  obtain ⟨p,g,h,hn,hg⟩ := G.phase_probe ht ε he
  obtain ⟨p',g',h',hn',hg'⟩ := G.phase_probe hs ε he
  have hshort : D.Short := D.short_basis z hb G
  refine ⟨_,_,D.probe_width hshort G.axes hn hr p,D.probe_width hshort G.axes hn' hr' p',
    ⟨z,hg⟩,⟨z,hg'⟩,?_⟩
  intro j hj hj'
  rcases D.fiber_cases j with hB|⟨F,hk,ha,_⟩
  · obtain ⟨x,y,hx,hy,hd⟩ := D.bravais_separation hB G.axes hn hn' hj hj'
    obtain ⟨hne,hl,_⟩ := hcontrol x y hx hy
    exact (hd.elim hne hl.not_ge).elim
  obtain ⟨v,hv,w,hw,hx⟩ := D.column_support_of_length F hk G.axes hn he' hj
  obtain ⟨v',hv',w',hw',hy⟩ := D.column_support_of_length F hk G.axes hn' he' hj'
  have h₁ := hn.2.2 v hv w hw
  have h₂ := hn'.2.2 v' hv' w' hw'
  obtain ⟨hne,hl,hd⟩ := hcontrol _ _ h₁ h₂
  refine ⟨_,hd,?_⟩
  exact FiberRows.OnColumn.saturated_pair (G := F) hx hy D.ha D.data.low ha
    (G.axes.synth_horizontal _ _) (G.axes.synth_horizontal _ _) (hr.bound h₁) (hr'.bound h₂) hne hl

end Mixed

end Projected
