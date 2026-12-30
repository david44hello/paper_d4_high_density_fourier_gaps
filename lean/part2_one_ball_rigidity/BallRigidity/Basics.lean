-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

theorem RegularAt.mono {X : Config} {i : X.Site} {e e' : ℝ}
    (h : RegularAt X e i) (he : e ≤ e') : RegularAt X e' i := by
  obtain ⟨hmin, F, hc, hi, hmax⟩ := h
  exact ⟨fun j hj => (sub_le_sub_left he 2).trans (hmin j hj), F, hc, hi,
    fun j hj => (hmax j hj).trans (by linarith)⟩

theorem Regular.mono {X : Config} {e e' : ℝ} (h : Regular X e) (he : e ≤ e') :
    Regular X e' := fun i => (h i).mono he

theorem RegularAt.translate_iff (X : Config) (t : E4) (e : ℝ) (i : X.Site) :
    RegularAt (X.translate t) e i ↔ RegularAt X e i := by
  simp only [RegularAt, Config.translate, dist_add_right]
  rfl

theorem Window.translate_iff (X : Config) (t : E4) (e r : ℝ) (x : E4) :
    Window (X.translate t) e r (x + t) ↔ Window X e r x := by
  unfold Window
  change (∀ i : X.Site, dist (X.pos i + t) (x + t) < r →
    RegularAt (X.translate t) e i) ↔ _
  simp only [dist_add_right, RegularAt.translate_iff]

theorem SepWindow.translate_iff (X : Config) (t : E4) (b r : ℝ) (x : E4) :
    SepWindow (X.translate t) b r (x + t) ↔ SepWindow X b r x := by
  simp only [SepWindow, Config.translate, dist_add_right]

theorem Window.weaken {X : Config} {x y : E4} {e f r s : ℝ}
    (h : Window X e r x) (he : e ≤ f) (hr : dist y x + s ≤ r) :
    Window X f s y := by
  intro i hi
  exact (h i (by linarith [dist_triangle (X.pos i) y x])).mono he

theorem SepWindow.weaken {X : Config} {x y : E4} {b c r s : ℝ}
    (h : SepWindow X b r x) (hb : b ≤ c) (hr : dist y x + s ≤ r) :
    SepWindow X c s y := by
  intro i j hij hi hj
  exact (sub_le_sub_left hb _).trans (h i j hij
    (by linarith [dist_triangle (X.pos i) y x]) (by linarith [dist_triangle (X.pos j) y x]))

theorem Near.weaken {P Q : Config → Prop} (h : Near P) (hq : ∀ X, Q X → P X) :
    Near Q := by
  intro ε hε
  obtain ⟨d, hd, H⟩ := h ε hε
  exact ⟨d, hd, fun δ hδ hδd hδ1 X hx => H δ hδ hδd hδ1 X (hq X hx)⟩

theorem Sharp.weaken {P Q : Config → Prop} (h : Sharp P) (hq : ∀ X, P X → Q X) :
    Sharp Q := by
  intro c hc d hd
  obtain ⟨δ, X, hδ, hδd, hδ1, hlat, hp, hg, hbad⟩ := h c hc d hd
  exact ⟨δ, X, hδ, hδd, hδ1, hlat, hq X hp, hg, hbad⟩

theorem Tested.translate_iff (X : Config) (t : E4) (e r b R : ℝ) (x : E4) :
    Tested (X.translate t) e r b R (x + t) ↔ Tested X e r b R x :=
  or_congr (Window.translate_iff ..) (SepWindow.translate_iff ..)

theorem rigid_untranslate {X : Config} {t : E4} (h : (X.translate t).Rigid) : X.Rigid := by
  change ∃ (g : E4 ≃ᵢ E4) (f : X.Site ≃ D4), ∀ i, X.pos i + t = g (f i : E4) at h
  obtain ⟨g, f, hf⟩ := h
  refine ⟨g.trans (IsometryEquiv.addRight (-t)), f, fun i => ?_⟩
  change X.pos i = g (f i : E4) + -t
  rw [← hf]
  abel

end BallRigidity
