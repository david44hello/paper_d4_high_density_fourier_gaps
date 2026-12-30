-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Box
public import Projected.Spectrum
public import Projected.ArcPair
public import Projected.Cardinal

/-!
# From a transverse gap to the open middle box
Version 1.00. Part II, Sections 3–4. A cardinal test fixes the omitted index.
Compactness of its support lets one test a whole neighborhood of a row frequency.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line

set_option autoImplicit false

variable {A : Label → ℂ} {a b : E4} {R s c δ : ℝ}

/-- A horizontal wave lifts out of any open gap tested against a fixed compact
set of vertical frequencies. The vertical test may already have been evaluated. -/
theorem wave_lift_horizontal {u : SeqC} {G : ℝ → ℝ → Prop} {K : Set ℝ}
    (ho : IsOpen {p : ℝ × ℝ | G p.1 p.2}) (hK : IsCompact K)
    (hgap : ∀ f : Test, HasCompactSupport f →
      (∀ x ∈ tsupport f, ∀ y ∈ K, G x y) → HasSum (fun i => u i * atInt f i) 0)
    (t : ℝ) (hw : Wave u t) : ∃ y ∈ K, ¬ G t y := by
  by_contra! hall
  have hsub : ({t} : Set ℝ) ×ˢ K ⊆ {p : ℝ × ℝ | G p.1 p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x = t at hx
    subst x
    exact hall y hy
  obtain ⟨U, V, hU, _, htU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t (htU (Set.mem_singleton t))
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨f, hc, hf, hn⟩ := hw ε hε
  exact hn (hgap f hc fun x hx y hy => @hUV (x, y) ⟨hball (hf hx), hV hy⟩)

theorem isOpen_near₂ (a b : E4) (R : ℝ) :
    IsOpen {p : ℝ × ℝ | Near₂ a b R p.1 p.2} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨i, j, h⟩
  refine ⟨{q : ℝ × ℝ | ‖(q.1 - i) • a + (q.2 - j) • b‖ ^ 2 < R},
    fun _ hq => ⟨i, j, hq⟩, ?_, h⟩
  exact isOpen_lt (by fun_prop) continuous_const

/-- Selecting the second index by a cardinal test lifts every first-axis wave. -/
theorem BoxGap₂.wave_lift_first (h : BoxGap₂ A a b R) (n : ℤ) (t : ℝ)
    (hw : Wave (fun i => A (i, n)) t) : ∃ y, ¬ Near₂ a b R t y := by
  obtain ⟨g, hgc, _, hg⟩ := cardinal n
  have hgap (f : Test) (hfc : HasCompactSupport f)
      (hnear : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Near₂ a b R x y) :
      HasSum (fun i => A (i, n) * atInt f i) 0 := by
    refine (h f g hfc hgc hnear).prod_fiberwise fun i => ?_
    let F (j : ℤ) := A (i, j) * (atInt f i * atInt g j)
    have hz (j : ℤ) (hj : j ≠ n) : F j = 0 := by
      simp only [F, atInt, hg, ite_eq_right hj, mul_zero]
    simpa only [F, atInt, hg, ite_true, mul_one] using hasSum_single n hz
  obtain ⟨y, _, hy⟩ := wave_lift_horizontal (isOpen_near₂ a b R) hgc.isCompact hgap t hw
  exact ⟨y, hy⟩

theorem Near₂.swap {x y : ℝ} (h : Near₂ a b R x y) : Near₂ b a R y x := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, by rwa [add_comm]⟩

theorem BoxGap₂.swap (h : BoxGap₂ A a b R) :
    BoxGap₂ (fun z => A (z.2, z.1)) b a R := by
  intro g f hg hf hnear
  have hs := h f g hf hg fun x hx y hy => (hnear y hy x hx).swap
  refine ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hs).congr_fun ?_
  rintro ⟨j, i⟩
  change A (i, j) * (atInt g j * atInt f i) = A (i, j) * (atInt f i * atInt g j)
  rw [mul_comm (atInt g j)]

/-- A second-axis wave lifts in the original coordinate order. -/
theorem BoxGap₂.wave_lift_second (h : BoxGap₂ A a b R) (m : ℤ) (t : ℝ)
    (hw : Wave (fun j => A (m, j)) t) : ∃ x, ¬ Near₂ a b R x t := by
  obtain ⟨x, hx⟩ := h.swap.wave_lift_first m t hw
  exact ⟨x, fun hnear => hx hnear.swap⟩

/-- The lift relation and the bound can be chosen separately for each row. -/
theorem MiddleArc.of_wave_lift {u : SeqC} {P : ℝ → ℝ → Prop}
    (hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C)
    (hlift : ∀ t, Wave u t → ∃ y, P t y)
    (hmid : ∀ t y, P t y → Box.Middle t) : MiddleArc u := by
  refine ⟨hu, ?_⟩
  intro t hw
  obtain ⟨y, hy⟩ := hlift t hw
  exact ⟨⌊t⌋, hmid t y hy⟩

/-- Any two-coordinate constraint on lifted waves suffices if it implies (4). -/
theorem ArcBox.of_wave_lifts {P : ℝ → ℝ → Prop} {C : ℝ} (hA : ∀ z, ‖A z‖ ≤ C)
    (hrow : ∀ n t, Wave (fun i => A (i, n)) t → ∃ y, P t y)
    (hcol : ∀ m t, Wave (fun j => A (m, j)) t → ∃ x, P x t)
    (hbox : ∀ x y, P x y → Box.InBox x y) : ArcBox A := by
  constructor
  · intro n
    exact MiddleArc.of_wave_lift ⟨C, fun i => hA (i, n)⟩ (hrow n)
      (fun x y h => (hbox x y h).1)
  · intro m
    exact MiddleArc.of_wave_lift (P := fun y x => P x y) ⟨C, fun j => hA (m, j)⟩
      (hcol m) (fun y x h => (hbox x y h).2)

/-- The strict exclusion still applies at the upper cutoff for the label. -/
theorem Box.inBox_of_not_near₂ (hs : s ≤ Box.B c δ)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (hδ : δ ^ 2 = 1 - c ^ 2)
    (ha : 1 ≤ ‖a‖ ^ 2) (hab : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hred : |inner ℝ a b| ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 = δ ^ 2)
    {x y : ℝ} (h : ¬ Near₂ a b (1 - s) x y) : Box.InBox x y := by
  by_contra hout
  obtain ⟨i, j, hij⟩ := Box.box_exclusion hc hc' hδ ha hab hred hdet hout
  apply h
  refine ⟨i, j, ?_⟩
  rw [sub_smul, sub_smul, sub_add_sub_comm]
  exact hij.trans_le (sub_le_sub_left hs 1)

/-- Part II, (2)–(4). Every row and column has spectrum in the open middle half. -/
theorem BoxGap₂.arcBox (h : BoxGap₂ A a b (1 - s)) (hA : ∀ z, ‖A z‖ ≤ 1)
    (hs : s ≤ Box.B c δ)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (hδ : δ ^ 2 = 1 - c ^ 2)
    (ha : 1 ≤ ‖a‖ ^ 2) (hab : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2)
    (hred : |inner ℝ a b| ≤ ‖a‖ ^ 2 / 2)
    (hdet : ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 = δ ^ 2) : ArcBox A :=
  ArcBox.of_wave_lifts (P := fun x y => ¬ Near₂ a b (1 - s) x y) hA
    h.wave_lift_first h.wave_lift_second
    (fun _ _ => Box.inBox_of_not_near₂ hs hc hc' hδ ha hab hred hdet)

end Projected
