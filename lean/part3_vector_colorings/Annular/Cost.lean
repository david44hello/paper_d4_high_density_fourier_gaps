-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Boxes
public import Annular.Gram
public import Annular.Vector
public import Annular.Bochner

/-!
# From colorings to vanishing cost
Version 1.00. Integrals use only local finiteness on a compact ball. The sequence
need not attain its limiting cost and the shifts need not be discrete.
-/

@[expose] public section
noncomputable section
namespace Annular
open MeasureTheory Filter Real
open scoped Classical Topology InnerProductSpace

section Weights
variable {h : V → ℝ}
/-- Recover the cosine transform by undoing the affine change of variables. -/
theorem generalWeight_iff_kernel (h : V → ℝ) :
    GeneralWeight h ↔ ∃ μ : Measure V, IsProbabilityMeasure μ ∧ μ.map (fun y => -y) = μ ∧
      ∀ x, kernel h x = ∫ y, Real.cos (2 * π * ⟪x, y⟫_ℝ) ∂μ := by
  constructor
  · rintro ⟨μ, hp, he, hr⟩
    refine ⟨μ, hp, he, fun x => ?_⟩
    rw [kernel, hr]
    ring
  · rintro ⟨μ, hp, he, hr⟩
    refine ⟨μ, hp, he, fun x => ?_⟩
    rw [← hr, kernel]
    ring

theorem admissible_iff_generalWeight (h : V → ℝ) :
    Admissible h ↔ (∀ x, h x ∈ Set.Icc (0 : ℝ) 1) ∧ GeneralWeight h := by
  rw [admissible_iff_probability, generalWeight_iff_kernel]
  rfl

theorem Admissible.generalWeight (hh : Admissible h) : GeneralWeight h :=
  ((admissible_iff_generalWeight h).mp hh).2

/-- Constant sequences include every admissible weight for every measure. -/
theorem Admissible.limitWeight (hh : Admissible h) (η : Measure V) : LimitWeight η h :=
  ⟨hh.bounds, fun _ => h, fun _ => hh.generalWeight, ae_of_all _ fun _ => tendsto_const_nhds⟩

end Weights

theorem colorable_vanishing {A : Set V} (ha : Colorable A) : Vanishing A := by
  rcases ha with h | ⟨hc, hg⟩
  · exact vectors_vanishing h
  · exact gram_vanishing interpolate A hc hg

theorem constant_admissible : Admissible (fun _ => 1) := by
  refine (admissible_iff_probability _).2 ⟨fun x => by simp, Measure.dirac 0, inferInstance, ?_, ?_⟩
  · rw [Measure.map_dirac]
    simp
  · intro x
    simp [kernel]
    norm_num

variable {β : ℝ} {w h : V → ℝ} {η : Measure V}

lemma Window.nonneg (hw : Window β w) (x : V) : 0 ≤ w x := by
  by_cases hx : x ∈ annulus β
  · exact (hw.pos x hx).le
  · exact (hw.off x hx).ge

theorem Window.compact (hw : Window β w) : HasCompactSupport w := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : V) (√2))
  intro x hx
  apply hw.off
  intro hx'
  exact hx (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx'.2.le)

theorem Window.product (hw : Window β w) (hh : Admissible h) :
    Continuous (fun x => w x * h x) ∧ HasCompactSupport (fun x => w x * h x) :=
  ⟨hw.cont.mul hh.cont, hw.compact.mul_right⟩

lemma cost_nonneg (hw : Window β w) (hh : Admissible h) (η : Measure V) :
    0 ≤ cost w h η :=
  integral_nonneg fun x => mul_nonneg (hw.nonneg x) (hh.bounds x).1

theorem leastCost_le (hw : Window β w) (hh : Admissible h) (η : Measure V) :
    leastCost w η ≤ cost w h η := by
  refine csInf_le ⟨0, ?_⟩ ⟨h, hh, rfl⟩
  rintro s ⟨u, hu, rfl⟩
  exact cost_nonneg hw hu η

theorem leastCost_nonneg (hw : Window β w) (η : Measure V) : 0 ≤ leastCost w η := by
  refine le_csInf ⟨_, _, constant_admissible, rfl⟩ ?_
  rintro s ⟨u, hu, rfl⟩
  exact cost_nonneg hw hu η

/-- The annular criterion uses only a carrying set up to null sets. -/
theorem leastCost_zero [IsLocallyFiniteMeasure η] (hw : Window β w)
    {A : Set V} (ha : Colorable A) (hs : η (annulus β \ A) = 0) : leastCost w η = 0 := by
  obtain ⟨u, hu, ht⟩ := colorable_vanishing ha
  have hf : ∀ᵐ x ∂η, Tendsto (fun n => w x * u n x) atTop (𝓝 (0 : ℝ)) := by
    have he : ∀ᵐ x ∂η, x ∉ annulus β \ A := by
      rw [ae_iff]
      simpa
    filter_upwards [he] with x hx
    by_cases hm : x ∈ annulus β
    · have hxa : x ∈ A := by by_contra h; exact hx ⟨hm, h⟩
      simpa using (ht x hxa).const_mul (w x)
    · simp [hw.off x hm]
  have hlim : Tendsto (fun n => cost w (u n) η) atTop (𝓝 0) := by
    have he := tendsto_integral_of_dominated_convergence
      (μ := η) (F := fun n x => w x * u n x) (f := fun _ => (0 : ℝ)) w
      (fun n => (hw.cont.mul (hu n).cont).aestronglyMeasurable)
      (hw.cont.integrable_of_hasCompactSupport hw.compact)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg x) ((hu n).bounds x).1)]
        exact mul_le_of_le_one_right (hw.nonneg x) ((hu n).bounds x).2)
      hf
    simpa [cost] using he
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n =>
    leastCost_le hw (hu n) η)) (leastCost_nonneg hw η)

/-- Passing to the infimum when the cost has a negative coefficient. -/
theorem lower_by_leastCost (_hw : Window β w) (η : Measure V)
    {x y C : ℝ} (hC : 0 < C) (hall : ∀ h, Admissible h → x - C * cost w h η ≤ y) :
    x - C * leastCost w η ≤ y := by
  have he : (x - y) / C ≤ leastCost w η := by
    refine le_csInf ⟨_, _, constant_admissible, rfl⟩ ?_
    rintro s ⟨u, hu, rfl⟩
    rw [div_le_iff₀ hC]
    linarith [hall u hu]
  rw [div_le_iff₀ hC] at he
  linarith

end Annular
