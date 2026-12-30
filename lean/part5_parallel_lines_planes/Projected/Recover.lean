-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Coordinates
public import Projected.FiberRows

/-!
# Recovering the row normal from two frequencies
Version 1.00. Part IV §10 uses the order of the two points to orient the normal.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

/-- The difference gives the direction. The distance from the origin to the line
through the points gives the axial step, which determines the scale at density `q`. -/
def normalOf (q : ℝ) (w₁ w₂ : E4) : E4 :=
  let v := ‖w₂ - w₁‖⁻¹ • (w₂ - w₁)
  (q / ‖w₁ - ⟪v, w₁⟫_ℝ • v‖) • v

variable {w₁ w₂ : E4}

theorem continuousAt_normalOf (q : ℝ) (hne : w₁ ≠ w₂)
    (hden : let v := ‖w₂ - w₁‖⁻¹ • (w₂ - w₁)
            ‖w₁ - ⟪v, w₁⟫_ℝ • v‖ ≠ 0) :
    ContinuousAt (fun p : E4 × E4 => normalOf q p.1 p.2) (w₁, w₂) := by
  let d (p : E4 × E4) := p.2 - p.1
  let v (p : E4 × E4) := ‖d p‖⁻¹ • d p
  have hw : ContinuousAt Prod.fst (w₁, w₂) := continuous_fst.continuousAt
  have hd : ContinuousAt d (w₁, w₂) := continuous_snd.continuousAt.sub hw
  have hn : ‖d (w₁, w₂)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hv : ContinuousAt v (w₁, w₂) := (hd.norm.inv₀ hn).smul hd
  have hp := (hw.sub ((hv.inner (𝕜 := ℝ) hw).smul hv)).norm
  have hq : ContinuousAt (fun _ : E4 × E4 => q) (w₁, w₂) := continuousAt_const
  exact (hq.div hp hden).smul hv

namespace Axes
variable {a u : Pair} {α k q : ℝ}
variable (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (hw₁ : horizontal a w₁) (hw₂ : horizontal a w₂)
    (heq : ⟪u 0, w₁⟫_ℝ = ⟪u 0, w₂⟫_ℝ)
include hu ha hw₁ hw₂ heq

private theorem direction_of_lt (hlt : ⟪u 1, w₁⟫_ℝ < ⟪u 1, w₂⟫_ℝ) :
    ‖w₂ - w₁‖⁻¹ • (w₂ - w₁) = u 1 := by
  have hd : horizontal a (w₂ - w₁) := fun i => by
    rw [inner_sub_right, hw₂ i, hw₁ i, sub_self]
  have h := hu.eq_sum_hcoords ha hd
  simp only [Fin.sum_univ_two, hcoords, inner_sub_right, heq, sub_self, zero_smul, zero_add] at h
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), hu.1.norm_eq_one,
    mul_one, inv_smul_smul₀ (sub_pos.mpr hlt).ne']

private theorem direction_eq_or_neg (hne : w₁ ≠ w₂) :
    ‖w₂ - w₁‖⁻¹ • (w₂ - w₁) = u 1 ∨ ‖w₂ - w₁‖⁻¹ • (w₂ - w₁) = -u 1 := by
  rcases lt_trichotomy ⟪u 1, w₁⟫_ℝ ⟪u 1, w₂⟫_ℝ with h | h | h
  · exact Or.inl (hu.direction_of_lt ha hw₁ hw₂ heq h)
  · apply (hne (hu.hcoords_injOn ha hw₁ hw₂ ?_)).elim
    funext i
    fin_cases i
    · exact heq
    · exact h
  · right
    rw [← neg_sub w₁ w₂, norm_neg, smul_neg, hu.direction_of_lt ha hw₂ hw₁ heq.symm h]

/-- Removing the component along the line leaves exactly the first coordinate
times the first axis, for either orientation of the line. -/
theorem normalOf_denominator (hne : w₁ ≠ w₂) (hα : |⟪u 0, w₁⟫_ℝ| = α) :
    let v := ‖w₂ - w₁‖⁻¹ • (w₂ - w₁)
    ‖w₁ - ⟪v, w₁⟫_ℝ • v‖ = α := by
  have h := hu.eq_sum_hcoords ha hw₁
  simp only [Fin.sum_univ_two, hcoords] at h
  dsimp only
  rcases hu.direction_eq_or_neg ha hw₁ hw₂ heq hne with hv | hv <;>
    simp only [hv, inner_neg_left, neg_smul, smul_neg, neg_neg, sub_eq_iff_eq_add.mpr h,
      norm_smul, Real.norm_eq_abs, hu.1.norm_eq_one, mul_one, hα]

variable (hα : |⟪u 0, w₁⟫_ℝ| = α) (hpos : 0 < α) (hq : q = α * k)
include hα hpos hq

private theorem normalOf_scale (hne : w₁ ≠ w₂) :
    normalOf q w₁ w₂ = k • (‖w₂ - w₁‖⁻¹ • (w₂ - w₁)) := by
  have hd := hu.normalOf_denominator ha hw₁ hw₂ heq hne hα
  dsimp only [normalOf] at hd ⊢
  rw [hd, hq, mul_div_cancel_left₀ _ hpos.ne']

theorem normalOf_eq_or_neg (hne : w₁ ≠ w₂) :
    normalOf q w₁ w₂ = k • u 1 ∨ normalOf q w₁ w₂ = -(k • u 1) := by
  rw [hu.normalOf_scale ha hw₁ hw₂ heq hα hpos hq hne]
  rcases hu.direction_eq_or_neg ha hw₁ hw₂ heq hne with hv | hv
  · exact Or.inl (by rw [hv])
  · exact Or.inr (by rw [hv, smul_neg])

theorem normalOf_eq_of_lt (hlt : ⟪u 1, w₁⟫_ℝ < ⟪u 1, w₂⟫_ℝ) :
    normalOf q w₁ w₂ = k • u 1 := by
  have hne : w₁ ≠ w₂ := fun h => hlt.ne (congrArg (fun w => ⟪u 1, w⟫_ℝ) h)
  rw [hu.normalOf_scale ha hw₁ hw₂ heq hα hpos hq hne, hu.direction_of_lt ha hw₁ hw₂ heq hlt]

/-- One radius works for both points. The perturbed points can be anywhere in
the ambient space, so the estimate applies across fibers with different axes. -/
theorem normalOf_stable (hlt : ⟪u 1, w₁⟫_ℝ < ⟪u 1, w₂⟫_ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x y : E4, dist x w₁ < ε → dist y w₂ < ε →
      dist (normalOf q x y) (k • u 1) < δ := by
  have hne : w₁ ≠ w₂ := fun h => hlt.ne (congrArg (fun w => ⟪u 1, w⟫_ℝ) h)
  have hd := hu.normalOf_denominator ha hw₁ hw₂ heq hne hα
  have hc := continuousAt_normalOf q hne (ne_of_eq_of_ne hd hpos.ne')
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨ε, hε, fun x y hx hy => ?_⟩
  rw [← hu.normalOf_eq_of_lt ha hw₁ hw₂ heq hα hpos hq hlt]
  exact h (x := (x, y)) (by rw [Prod.dist_eq]; exact max_lt hx hy)

end Axes
end Projected
