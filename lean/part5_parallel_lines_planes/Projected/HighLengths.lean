-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.FirstRange
public import Projected.SmallArea
public import Projected.TallSection
public import Projected.SliceHeight

/-!
# Covering estimates for the extended line range
Version 1.00. The only critical widths occur at maximal determinant and a section of squared area one.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Matrix

def maximumD : ℝ := 1 + Real.sqrt 3 / 2

theorem threshold_sq : threshold^2 = maximumD := by
  unfold threshold maximumD
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem maximumD_bounds : 9/5 < maximumD ∧ maximumD < 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold maximumD
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem rectangle_bound {D : ℝ} (hl : 1 ≤ D) (hu : D ≤ maximumD) :
    2 + D + 1/(4*D) ≤ 4 ∧ (2 + D + 1/(4*D) = 4 → D = maximumD) := by
  have h := small_area_covering (u := 1) (c := 0) (by norm_num) le_rfl (by norm_num) hl hu
  constructor
  · have hr : 1/(4*D) = 4 * (1/(16*D)) := by ring
    rw [hr]
    linarith only [h.1]
  intro he
  have hr : 1/(4*D) = 4 * (1/(16*D)) := by ring
  rw [hr] at he
  exact (h.2 (by linarith)).2

/-- At the lower endpoint of a section with squared area D, successive
rounding is strictly better than the rectangular bound if D is maximal. -/
theorem at_full_area {x y D : ℝ} (hx : 1 ≤ x) (hy : 3*y/4 ≤ 1)
    (hxy : x*y = D) (hc : x^3 ≤ 2*D) (hd : D = maximumD) :
    x + y + 1 < 2+D := by
  have hlo : 9/5 < D := hd.symm ▸ maximumD_bounds.1
  have hhi : D < 2 := hd.symm ▸ maximumD_bounds.2
  have hx' : 1 < x := by
    refine hx.lt_of_ne ?_
    rintro rfl
    linarith
  have hxhi : x < 9/5 := by
    by_contra! he
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5) he 3
    linarith
  have hy' : 1 < y := by
    by_contra! he
    nlinarith
  nlinarith [mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')]

theorem middle_area_strict {u D : ℝ} (hu : 1 < u) (hud : u < D)
    (hd : D ≤ maximumD) :
    (1+u)/4 + (D/u)/4 + 1/(16*D) < 1 := by
  have h := (rectangle_bound (hu.trans hud).le hd).1
  have hi : u + D/u < 1 + D := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith : 0 < u)]
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hud)]
  rw [show 1/(16*D) = (1/(4*D))/4 by ring]
  linarith

structure Reduced (a b c v : E4) : Prop where
  normal : NormalFrame v ![a,b,c]
  unitMin : MinLength (Set.range (shift ![a,b,c])) 1
  shortest : MinLength (Set.range (shift ![a,b,c])) ‖a‖
  second : shadow a b ≠ 0
  least : ∀ w ∈ Set.range (shift ![a,b,c]), shadow a w ≠ 0 → ‖shadow a b‖ ≤ ‖shadow a w‖
  low : 1 < covol ![a,b,c]
  high : covol ![a,b,c] ≤ threshold

def StrongCover (b : Frame) (v : E4) : Prop :=
  ∃ R : ℝ, R + 1/(16*covol b^2) < 1 ∧
    ∀ w : E4, ∃ n, ‖w - shift b n‖^2 ≤ ⟪v,w⟫_ℝ^2 + R

variable {a b c v : E4}

namespace Reduced

variable (h : Reduced a b c v)
include h

theorem x_lower : 1 ≤ ‖a‖^2 :=
  one_le_pow₀ (h.unitMin.2 _ (LayerFrame.mem ![a,b,c] 0) (norm_pos_iff.mp h.shortest.1))

theorem lifts : 3*‖a‖^2/4 ≤ ‖shadow a b‖^2 ∧
    3*‖shadow a b‖^2/4 ≤ ‖orthThird a b c‖^2 :=
  lengths_bounds h.normal.2.1 h.shortest h.second h.least

theorem area_lower : 3/4 ≤ ‖a‖^2 * ‖shadow a b‖^2 := by
  nlinarith [h.lifts.1, h.x_lower]

theorem area_pos : 0 < ‖a‖^2 * ‖shadow a b‖^2 := by linarith [h.area_lower]

theorem product_eq :
    ‖a‖^2 * ‖shadow a b‖^2 * ‖orthThird a b c‖^2 = covol ![a,b,c]^2 :=
  lengths_product h.normal.2.1 (norm_pos_iff.mp h.shortest.1) h.second

theorem third_eq :
    ‖orthThird a b c‖^2 = covol ![a,b,c]^2 / (‖a‖^2 * ‖shadow a b‖^2) :=
  (eq_div_iff h.area_pos.ne').mpr ((mul_comm _ _).trans h.product_eq)

theorem determinant_bounds : 1 < covol ![a,b,c]^2 ∧ covol ![a,b,c]^2 ≤ maximumD := by
  rw [← threshold_sq]
  exact ⟨one_lt_pow₀ h.low (by decide), pow_le_pow_left₀ (by linarith [h.low]) h.high 2⟩

theorem cubic : (‖a‖^2)^3 ≤ 2 * covol ![a,b,c]^2 := by
  rw [← pow_mul]
  exact hermite_three h.normal.2.1 h.shortest

theorem strict_small (hu : ‖a‖^2 * ‖shadow a b‖^2 < 1) : StrongCover ![a,b,c] v := by
  let u := ‖a‖^2 * ‖shadow a b‖^2
  refine ⟨1/(2*(1+Real.sqrt (1-u))) + ‖orthThird a b c‖^2/4, ?_, ?_⟩
  · rw [h.third_eq, show covol ![a,b,c]^2/u/4 = covol ![a,b,c]^2/(4*u) by ring]
    exact small_area_covering_lt h.area_lower hu h.determinant_bounds.1.le h.determinant_bounds.2
  intro w
  rw [← add_assoc]
  exact exists_slice_height h.normal h.unitMin hu.le w

theorem strict_tall (hu : covol ![a,b,c]^2 < ‖a‖^2 * ‖shadow a b‖^2) :
    StrongCover ![a,b,c] v := by
  have ht := tall_section_strict h.product_eq.symm h.x_lower h.lifts.1 h.lifts.2
    h.cubic h.determinant_bounds.1 h.determinant_bounds.2 hu
  refine ⟨_, ?_, shortest_rounding h.normal h.shortest h.second⟩
  rw [show 1/(16*covol ![a,b,c]^2) = (1/(4*covol ![a,b,c]^2))/4 by ring]
  linarith

theorem strict_equal (hu : ‖a‖^2 * ‖shadow a b‖^2 = covol ![a,b,c]^2)
    (hd : covol ![a,b,c]^2 = maximumD) : StrongCover ![a,b,c] v := by
  have hz := h.third_eq
  rw [hu, div_self (by linarith [h.determinant_bounds.1] : covol ![a,b,c]^2 ≠ 0)] at hz
  have ht := at_full_area h.x_lower (h.lifts.2.trans hz.le) hu h.cubic hd
  have hr := (rectangle_bound h.determinant_bounds.1.le h.determinant_bounds.2).1
  refine ⟨_, ?_, shortest_rounding h.normal h.shortest h.second⟩
  rw [show 1/(16*covol ![a,b,c]^2) = (1/(4*covol ![a,b,c]^2))/4 by ring]
  linarith

end Reduced

theorem StrongCover.strip {d : Frame} (hd : 0 < covol d) (hc : StrongCover d v) :
    ∃ r, StripCovered d v r ∧ (1 / (2 * covol d)) / 2 < r := by
  obtain ⟨R,hr,he⟩ := hc
  have hs : ((1 / (2 * covol d)) / 2)^2 = 1/(16 * covol d^2) := by ring
  have hl : 0 < 1-R := by linarith [sq_nonneg ((1 / (2 * covol d)) / 2)]
  refine ⟨Real.sqrt (1-R),stripCovered_of_sq ?_ he, ?_⟩
  · rw [Real.sq_sqrt hl.le]; linarith
  exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by rw [hs,Real.sq_sqrt hl.le];linarith)

end Projected
