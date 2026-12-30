-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.HighLengths
public import Projected.HarmonicArc
public import Projected.LastSlice
public import Projected.TwoHarmonics

/-!
# Phase rigidity in the full line range
Version 1.00. Two harmonics suffice in small sections. The exceptional section also meets the character criterion.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierGaps.Line
open scoped InnerProductSpace Matrix

theorem small_section_threshold {u D Z : ℝ} (hu : 3/4 ≤ u)
    (hl : 1 < D) (hh : D ≤ maximumD) (hZ : Z = D/u) :
    let C := 1 - 1/(2*(1+Real.sqrt (1-u)))
    0 < Z ∧ 0 < C - 1/(4*D) ∧ Real.sqrt Z / 4 < Real.sqrt (C - 1/(4*D)) := by
  intro C
  have hu0 : 0 < u := by linarith
  have hD0 : 0 < D := by linarith
  have hz : 0 < Z := hZ.symm ▸ div_pos hD0 hu0
  have hz' : Z < 4 := by
    rw [hZ, div_lt_iff₀ hu0]
    linarith [maximumD_bounds.2]
  have hC : 1/2 ≤ C := by
    have ht : 1/(2*(1+Real.sqrt (1-u))) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.sqrt_nonneg (1-u)])
    unfold C
    linarith
  have hq : 1/(4*D) < 1/4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hp : 1/4 < C - 1/(4*D) := by linarith
  refine ⟨hz,by linarith,?_⟩
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt (by linarith : 0 ≤ C - 1/(4*D))]
  linarith

theorem saturation_width {x y z D : ℝ}
    (hx : 1 ≤ x) (hy : 3*x/4 ≤ y) (hvol : x*y*z = D)
    (hu : x*y = 3/4) (hd : D = 3/2) :
    Width₃ x y z < 1 - 1/(4*D) := by
  have hx' : x = 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ x)
    nlinarith
  have hy' : y = 3/4 := by rw [hx',one_mul] at hu; exact hu
  have hz : z = 2 := by rw [hu,hd] at hvol; linarith
  rw [hx',hy',hz,hd]
  norm_num [Width₃, min_def]

variable {a b c v : E4}

namespace Reduced

variable (h : Reduced a b c v)
include h

theorem small_section_phase (hu : ‖a‖^2 * ‖shadow a b‖^2 ≤ 47/50) :
    PhaseCriterion ![a,b,c] (1 / (2 * covol ![a,b,c])) := by
  let u := ‖a‖^2 * ‖shadow a b‖^2
  let D := covol ![a,b,c]^2
  let Z := ‖orthThird a b c‖^2
  let q := 1 / (2 * covol ![a,b,c])
  let B := 1 / (2 * (1 + Real.sqrt (1-u)))
  let C := 1-B
  have h₀ : 3/4 ≤ u := h.area_lower
  have h₁ : u ≤ 1 := by unfold u; linarith only [hu]
  have hd : 1 < D := h.determinant_bounds.1
  have hd' : D ≤ maximumD := h.determinant_bounds.2
  have hZ : Z = D/u := h.third_eq
  have hq : q^2 = 1/(4*D) := by unfold q D; ring
  have hq' : (2*q)^2 = 1/D := by rw [mul_pow,hq]; ring
  obtain ⟨hz,hp,ha⟩ := small_section_threshold h₀ hd hd' hZ
  let H := Real.sqrt Z
  let l := Real.sqrt (C - 1/(4*D))
  have hH : H ^ 2 = Z := Real.sq_sqrt hz.le
  have hl : l ^ 2 = C - 1/(4*D) := Real.sq_sqrt hp.le
  intro A hA hgap hgap'
  change BoxGap₃ A a b c (1 - q^2) at hgap
  change BoxGap₃ (fun z => A z ^ 2) a b c (1 - (2*q)^2) at hgap'
  have hb := exists_slice_rounding (c := c) (exists_frame_pair_rounding h.normal.2.1 h.unitMin h₁)
  have hfirst (t : ℝ) (hw : Wave (fun k => A (0,0,k)) t) (j : ℤ) :
      l^2 ≤ (t-j)^2 * H^2 := by
    have hh : 1-q^2 ≤ B + (t-j)^2 * Z := hgap.last_slice hb 0 0 t hw j
    rw [hl, hH]
    unfold C
    rw [hq] at hh
    linarith
  have hsecond (t : ℝ) (hw : Wave (fun k => A (0,0,k)^2) t) (j : ℤ) :
      C - 1/D ≤ (t-j)^2 * H^2 := by
    have hh : 1-(2*q)^2 ≤ B + (t-j)^2 * Z := hgap'.last_slice hb 0 0 t hw j
    rw [hH]
    unfold C
    rw [hq'] at hh
    linarith
  obtain ⟨hi,hii⟩ := harmonic_arc (A := fun n => A (0,0,n))
    (fun n => hA _) (Real.sqrt_pos.mpr hz) ha hfirst hsecond
  obtain ⟨_,he,he'⟩ := TwoHarmonics.two_harmonic_exclusion (C := C)
    h₀ hu (Real.sqrt_nonneg _) (Real.sq_sqrt (sub_nonneg.mpr h₁)) rfl hd hd'
    (hH.trans hZ) (Real.sqrt_nonneg _) hl hi hii
  have hwidth := saturation_width h.x_lower h.lifts.1 h.product_eq he he'
  rw [hq] at hgap
  exact hgap.character (norm_pos_iff.mp h.shortest.1) h.second hA hwidth

theorem phase : PhaseCriterion ![a,b,c] (1 / (2 * covol ![a,b,c])) := by
  rcases le_total (‖a‖^2 * ‖shadow a b‖^2) (47/50) with hu | hu
  · exact h.small_section_phase hu
  · exact wide_phase h.normal.2.1 h.unitMin h.shortest h.second h.least h.high (Or.inr hu)

theorem single_of_strict {X : Config} {p : E4} (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hf : ∀ i j, ∃ n : ℤ, ⟪(![a,b,c] : Frame) j, X.pos i - p⟫_ℝ = (n:ℝ))
    (hc : StrongCover ![a,b,c] v) : Single X := by
  have hp := LayerFrame.covol_pos h.normal.2.1
  obtain ⟨r,hr,hq⟩ := hc.strip hp
  exact single_of_combs hg h.normal hf (by positivity : 0 < 1 / (2 * covol ![a,b,c]))
    (by field_simp) (comb_of_strict_cover hg ht h.normal hf hr hq) h.phase

end Reduced
end Projected
