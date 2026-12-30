-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ProjectGap
public import Projected.ArcPair
public import Projected.Gram
public import Projected.ShortNumerics
public import Projected.LargeSections

/-!
# Induction for the transverse character
Version 1.00. Reduce spectral bounds to the successive one-dimensional character tests.
-/

@[expose] public section
noncomputable section
namespace Projected

open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

theorem freq_representative (r : ℝ) :
    ∃ s ∈ Set.Ico (0:ℝ) 1, ∀ n : ℤ, freq s n = freq r n := by
  refine ⟨r - ⌊r⌋, ⟨sub_nonneg.mpr (Int.floor_le r), by linarith [Int.lt_floor_add_one r]⟩, ?_⟩
  intro n
  have hz : 2 * Real.pi * Complex.I * ((r - ⌊r⌋ : ℝ):ℂ) * n =
      2 * Real.pi * Complex.I * r * n - (↑(⌊r⌋ * n) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [freq, freq, hz, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem Character₂.normalized {A : Label → ℂ} (h : Character₂ A) :
    ∃ r s : ℝ, r ∈ Set.Ico (0:ℝ) 1 ∧ s ∈ Set.Ico (0:ℝ) 1 ∧
      ∀ m n : ℤ, A (m,n) = A (0,0) * freq r m * freq s n := by
  obtain ⟨r,s,he⟩ := h
  obtain ⟨a,ha,ea⟩ := freq_representative r
  obtain ⟨b,hb,eb⟩ := freq_representative s
  exact ⟨a,b,ha,hb,fun m n => by rw [ea,eb]; exact he (m,n)⟩

theorem BoxGap₂.row_character {A : Label → ℂ} {a b : E4} {R : ℝ}
    (h : BoxGap₂ A a b R) (ha : a ≠ 0) (hA : ∀ z, ‖A z‖ = 1)
    (hr : ‖a‖^2/4 + ‖shadow a b‖^2/16 < R) (n : ℤ) :
    ∃ s ∈ Set.Ico (0:ℝ) 1, ∀ m : ℤ, A (n,m) = A (n,0) * freq s m := by
  have hh (t : ℝ) (hw : Wave (fun m => A (n,m)) t) (j : ℤ) : 1/4 < |t - (j:ℝ)| := by
    by_contra! he
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hs
    linarith only [hr, h.slice ha n t hw j, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖shadow a b‖)]
  have hm : MiddleArc (fun m => A (n,m)) := by
    refine ⟨⟨1, fun m => (hA _).le⟩, fun t hw => ⟨⌊t⌋, ?_, ?_⟩⟩
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))] using hh t hw ⌊t⌋
    · have hu := hh t hw (⌊t⌋ + 1)
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one t))] at hu
      linarith
  obtain ⟨s,hs,he⟩ := hm.character (fun m => hA _)
  exact ⟨s, ⟨by linarith [hs.1],by linarith [hs.2]⟩, he⟩

def Width₂ (x y : ℝ) := (x+y)/4 - 3/16 * min x y
def Width₃ (x y z : ℝ) := (x+y+z)/4 - 3/16 * min x (min y z)

theorem width₂_split {x y R : ℝ} (h : Width₂ x y < R) :
    x/4 + y/16 < R ∧ x/16 + y/4 < R := by
  unfold Width₂ at h
  constructor <;> linarith [min_le_left x y, min_le_right x y]

theorem width₃_split {x y z R : ℝ} (h : Width₃ x y z < R) :
    Width₂ y z < R - x/4 ∧ x/16 + (y+z)/4 < R := by
  unfold Width₃ at h
  unfold Width₂
  constructor <;> linarith [min_le_left x (min y z), min_le_right x (min y z)]

theorem wide_width {x y z D : ℝ} (hx : 1 ≤ x) (hy : 3*x/4 ≤ y) (hz : 3*y/4 ≤ z)
    (hprod : x*y*z = D) (hx3 : x^3 ≤ 2*D) (hl : 1/2 ≤ D)
    (hu : D ≤ 1+Real.sqrt 3/2) (hcase : D ≤ 1 ∨ 47/50 ≤ x*y) :
    Width₃ x y z < 1 - 1/(4*D) := by
  rcases le_or_gt D 1 with hd|hd
  · exact estimate10_of_le_one hprod.symm hx hy hz hx3 hl hd
  have hs := LargeSections.estimate11 hd hu hprod hx hy hz hx3 (hcase.resolve_left hd.not_ge)
  have hz' : 3/4 ≤ z := by
    by_contra! hz'
    have hy' : y < 1 := by linarith
    have hx' : x < 4/3 := by linarith
    have hxy : x*y ≤ 4/3 := by
      calc
        _ ≤ 4/3 * 1 := mul_le_mul hx'.le hy'.le (by linarith) (by norm_num)
        _ = _ := mul_one _
    nlinarith [mul_lt_mul_of_pos_left hz' (by norm_num : (0:ℝ)<4/3),
      mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ z)]
  have hm : 3/4 ≤ min x (min y z) := le_min (by linarith) (le_min (by linarith) hz')
  have he : 1/(4*D) = (1/D)/4 := by ring
  unfold Width₃
  rw [he]
  linarith only [hs,hm]

end Projected
