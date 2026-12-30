-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Extension
public import Projected.LineLimit
public import Projected.Cardinal
public import Projected.LineFiber
public import Projected.SectionTest
public import Projected.Covering

/-!
# The gap on each transverse line
Version 1.00. Extract a single fiber by cardinal tests in reciprocal coordinates, including the closed covering endpoint.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

variable {X : Config} {b : Frame} {v p : E4} {r : ℝ}

def StripCovered (b : Frame) (v : E4) (r : ℝ) : Prop :=
  ∀ x : E4, |⟪v,x⟫_ℝ| < r → ∃ n, dist x (shift b n) < 1

/-- A bound on distance after rounding controls the open strip even
when equality holds at the endpoints. -/
theorem stripCovered_of_sq {D : ℝ} (hD : D + r^2 ≤ 1)
    (hc : ∀ x : E4, ∃ n, ‖x - shift b n‖^2 ≤ ⟪v,x⟫_ℝ^2 + D) : StripCovered b v r := by
  intro x hx
  obtain ⟨n, hn⟩ := hc x
  have hs := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hs
  exact ⟨n, by rw [dist_eq_norm]; nlinarith⟩

theorem line_gap (hg : X.UnitGap) (hn : NormalFrame v b)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hcov : StripCovered b v r) (m : Fin 3 → ℤ) :
    heightGap (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)
      (fun _ => 1) (1 / (2 * covol b)) r := by
  intro φ hc hs
  have hex (k : Fin 3) : ∃ g, Selector g (m k) := cardinal (m k)
  choose g hsel using hex
  obtain ⟨f, hfc, hf0, hfs, hfz, hF⟩ := section_test hn m g hsel φ hc
  choose n he using hf
  have ha (k : Fin 3) : IntegralOn X (b k) := by
    intro i j
    refine ⟨n i k - n j k, ?_⟩
    rw [Int.cast_sub, ← he, ← he, ← inner_sub_right, sub_sub_sub_cancel_right]
  have hsum := gap_extension (gap_recenter hg p) (Set.range (shift b))
    (by rintro _ ⟨l,rfl⟩; exact (IntegralOn.shift ha l).translate _) f hfc
    (by
      intro x hx
      obtain ⟨l, hl⟩ := hcov x (abs_lt.mpr (hs (hfs x hx)))
      exact ⟨_, ⟨l,rfl⟩, hl⟩)
    (by
      rintro _ ⟨l,rfl⟩ hl
      exact hfz l (fun he => hl (by simp [he, shift])))
  have hscaled := hsum.mul_left (covol b : ℂ)⁻¹
  rw [hf0] at hscaled
  have hcoef : (covol b : ℂ)⁻¹ * ((1/2 : ℂ) * φ 0) =
      ((1 / (2 * covol b) : ℝ) : ℂ) * φ 0 := by
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcoef] at hscaled
  have ht : HasSum (fun i : lineSites X b p m => (𝓕 φ) ⟪v, X.pos i.val - p⟫_ℝ)
      (((1 / (2 * covol b) : ℝ) : ℂ) * φ 0) := by
    refine (hasSum_subtype_iff_indicator (s := lineSites X b p m)
      (f := fun i : X.Site => (𝓕 φ) ⟪v, X.pos i - p⟫_ℝ)).mpr ?_
    refine hscaled.congr_fun ?_
    intro i'
    let i : X.Site := i'
    change (lineSites X b p m).indicator (fun j => (𝓕 φ) ⟪v,X.pos j - p⟫_ℝ) i =
      (covol b : ℂ)⁻¹ * (𝓕 f) (X.pos i + -p)
    rw [← sub_eq_add_neg, hF _ (n i) (he i)]
    have hiff : i ∈ lineSites X b p m ↔ n i = m := by
      change (∀ k, ⟪b k, X.pos i - p⟫_ℝ = (m k : ℝ)) ↔ _
      constructor
      · intro h
        exact funext fun k => Int.cast_injective (α := ℝ) ((he i k).symm.trans (h k))
      · rintro rfl
        exact he i
    by_cases hm : n i = m
    · rw [Set.indicator_of_mem (hiff.mpr hm), ite_eq_left hm]
    · rw [Set.indicator_of_notMem (mt hiff.mp hm), ite_eq_right hm]
  simpa only [one_mul] using ht

theorem comb_of_strict_cover (hg : X.UnitGap) (ht : X.TranslationBounded) (hn : NormalFrame v b)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hcov : StripCovered b v r) (hr : (1 / (2 * covol b)) / 2 < r) (m : Fin 3 → ℤ) :
    Comb (1 / (2 * covol b)) (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) := by
  have hp := LayerFrame.covol_pos hn.2.1
  exact lineSites_comb ht hn (by positivity) hr (line_gap hg hn hf hcov m)

theorem twins_of_critical_cover (hg : X.UnitGap) (ht : X.TranslationBounded) (hn : NormalFrame v b)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hcov : StripCovered b v ((1 / (2 * covol b)) / 2)) (m : Fin 3 → ℤ) :
    Twins ((1 / (2 * covol b)) / 2) (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) := by
  have hp := LayerFrame.covol_pos hn.2.1
  exact lineSites_twins ht hn (by positivity) (line_gap hg hn hf hcov m)

end Projected
