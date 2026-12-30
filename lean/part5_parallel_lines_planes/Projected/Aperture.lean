-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.BoxArc
public import Projected.PlaneBasis
public import Projected.TripleProduct

/-!
# Transverse spectral widths
Version 1.10. Part IV, Section 10, (7). Rounding along each lattice row
bounds the distance of the other coordinate from a half-integer.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

set_option autoImplicit false

variable {u v : E4} {R D x y S d : ℝ}

/-- Round the second coordinate to the nearest integer, then minimize along
that row. This bounds the squared lattice distance from above, with Gram
determinant `D` equal to the squared area. -/
theorem Box.gap_le_row (hu : 0 < ‖u‖ ^ 2)
    (hdet : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 = D)
    (h : ¬ Near₂ u v R x y) :
    R ≤ ‖u‖ ^ 2 / 4 + D / ‖u‖ ^ 2 * (y - round y) ^ 2 := by
  obtain ⟨i, hi⟩ := reduce_along_row hu hdet x (y - round y)
  rw [← norm_sq_eq_gram] at hi
  exact le_of_not_gt fun hlt => h ⟨i, round y, hi.trans_lt hlt⟩

private theorem half_arc_of_gap (hu : 1 ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 1.02)
    (hdet : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 = D) (hD : D ≤ 1)
    (hcut : 1.02 / 4 + (1 / 2 - d) ^ 2 ≤ 1 - S)
    (h : ¬ Near₂ u v (1 - S) x y) :
    ∃ k : ℤ, |y - 1 / 2 - k| ≤ d := by
  have hp := zero_lt_one.trans_le hu.1
  have hq : D / ‖u‖ ^ 2 ≤ 1 := (div_le_one hp).mpr (hD.trans hu.1)
  have hl : 1 / 2 - d ≤ |y - round y| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    have hg := Box.gap_le_row hp hdet h
    have he := mul_le_of_le_one_left (sq_nonneg (y - round y)) hq
    linarith only [hu.2, hcut, hg, he]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_sub_round y)
  rcases le_abs.mp hl with hpos | hneg
  · exact ⟨round y, abs_le.mpr (by constructor <;> linarith only [hpos, hhi])⟩
  · refine ⟨round y - 1, ?_⟩
    rw [Int.cast_sub, Int.cast_one]
    exact abs_le.mpr (by constructor <;> linarith only [hneg, hlo])

theorem BoundedArc.middleArc {f : SeqC} (h : BoundedArc (1 / 2) d f)
    (hd : d < 1 / 4) : MiddleArc f := by
  refine ⟨h.1, fun t hw => ?_⟩
  obtain ⟨k, hk⟩ := h.2 t hw
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  exact ⟨k, by constructor <;> linarith only [hl, hu, hd]⟩

variable {a : Pair} {A : Label → ℂ}

/-- Both coordinates have the same half-width about 1/2 modulo one. -/
theorem BoxGap₂.aperture (h : BoxGap₂ A (a 0) (a 1) (1 - S))
    (hA : ∃ M : ℝ, ∀ z, ‖A z‖ ≤ M)
    (hi : LinearIndependent ℝ a) (ha : area a ≤ 1)
    (h₀ : 1 ≤ ‖a 0‖ ^ 2 ∧ ‖a 0‖ ^ 2 ≤ 1.02)
    (h₁ : 1 ≤ ‖a 1‖ ^ 2 ∧ ‖a 1‖ ^ 2 ≤ 1.02)
    (hcut : 1.02 / 4 + (1 / 2 - d) ^ 2 ≤ 1 - S) (hd : d < 1 / 4) :
    SliceArcsAt (1/2) d A ∧ ArcBox A := by
  obtain ⟨M, hM⟩ := hA
  have hD : area a ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) ha
  have hdet := area_sq_det hi
  have hrev : ‖a 1‖ ^ 2 * ‖a 0‖ ^ 2 - ⟪a 1, a 0⟫_ℝ ^ 2 = area a ^ 2 := by
    rw [mul_comm, real_inner_comm]
    exact hdet
  have hrow (n : ℤ) : BoundedArc (1 / 2) d (fun i => A (i, n)) := by
    refine ⟨⟨M, fun i => hM (i, n)⟩, fun t hw => ?_⟩
    obtain ⟨y, hy⟩ := h.wave_lift_first n t hw
    exact half_arc_of_gap h₁ hrev hD hcut (x := y) (fun hn => hy hn.swap)
  have hcol (m : ℤ) : BoundedArc (1 / 2) d (fun j => A (m, j)) := by
    refine ⟨⟨M, fun j => hM (m, j)⟩, fun t hw => ?_⟩
    obtain ⟨x, hx⟩ := h.wave_lift_second m t hw
    exact half_arc_of_gap h₀ hdet hD hcut hx
  exact ⟨⟨hrow, hcol⟩,
    ⟨fun n => (hrow n).middleArc hd, fun m => (hcol m).middleArc hd⟩⟩

theorem SliceArcsAt.forget {c : ℝ} (h : SliceArcsAt c d A) : SliceArcs d A :=
  ⟨fun j => ⟨c, h.1 j⟩,fun i => ⟨c, h.2 i⟩⟩

/-- Part IV, (7) for the two initial frequency tests. -/
theorem BoxGap₂.aperture_635 (h : BoxGap₂ A (a 0) (a 1) (1 - 0.635))
    (hA : ∃ M : ℝ, ∀ z, ‖A z‖ ≤ M)
    (hi : LinearIndependent ℝ a) (ha : area a ≤ 1)
    (h₀ : 1 ≤ ‖a 0‖ ^ 2 ∧ ‖a 0‖ ^ 2 ≤ 1.02)
    (h₁ : 1 ≤ ‖a 1‖ ^ 2 ∧ ‖a 1‖ ^ 2 ≤ 1.02) :
    SliceArcs 0.17 A ∧ ArcBox A := by
  obtain ⟨h₁, h₂⟩ := h.aperture (d := 0.17) hA hi ha h₀ h₁ (by norm_num) (by norm_num)
  exact ⟨h₁.forget, h₂⟩

/-- Part IV, (7) for the test near the normal reciprocal atom. -/
theorem BoxGap₂.aperture_537 (h : BoxGap₂ A (a 0) (a 1) (1 - 0.537))
    (hA : ∃ M : ℝ, ∀ z, ‖A z‖ ≤ M)
    (hi : LinearIndependent ℝ a) (ha : area a ≤ 1)
    (h₀ : 1 ≤ ‖a 0‖ ^ 2 ∧ ‖a 0‖ ^ 2 ≤ 1.02)
    (h₁ : 1 ≤ ‖a 1‖ ^ 2 ∧ ‖a 1‖ ^ 2 ≤ 1.02) :
    SliceArcsAt (1/2) 0.045 A ∧ ArcBox A :=
  h.aperture hA hi ha h₀ h₁ (by norm_num) (by norm_num)

end Projected
