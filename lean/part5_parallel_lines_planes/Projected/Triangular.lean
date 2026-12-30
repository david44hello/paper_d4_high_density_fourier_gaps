-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# Deep holes of the unit triangular lattice
Version 1.00. Part V, §2. The two triangle centers give the only classes
at squared distance at least one third. Their difference has order three.
-/

@[expose] public section
noncomputable section
namespace Projected
open scoped InnerProductSpace

set_option autoImplicit false

/-- The same sign must be taken in both coordinates. -/
def IsTriangularHole (x y : ℝ) : Prop :=
  (∃ i j : ℤ, x - i = 1 / 3 ∧ y - j = 1 / 3) ∨
  (∃ i j : ℤ, x - i = -(1 / 3) ∧ y - j = -(1 / 3))

private def triSq (x y : ℝ) : ℝ := x ^ 2 + x * y + y ^ 2

-- Weight the three lower bounds by the barycentric coordinates. The
-- deficit from 1/3 is the squared distance to the triangle center.
private theorem triangular_center {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x + y ≤ 1) (h₀ : 1 / 3 ≤ triSq x y)
    (h₁ : 1 / 3 ≤ triSq (x - 1) y) (h₂ : 1 / 3 ≤ triSq x (y - 1)) :
    x = 1 / 3 ∧ y = 1 / 3 := by
  unfold triSq at h₀ h₁ h₂
  have h : (x - 1 / 3) ^ 2 + (y - 1 / 3) ^ 2 ≤ 0 := by
    linear_combination
      2 * (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs)) +
      2 * (mul_le_mul_of_nonneg_left h₁ hx) +
      2 * (mul_le_mul_of_nonneg_left h₂ hy) + sq_nonneg (x + y - 2 / 3)
  have he := h.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg (x - 1 / 3)) (sq_nonneg (y - 1 / 3))] at he
  simpa only [sq_eq_zero_iff, sub_eq_zero] using he

private theorem triangular_classify {x y : ℝ}
    (h : ∀ i j : ℤ, 1 / 3 ≤ triSq (x - i) (y - j)) : IsTriangularHole x y := by
  have hcell (i j : ℤ) : 1 / 3 ≤ triSq (Int.fract x - i) (Int.fract y - j) := by
    simpa only [Int.fract, Int.cast_add, sub_add_eq_sub_sub] using h (⌊x⌋ + i) (⌊y⌋ + j)
  by_cases hs : Int.fract x + Int.fract y ≤ 1
  · refine Or.inl ⟨⌊x⌋, ⌊y⌋, triangular_center (Int.fract_nonneg x) (Int.fract_nonneg y) hs
      ?_ ?_ ?_⟩
    · simpa using hcell 0 0
    · simpa using hcell 1 0
    · simpa using hcell 0 1
  -- Reflect the upper triangle through the center of the unit square.
  have href (i j : ℤ) :
      1 / 3 ≤ triSq (1 - Int.fract x - i) (1 - Int.fract y - j) := by
    refine (hcell (1 - i) (1 - j)).trans_eq ?_
    simp only [Int.cast_sub, Int.cast_one, triSq]
    ring
  obtain ⟨hx, hy⟩ := triangular_center
    (sub_nonneg.mpr (Int.fract_lt_one x).le) (sub_nonneg.mpr (Int.fract_lt_one y).le)
    (by linarith only [hs]) (by simpa using href 0 0)
    (by simpa using href 1 0) (by simpa using href 0 1)
  refine Or.inr ⟨⌊x⌋ + 1, ⌊y⌋ + 1, ?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_one]
    unfold Int.fract at hx
    linarith
  · simp only [Int.cast_add, Int.cast_one]
    unfold Int.fract at hy
    linarith

-- For integral k, k(k-1) is nonnegative. Use k = i, j, i+j.
private theorem triangular_bound (i j : ℤ) :
    1 / 3 ≤ triSq (1 / 3 - i) (1 / 3 - j) := by
  have hk (k : ℤ) : 0 ≤ (k : ℝ) * (k - 1 : ℝ) := by
    rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with h | h
    · have h' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos h' (by linarith)
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg (by linarith) (sub_nonneg.mpr h')
  have hs := hk (i + j)
  rw [Int.cast_add] at hs
  unfold triSq
  linear_combination (hk i + hk j + hs) / 2

variable {v : Pair} {x y : ℝ}

private theorem triangular_dist_sq (ha : ‖v 0‖ = 1) (hb : ‖v 1‖ = 1)
    (hab : ⟪v 0, v 1⟫_ℝ = 1 / 2) (x y : ℝ) (z : Label) :
    ‖synth v x y - shift₂ v z‖ ^ 2 = triSq (x - z.1) (y - z.2) := by
  rw [synth, shift₂, add_sub_add_comm, ← sub_smul, ← sub_smul]
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, ha, hb, hab, triSq]
  ring

/-- Both classes attain the stated minimum squared distance to the lattice. -/
theorem IsTriangularHole.isLeast (h : IsTriangularHole x y)
    (ha : ‖v 0‖ = 1) (hb : ‖v 1‖ = 1) (hab : ⟪v 0, v 1⟫_ℝ = 1 / 2) :
    IsLeast (Set.range fun z : Label => ‖synth v x y - shift₂ v z‖ ^ 2) (1 / 3) := by
  simp only [triangular_dist_sq ha hb hab]
  constructor
  · rcases h with ⟨i, j, hx, hy⟩ | ⟨i, j, hx, hy⟩ <;>
      exact ⟨(i, j), by norm_num [hx, hy, triSq]⟩
  · rintro _ ⟨⟨m, n⟩, rfl⟩
    rcases h with ⟨i, j, hx, hy⟩ | ⟨i, j, hx, hy⟩
    · refine (triangular_bound (m - i) (n - j)).trans_eq ?_
      rw [Int.cast_sub, Int.cast_sub, sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy]
      unfold triSq
      ring
    · refine (triangular_bound (i - m) (j - n)).trans_eq ?_
      rw [Int.cast_sub, Int.cast_sub, sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy]
      unfold triSq
      ring

/-- Part V, §2. In a unit frame at 60 degrees the only deep holes are
the simultaneous positive and negative thirds, modulo integer shifts. -/
theorem triangular_hole_iff (ha : ‖v 0‖ = 1) (hb : ‖v 1‖ = 1)
    (hab : ⟪v 0, v 1⟫_ℝ = 1 / 2) (x y : ℝ) :
    (∀ z : Label, 1 / 3 ≤ ‖synth v x y - shift₂ v z‖ ^ 2) ↔ IsTriangularHole x y := by
  constructor
  · intro h
    apply triangular_classify
    intro i j
    simpa only [triangular_dist_sq ha hb hab] using h (i, j)
  · exact fun h z => (h.isLeast ha hb hab).2 (Set.mem_range_self z)

/-- Class of the lower triangle center in basis coordinates modulo one. -/
def triangularHole : UnitAddCircle × UnitAddCircle := (↑(1 / 3 : ℝ), ↑(1 / 3 : ℝ))

private theorem triangular_mod_iff (x y t : ℝ) :
    (∃ i j : ℤ, x - i = t ∧ y - j = t) ↔
      ((x : UnitAddCircle), (y : UnitAddCircle)) = (↑t, ↑t) := by
  have hc (u : ℝ) : (u : UnitAddCircle) = ↑t ↔ ∃ k : ℤ, u - k = t := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
    exact exists_congr fun k => by constructor <;> intro <;> linarith
  simp only [Prod.ext_iff, hc]
  constructor
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩

/-- The two representatives on the coordinate torus. -/
theorem isTriangularHole_iff (x y : ℝ) :
    IsTriangularHole x y ↔
      ((x : UnitAddCircle), (y : UnitAddCircle)) = triangularHole ∨
      ((x : UnitAddCircle), (y : UnitAddCircle)) = -triangularHole :=
  or_congr (triangular_mod_iff x y (1 / 3)) (triangular_mod_iff x y (-(1 / 3)))

/-- The difference of the two hole classes has exact order three. -/
theorem triangularHole_sub_neg_order : addOrderOf (triangularHole - -triangularHole) = 3 := by
  have h : addOrderOf ((2 / 3 : ℝ) : UnitAddCircle) = 3 := by
    simpa using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ))
      (m := 2) (n := 3) (by decide) (by decide)
  change addOrderOf (((1 / 3 - -(1 / 3) : ℝ) : UnitAddCircle),
    ((1 / 3 - -(1 / 3) : ℝ) : UnitAddCircle)) = 3
  rw [show (1 / 3 - -(1 / 3) : ℝ) = 2 / 3 by norm_num, Prod.addOrderOf_mk, h]
  decide

end Projected
