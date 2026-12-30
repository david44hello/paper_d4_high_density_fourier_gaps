-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation

/-!
# The scalar covering estimate for plane sections of area at most one
Version 1.00. Part V, §§2–3. Chords in the two variables give a single bound
on the full interval of squared areas from 3/4 to 1.
-/

@[expose] public section
namespace Projected

/- The partial fractions have positive coefficients. Use the chords of
`1 / (1 + c)` and `1 / (1 - c)` between zero and one half. -/
private theorem small_area_partial_fractions {u c D : ℝ}
    (hu : 3 / 4 ≤ u) (hc : 0 ≤ c) (hc₂ : c ^ 2 = 1 - u) (hD : 1 ≤ D) :
    1 / (2 * (1 + c)) + D / (4 * u) ≤ 1 / 2 + D / 4 - (2 - D) / 6 * c := by
  have hc₁ : c ≤ 1 / 2 := by nlinarith only [hu, hc₂, sq_nonneg (c - 1 / 2)]
  have hp : 0 < 1 + c := by positivity
  have hm : 0 < 1 - c := by linarith
  have hprod := mul_nonneg hc (sub_nonneg.mpr hc₁)
  have hplus : 1 / (1 + c) ≤ 1 - 2 * c / 3 := by
    rw [div_le_iff₀ hp]
    linarith only [hprod]
  have hminus : 1 / (1 - c) ≤ 1 + 2 * c := by
    rw [div_le_iff₀ hm]
    linarith only [hprod]
  have hDpos : 0 < D := by linarith
  calc
    _ = (D + 4) / 8 * (1 / (1 + c)) + D / 8 * (1 / (1 - c)) := by
      rw [show u = (1 + c) * (1 - c) by linarith only [hc₂]]
      field_simp
      ring
    _ ≤ (D + 4) / 8 * (1 - 2 * c / 3) + D / 8 * (1 + 2 * c) := by gcongr
    _ = _ := by ring

/- The chord of the reciprocal term between 1 and 1 + √3/2. -/
private theorem small_area_reciprocal_chord {D : ℝ}
    (hD₀ : 1 ≤ D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2) :
    1 / (16 * D) ≤ (1 - (4 - 2 * Real.sqrt 3) * (D - 1)) / 16 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : 0 ≤ 4 - 2 * Real.sqrt 3 := by nlinarith only [hs]
  have hb : 0 ≤ 1 - (4 - 2 * Real.sqrt 3) * D := by
    linarith only [hs, mul_le_mul_of_nonneg_left hD₁ ha]
  have hDpos : 0 < D := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_nonneg (sub_nonneg.mpr hD₀) hb]

/-- The covering estimate and rigidity for a nonnegative parameter with `c² = 1 - u`.
The two chord bounds leave respective losses `(2 - D)c/6` and `√3 (D_* - D)/8`. -/
theorem small_area_covering {u c D : ℝ}
    (hu : 3 / 4 ≤ u) (hc : 0 ≤ c) (hc₂ : c ^ 2 = 1 - u)
    (hD₀ : 1 ≤ D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2) :
    1 / (2 * (1 + c)) + D / (4 * u) + 1 / (16 * D) ≤ 1 ∧
    (1 / (2 * (1 + c)) + D / (4 * u) + 1 / (16 * D) = 1 →
      u = 1 ∧ D = 1 + Real.sqrt 3 / 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hbound :
      1 / (2 * (1 + c)) + D / (4 * u) + 1 / (16 * D) +
        (2 - D) / 6 * c + Real.sqrt 3 / 8 * (1 + Real.sqrt 3 / 2 - D) ≤ 1 := by
    linarith only [hs, small_area_partial_fractions hu hc hc₂ hD₀,
      small_area_reciprocal_chord hD₀ hD₁]
  have ha : 0 < (2 - D) / 6 := by
    have hs₂ : Real.sqrt 3 < 2 := by nlinarith only [hs]
    linarith only [hs₂, hD₁]
  have hb : 0 < Real.sqrt 3 / 8 := by positivity
  have h₁ := mul_nonneg ha.le hc
  have h₂ := mul_nonneg hb.le (sub_nonneg.mpr hD₁)
  refine ⟨by linarith only [hbound, h₁, h₂], fun he => ?_⟩
  have hc0 : c = 0 := by
    by_contra h
    linarith only [hbound, he, h₂, mul_pos ha (lt_of_le_of_ne hc (Ne.symm h))]
  refine ⟨by rw [hc0] at hc₂; linarith only [hc₂], ?_⟩
  by_contra h
  linarith only [hbound, he, h₁, mul_pos hb (sub_pos.mpr (lt_of_le_of_ne hD₁ h))]

/-- Part V, (12), for squared area at most one. -/
theorem small_area_covering_le {u D : ℝ} (hu₀ : 3 / 4 ≤ u) (hu₁ : u ≤ 1)
    (hD₀ : 1 ≤ D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2) :
    1 / (2 * (1 + Real.sqrt (1 - u))) + D / (4 * u) + 1 / (16 * D) ≤ 1 :=
  (small_area_covering hu₀ (Real.sqrt_nonneg _) (Real.sq_sqrt (sub_nonneg.mpr hu₁)) hD₀ hD₁).1

/-- Exactly one point of the closed rectangle attains equality. -/
theorem small_area_covering_eq_iff {u D : ℝ} (hu₀ : 3 / 4 ≤ u) (hu₁ : u ≤ 1)
    (hD₀ : 1 ≤ D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2) :
    1 / (2 * (1 + Real.sqrt (1 - u))) + D / (4 * u) + 1 / (16 * D) = 1 ↔
      u = 1 ∧ D = 1 + Real.sqrt 3 / 2 := by
  refine ⟨(small_area_covering hu₀ (Real.sqrt_nonneg _)
    (Real.sq_sqrt (sub_nonneg.mpr hu₁)) hD₀ hD₁).2, ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [sub_self, Real.sqrt_zero]
  field_simp
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Part V, (8), including the triangular endpoint `u = 3/4` even at maximal `D`. -/
theorem small_area_covering_lt {u D : ℝ} (hu₀ : 3 / 4 ≤ u) (hu₁ : u < 1)
    (hD₀ : 1 ≤ D) (hD₁ : D ≤ 1 + Real.sqrt 3 / 2) :
    1 / (2 * (1 + Real.sqrt (1 - u))) + D / (4 * u) + 1 / (16 * D) < 1 := by
  refine lt_of_le_of_ne (small_area_covering_le hu₀ hu₁.le hD₀ hD₁) fun he => ?_
  exact hu₁.ne ((small_area_covering_eq_iff hu₀ hu₁.le hD₀ hD₁).mp he).1

end Projected
