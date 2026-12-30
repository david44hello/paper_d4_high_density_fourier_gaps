-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.Gram
public import Projected.Rounding

/-!
# Equality in successive rounding
Version 1.00. Part V, §3. A consistent choice at half-integers fixes a
single possible deepest class, even in the original sheared coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace

set_option autoImplicit false

/-- Round the negative so that the residual belongs to (-1/2, 1/2]. -/
private theorem round_half (x : ℝ) :
    ∃ i : ℤ, (x - i)^2 ≤ 1/4 ∧ (1/4 ≤ (x - i)^2 → x - i = 1/2) := by
  obtain ⟨hl, hu⟩ := round_eq_iff.mp (rfl : round (-x) = round (-x))
  refine ⟨-round (-x), ?_⟩
  rw [Int.cast_neg]
  have h₁ : -(1/2 : ℝ) < x - -(round (-x) : ℝ) := by linarith only [hu]
  have h₂ : x - -(round (-x) : ℝ) ≤ 1/2 := by linarith only [hl]
  refine ⟨by linarith only [sq_le_sq' h₁.le h₂], fun h => h₂.antisymm ?_⟩
  by_contra! hlt
  linarith only [h, sq_lt_sq' h₁ hlt]

/-- For a unit direction, equality determines the lift once the remaining
vector is fixed. -/
private theorem round_unit {a : E4} (ha : ‖a‖^2 = 1) (s : ℝ) (w : E4) :
    ∃ i : ℤ, ‖(s - i) • a + w‖^2 ≤ 1/4 + ‖shadow a w‖^2 ∧
      (1/4 + ‖shadow a w‖^2 ≤ ‖(s - i) • a + w‖^2 →
        s - i = 1/2 - ⟪a,w⟫_ℝ) := by
  obtain ⟨i, hi, he⟩ := round_half (s + ⟪a,w⟫_ℝ)
  have hg := shadow_gram a ((s - i) • a + w)
  rw [ha, one_mul, one_mul, shadow_add, shadow_smul, shadow_self, smul_zero, zero_add,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, mul_one,
    sub_add_eq_add_sub] at hg
  refine ⟨i, by linarith only [hg, hi], fun h => ?_⟩
  have heq := he (by linarith only [hg, h])
  linarith only [heq]

variable {a b c : E4} {s t u s' t' u' : ℝ}

/-- Every point outside the open gap has the same representative. The
half-integer last coordinate also rules out the zero class. -/
theorem deep_representative (ha : ‖a‖^2 = 1) (hb : ‖shadow a b‖^2 = 1)
    (hz : 0 < ‖orthThird a b c‖^2) :
    ∃ s₀ t₀ : ℝ, ∀ s t u : ℝ, ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s t u →
      ∃ i j k : ℤ, s - i = s₀ ∧ t - j = t₀ ∧ u - k = 1/2 := by
  let t₀ := 1/2 - ⟪shadow a b, (1/2 : ℝ) • shadow a c⟫_ℝ
  refine ⟨1/2 - ⟪a, t₀ • b + (1/2 : ℝ) • c⟫_ℝ, t₀, ?_⟩
  intro s t u h
  obtain ⟨k, hk, ek⟩ := round_half u
  obtain ⟨j, hj, ej⟩ := round_unit hb t ((u - k) • shadow a c)
  obtain ⟨i, hi, ei⟩ := round_unit ha s ((t - j) • b + (u - k) • c)
  rw [shadow_smul, ← orthThird, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hj ej
  rw [shadow_add, shadow_smul, shadow_smul] at hi ei
  have hmin : 1/2 + ‖orthThird a b c‖^2 / 4 ≤
      ‖(s - i) • a + ((t - j) • b + (u - k) • c)‖^2 := by
    rw [← add_assoc]
    exact le_of_not_gt fun hlt => h ⟨i, j, k, hlt⟩
  -- The three upper bounds must all be attained.
  have hkz := mul_le_mul_of_nonneg_right hk hz.le
  replace ek := ek (le_of_mul_le_mul_right (by linarith only [hmin, hi, hj]) hz)
  replace ej := ej (by linarith only [hmin, hi, hkz])
  replace ei := ei (by linarith only [hmin, hj, hkz])
  rw [ek] at ej ei
  rw [ej] at ei
  exact ⟨i, j, k, ei, ej, ek⟩

/-- Deepest points at the critical bound agree modulo the lattice. -/
theorem deep_unique (ha : ‖a‖^2 = 1) (hb : ‖shadow a b‖^2 = 1)
    (hz : 0 < ‖orthThird a b c‖^2)
    (h : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s t u)
    (h' : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s' t' u') :
    ∃ i j k : ℤ, s - s' = (i : ℝ) ∧ t - t' = (j : ℝ) ∧ u - u' = (k : ℝ) := by
  obtain ⟨_, _, rep⟩ := deep_representative ha hb hz
  obtain ⟨i, j, k, hs, ht, hu⟩ := rep s t u h
  obtain ⟨i', j', k', hs', ht', hu'⟩ := rep s' t' u' h'
  refine ⟨i - i', j - j', k - k', ?_, ?_, ?_⟩ <;> rw [Int.cast_sub]
  · linarith only [hs, hs']
  · linarith only [ht, ht']
  · linarith only [hu, hu']

/-- Negation preserves the gap, so doubling a deepest point gives a lattice point. -/
theorem deep_order_two (ha : ‖a‖^2 = 1) (hb : ‖shadow a b‖^2 = 1)
    (hz : 0 < ‖orthThird a b c‖^2)
    (h : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) s t u) :
    ∃ i j k : ℤ, 2 * s = (i : ℝ) ∧ 2 * t = (j : ℝ) ∧ 2 * u = (k : ℝ) := by
  have hneg : ¬ Near₃ a b c (1/2 + ‖orthThird a b c‖^2 / 4) (-s) (-t) (-u) := by
    rintro ⟨i, j, k, hijk⟩
    apply h
    refine ⟨-i, -j, -k, ?_⟩
    simpa only [Int.cast_neg, sub_eq_add_neg, neg_neg, ← neg_add, neg_smul, norm_neg] using hijk
  simpa only [sub_neg_eq_add, ← two_mul] using deep_unique ha hb hz h hneg

end Projected
