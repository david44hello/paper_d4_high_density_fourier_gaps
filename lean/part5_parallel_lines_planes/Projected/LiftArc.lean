-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.Gram

/-!
# Arcs above fixed projected frequencies
Version 1.00. Part V, Section 1. Choose the projected lifts once for each
label. Their component along the first vector determines the arc center.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace

set_option autoImplicit false

private theorem reduce_translate {p : E4} (hp : p ≠ 0) (s : ℝ) (w : E4) :
    ∃ j : ℤ, ‖(s - j) • p + w‖^2 ≤ ‖shadow p w‖^2 + ‖p‖^2 / 4 := by
  obtain ⟨m, _, hm⟩ := reduce_along hp (s • p + w)
  rw [shadow_add, shadow_smul, shadow_self, smul_zero, zero_add] at hm
  refine ⟨-m, ?_⟩
  rw [Int.cast_neg, sub_neg_eq_add, add_smul, add_right_comm]
  exact hm

private theorem reduce_last (p : E4) (s : ℝ) :
    ∃ j : ℤ, ‖(s - j) • p‖^2 ≤ ‖p‖^2 / 4 := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  simpa [shadow_zero] using reduce_translate hp s 0

/-- For a fixed lift of the remaining coordinates, the closed quarter
neighborhood of the center modulo one is inside the open gap. -/
private theorem lift_center {a w : E4} {R : ℝ} (ha : a ≠ 0)
    (hR : ‖a‖^2 / 16 + ‖shadow a w‖^2 < R) :
    ∃ center : ℝ, ∀ (t : ℝ) (k : ℤ), |t - center - k| ≤ 1/4 →
      ‖(t - k) • a + w‖^2 < R := by
  let d := ⟪a, w⟫_ℝ / ‖a‖^2
  have hperp : ⟪a, shadow a w⟫_ℝ = 0 := by
    rw [shadow, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)), sub_self]
  refine ⟨-d, ?_⟩
  intro t k hk
  have he : (t - k) • a + w = (t - -d - k) • a + shadow a w := by
    unfold shadow
    dsimp only [d]
    module
  rw [he, norm_add_sq_real, real_inner_smul_left, hperp, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow]
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2) (sq_nonneg ‖a‖)
  linarith only [hsq, hR]

/-- All lifts of a fixed second coordinate outside the gap avoid the same
closed half-circle in the first coordinate. -/
theorem lift_arc₂ {a b : E4} {R : ℝ} (ha : a ≠ 0)
    (hR : ‖a‖^2 / 16 + ‖shadow a b‖^2 / 4 < R) :
    ∀ s : ℝ, ∃ center : ℝ, ∀ t : ℝ, ¬ Near₂ a b R t s →
      ∀ k : ℤ, 1/4 < |t - center - k| := by
  intro s
  obtain ⟨j, hj⟩ := reduce_last (shadow a b) s
  have h : ‖a‖^2 / 16 + ‖shadow a ((s - j) • b)‖^2 < R := by
    rw [shadow_smul]
    exact (add_le_add le_rfl hj).trans_lt hR
  obtain ⟨center, hc⟩ := lift_center ha h
  exact ⟨center, fun t ht k => lt_of_not_ge fun hk => ht ⟨k, j, hc t k hk⟩⟩

/-- Reduce the third coordinate first, then the second. Both integer
lifts are independent of the varying first coordinate. -/
theorem lift_arc₃ {a b c : E4} {R : ℝ} (ha : a ≠ 0) (hb : shadow a b ≠ 0)
    (hR : ‖a‖^2 / 16 + (‖shadow a b‖^2 + ‖orthThird a b c‖^2) / 4 < R) :
    ∀ s u : ℝ, ∃ center : ℝ, ∀ t : ℝ, ¬ Near₃ a b c R t s u →
      ∀ k : ℤ, 1/4 < |t - center - k| := by
  intro s u
  obtain ⟨l, hl⟩ := reduce_last (orthThird a b c) u
  obtain ⟨j, hj⟩ := reduce_translate hb s ((u - l) • shadow a c)
  have h : ‖a‖^2 / 16 + ‖shadow a ((s - j) • b + (u - l) • c)‖^2 < R := by
    rw [shadow_add, shadow_smul, shadow_smul]
    rw [shadow_smul, ← orthThird] at hj
    linarith only [hl, hj, hR]
  obtain ⟨center, hc⟩ := lift_center ha h
  refine ⟨center, fun t ht k => lt_of_not_ge fun hk => ht ⟨k, j, l, ?_⟩⟩
  rw [add_assoc]
  exact hc t k hk

end Projected
