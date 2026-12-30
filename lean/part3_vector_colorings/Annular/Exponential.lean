-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Window

/-!
# The exponential gain on the inner ball
Version 1.00. Splitting the exponent in half yields the gain in (6) with
the same radius and cutoffs as the integrated estimate.
-/

@[expose] public section
noncomputable section
namespace Annular
open Filter Real
open scoped Classical

theorem exponential_gain_full {r : ℝ} (hr : r < 1) (M L : ℝ) :
    ∀ᶠ T : ℝ in atTop, L + exp ((1-r)/2 * T) ≤
      (exp (T * (1-r)) - (1+M)) / T := by
  have hs : (1 + r)/2 < 1 := by linarith
  filter_upwards [exponential_gain hs 0 1, exponential_gain hs M L,
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  rw [le_div_iff₀ hT] at h1 h2 ⊢
  have hx : T * (1 - (1 + r) / 2) = (1-r) / 2 * T := by ring
  rw [hx] at h1 h2
  rw [show T * (1 - r) = (1 - r)/2 * T + (1 - r)/2 * T by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right h1 (exp_pos ((1-r)/2*T)).le, h2]

theorem Cutoffs.exponential {g : Profiles} {r : ℝ} (u : Cutoffs g r)
    (hr : r < 1) (hc : ProfileContinuity g) (M : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, |c| ≤ M → ∀ t : ℝ, 0 ≤ t →
      15 * u.χ t * J g t + (if t ≤ r then exp (c₁ * T) else 0) ≤
        residual T (u.k T c) t := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn
    (hc.other.mono Set.Icc_subset_Ici_self)
  refine ⟨(1-r)/2, by linarith, ?_⟩
  filter_upwards [exponential_gain_full hr M (15 * L), eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (4 * u.B)] with T he hT hT'
  intro c hM t ht
  split
  · next h =>
      refine le_trans ?_ (he.trans (u.low hr h hT hM))
      have hχ : u.χ t * J g t ≤ L := by
        have hJ := hL t ⟨ht, h⟩
        exact (mul_le_mul_of_nonneg_left (le_norm_self _) (u.χ_bounds t).1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (u.χ_bounds t).2).trans hJ)
      linarith only [hχ]
  · next h => simpa only [add_zero] using u.high (c := c) hT (lt_of_not_ge h) hT'

end Annular
