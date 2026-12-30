-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BootstrapData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- Iterating the doubling estimate extends tracking by any fixed factor. -/
theorem tracks_far (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {g h : E4 ≃ᵢ E4} {x : E4} {R a : ℝ},
      4 ≤ R → 0 < a → Tracks g h x R a → Tracks g h x (L*R) (C*a) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, L ≤ (2 : ℝ)^n :=
    hpow.eventually (eventually_ge_atTop L)
  obtain ⟨n, hn⟩ := hlarge.exists
  have hC : 1 ≤ (9 : ℝ)^n :=
    (hL.trans hn).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  refine ⟨(9 : ℝ)^n, hC, ?_⟩
  intro g h x R a hR _ha ht
  have hR0 : 0 ≤ R := by linarith
  have hd (k : ℕ) : Tracks g h x ((2 : ℝ)^k * R) ((9 : ℝ)^k * a) := by
    induction k with
    | zero =>
      simpa only [pow_zero, one_mul] using ht
    | succ k ih =>
      have hk : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
      have hr : 4 ≤ (2 : ℝ)^k * R :=
        hR.trans (le_mul_of_one_le_left hR0 hk)
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ih.twice hr
  intro u hu
  exact hd n u (hu.trans_le (mul_le_mul_of_nonneg_right hn hR0))

/-- Two lattices fitted on the same ball track one another on any fixed
enlargement, with a uniform loss of accuracy. -/
theorem fit_far (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Config} {g h : E4 ≃ᵢ E4} {x : E4} {R a : ℝ},
      16 ≤ R → 0 < a → a ≤ 1 → Fits X g x R a → Fits X h x R a →
        Tracks g h x (L*R) (C*a) := by
  obtain ⟨C, hC, hfar⟩ := tracks_far (2*L) (by linarith)
  refine ⟨C*2, by linarith, ?_⟩
  intro X g h x R a hR ha ha1 hg hh
  have ht : Tracks g h x (R/2) (2*a) := by
    rw [two_mul]
    intro u hu
    exact fits_tracks ha.le hg hh u (by linarith)
  have hbig := hfar (by linarith : 4 ≤ R/2) (by positivity : 0 < 2*a) ht
  rw [show 2*L*(R/2) = L*R by ring, ← mul_assoc C 2 a] at hbig
  exact hbig

end BallRigidity
