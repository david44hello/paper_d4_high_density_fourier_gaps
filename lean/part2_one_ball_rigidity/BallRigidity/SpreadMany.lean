-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BootstrapData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem matches_enlarge (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Config} {n : E4} {d R a : ℝ}, ‖n‖ = 1 →
      MatchesFrom X n d R a → 16 ≤ R → 0 < a → C*a ≤ R/10000 →
      MatchesFrom X n (d+C*R) (L*R) (C*a) := by
  have hpow : Tendsto (fun j : ℕ => (5/4 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, L ≤ (5/4 : ℝ)^j :=
    (hpow.eventually (eventually_ge_atTop L)).exists
  have hdom (k : ℕ) : (5/4 : ℝ)^k ≤ (1501 : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  refine ⟨(1501 : ℝ)^j, hL.trans (hj.trans (hdom j)), ?_⟩
  intro X n d R a hn h hR ha hsmall
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hiter (k : ℕ) : (1501 : ℝ)^k*a ≤ R/10000 →
      MatchesFrom X n (d+(1501 : ℝ)^k*R) ((5/4 : ℝ)^k*R) ((1501 : ℝ)^k*a) := by
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      intro x hx
      exact h x (by linarith only [hx, hR0])
    | succ k ih =>
      intro hk
      have hprev : (1501 : ℝ)^k*a ≤ R/10000 :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1501) (Nat.le_succ k))
          ha.le).trans hk
      have hr : R ≤ (5/4 : ℝ)^k*R :=
        le_mul_of_one_le_left hR0 (one_le_pow₀ (by norm_num))
      have hstep := MatchesFrom.extend hn (ih hprev) (hR.trans hr)
        (by positivity) (hprev.trans (div_le_div_of_nonneg_right hr (by norm_num)))
      have hbound := mul_le_mul_of_nonneg_right (hdom k) hR0
      have hradius : (5/4 : ℝ)^(k+1)*R = 5*((5/4 : ℝ)^k*R)/4 := by
        rw [pow_succ]
        ring
      have herror : (1501 : ℝ)^(k+1)*a = 1501*((1501 : ℝ)^k*a) := by
        rw [pow_succ]
        ring
      rw [hradius, herror]
      intro x hx
      apply hstep x
      rw [pow_succ] at hx
      linarith only [hx, hbound, hr, hR0]
  intro x hx
  obtain ⟨g, hg⟩ := hiter j hsmall x hx
  refine ⟨g, fit_restrict hg ?_ le_rfl⟩
  rw [dist_self, zero_add]
  exact mul_le_mul_of_nonneg_right hj hR0

end BallRigidity
