-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SpreadMany

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private theorem deep_bootstrap_bounds (B C : ℝ) :
    ∀ᶠ k : ℕ in atTop, 16 ≤ spatial k / 8 ∧
      C * (B / (2 : ℝ)^(5*k)) ≤ tolerance (k+1) ∧
      C * (B / (2 : ℝ)^(5*k)) ≤ spatial k / 8 / 10000 := by
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hpow.eventually (eventually_ge_atTop 80000),
    hpow.eventually (eventually_ge_atTop (C * B * 16))] with k hk hCB
  have hs : 80000 ≤ spatial k := by
    unfold spatial
    exact hk.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show k ≤ 16*k by omega))
  have ht : C * (B / (2 : ℝ)^(5*k)) ≤ tolerance (k+1) := by
    unfold tolerance
    rw [← mul_div_assoc, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show 4 * (k+1) = 4 + 4*k by omega,
      show 5*k = k + 4*k by omega,
      pow_add (2 : ℝ) 4 (4*k), pow_add (2 : ℝ) k (4*k),
      show (2 : ℝ)^4 = 16 by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCB (by positivity)
  have ht1 : tolerance (k+1) ≤ 1 := by
    unfold tolerance
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact ⟨by linarith only [hs], ht, ht.trans (by linarith only [ht1, hs])⟩

private theorem deep_bootstrap_radius (k : ℕ) :
    spatial (k+1) = 524288 * (spatial k / 8) := by
  unfold spatial
  rw [show 16 * (k+1) = 16 + 16*k by omega,
    pow_add (2 : ℝ) 16 (16*k)]
  ring

theorem deep_bootstrap (h : Improves) {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (hl : LocalLaw e)
    {X : Config} {n : E4} (hu : X.UnitGap) (hv : ‖n‖ = 1) (hw : Forward X n e) :
    DeepMatch X n := by
  obtain ⟨B, hB, himprove⟩ := h
  obtain ⟨C, hC, henlarge⟩ := matches_enlarge 524288 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (himprove.and (deep_bootstrap_bounds B C))
  have htN : 0 < tolerance N := by
    unfold tolerance
    positivity
  obtain ⟨D, hD, hstart⟩ := forward_matching he he' hl htN (spatial N)
  let A : ℝ := D + C + 1
  have hAC : C + 1 ≤ A := by
    unfold A
    linarith only [hD]
  have hA : 1 ≤ A := by linarith only [hAC, hC]
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hbase : MatchesFrom X n (A * spatial N) (spatial N) (tolerance N) := by
    have hs : 1 ≤ spatial N := by
      unfold spatial
      exact one_le_pow₀ (by norm_num)
    have hDA : D ≤ A := by
      unfold A
      linarith only [hC]
    intro x hx
    exact hstart X n hu hv hw x
      (hDA.trans ((le_mul_of_one_le_right hApos.le hs).trans hx))
  have hstep (k : ℕ) (hk : N ≤ k)
      (ih : MatchesFrom X n (A * spatial k) (spatial k) (tolerance k)) :
      MatchesFrom X n (A * spatial (k+1)) (spatial (k+1)) (tolerance (k+1)) := by
    obtain ⟨hi, hR, ht, ha⟩ := hN k hk
    have hs : 0 < spatial k := by
      unfold spatial
      positivity
    have hsmall : MatchesFrom X n (A * spatial k) (spatial k / 8)
        (B / (2 : ℝ)^(5*k)) := by
      intro x hx
      obtain ⟨g, hg⟩ := ih x hx
      have hx' : spatial k ≤ ⟪x,n⟫_ℝ :=
        (le_mul_of_one_le_left hs.le hA).trans hx
      have hwin : Window X 1 (spatial k) x :=
        (hw.window hv hx').weaken he' (by simp)
      exact hi X x g hu hwin hg
    have hlarge := henlarge hv hsmall hR (by positivity) ha
    have hdepth : A * spatial k + C * (spatial k / 8) ≤ A * spatial (k+1) := by
      rw [deep_bootstrap_radius k]
      calc
        _ = (8 * A + C) * (spatial k / 8) := by ring
        _ ≤ (A * 524288) * (spatial k / 8) :=
          mul_le_mul_of_nonneg_right (by linarith only [hAC, hA]) (by positivity)
        _ = _ := mul_assoc _ _ _
    intro x hx
    obtain ⟨g, hg⟩ := hlarge x (hdepth.trans hx)
    exact ⟨g, fit_restrict hg (by simp [deep_bootstrap_radius k]) ht⟩
  have hiter (j : ℕ) :
      MatchesFrom X n (A * spatial (N+j)) (spatial (N+j)) (tolerance (N+j)) := by
    induction j with
    | zero => exact hbase
    | succ j ih => exact hstep (N+j) (Nat.le_add_right N j) ih
  refine ⟨A, hApos, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hiter j

end BallRigidity
