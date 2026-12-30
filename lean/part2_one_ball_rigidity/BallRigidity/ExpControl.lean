-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detecting

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps MeasureTheory Filter Real
open scoped Topology Classical

/-- A finite family of probes has a common compact support inside the open unit ball. -/
private theorem common_probe_support (φ : ℕ → Probe) (A : Finset ℕ) :
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball (0 : E4) 1 ∧
      ∀ i ∈ A, tsupport (φ i).test ⊆ K := by
  induction A using Finset.induction_on with
  | empty =>
      exact ⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩
  | insert i A _ ih =>
      obtain ⟨K, hK, hsub, hcover⟩ := ih
      refine ⟨tsupport (φ i).test ∪ K, (φ i).compact.isCompact.union hK,
        Set.union_subset (φ i).support hsub, ?_⟩
      intro j hj ξ hξ
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Or.inl hξ
      · exact Or.inr (hcover j hj' hξ)

/- Reserve half the common residual growth rate to absorb the coefficient
bounds and an arbitrary fixed positive normalization factor. -/
set_option maxHeartbeats 700000 in
private theorem finite_probe_decay (φ : ℕ → Probe) (A : Finset ℕ)
    {N : ℝ} (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ i ∈ A, ∀ ξ : E4,
      weight / 4 * ‖(φ i).test ξ‖ ^ 2 ≤
        Real.exp (-c * T) / N * (1 / 2 * residual T (‖ξ‖ ^ 2)) := by
  obtain ⟨K, hK, hsub, hcover⟩ := common_probe_support φ A
  obtain ⟨b, hb, hg⟩ := residual_compact_growth hK hsub
  refine ⟨b / 2, half_pos hb, ?_⟩
  refine (Filter.eventually_all_finset A).mpr ?_
  intro i hi
  obtain ⟨M, hM⟩ := (φ i).compact.isCompact.exists_bound_of_continuousOn
    (f := fun ξ : E4 => weight / 4 * ‖(φ i).test ξ‖ ^ 2)
    (continuous_const.mul ((φ i).test.continuous.norm.pow 2)).continuousOn
  filter_upwards [hg, eventually_ge_atTop T₀,
    eventually_ge_atTop ((2 * M * N) / (b / 2))] with T hT ht hlarge ξ
  by_cases hξ : ξ ∈ tsupport (φ i).test
  · have h1 : 2 * M * N ≤ b / 2 * T :=
      ((div_le_iff₀ (half_pos hb)).mp hlarge).trans_eq (mul_comm _ _)
    have h2 : 2 * M * N ≤
        Real.exp (-(b / 2) * T) * residual T (‖ξ‖ ^ 2) := by
      calc
        2 * M * N ≤ Real.exp (b / 2 * T) := by
          linarith only [h1, Real.add_one_le_exp (b / 2 * T)]
        _ = Real.exp (-(b / 2) * T) * Real.exp (b * T) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ Real.exp (-(b / 2) * T) * residual T (‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hT ξ (hcover i hi hξ)) (Real.exp_pos _).le
    refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((hM ξ hξ).trans ?_))
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    linarith only [h2]
  · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le hN.le)
      (mul_nonneg (by norm_num) (residual_nonneg ht (sq_nonneg _)))

set_option maxHeartbeats 700000 in
theorem observed_decay (φ : ℕ → Probe) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (Y : Config) (P : Presentation Y), Y.HalfDensity →
        0 ≤ P.remainder T ∧
        Integrable (fun t => observed φ m (Y.translate t)) P.law ∧
        (∫ t, observed φ m (Y.translate t) ∂P.law) ≤ Real.exp (-c*T) * P.remainder T := by
  let A := Finset.range (m + 1)
  have hN : 0 < (m + 1 : ℝ) := by positivity
  obtain ⟨c, hc, hdecay⟩ := finite_probe_decay φ A hN
  refine ⟨c, hc, ?_⟩
  filter_upwards [hdecay, eventually_ge_atTop T₀] with T hdom hT
  let d := Real.exp (-c * T) / (m + 1 : ℝ)
  intro Y P hy
  obtain ⟨hj, hi⟩ := periodicExpansions Y P hy
  have hJ := hj T hT
  have hn : 0 ≤ P.remainder T := by
    rw [← hJ.tsum_eq]
    exact tsum_nonneg (fun ξ => mul_nonneg
      (mul_nonneg (by norm_num) (residual_nonneg hT (sq_nonneg ‖ξ.val‖))) (sq_nonneg _))
  have hl (i : ℕ) (h : i ∈ A) :
      (∫ t, (φ i).error (Y.translate t) ∂P.law) ≤ d * P.remainder T := by
    refine hasSum_le ?_ (hi (φ i)).2 (hJ.mul_left d)
    intro ξ
    rw [← mul_assoc d]
    exact mul_le_mul_of_nonneg_right (hdom i h ξ.val) (sq_nonneg _)
  have hg : ∀ i ∈ A, Integrable (fun t => (φ i).error (Y.translate t)) P.law :=
    fun i _ => (hi (φ i)).1
  refine ⟨hn, ?_, ?_⟩
  · exact integrable_finsetSum A hg
  change (∫ t, ∑ i ∈ A, (φ i).error (Y.translate t) ∂P.law) ≤ _
  rw [integral_finsetSum A hg]
  refine (Finset.sum_le_sum hl).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [A, Finset.card_range, Nat.cast_add, Nat.cast_one, d]
  apply le_of_eq
  field_simp

end BallRigidity
