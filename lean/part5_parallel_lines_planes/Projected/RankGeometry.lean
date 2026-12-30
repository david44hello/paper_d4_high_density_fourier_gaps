-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Rank

/-!
# Successive rounding and the arc above a projected frequency
Version 1.00. Part V, Section 1. Fixing the tail integers fixes the shift
of the first coordinate in the orthogonal decomposition.
-/

@[expose] public section
noncomputable section
namespace Projected
open scoped InnerProductSpace

set_option autoImplicit false

namespace Rank
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin (n+1) → E} {d : Fin (n+1) → ℝ}

private theorem Steps.head_nonneg (h : Steps (n+1) b d) : 0 ≤ d 0 := by
  rw [Steps] at h
  rw [h.2.1]
  exact sq_nonneg _

/-- The same center works for every lift of a fixed projected representative. -/
private theorem Steps.norm_cons (h : Steps (n+1) b d) (s : Fin n → ℝ) (m : Fin n → ℤ) :
    ∃ a : ℝ, ∀ (t : ℝ) (j : ℤ), ‖vector b (cons t s) (cons j m)‖^2 =
      |t - a - (j : ℝ)|^2 * d 0 + ‖vector (drop b) s m‖^2 := by
  rw [Steps] at h
  have hperp (i : Fin n) : ⟪b 0, drop b i⟫_ℝ = 0 := by
    rw [drop, proj, coeff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h.1)), sub_self]
  have horth : ⟪b 0, vector (drop b) s m⟫_ℝ = 0 := by
    simp [vector, inner_sum, real_inner_smul_right, hperp]
  let c := ∑ i, (s i - (m i : ℝ)) * coeff (b 0) (b i.succ)
  have htail : vector (drop b) s m =
      vector (fun i : Fin n => b i.succ) s m - c • b 0 := by
    simp only [vector, drop, proj, smul_sub, smul_smul, Finset.sum_sub_distrib, c,
      Finset.sum_smul]
  refine ⟨-c, ?_⟩
  intro t j
  have hv : vector b (cons t s) (cons j m) =
      (t - -c - (j : ℝ)) • b 0 + vector (drop b) s m := by
    rw [htail]
    simp only [vector, Fin.sum_univ_succ, cons_zero, cons_succ]
    module
  rw [hv, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, mul_pow, h.2.1]

private theorem Steps.round_head (h : Steps (n+1) b d) (s : Fin n → ℝ) (m : Fin n → ℤ)
    (t : ℝ) : ∃ j : ℤ, ‖vector b (cons t s) (cons j m)‖^2 ≤
      d 0 / 4 + ‖vector (drop b) s m‖^2 := by
  obtain ⟨a, ha⟩ := h.norm_cons s m
  refine ⟨round (t - a), ?_⟩
  rw [ha]
  apply add_le_add_left
  calc
    _ ≤ (1 / 2 : ℝ)^2 * d 0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2)
        h.head_nonneg
    _ = _ := by ring

/-- Rounding along the first direction costs at most a quarter of its squared length. -/
theorem Steps.lift (h : Steps (n+1) b d) {R : ℝ} {s : Fin n → ℝ}
    (hs : Near (drop b) (R - d 0 / 4) s) (t : ℝ) : Near b R (cons t s) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨j, hj⟩ := h.round_head s m t
  exact ⟨cons j m, hj.trans_lt (by linarith only [hm])⟩

private theorem Steps.rounding {r : ℕ} {v : Fin r → E} {δ : Fin r → ℝ}
    (h : Steps r v δ) (x : Fin r → ℝ) :
    ∃ k, ‖vector v x k‖^2 ≤ (∑ i, δ i) / 4 := by
  induction r with
  | zero => exact ⟨0, by simp [vector]⟩
  | succ r ih =>
    have ht : Steps r (drop v) (fun i => δ i.succ) := by
      rw [Steps] at h
      exact h.2.2
    obtain ⟨m, hm⟩ := ih ht (fun i => x i.succ)
    obtain ⟨j, hj⟩ := h.round_head (fun i => x i.succ) m (x 0)
    have hx : cons (x 0) (fun i : Fin r => x i.succ) = x := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hx] at hj
    refine ⟨cons j m, ?_⟩
    rw [Fin.sum_univ_succ, add_div]
    exact hj.trans (add_le_add le_rfl hm)

/-- Above a fixed tail, lifts outside the gap avoid a closed half-circle. -/
theorem Steps.quarter (h : Steps (n+1) b d) {R : ℝ}
    (hr : (∑ i, d i) / 4 - 3/16 * d 0 < R) (s : Fin n → ℝ) :
    ∃ a : ℝ, ∀ t, ¬ Near b R (cons t s) → ∀ k : ℤ, 1/4 < |t - a - (k : ℝ)| := by
  have ht : Steps n (drop b) (fun i => d i.succ) := by
    rw [Steps] at h
    exact h.2.2
  obtain ⟨m, hm⟩ := ht.rounding s
  obtain ⟨a, ha⟩ := h.norm_cons s m
  refine ⟨a, ?_⟩
  intro t hfar k
  refine lt_of_not_ge fun hk => hfar ⟨cons k m, ?_⟩
  rw [ha]
  rw [Fin.sum_univ_succ] at hr
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hk 2) h.head_nonneg
  linarith only [hsq, hm, hr]

end Rank

end Projected
