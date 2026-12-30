-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem axes_positive {n w : E4}
    (h : ∀ i : Fin 4, (n i = 0 → w i = 0) ∧ (n i ≠ 0 → 0 < n i * w i)) :
    positiveLift n w := by
  have hzero : positiveLift n 0 :=
    ⟨fun _ => 0, ConeForm.zero, fun _ => by simp⟩
  have hatom (v : E4) (hf : frequency v) (hi : ⟪v, n⟫_ℝ < 0)
      (a : ℝ) (ha : 0 ≤ a) : positiveLift n (a • (-v)) := by
    refine ⟨_, ConeForm.smul a (ConeForm.atom v hf hi), ?_⟩
    intro u
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
    exact mul_nonneg ha (cost_nonneg v u)
  have haxis (i : Fin 4) : positiveLift n (w i • gridBasis i) := by
    by_cases hn : n i = 0
    · rw [(h i).1 hn, zero_smul]
      exact hzero
    obtain ⟨hf, hfneg, hcoord⟩ := grid_axes i
    rcases mul_pos_iff.mp ((h i).2 hn) with ⟨hnp, hwp⟩ | ⟨hnm, hwm⟩
    · have hi : ⟪-gridBasis i, n⟫_ℝ < 0 := by
        rw [inner_neg_left, hcoord n]
        exact neg_lt_zero.mpr hnp
      simpa only [neg_neg] using hatom (-gridBasis i) hfneg hi (w i) hwp.le
    · have hi : ⟪gridBasis i, n⟫_ℝ < 0 := by
        rw [hcoord n]
        exact hnm
      simpa only [neg_smul, smul_neg, neg_neg] using
        hatom (gridBasis i) hf hi (-w i) (neg_nonneg.mpr hwm.le)
  have hsum (s : Finset (Fin 4)) :
      positiveLift n (∑ i ∈ s, w i • gridBasis i) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact hzero
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        obtain ⟨B, hB, hBpos⟩ := haxis i
        obtain ⟨C, hC, hCpos⟩ := ih
        refine ⟨_, ConeForm.add hB hC, ?_⟩
        intro u
        rw [Complex.add_re]
        exact add_nonneg (hBpos u) (hCpos u)
  rw [← gridBasis_sum w]
  exact hsum Finset.univ

theorem residual_positive {n : E4} (v : E4) :
    ∃ r : ℝ, 0 < r ∧ positiveLift n (n + r • (v + flipZeros n v)) := by
  let d := v + flipZeros n v
  have hsign : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i : Fin 4,
      n i ≠ 0 → 0 < n i * (n i + r * d i) := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases hi : n i = 0
    · exact Filter.Eventually.of_forall fun _ hne => (hne hi).elim
    have hc : Continuous (fun r : ℝ => n i * (n i + r * d i)) :=
      continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
    have hp : 0 < n i * (n i + 0 * d i) := by
      rw [zero_mul, add_zero, ← pow_two]
      exact sq_pos_of_ne_zero hi
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds hp)] with r hr
    exact fun _ => hr
  have hlift : ∀ᶠ r in 𝓝 (0 : ℝ), positiveLift n (n + r • d) := by
    filter_upwards [hsign] with r hr
    apply axes_positive
    intro i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, hr i⟩
    intro hi
    have hd : d i = 0 := by
      change v i + (if n i = 0 then -v i else v i) = 0
      rw [if_pos hi, add_neg_cancel]
    rw [hd, mul_zero, add_zero, hi]
  have hpos : ∃ᶠ r in 𝓝 (0 : ℝ), 0 < r := by
    have hright : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    intro h
    exact hright.frequently (h.filter_mono nhdsWithin_le_nhds)
  exact (hpos.and_eventually hlift).exists

end BallRigidity
