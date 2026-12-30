-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem phase_family_inward {n : E4} (hn : ‖n‖ = 1) {v : E4} (hv : v ∈ phaseFamily n) :
    frequency v ∧ ⟪v,n⟫_ℝ < 0 ∧ frequency (flipZeros n v) ∧ ⟪flipZeros n v,n⟫_ℝ < 0 := by
  have hsum : 0 < ∑ i, |n i| := by
    have hex : ∃ i : Fin 4, n i ≠ 0 := by
      by_contra! h
      have hz : n = 0 := by
        ext i
        exact h i
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨i, hi⟩ := hex
    refine Finset.sum_pos' (fun j _ => abs_nonneg (n j)) ?_
    exact ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  have hsign (i : Fin 4) : baseSign n i = 1 ∨ baseSign n i = -1 := by
    by_cases hi : 0 < n i <;> simp [baseSign, hi]
  have hprod (i : Fin 4) : baseSign n i * n i = -|n i| := by
    by_cases hi : 0 < n i
    · simp [baseSign, hi, abs_of_pos hi]
    · simp [baseSign, hi, abs_of_nonpos (le_of_not_gt hi)]
  have hinner (s : Fin 4 → ℝ) (hs : ∀ i, s i * n i = -|n i|) :
      ⟪halfVec s,n⟫_ℝ < 0 := by
    rw [real_inner_comm, halfVec_inner]
    simp only [hs, Finset.sum_neg_distrib]
    exact mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.mpr hsum)
  have hhalf (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (hp : ∀ i, s i * n i = -|n i|) :
      frequency (halfVec s) ∧ ⟪halfVec s,n⟫_ℝ < 0 ∧
      frequency (flipZeros n (halfVec s)) ∧ ⟪flipZeros n (halfVec s),n⟫_ℝ < 0 := by
    let t : Fin 4 → ℝ := fun i => if n i = 0 then -s i else s i
    have ht (i : Fin 4) : t i = 1 ∨ t i = -1 := by
      by_cases hi : n i = 0
      · rcases hs i with h | h <;> simp [t, hi, h]
      · simpa [t, hi] using hs i
    have htp (i : Fin 4) : t i * n i = -|n i| := by
      by_cases hi : n i = 0
      · simp [hi]
      · simpa [t, hi] using hp i
    have hflip : flipZeros n (halfVec s) = halfVec t := by
      ext i
      change (if n i = 0 then -(s i / 2) else s i / 2) = t i / 2
      by_cases hi : n i = 0 <;> simp [t, hi, neg_div]
    rw [hflip]
    exact ⟨halfVec_frequency s hs, hinner s hp, halfVec_frequency t ht, hinner t htp⟩
  have hbase := hhalf (baseSign n) hsign hprod
  unfold phaseFamily at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hbase
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases hi : n i = 0
    · rw [axisDir, if_pos hi]
      exact hbase
    rw [axisDir, if_neg hi]
    have hflip : flipZeros n (baseSign n i • gridBasis i) =
        baseSign n i • gridBasis i := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [flipZeros, hi]
      · simp [flipZeros, PiLp.smul_apply, gridBasis, Matrix.one_apply, hji]
    obtain ⟨hf, hneg, haxis⟩ := grid_axes i
    have hfreq : frequency (baseSign n i • gridBasis i) := by
      rcases hsign i with h | h
      · rw [h, one_smul]
        exact hf
      · rw [h, neg_one_smul]
        exact hneg
    have hlt : ⟪baseSign n i • gridBasis i,n⟫_ℝ < 0 := by
      rw [real_inner_smul_left, haxis, hprod]
      exact neg_lt_zero.mpr (abs_pos.mpr hi)
    rw [hflip]
    exact ⟨hfreq, hlt, hfreq, hlt⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    refine hhalf (turnSign n j) ?_ ?_
    · intro i
      unfold turnSign
      split
      · exact Or.inr rfl
      · exact hsign i
    · intro i
      by_cases hi : n i = 0
      · simp [hi]
      · simpa [turnSign, hi] using hprod i

end BallRigidity
