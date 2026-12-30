-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands
public import FourierGaps.Grid

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace Matrix

-- The signed coordinate axes eliminate every large coordinate.
private theorem carrier_axis_bound {y w : E4}
    (hw : ∀ v ∈ dirs y, ⟪w,v⟫_ℝ = 0) (i : Fin 4) (hi : w i ≠ 0) :
    |y i| ≤ (37/100) * ‖y‖ := by
  have hinner (x : E4) : ⟪gridBasis i, x⟫_ℝ = x i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [gridBasis, Matrix.one_apply]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hright (x : E4) : ⟪x, gridBasis i⟫_ℝ = x i := by
    rw [real_inner_comm, hinner]
  have hf : frequency (gridBasis i) := by
    constructor
    · have hn : ‖gridBasis i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner]
        simp [gridBasis, Matrix.one_apply]
      rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hn, Real.sqrt_one]
    · intro x
      obtain ⟨z, hz, _⟩ := x.property
      exact ⟨z i, (hinner x.val).trans (hz i)⟩
  have hneg : frequency (-gridBasis i) := by
    refine ⟨(norm_neg (gridBasis i)).trans hf.1, ?_⟩
    intro x
    obtain ⟨n, hn⟩ := hf.2 x
    refine ⟨-n, ?_⟩
    rw [inner_neg_left, hn, Int.cast_neg]
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply le_of_not_gt
    intro h
    have hv : gridBasis i ∈ dirs y := by
      refine ⟨hf, ?_⟩
      rw [hright, neg_mul]
      exact h
    have hzero := hw (gridBasis i) hv
    rw [hright] at hzero
    exact hi hzero
  · apply le_of_not_gt
    intro h
    have hv : -gridBasis i ∈ dirs y := by
      refine ⟨hneg, ?_⟩
      rw [inner_neg_right, hright, neg_mul]
      exact neg_lt_neg h
    have hzero := hw (-gridBasis i) hv
    rw [inner_neg_right, hright] at hzero
    apply hi
    linarith only [hzero]

private def carrierHalf (s : Fin 4 → ℝ) : E4 :=
  WithLp.toLp 2 (fun i => s i / 2)

private theorem carrier_half_inner (x : E4) (s : Fin 4 → ℝ) :
    ⟪x, carrierHalf s⟫_ℝ = (1/2 : ℝ) * ∑ i, s i * x i := by
  have hv (i : Fin 4) : carrierHalf s i = s i / 2 := rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv i]
  ring

-- Changing coordinate signs preserves the even sum defining D₄.
private theorem carrier_half_frequency (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : frequency (carrierHalf s) := by
  have hv (i : Fin 4) : carrierHalf s i = s i / 2 := rfl
  constructor
  · have hsq (i : Fin 4) : ‖carrierHalf s i‖ ^ 2 = 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs, hv i]
      rcases hs i with hi | hi <;> rw [hi] <;> ring
    have hn : ‖carrierHalf s‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [hsq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (carrierHalf s)), hn, Real.sqrt_one]
  · intro x
    obtain ⟨z, hz, ⟨n, hn⟩⟩ :=
      signedPerm_mem_D4 (Equiv.refl (Fin 4)) s hs x.val x.property
    have hcoord (i : Fin 4) : s i * x.val i = (z i : ℝ) := hz i
    have hsum : (∑ i, s i * x.val i) = ∑ i, (z i : ℝ) :=
      Finset.sum_congr rfl fun i _ => hcoord i
    refine ⟨n, ?_⟩
    rw [real_inner_comm, carrier_half_inner, hsum, ← Int.cast_sum, hn, Int.cast_add]
    ring

private theorem carrier_norm_sq (y : E4) :
    ‖y‖ ^ 2 = ∑ k, |y k| ^ 2 := by
  simpa only [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq y

private theorem carrier_sq_le (y : E4) (S : Finset (Fin 4)) :
    (∑ k ∈ S, |y k| ^ 2) ≤ (∑ k ∈ S, |y k|) ^ 2 := by
  rw [sq (∑ k ∈ S, |y k|), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun l => |y l|) (fun l _ => abs_nonneg _) hk)
    (abs_nonneg _)

private theorem carrier_norm_le (y : E4) : ‖y‖ ≤ ∑ k, |y k| := by
  have hs : 0 ≤ ∑ k, |y k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  apply (sq_le_sq₀ (norm_nonneg y) hs).mp
  rw [carrier_norm_sq]
  exact carrier_sq_le y Finset.univ

-- After removing two small coordinates, the remaining absolute sum
-- exceeds 74/100 of the norm.
private theorem carrier_gap {y : E4} (hy : y ≠ 0) {i j : Fin 4}
    (hij : i ≠ j) (hord : |y i| ≤ |y j|)
    (hj : |y j| ≤ (37/100) * ‖y‖) :
    (74/100) * ‖y‖ + 2 * |y i| < ∑ k, |y k| := by
  let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
  have hsplit (f : Fin 4 → ℝ) :
      (∑ k, f k) = f i + (f j + ∑ k ∈ S, f k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hnorm : ‖y‖ ^ 2 =
      |y i| ^ 2 + (|y j| ^ 2 + ∑ k ∈ S, |y k| ^ 2) :=
    (carrier_norm_sq y).trans (hsplit (fun k => |y k| ^ 2))
  have hi2 : |y i| ^ 2 ≤ ((37/100) * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hord.trans hj) 2
  have hj2 : |y j| ^ 2 ≤ ((37/100) * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hc : 2 * ((37/100) * ‖y‖) ^ 2 + ((74/100) * ‖y‖) ^ 2 < ‖y‖ ^ 2 := by
    calc
      _ = (2 * (37/100 : ℝ) ^ 2 + (74/100 : ℝ) ^ 2) * ‖y‖ ^ 2 := by ring
      _ < 1 * ‖y‖ ^ 2 :=
        mul_lt_mul_of_pos_right (by norm_num) (pow_pos (norm_pos_iff.mpr hy) 2)
      _ = _ := one_mul _
  have hrest : (74/100) * ‖y‖ < ∑ k ∈ S, |y k| := by
    have hs : 0 ≤ ∑ k ∈ S, |y k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    apply (sq_lt_sq₀ (by positivity : 0 ≤ (74/100 : ℝ) * ‖y‖) hs).mp
    linarith only [hnorm, hi2, hj2, hc, carrier_sq_le y S]
  rw [hsplit (fun k => |y k|)]
  linarith only [hrest, hord]

/-- The inward unit frequencies of the dual lattice span Euclidean four-space. -/
theorem carrier_total {y : E4} (hy : y ≠ 0) {w : E4}
    (hw : ∀ v ∈ dirs y, ⟪w,v⟫_ℝ = 0) : w = 0 := by
  let s : Fin 4 → ℝ := fun k => if 0 ≤ y k then -1 else 1
  have hs (k : Fin 4) : s k = 1 ∨ s k = -1 := by
    by_cases hk : 0 ≤ y k <;> simp [s, hk]
  have hs0 (k : Fin 4) : s k ≠ 0 := by
    rcases hs k with hk | hk <;> rw [hk] <;> norm_num
  have hsy (k : Fin 4) : s k * y k = -|y k| := by
    by_cases hk : 0 ≤ y k
    · simp [s, hk, abs_of_nonneg hk]
    · simp [s, hk, abs_of_neg (lt_of_not_ge hk)]
  have hbase : ⟪y, carrierHalf s⟫_ℝ = -(1/2 : ℝ) * ∑ k, |y k| := by
    rw [carrier_half_inner]
    simp only [hsy, Finset.sum_neg_distrib, mul_neg, neg_mul]
  have horth : ⟪w, carrierHalf s⟫_ℝ = 0 := by
    apply hw
    refine ⟨carrier_half_frequency s hs, ?_⟩
    linarith only [hbase, carrier_norm_le y, norm_pos_iff.mpr hy]
  ext a
  change w a = 0
  by_contra ha
  -- Orthogonality to the opposing sign vector forces a second nonzero coordinate.
  obtain ⟨b, hba, hb⟩ : ∃ b : Fin 4, b ≠ a ∧ w b ≠ 0 := by
    by_contra hn
    have hsingle : (∑ k, s k * w k) = s a * w a := by
      refine Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_
      intro k _ hk
      have hk0 : w k = 0 := by
        by_contra hk'
        exact hn ⟨k, hk, hk'⟩
      rw [hk0, mul_zero]
    rw [carrier_half_inner, hsingle] at horth
    exact (mul_ne_zero (show (1/2 : ℝ) ≠ 0 by norm_num)
      (mul_ne_zero (hs0 a) ha)) horth
  obtain ⟨i, j, hij, hi, hj, hord⟩ :
      ∃ i j : Fin 4, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 ∧ |y i| ≤ |y j| := by
    rcases le_total |y a| |y b| with h | h
    · exact ⟨a, b, hba.symm, ha, hb, h⟩
    · exact ⟨b, a, hba, hb, ha, h⟩
  have hgap := carrier_gap hy hij hord (carrier_axis_bound hw j hj)
  -- Flip only the sign at the smaller of the two coordinates.
  let t : Fin 4 → ℝ := fun k => if k = i then -s k else s k
  have ht (k : Fin 4) : t k = 1 ∨ t k = -1 := by
    by_cases hk : k = i
    · subst k
      rcases hs i with h | h <;> simp [t, h]
    · simpa only [t, if_neg hk] using hs k
  have hflip (x : E4) :
      ⟪x, carrierHalf t⟫_ℝ - ⟪x, carrierHalf s⟫_ℝ = -(s i * x i) := by
    rw [carrier_half_inner, carrier_half_inner, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [show t i = -s i by simp [t]]
      ring
    · intro k _ hk
      simp [t, hk]
    · simp
  have hty : ⟪y, carrierHalf t⟫_ℝ < -(37/100) * ‖y‖ := by
    have hchange := hflip y
    rw [hsy i, neg_neg] at hchange
    linarith only [hchange, hbase, hgap]
  have hwt := hw (carrierHalf t) ⟨carrier_half_frequency t ht, hty⟩
  exact (mul_ne_zero (hs0 i) hi) (by linarith only [hflip w, horth, hwt])

end BallRigidity
