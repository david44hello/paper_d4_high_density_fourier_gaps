-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem lattice_parity_bound (u : E4) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i : Fin 4, ∃ z : ℤ, |u i - (z : ℝ)| ≤ 2 * d)
    (hh : ∃ z : ℤ, |⟪halfVec s, u⟫_ℝ - (z : ℝ)| ≤ d) :
    latticeDist u ≤ 10 * d := by
  rcases le_or_gt 1 (10 * d) with hlarge | hsmall
  · exact (lattice_le u).trans hlarge
  choose z hz using h
  obtain ⟨n, hn⟩ := hh
  rw [real_inner_comm, halfVec_inner] at hn
  have hsigned (i : Fin 4) : ∃ k : ℤ, (k : ℝ) = s i * (z i : ℝ) := by
    rcases hs i with hi | hi
    · exact ⟨z i, by rw [hi, one_mul]⟩
    · exact ⟨-z i, by rw [hi, neg_one_mul, Int.cast_neg]⟩
  choose w hw using hsigned
  have hsum : |(∑ i, s i * u i) - ((∑ i, w i : ℤ) : ℝ)| ≤ 8 * d := by
    rw [Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    trans ∑ _i : Fin 4, 2 * d
    · refine Finset.sum_le_sum fun i _ => ?_
      have ha : |s i| = 1 := by
        rcases hs i with hi | hi <;> simp [hi]
      rw [hw i, ← mul_sub, abs_mul, ha, one_mul]
      exact hz i
    · rw [Fin.sum_univ_four]
      exact le_of_eq (by ring)
  have hdisc (m : ℤ) (hm : |(m : ℝ)| < 1) : m = 0 := by
    rw [← Int.cast_abs] at hm
    have hm' : |m| < 1 := by exact_mod_cast hm
    rw [abs_lt] at hm'
    omega
  -- The signed integer sum differs from twice n by less than one.
  have he : (∑ i, w i) = n + n := by
    apply sub_eq_zero.mp
    apply hdisc
    rw [Int.cast_sub, Int.cast_add]
    obtain ⟨ha, hb⟩ := abs_le.mp hsum
    obtain ⟨hc, he'⟩ := abs_le.mp hn
    apply abs_lt.mpr
    constructor <;> linarith only [ha, hb, hc, he', hsmall]
  have hwmem : intVec w ∈ D4 := ⟨w, fun _ => rfl, n, he⟩
  let v : E4 := WithLp.toLp 2 (fun i => s i * (w i : ℝ))
  have hv : v ∈ D4 :=
    signedPerm_mem_D4 (Equiv.refl (Fin 4)) s hs (intVec w) hwmem
  have hcoord (i : Fin 4) : ‖(u - v) i‖ ≤ 2 * d := by
    rw [Real.norm_eq_abs]
    change |u i - s i * (w i : ℝ)| ≤ 2 * d
    rw [hw i]
    rcases hs i with hi | hi <;>
      simpa only [hi, one_mul, neg_one_mul, neg_neg] using hz i
  calc
    latticeDist u ≤ dist u v := by
      unfold latticeDist
      apply Metric.infDist_le_dist_of_mem
      exact hv
    _ ≤ 4 * d := by
      rw [dist_eq_norm]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      calc
        (∑ i : Fin 4, ‖(u - v) i‖ ^ 2) ≤ ∑ _i : Fin 4, (2 * d) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = (4 * d) ^ 2 := by
          rw [Fin.sum_univ_four]
          ring
    _ ≤ 10 * d := by linarith only [hd]

end BallRigidity
