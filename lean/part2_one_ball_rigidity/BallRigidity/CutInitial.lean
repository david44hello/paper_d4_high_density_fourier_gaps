-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Telescoping

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

theorem cut_initial {χ η φ ψ : Probe4} {a : ℝ} (ha : 0 < a)
    (hd : CutData χ η φ a) {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (hψ : modified χ φ ψ (ratio N 0))
    (hs : Summable (sumTerm D D.root.val ψ 1 D.root.val)) :
    (∑' x : D4, sumTerm D D.root.val ψ 1 D.root.val x) =
      ⟪D.u D.vertex,D.root.val⟫_ℝ -
      2 * (∑' x : D4, sumTerm D D.root.val φ ((2:ℝ)^N) D.root.val x) := by
  have hS : 1 ≤ (2 : ℝ)^N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hSpos : 0 < (2 : ℝ)^N := zero_lt_one.trans_le hS
  obtain ⟨φ', hφ', _, hsupp⟩ := band_scale_test hd.2.2.2.1.1 hSpos
  -- The cutoff is constant on the support of the dilated probe.
  have hcut : ψ = χ - (2 : ℂ) • φ' := by
    ext1 k
    change ψ k = χ k - (2 : ℂ) * φ' k
    rw [hψ k, ratio, pow_zero, div_one, ← hφ' k, mul_sub, mul_one]
    by_cases hk : φ' k = 0
    · simp only [hk, mul_zero]
    have hb := hd.2.2.2.2.1 (hsupp k (subset_tsupport φ' hk))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hSpos.le] at hb
    have hle : ‖k‖ ≤ a :=
      (le_mul_of_one_le_left (norm_nonneg k) hS).trans
        (hb.trans (half_le_self ha.le))
    rw [hd.2.2.2.2.2 k hle]
  have hunit (θ : Probe4) : scaledTest θ θ 1 := by
    intro k
    rw [one_smul]
  -- The unshifted cardinal sample is killed by the displacement at zero.
  have hχ : HasSum (sumTerm D D.root.val χ 1 D.root.val)
      ⟪D.u D.vertex,D.root.val⟫_ℝ := by
    refine (hasSum_ite_eq D.vertex ⟪D.u D.vertex,D.root.val⟫_ℝ).congr_fun ?_
    intro x
    change sumTerm D D.root.val χ 1 D.root.val x =
      if x = D.vertex then ⟪D.u D.vertex,D.root.val⟫_ℝ else 0
    have hzero : ⟪D.root.val,D.u x⟫_ℝ * ((𝓕 χ) x.val).re = 0 := by
      by_cases hz : x.val = 0
      · have hu : D.u x = 0 := by
          rw [Normalized.u, D.base x hz, hz, sub_zero]
        rw [hu, inner_zero_right, zero_mul]
      · rw [hd.1.2.2.2 x, if_neg hz, Complex.zero_re, mul_zero]
    have hshift : (𝓕 χ) (x.val - D.root.val) =
        if x.val - D.root.val = 0 then 1 else 0 :=
      hd.1.2.2.2 ⟨x.val - D.root.val,
        d4_sub_mem x.property (mem_d4Shell_iff.mp D.root.property).1⟩
    rw [sumTerm, deltaAt, scaledDiff_apply zero_lt_one (hunit χ),
      Complex.sub_re, mul_sub, hzero, sub_zero, hshift]
    by_cases hx : x = D.vertex
    · subst x
      rw [if_pos (sub_eq_zero.mpr D.vertex_eq), Complex.one_re, mul_one,
        if_pos rfl, real_inner_comm]
    · have hne : x.val - D.root.val ≠ 0 := by
        intro he
        exact hx (Subtype.ext ((sub_eq_zero.mp he).trans D.vertex_eq.symm))
      rw [if_neg hne, Complex.zero_re, mul_zero, if_neg hx]
  -- Fourier linearity and dilation identify the difference of the two sums.
  have hadd : χ = ψ + (φ' + φ') := by
    rw [hcut, two_smul, sub_add_cancel]
  have hdelta (r x : E4) :
      deltaAt φ' 1 r x = deltaAt φ ((2 : ℝ)^N) r x := by
    unfold deltaAt
    rw [scaledDiff_apply zero_lt_one (hunit φ'), scaledDiff_apply hSpos hφ']
  have hdiff : HasSum
      (fun x : D4 => 2 * sumTerm D D.root.val φ ((2 : ℝ)^N) D.root.val x)
      (⟪D.u D.vertex,D.root.val⟫_ℝ -
        (∑' x : D4, sumTerm D D.root.val ψ 1 D.root.val x)) := by
    refine (hχ.sub hs.hasSum).congr_fun ?_
    intro x
    change 2 * sumTerm D D.root.val φ ((2 : ℝ)^N) D.root.val x =
      sumTerm D D.root.val χ 1 D.root.val x -
        sumTerm D D.root.val ψ 1 D.root.val x
    simp only [sumTerm, hadd, delta_add, hdelta]
    ring
  rw [← tsum_mul_left, hdiff.tsum_eq, sub_sub_cancel]

end BallRigidity

end

end
