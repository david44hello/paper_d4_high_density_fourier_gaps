-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ConeAxis
public import BallRigidity.ConeSign
public import BallRigidity.ConeParity
public import BallRigidity.ConeRound
public import BallRigidity.ConeTaylor

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

private theorem positive_atom {n v : E4} (hn : ‖n‖ = 1) (hv : v ∈ phaseFamily n) :
    ∃ (B : E4 → ℂ) (r : ℝ), ConeForm n n B ∧ 0 < r ∧
      ∀ u, r * phaseCost v u ≤ (B u).re := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := phase_family_inward hn hv
  obtain ⟨r,hr,C,hC,hp⟩ := residual_positive (n := n) v
  have h := hC.add (ConeForm.smul r
    ((ConeForm.atom v h₁ h₂).add (ConeForm.atom (flipZeros n v) h₃ h₄)))
  rw [← neg_add, smul_neg, add_neg_cancel_right] at h
  refine ⟨_,r,h,hr,fun u => ?_⟩
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re, Complex.one_re, phaseCost]
  have hc := mul_nonneg hr.le (cost_nonneg (flipZeros n v) u)
  unfold phaseCost at hc
  linarith only [hc,hp u]

private theorem positive_family {n : E4} (hn : ‖n‖ = 1)
    (S : Finset E4) (hs : S ⊆ phaseFamily n) :
    ∃ (B : E4 → ℂ) (r : ℝ), ConeForm n n B ∧ 0 < r ∧
      ∀ u, r * (∑ v ∈ S, phaseCost v u) ≤ (B u).re := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨B,hB,hp⟩ := axes_positive (n := n) (w := n)
      (fun i => ⟨id, fun hi => mul_self_pos.mpr hi⟩)
    exact ⟨B,1,hB,zero_lt_one,fun u => by simpa using hp u⟩
  | @insert v S hv ih =>
    obtain ⟨B,r,hB,hr,hb⟩ := positive_atom hn (hs (Finset.mem_insert_self v S))
    obtain ⟨C,s,hC,hs',hc⟩ := ih ((Finset.subset_insert v S).trans hs)
    have h := ConeForm.smul (1/2) (hB.add hC)
    rw [← two_smul ℝ n, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
      one_smul] at h
    refine ⟨_, min r s/2, h, by positivity, fun u => ?_⟩
    rw [Finset.sum_insert hv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      zero_mul, sub_zero]
    have hx := (mul_le_mul_of_nonneg_right (min_le_left r s) (cost_nonneg v u)).trans (hb u)
    have hy := (mul_le_mul_of_nonneg_right (min_le_right r s)
      (Finset.sum_nonneg (s := S) (fun v _ => cost_nonneg v u))).trans (hc u)
    linarith only [hx,hy]

theorem coercive_cone {n : E4} (hn : ‖n‖ = 1) :
    ∃ (B : E4 → ℂ) (c : ℝ), ConeForm n n B ∧ 0 < c ∧
      ∀ u, c * latticeDist u ^ 2 ≤ (B u).re := by
  obtain ⟨B,r,hB,hr,h⟩ := positive_family hn (phaseFamily n) (Finset.Subset.refl _)
  refine ⟨B,r/100,hB,by positivity,?_⟩
  intro u
  let L := ∑ v ∈ phaseFamily n, phaseCost v u
  have hL : 0 ≤ L := Finset.sum_nonneg (fun v _ => cost_nonneg v u)
  have hround (v : E4) (hv : v ∈ phaseFamily n) :
      ∃ z : ℤ, |⟪v,u⟫_ℝ - (z:ℝ)| ≤ Real.sqrt L := by
    obtain ⟨z,hz⟩ := cost_round v u
    refine ⟨z,?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hz.trans (Finset.single_le_sum
      (f := fun v => phaseCost v u) (fun v _ => cost_nonneg v u) hv))
  have hs (i : Fin 4) : baseSign n i = 1 ∨ baseSign n i = -1 := by
    unfold baseSign; split <;> simp
  have hle := lattice_parity_bound u _ hs (Real.sqrt_nonneg L)
    (near_axis (Real.sqrt_nonneg L) hround)
    (hround _ (Finset.mem_insert_self _ _))
  have hsq := pow_le_pow_left₀ (show 0 ≤ latticeDist u from Metric.infDist_nonneg) hle 2
  rw [mul_pow, Real.sq_sqrt hL] at hsq
  refine le_trans ?_ (h u)
  change _ ≤ r*L
  linarith only [mul_le_mul_of_nonneg_left hsq hr.le]

end BallRigidity
