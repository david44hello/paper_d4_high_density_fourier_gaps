-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.GapWitness
public import FourierGaps.LatticePoisson
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap

private theorem small_bump {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓢(E4, ℂ), f 0 = 1 ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.closedBall (0 : E4) r := by
  let b : ContDiffBump (0 : E4) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hc : HasCompactSupport (Complex.ofReal ∘ b) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_, hc, ?_⟩
  · change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · exact (tsupport_comp_subset Complex.ofReal_zero b).trans b.tsupport_eq.subset

/-- A frequency pairing integrally with all site differences cannot lie in the
punctured unit ball. Translating a small test by this frequency changes every
Fourier summand by the same nonzero phase. -/
theorem gap_minimum {Z : Config} (hg : Z.UnitGap) {v : E4} (hv : v ≠ 0)
    (hi : ∀ i j, ∃ m : ℤ, ⟪v, Z.pos i - Z.pos j⟫_ℝ = (m : ℝ)) : 1 ≤ ‖v‖ := by
  by_contra! hlt
  obtain ⟨r, hr, hsmall⟩ := exists_between
    (lt_min (norm_pos_iff.mpr hv) (sub_pos.mpr hlt))
  obtain ⟨hrv, hr1⟩ := lt_min_iff.mp hsmall
  obtain ⟨f, hf0, hfc, hfs⟩ := small_bump hr
  have hf := hg f hfc (hfs.trans (Metric.closedBall_subset_ball (hrv.trans hlt)))
  rw [hf0, mul_one] at hf
  -- Center the second test at -v so that its support misses zero.
  let g := SchwartzMap.compSubConstCLM ℂ (-v) f
  have hgs : tsupport g ⊆ Metric.closedBall (-v) r := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have hx' := hfs (subset_tsupport f (show f (x - -v) ≠ 0 from hx))
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx'
  have hgc : HasCompactSupport g := IsCompact.of_isClosed_subset
    (isCompact_closedBall (-v) r) (isClosed_tsupport g) hgs
  have hball : r + dist (-v) 0 < 1 := by
    rw [dist_zero_right, norm_neg]
    exact lt_sub_iff_add_lt.mp hr1
  have hg0 : g 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hrv.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_left, norm_neg] using hgs h)
  have hsum := hg g hgc (hgs.trans (Metric.closedBall_subset_ball' hball))
  rw [hg0, mul_zero] at hsum
  obtain ⟨j⟩ := gap_site hg
  let phase (i : Z.Site) := Complex.exp (2 * Real.pi * Complex.I * (⟪v, Z.pos i⟫_ℝ : ℂ))
  have hphase (i : Z.Site) : phase i = phase j := by
    obtain ⟨m, hm⟩ := hi i j
    rw [inner_sub_right] at hm
    unfold phase
    rw [sub_eq_iff_eq_add.mp hm, Complex.ofReal_add, Complex.ofReal_intCast,
      mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, one_mul]
  apply mul_ne_zero (show phase j ≠ 0 from Complex.exp_ne_zero _) (by norm_num : (1 / 2 : ℂ) ≠ 0)
  refine HasSum.unique ((hf.mul_left (phase j)).congr_fun ?_) hsum
  intro i
  exact (fourier_lattice_translate f v (Z.pos i)).trans
    (congrArg (· * (𝓕 f) (Z.pos i)) (hphase i))

/-- The sites of a configuration with the unit gap lie in no affine hyperplane. -/
theorem exists_inner_sub_ne_zero {Z : Config} (hg : Z.UnitGap) {z : E4} (hz : z ≠ 0) :
    ∃ i j, ⟪z, Z.pos i - Z.pos j⟫_ℝ ≠ 0 := by
  by_contra! h
  let v := ((1 / 2 : ℝ) * ‖z‖⁻¹) • z
  have hn : ‖v‖ = 1 / 2 :=
    norm_smul_inv_norm' (𝕜 := ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 2) hz
  have hv : v ≠ 0 := norm_pos_iff.mp (by rw [hn]; norm_num)
  have hmin := gap_minimum hg hv (fun i j => ⟨0, by simp [v, real_inner_smul_left, h i j]⟩)
  rw [hn] at hmin
  norm_num at hmin

end Projected
