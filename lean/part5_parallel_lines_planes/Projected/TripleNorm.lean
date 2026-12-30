-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.Triple

/-!
# Unit modulus from two tests
Version 1.00. Part IV, Section 10. Interpolate the narrow slice and multiply
by its reflection to test the squared modulus at integer samples.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

variable {a b u : SeqC} {c d r c₁ c₂ c₃ : ℝ}

/-- Centering preserves sample norms. Undo the normalization used to put
the sequence in the unit disk before testing those norms. -/
private theorem BoundedArc.interpolate_norm (ha : BoundedArc c d a)
    (hd : 0 ≤ d) (hr : d < r) (hs : r < 1/2) :
    ∃ H, Growth r H ∧ ∀ n : ℤ, ‖H n‖ = ‖a n‖ := by
  obtain ⟨M, hM⟩ := ha.1
  let R : ℝ := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 M)
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let v : SeqC := fun n => a n / (R : ℂ)
  have he (n : ℤ) : (R : ℂ) * v n = a n := mul_div_cancel₀ _ hne
  have hv : ArcAt c d v := by
    refine (arcAt_iff_spectrum c d v).mpr ⟨?_, ?_⟩
    · intro n
      dsimp only [v]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR, one_mul]
      exact (hM n).trans (le_max_right 1 M)
    · intro x hx
      have hw := wave_scale hne hx
      rw [funext he] at hw
      exact ha.2 x hw
  obtain ⟨F, ⟨hF, C, hC, hb⟩, hf⟩ := (ArcAt.center c d v hv).interpolate hd hr hs
  refine ⟨fun z => (R : ℂ) * F z, ?_, fun n => ?_⟩
  · refine ⟨(differentiable_const _).mul hF, R * C, by positivity, fun z => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z) hR.le
  · change ‖(R : ℂ) * F n‖ = ‖a n‖
    rw [hf n, mul_left_comm, he n]
    simp [norm_freq]

/-- The integer zeros of the entire function 1 - H · mirror H are exactly
the samples where the original sequence has modulus one. -/
private theorem BoundedArc.modulus_defect (hu : BoundedArc c 0.045 u) :
    ∃ D, Growth 0.10 D ∧ ∀ n : ℤ, D n ≠ 0 ↔ ‖u n‖ ≠ 1 := by
  obtain ⟨H, hH, hh⟩ := hu.interpolate_norm (r := 0.05)
    (by norm_num) (by norm_num) (by norm_num)
  have hm : Growth 0.10 (fun z => H z * mirror H z) := by
    rw [show (0.10 : ℝ) = 0.05 + 0.05 by norm_num]
    exact hH.mul hH.reflect
  refine ⟨fun z => 1 - H z * mirror H z, ?_, fun n => ?_⟩
  · obtain ⟨_, C, hC, hb⟩ := hm.sub_one (by norm_num)
    refine ⟨(differentiable_const _).sub hm.1, C, hC, fun z => ?_⟩
    rw [norm_sub_rev]
    exact hb z
  · apply not_congr
    rw [sub_eq_zero, mirror_sample, hh n, ← Complex.ofReal_one, Complex.ofReal_inj, eq_comm]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (u n)) zero_le_one)

/-- The two test interpolants and the modulus defect have total growth
radius 0.46, strictly below the sampling threshold. -/
private theorem BoundedArc.intersect_modulus_defect (ha : BoundedArc c₁ 0.17 a)
    (hb : BoundedArc c₂ 0.17 b) (hu : BoundedArc c₃ 0.045 u)
    {i j k : ℤ} (hi : a i ≠ 0) (hj : b j ≠ 0) (hk : ‖u k‖ ≠ 1) :
    ∃ n, a n ≠ 0 ∧ b n ≠ 0 ∧ ‖u n‖ ≠ 1 := by
  obtain ⟨F, hF, hf⟩ := ha.interpolate_support (r := 0.18)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨G, hG, hg⟩ := hb.interpolate_support (r := 0.18)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hd⟩ := hu.modulus_defect
  obtain ⟨m, hm, hm'⟩ := product_persistence (by norm_num) hF hG
    ((hf i).mpr hi) ((hg j).mpr hj)
  obtain ⟨n, hn, hn'⟩ := product_persistence (by norm_num) (hF.mul hG) hD
    (x := (m : ℂ)) (mul_ne_zero hm hm') ((hd k).mpr hk)
  exact ⟨n, (hf n).mp (left_ne_zero_of_mul hn), (hg n).mp (right_ne_zero_of_mul hn),
    (hd n).mp hn'⟩

/-- If the modulus fails anywhere, three rows give a column meeting both
test supports and the failure set. On that column they meet at one label. -/
theorem SliceArcs.two_tests_modulus {f g h : Label → ℂ}
    (hf : SliceArcs 0.17 f) (hg : SliceArcs 0.17 g) (hh : SliceArcs 0.045 h)
    (hf' : ∃ z, f z ≠ 0) (hg' : ∃ z, g z ≠ 0)
    (hs : ∀ z, f z ≠ 0 → g z ≠ 0 → ‖h z‖ = 1) : ∀ z, ‖h z‖ = 1 := by
  obtain ⟨⟨i, j⟩, hij⟩ := hf'
  obtain ⟨⟨k, l⟩, hkl⟩ := hg'
  rintro ⟨p, q⟩
  by_contra hpq
  obtain ⟨_, ha⟩ := hf.1 j
  obtain ⟨_, hb⟩ := hg.1 l
  obtain ⟨_, hu⟩ := hh.1 q
  obtain ⟨m, hm, hm', hm''⟩ := ha.intersect_modulus_defect hb hu
    (i := i) (j := k) (k := p) hij hkl hpq
  obtain ⟨_, ha'⟩ := hf.2 m
  obtain ⟨_, hb'⟩ := hg.2 m
  obtain ⟨_, hu'⟩ := hh.2 m
  obtain ⟨n, hn, hn', hn''⟩ := ha'.intersect_modulus_defect hb' hu'
    (i := j) (j := l) (k := q) hm hm' hm''
  exact hn'' (hs (m, n) hn hn')

end Projected
