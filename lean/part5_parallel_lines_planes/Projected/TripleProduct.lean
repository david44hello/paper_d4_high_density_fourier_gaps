-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.Triple

/-!
# Product identities from two tests
Version 1.00. Part IV, Section 10. Center the four narrow factors by the
same modulation so that their two products have the same phase at each sample.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

/-- Both families of slices have the specified common center and half-width. -/
def SliceArcsAt (c d : ℝ) (f : Label → ℂ) : Prop :=
  (∀ j, BoundedArc c d (fun i => f (i, j))) ∧
  (∀ i, BoundedArc c d (fun j => f (i, j)))

variable {a b h k m n : SeqC} {c c₁ c₂ : ℝ}

/-- Restore the original scale after interpolation, keeping the centering phase. -/
private theorem BoundedArc.interpolate_centered (ha : BoundedArc c 0.045 a) :
    ∃ F, Growth 0.05 F ∧ ∀ i : ℤ, F i = freq (-c) i * a i := by
  obtain ⟨M, hM⟩ := ha.1
  let R : ℝ := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 M)
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let v : SeqC := fun i => a i / (R : ℂ)
  have he (i : ℤ) : (R : ℂ) * v i = a i := mul_div_cancel₀ _ hne
  have hv : ArcAt c 0.045 v := by
    refine (arcAt_iff_spectrum _ _ _).mpr ⟨?_, ?_⟩
    · intro i
      dsimp only [v]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR, one_mul]
      exact (hM i).trans (le_max_right 1 M)
    · intro x hx
      have hw := wave_scale hne hx
      rw [funext he] at hw
      exact ha.2 x hw
  obtain ⟨F, ⟨hF, C, hC, hb⟩, hf⟩ := (ArcAt.center _ _ _ hv).interpolate
    (r := 0.05) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun z => (R : ℂ) * F z, ?_, fun i => ?_⟩
  · refine ⟨(differentiable_const _).mul hF, R * C, by positivity, fun z => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z) hR.le
  · change (R : ℂ) * F i = freq (-c) i * a i
    rw [hf i, mul_left_comm, he i]

private theorem growth_sub {r : ℝ} {F G : ℂ → ℂ} (hf : Growth r F) (hg : Growth r G) :
    Growth r (fun z => F z - G z) := by
  obtain ⟨hF, C, hC, hb⟩ := hf
  obtain ⟨hG, D, hD, hd⟩ := hg
  refine ⟨hF.sub hG, C + D, add_pos hC hD, fun z => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z) (hd z))

/-- The same nonzero phase multiplies both products, so the integer zeros
of their interpolated difference are precisely the samples of agreement. -/
private theorem BoundedArc.product_defect (hh : BoundedArc c 0.045 h)
    (hk : BoundedArc c 0.045 k) (hm : BoundedArc c 0.045 m) (hn : BoundedArc c 0.045 n) :
    ∃ D, Growth 0.10 D ∧ ∀ i : ℤ, D i ≠ 0 ↔ h i * k i ≠ m i * n i := by
  obtain ⟨H, hH, he⟩ := hh.interpolate_centered
  obtain ⟨K, hK, ke⟩ := hk.interpolate_centered
  obtain ⟨M, hM, me⟩ := hm.interpolate_centered
  obtain ⟨N, hN, ne⟩ := hn.interpolate_centered
  rw [show (0.10 : ℝ) = 0.05 + 0.05 by norm_num]
  refine ⟨_, growth_sub (hH.mul hK) (hM.mul hN), fun i => ?_⟩
  rw [he i, ke i, me i, ne i, mul_mul_mul_comm _ (h i), mul_mul_mul_comm _ (m i),
    ← mul_sub, mul_ne_zero_iff, sub_ne_zero]
  simp [freq]

/-- A failure of the identity meets both test supports since the three
growth radii sum to 0.46, below the sampling threshold. -/
private theorem BoundedArc.intersect_product_defect (ha : BoundedArc c₁ 0.17 a)
    (hb : BoundedArc c₂ 0.17 b) (hh : BoundedArc c 0.045 h) (hk : BoundedArc c 0.045 k)
    (hm : BoundedArc c 0.045 m) (hn : BoundedArc c 0.045 n)
    {i j p : ℤ} (hi : a i ≠ 0) (hj : b j ≠ 0) (hp : h p * k p ≠ m p * n p) :
    ∃ t, a t ≠ 0 ∧ b t ≠ 0 ∧ h t * k t ≠ m t * n t := by
  obtain ⟨F, hF, hf⟩ := ha.interpolate_support (r := 0.18)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨G, hG, hg⟩ := hb.interpolate_support (r := 0.18)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hd⟩ := hh.product_defect hk hm hn
  obtain ⟨s, hs, hs'⟩ := product_persistence (by norm_num) hF hG
    ((hf i).mpr hi) ((hg j).mpr hj)
  obtain ⟨t, ht, ht'⟩ := product_persistence (by norm_num) (hF.mul hG) hD
    (x := (s : ℂ)) (mul_ne_zero hs hs') ((hd p).mpr hp)
  exact ⟨t, (hf t).mp (left_ne_zero_of_mul ht), (hg t).mp (right_ne_zero_of_mul ht),
    (hd t).mp ht'⟩

/-- An identity on the common support of the two tests holds on all labels.
First find a column meeting both supports and the failure set, then a single
label on that column meeting all three. -/
theorem SliceArcs.two_tests_product {f g h k m n : Label → ℂ}
    (hf : SliceArcs 0.17 f) (hg : SliceArcs 0.17 g)
    (hh : SliceArcsAt (1 / 2) 0.045 h) (hk : SliceArcsAt (1 / 2) 0.045 k)
    (hm : SliceArcsAt (1 / 2) 0.045 m) (hn : SliceArcsAt (1 / 2) 0.045 n)
    (hf' : ∃ z, f z ≠ 0) (hg' : ∃ z, g z ≠ 0)
    (hs : ∀ z, f z ≠ 0 → g z ≠ 0 → h z * k z = m z * n z) :
    ∀ z, h z * k z = m z * n z := by
  obtain ⟨⟨i, j⟩, hij⟩ := hf'
  obtain ⟨⟨u, v⟩, huv⟩ := hg'
  rintro ⟨p, q⟩
  by_contra hpq
  obtain ⟨_, ha⟩ := hf.1 j
  obtain ⟨_, hb⟩ := hg.1 v
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := ha.intersect_product_defect hb
    (hh.1 q) (hk.1 q) (hm.1 q) (hn.1 q) (i := i) (j := u) (p := p) hij huv hpq
  obtain ⟨_, ha'⟩ := hf.2 s
  obtain ⟨_, hb'⟩ := hg.2 s
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := ha'.intersect_product_defect hb'
    (hh.2 s) (hk.2 s) (hm.2 s) (hn.2 s) (i := j) (j := v) (p := q) hs₁ hs₂ hs₃
  exact ht₃ (hs (s, t) ht₁ ht₂)

end Projected
