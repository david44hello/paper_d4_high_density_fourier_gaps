-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ArbitraryArc

/-!
# The three-test product principle
Version 1.00. Part IV, Section 10. Normalize and center each factor separately.
The growth radii of the three interpolants add under multiplication.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

/-- A sequence with an arbitrary uniform bound and spectrum in the closed
arc of half-width `d` about `c`, modulo one. -/
def BoundedArc (c d : ℝ) (a : SeqC) : Prop :=
  (∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) ∧
  ∀ x : ℝ, Wave a x → ∃ k : ℤ, |x - c - (k : ℝ)| ≤ d

variable {a b u : SeqC} {c d r c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

theorem BoundedArc.of_arcAt (ha : ArcAt c d a) : BoundedArc c d a :=
  ⟨⟨1, ha.1⟩, ((arcAt_iff_spectrum c d a).mp ha).2⟩

theorem BoundedArc.nonneg (ha : BoundedArc c d a) (ha' : ∃ n, a n ≠ 0) : 0 ≤ d := by
  obtain ⟨n, hn⟩ := ha'
  by_contra hd
  apply hn
  refine absent_zero ?_ n
  intro x hx
  obtain ⟨k, hk⟩ := ha.2 x hx
  exact hd ((abs_nonneg _).trans hk)

/-- Scaling to the unit disk and modulating to center zero preserve precisely
the nonzero samples. The interpolant only needs to reproduce this support. -/
theorem BoundedArc.interpolate_support (ha : BoundedArc c d a)
    (hd : 0 ≤ d) (hr : d < r) (hs : r < 1/2) :
    ∃ F, Growth r F ∧ ∀ n : ℤ, F n ≠ 0 ↔ a n ≠ 0 := by
  obtain ⟨M, hM⟩ := ha.1
  let R : ℝ := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 M)
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let v : SeqC := fun n => a n / (R : ℂ)
  have hv : ArcAt c d v := by
    refine (arcAt_iff_spectrum c d v).mpr ⟨?_, ?_⟩
    · intro n
      dsimp only [v]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR, one_mul]
      exact (hM n).trans (le_max_right 1 M)
    · intro x hx
      have he : (fun n => (R : ℂ) * v n) = a := funext fun _ => mul_div_cancel₀ _ hne
      have hw := wave_scale hne hx
      rw [he] at hw
      exact ha.2 x hw
  obtain ⟨F, hF, hf⟩ := (ArcAt.center c d v hv).interpolate hd hr hs
  refine ⟨F, hF, fun n => ?_⟩
  rw [hf]
  simp [freq, v, hne]

/-- The three factors may have different centers and different norm bounds.
Nonempty support already implies that the corresponding half-width is nonnegative. -/
theorem BoundedArc.triple_intersection (ha : BoundedArc c₁ d₁ a)
    (hb : BoundedArc c₂ d₂ b) (hu : BoundedArc c₃ d₃ u) (hs : d₁ + d₂ + d₃ < 1/2)
    (ha' : ∃ i, a i ≠ 0) (hb' : ∃ j, b j ≠ 0) (hu' : ∃ k, u k ≠ 0) :
    ∃ n, a n ≠ 0 ∧ b n ≠ 0 ∧ u n ≠ 0 := by
  have h₁ := ha.nonneg ha'
  have h₂ := hb.nonneg hb'
  have h₃ := hu.nonneg hu'
  let ε := (1/2 - (d₁ + d₂ + d₃)) / 4
  have hp : 0 < ε := by unfold ε; linarith only [hs]
  have ht : (d₁ + ε) + (d₂ + ε) + (d₃ + ε) < 1/2 := by unfold ε; linarith only [hs]
  obtain ⟨F, hF, hf⟩ := ha.interpolate_support h₁ (lt_add_of_pos_right _ hp)
    (by linarith only [ht, h₂, h₃, hp])
  obtain ⟨G, hG, hg⟩ := hb.interpolate_support h₂ (lt_add_of_pos_right _ hp)
    (by linarith only [ht, h₁, h₃, hp])
  obtain ⟨H, hH, hh⟩ := hu.interpolate_support h₃ (lt_add_of_pos_right _ hp)
    (by linarith only [ht, h₁, h₂, hp])
  obtain ⟨i, hi⟩ := ha'
  obtain ⟨j, hj⟩ := hb'
  obtain ⟨k, hk⟩ := hu'
  -- Sampling uniqueness first gives a nonzero value of F * G. Its growth
  -- radius is the sum of the first two radii, leaving room for H.
  obtain ⟨m, hm, hm'⟩ := product_persistence (by linarith only [ht, h₃, hp]) hF hG
    ((hf i).mpr hi) ((hg j).mpr hj)
  obtain ⟨n, hn, hn'⟩ := product_persistence ht (hF.mul hG) hH
    (x := (m : ℂ)) (mul_ne_zero hm hm') ((hh k).mpr hk)
  exact ⟨n, (hf n).mp (left_ne_zero_of_mul hn), (hg n).mp (right_ne_zero_of_mul hn),
    (hh n).mp hn'⟩

private theorem triple_zero_of_intersection {ι : Type*} {A B C : ι → ℂ}
    (hi : (∃ i, A i ≠ 0) → (∃ j, B j ≠ 0) → (∃ k, C k ≠ 0) →
      ∃ n, A n ≠ 0 ∧ B n ≠ 0 ∧ C n ≠ 0)
    (hz : ∀ n, A n * B n * C n = 0) : A = 0 ∨ B = 0 ∨ C = 0 := by
  by_contra! hn
  obtain ⟨n, ha, hb, hc⟩ := hi
    (Function.ne_iff.mp hn.1) (Function.ne_iff.mp hn.2.1) (Function.ne_iff.mp hn.2.2)
  exact mul_ne_zero (mul_ne_zero ha hb) hc (hz n)

theorem BoundedArc.triple_zero (ha : BoundedArc c₁ d₁ a)
    (hb : BoundedArc c₂ d₂ b) (hu : BoundedArc c₃ d₃ u) (hs : d₁ + d₂ + d₃ < 1/2)
    (hz : ∀ n, a n * b n * u n = 0) : a = 0 ∨ b = 0 ∨ u = 0 :=
  triple_zero_of_intersection (ha.triple_intersection hb hu hs) hz

/-- The half-width is fixed for the array. The centers and bounds may
vary from slice to slice, in either coordinate. -/
def SliceArcs (d : ℝ) (f : ℤ × ℤ → ℂ) : Prop :=
  (∀ n, ∃ c, BoundedArc c d (fun m => f (m, n))) ∧
  (∀ m, ∃ c, BoundedArc c d (fun n => f (m, n)))

variable {f g h : ℤ × ℤ → ℂ}

/-- Intersect three nonempty rows to find a column meeting all three
supports. Intersect the three slices on that column to find a common point. -/
theorem SliceArcs.triple_intersection (hf : SliceArcs d₁ f) (hg : SliceArcs d₂ g)
    (hh : SliceArcs d₃ h) (hs : d₁ + d₂ + d₃ < 1/2)
    (hf' : ∃ z, f z ≠ 0) (hg' : ∃ z, g z ≠ 0) (hh' : ∃ z, h z ≠ 0) :
    ∃ z, f z ≠ 0 ∧ g z ≠ 0 ∧ h z ≠ 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := hf'
  obtain ⟨⟨k, l⟩, hkl⟩ := hg'
  obtain ⟨⟨p, q⟩, hpq⟩ := hh'
  obtain ⟨_, ha⟩ := hf.1 j
  obtain ⟨_, hb⟩ := hg.1 l
  obtain ⟨_, hu⟩ := hh.1 q
  obtain ⟨m, hm, hm', hm''⟩ := ha.triple_intersection hb hu hs ⟨i, hij⟩ ⟨k, hkl⟩ ⟨p, hpq⟩
  obtain ⟨_, ha'⟩ := hf.2 m
  obtain ⟨_, hb'⟩ := hg.2 m
  obtain ⟨_, hu'⟩ := hh.2 m
  obtain ⟨n, hn⟩ := ha'.triple_intersection hb' hu' hs ⟨j, hm⟩ ⟨l, hm'⟩ ⟨q, hm''⟩
  exact ⟨(m, n), hn⟩

/-- The product principle of Part IV, Section 10 for three tests. -/
theorem SliceArcs.triple_zero (hf : SliceArcs d₁ f) (hg : SliceArcs d₂ g)
    (hh : SliceArcs d₃ h) (hs : d₁ + d₂ + d₃ < 1/2)
    (hz : ∀ z, f z * g z * h z = 0) : f = 0 ∨ g = 0 ∨ h = 0 :=
  triple_zero_of_intersection (hf.triple_intersection hg hh hs) hz

/-- At the half-widths from (7) and twice the smaller half-width, the
first two tests at the chosen fiber force the third factor to vanish. -/
theorem SliceArcs.third_zero_of_two_tests
    (hf : SliceArcs 0.17 f) (hg : SliceArcs 0.17 g) (hh : SliceArcs 0.09 h)
    (hz : ∀ z, f z * g z * h z = 0)
    {z₀ : ℤ × ℤ} (hf₀ : f z₀ ≠ 0) (hg₀ : g z₀ ≠ 0) : h = 0 := by
  rcases hf.triple_zero hg hh (by norm_num) hz with h₁ | h₂ | h₃
  · exact (hf₀ (congrFun h₁ z₀)).elim
  · exact (hg₀ (congrFun h₂ z₀)).elim
  · exact h₃

end Projected
