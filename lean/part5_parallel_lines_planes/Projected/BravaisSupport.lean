-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# Support and separation on a Bravais fiber
Version 1.00. In Part IV §10 both tests sample the same reciprocal lattice, even with different physical origins.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality

namespace Mixed
variable {X : Config} (D : Mixed X) {z : Label} {b u : Pair} {ε : ℝ}

/-- A physical translation changes the phase in the Poisson sum but preserves
the basis of the coset and hence the set of possible frequencies. -/
theorem coset_support (hc : Coset X (D.fiber z) D.a b) (hu : Axes D.a u)
    {p ν : E4} {g h : Test} (hn : NearTest u ν ε g h) (hne : D.eval u p g h z ≠ 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h,
      synth u s t ∈ planeDual D.a b ∧ dist (synth u s t) ν < ε := by
  have hc' : Coset (X.translate (-p)) (D.fiber z) D.a b := by
    obtain ⟨hi, ho, x, e, he⟩ := hc
    refine ⟨hi, ho, x + -p, e, fun m => ?_⟩
    change X.pos (e m).val + -p = _
    rw [he, add_right_comm]
  obtain ⟨i⟩ := D.nonempty z
  have hex : ∃ w : planeDual D.a b, dualSample u g h w.val ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hs := coset_sum hc' hu D.ha i g h
    simp only [planarTransform, hzero, zero_mul, tsum_zero, mul_zero] at hs
    apply hne
    unfold eval
    apply mul_eq_zero.mpr
    right
    simpa only [Config.translate, sub_eq_add_neg] using hs.tsum_eq
  obtain ⟨w, hw⟩ := hex
  unfold dualSample at hw
  have hs := subset_tsupport g (left_ne_zero_of_mul hw)
  have ht := subset_tsupport h (right_ne_zero_of_mul hw)
  refine ⟨_, hs, _, ht, ?_, hn.2.2 _ hs _ ht⟩
  rw [hu.coords_synth D.ha w.property.1]
  exact w.property

theorem bravais_support (hb : Bravais X (D.fiber z) D.a) (hu : Axes D.a u)
    {p ν : E4} {g h : Test} (hn : NearTest u ν ε g h) (hne : D.eval u p g h z ≠ 0) :
    ∃ b, Coset X (D.fiber z) D.a b ∧ ∃ s ∈ tsupport g, ∃ t ∈ tsupport h,
      synth u s t ∈ planeDual D.a b ∧ dist (synth u s t) ν < ε := by
  obtain ⟨b, hc⟩ := hb
  exact ⟨b, hc, D.coset_support hc hu hn hne⟩

/-- Two nonzero probes on a Bravais fiber hit either the same reciprocal
point or two points separated by the disk gap. -/
theorem bravais_separation (hb : Bravais X (D.fiber z) D.a) (hu : Axes D.a u)
    {p₁ p₂ ν₁ ν₂ : E4} {g₁ h₁ g₂ h₂ : Test}
    (hn₁ : NearTest u ν₁ ε g₁ h₁) (hn₂ : NearTest u ν₂ ε g₂ h₂)
    (he₁ : D.eval u p₁ g₁ h₁ z ≠ 0) (he₂ : D.eval u p₂ g₂ h₂ z ≠ 0) :
    ∃ w₁ w₂, dist w₁ ν₁ < ε ∧ dist w₂ ν₂ < ε ∧
      (w₁ = w₂ ∨ 0.56 ≤ dist w₁ w₂) := by
  obtain ⟨b, hc, s₁, _, t₁, _, hw₁, hd₁⟩ := D.bravais_support hb hu hn₁ he₁
  obtain ⟨s₂, _, t₂, _, hw₂, hd₂⟩ := D.coset_support hc hu hn₂ he₂
  refine ⟨synth u s₁ t₁, synth u s₂ t₂, hd₁, hd₂, or_iff_not_imp_left.mpr ?_⟩
  intro hne
  obtain ⟨i⟩ := D.nonempty z
  have hmin := (coset_parameters (by linarith [D.data.low] : 0 < D.M) hc D.ha (D.disk z) i).2
    _ (dual_difference hw₁ hw₂) (sub_ne_zero.mpr hne)
  rw [dist_eq_norm]
  nlinarith [D.data.low, norm_nonneg (synth u s₁ t₁ - synth u s₂ t₂)]

end Mixed
end Projected
