-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

namespace Sample

private theorem eval_add_probe {ι : Type} (P : Sample ι)
    (p q : Probe4) (s : ℝ) (v : E4) :
    P.eval (p + q) s v = P.eval p s v + P.eval q s v := by
  simp only [Sample.eval, kernel, FourierTransform.fourier_add,
    SchwartzMap.add_apply, Complex.add_re, mul_add, Finset.sum_add_distrib]

private theorem controlled_of_zero {φ θ : Probe4} {v : E4}
    (hz : θ = 0 ∨ v = 0) : Controlled φ θ v := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro ι P s E t ψ _ hE _ _ _ hm
  have he : P.eval ψ s v = 0 := by
    rcases hz with hθ | hv
    · subst θ
      have hm0 : modified 0 φ 0 t := by
        intro k
        change (0 : ℂ) = 0 * (1 - φ (t • k))
        rw [zero_mul]
      rw [hm.unique hm0]
      have h := eval_add_probe P 0 0 s v
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    · simp only [Sample.eval, hv, inner_zero_left, zero_mul, Finset.sum_const_zero]
  rw [he, abs_zero, one_mul]
  exact hE

private theorem controlled_add_probe {φ θ₁ θ₂ : Probe4} {v : E4}
    (hc₁ : HasCompactSupport θ₁) (hc₂ : HasCompactSupport θ₂)
    (h₁ : Controlled φ θ₁ v) (h₂ : Controlled φ θ₂ v) :
    Controlled φ (θ₁ + θ₂) v := by
  obtain ⟨C, hC, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  refine ⟨C + B, add_pos hC hB, ?_⟩
  intro ι P s E t ψ hs hE hg ht ht1 hm
  obtain ⟨p, hp⟩ := make_modified hc₁ φ t
  obtain ⟨q, hq⟩ := make_modified hc₂ φ t
  have bp := h₁ P hs hE hg ht ht1 hp
  have bq := h₂ P hs hE hg ht ht1 hq
  rw [hm.unique (hp.add hq), eval_add_probe, add_mul]
  exact (abs_add_le _ _).trans (add_le_add bp bq)

private theorem controlled_add_vector {φ θ : Probe4} {v w : E4}
    (hv : Controlled φ θ v) (hw : Controlled φ θ w) :
    Controlled φ θ (v + w) := by
  obtain ⟨C, hC, hv⟩ := hv
  obtain ⟨B, hB, hw⟩ := hw
  refine ⟨C + B, add_pos hC hB, ?_⟩
  intro ι P s E t ψ hs hE hg ht ht1 hm
  have bv := hv P hs hE hg ht ht1 hm
  have bw := hw P hs hE hg ht ht1 hm
  have hid : P.eval ψ s (v + w) = P.eval ψ s v + P.eval ψ s w := by
    simp only [Sample.eval, inner_add_left, add_mul, Finset.sum_add_distrib]
  rw [hid, add_mul]
  exact (abs_add_le _ _).trans (add_le_add bv bw)

private theorem controlled_smul {φ θ : Probe4} {v : E4}
    (c : ℝ) (hv : Controlled φ θ v) :
    Controlled φ θ (c • v) := by
  obtain ⟨C, hC, h⟩ := hv
  refine ⟨|c| * C + 1, by positivity, ?_⟩
  intro ι P s E t ψ hs hE hg ht ht1 hm
  have hb := h P hs hE hg ht ht1 hm
  have hid : P.eval ψ s (c • v) = c * P.eval ψ s v := by
    simp only [Sample.eval, real_inner_smul_left, Finset.mul_sum, mul_assoc]
  rw [hid, abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg c)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hE

theorem patch {a : ℝ} (ha : 0 < a) (φ θ : Probe4) (hb : Band a θ)
    (H : ∀ (ψ : Probe4) (v : E4), InBand a v ψ → Controlled φ ψ v)
    (w : E4) : Controlled φ θ w := by
  refine (probe_induction
    (fun ψ => HasCompactSupport ψ ∧ Controlled φ ψ w)
    ?_ ?_ θ hb.1 ?_).2
  · refine ⟨?_, controlled_of_zero (Or.inl rfl)⟩
    refine HasCompactSupport.intro (isCompact_empty : IsCompact (∅ : Set E4)) ?_
    intro x _
    rfl
  · intro u v hu hv
    exact ⟨hu.1.add hv.1, controlled_add_probe hu.1 hv.1 hu.2 hv.2⟩
  · intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (ha.trans_le (hb.2 x hx).1)
    obtain ⟨U, hU, hxU, hw⟩ := local_carriers hx0 w
    refine ⟨U, hU, hxU, ?_⟩
    intro ψ hs hsub
    have hc : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset hb.1.isCompact (isClosed_tsupport ψ) hs
    have hbψ : Band a ψ := ⟨hc, fun z hz => hb.2 z (hs hz)⟩
    refine ⟨hc, ?_⟩
    induction hw using Submodule.span_induction with
    | mem v hv =>
        change ∀ z ∈ U, v ∈ dirs z at hv
        exact H ψ v ⟨(hv x hxU).1, hbψ, fun z hz => hv z (hsub hz)⟩
    | zero =>
        exact controlled_of_zero (Or.inr rfl)
    | add v u _ _ hv hu =>
        exact controlled_add_vector hv hu
    | smul c v _ hv =>
        exact controlled_smul c hv

end Sample

end BallRigidity

end

end
