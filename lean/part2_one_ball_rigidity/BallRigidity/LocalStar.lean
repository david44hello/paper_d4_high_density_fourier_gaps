-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.Reduction
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private def StarAlignment (δ : ℝ) (u : Fin 24 → E4) : Prop :=
  ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (f : d4Shell 1 → Fin 24),
    Function.Injective f ∧
    ∀ r : d4Shell 1, ‖u (f r) - O (r : E4)‖ < δ

/-- A sequence of increasingly accurate kissing configurations contains
a star that can be labeled within the prescribed tolerance. -/
private theorem align_star_sequence (hk : Kissing) {δ : ℝ} (hδ : 0 < δ)
    (e : ℕ → ℝ) (u : ℕ → Fin 24 → E4)
    (he : ∀ n, 0 ≤ e n) (hle : ∀ n, e n ≤ step n)
    (hu : ∀ n a, 2 - e n ≤ ‖u n a‖ ^ 2 ∧ ‖u n a‖ ^ 2 ≤ 2 + e n)
    (hsep : ∀ n a b, a ≠ b → 2 - e n ≤ dist (u n a) (u n b) ^ 2) :
    ∃ n : ℕ, StarAlignment δ (u n) := by
  have hz : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds step_zero he hle
  -- Extract a simultaneous limit of the 24 translated neighbors.
  let K (_ : Fin 24) := Metric.closedBall (0 : E4) 2
  have hc : IsCompact (Set.univ.pi K) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : E4) 2
  have hmem (n : ℕ) : u n ∈ Set.univ.pi K := by
    intro a _
    change u n a ∈ Metric.closedBall (0 : E4) 2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hstep : step n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [(hu n a).2, hle n, hstep]
  obtain ⟨v, _, s, hs, hv⟩ := hc.tendsto_subseq hmem
  have ht (a : Fin 24) : Tendsto (fun n => u (s n) a) atTop (𝓝 (v a)) :=
    tendsto_pi_nhds.mp hv a
  have hlo : Tendsto (fun n => 2 - e (s n)) atTop (𝓝 (2 - (0 : ℝ))) :=
    tendsto_const_nhds.sub (hz.comp hs.tendsto_atTop)
  have hup : Tendsto (fun n => 2 + e (s n)) atTop (𝓝 (2 + (0 : ℝ))) :=
    tendsto_const_nhds.add (hz.comp hs.tendsto_atTop)
  rw [sub_zero] at hlo
  rw [add_zero] at hup
  have hnorm (a : Fin 24) : ‖v a‖ ^ 2 = 2 := by
    have ha := (ht a).norm.pow 2
    exact le_antisymm
      (le_of_tendsto_of_tendsto ha hup
        (Eventually.of_forall fun n => (hu (s n) a).2))
      (le_of_tendsto_of_tendsto hlo ha
        (Eventually.of_forall fun n => (hu (s n) a).1))
  have hdist (a b : Fin 24) (hab : a ≠ b) :
      2 ≤ dist (v a) (v b) ^ 2 :=
    le_of_tendsto_of_tendsto hlo (((ht a).dist (ht b)).pow 2)
      (Eventually.of_forall fun n => hsep (s n) a b hab)
  -- The limiting separation keeps all 24 labels distinct.
  have hinj : Function.Injective v := by
    intro a b heq
    by_contra hab
    have hd := hdist a b hab
    rw [heq, dist_self] at hd
    norm_num at hd
  let F : Finset E4 := Finset.univ.image v
  have hcard : F.card = 24 := by
    unfold F
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hnormF : ∀ x ∈ F, ‖x‖ ^ 2 = 2 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hnorm a
  have hdistF : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 ≤ dist x y ^ 2 := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact hdist a b (fun hab => hxy (congrArg v hab))
  obtain ⟨O, hO⟩ := hk F (le_of_eq hcard.symm) hnormF hdistF
  -- Pull each rotated root back to its label in the limiting tuple.
  have hroot (r : d4Shell 1) : ∃ a : Fin 24, v a = O (r : E4) := by
    have hm : O (r : E4) ∈ (F : Set E4) := by
      rw [hO]
      exact ⟨(r : E4), r.property, rfl⟩
    have hm' : O (r : E4) ∈ F := hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm'
    exact ⟨a, ha⟩
  choose f hf using hroot
  have hfinj : Function.Injective f := by
    intro r t hrt
    apply Subtype.ext
    exact O.injective ((hf r).symm.trans ((congrArg v hrt).trans (hf t)))
  have hclose : ∀ᶠ n in atTop, ∀ a : Fin 24,
      dist (u (s n) a) (v a) < δ := by
    refine Filter.eventually_all.mpr fun a => ?_
    exact Metric.tendsto_nhds.mp (ht a) δ hδ
  obtain ⟨n, hn⟩ := hclose.exists
  refine ⟨s n, O, f, hfinj, ?_⟩
  intro r
  rw [← hf r, ← dist_eq_norm]
  exact hn (f r)

/-- Uniformly small squared-distance errors give a matched star at
every site of a regular configuration. -/
theorem star_tolerance (hk : Kissing) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a < 1/10 ∧ ∀ e : ℝ, 0 ≤ e → e ≤ a →
    ∀ X : Config, Regular X e → ∀ i : X.Site,
      MatchedStar δ e (Set.range X.pos) (X.pos i) := by
  by_contra hf
  push Not at hf
  -- Choose 24 witnesses at each offending site and translate it to zero.
  have bad (n : ℕ) : ∃ (e : ℝ) (u : Fin 24 → E4),
      0 ≤ e ∧ e ≤ step n ∧
      (∀ a, 2 - e ≤ ‖u a‖ ^ 2 ∧ ‖u a‖ ^ 2 ≤ 2 + e) ∧
      (∀ a b, a ≠ b → 2 - e ≤ dist (u a) (u b) ^ 2) ∧
      ¬ StarAlignment δ u := by
    have ha : min (step n) (1 / 20) < 1 / 10 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨e, he, hle, X, hX, i, hi⟩ :=
      hf (min (step n) (1 / 20)) (lt_min (step_pos n) (by norm_num)) ha
    have he1 : e ≤ 1 := (hle.trans (min_le_right _ _)).trans (by norm_num)
    obtain ⟨F, hcard, hiF, hF⟩ := (hX i).2
    have hemb : Nonempty (Fin 24 ↪ ↥F) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_coe]
      exact le_of_eq hcard.symm
    obtain ⟨j⟩ := hemb
    have hj (a : Fin 24) : (j a).val ≠ i := by
      intro heq
      apply hiF
      rw [← heq]
      exact (j a).property
    refine ⟨e, fun a => X.pos (j a).val - X.pos i, he,
      hle.trans (min_le_left _ _), ?_, ?_, ?_⟩
    · intro a
      rw [← dist_eq_norm, dist_comm]
      exact ⟨(hX i).1 _ (hj a), hF _ (j a).property⟩
    · intro a b hab
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact (hX (j a).val).1 (j b).val
        (fun heq => hab (j.injective (Subtype.ext heq.symm)))
    · rintro ⟨O, f, hfinj, hclose⟩
      apply hi
      have hinj : Function.Injective X.pos := by
        intro k l hkl
        by_contra hne
        have hd := (hX k).1 l (Ne.symm hne)
        rw [hkl, dist_self] at hd
        linarith only [hd, he1]
      have hsqrt : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hsqrt he
      refine ⟨⟨O, fun r => X.pos (j (f r)).val, ?_, ?_, hclose⟩, ?_⟩
      · intro r
        refine ⟨Set.mem_range_self _, fun h => hj (f r) (hinj h), ?_⟩
        refine le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg _) he)
        rw [add_sq, Real.sq_sqrt (by norm_num)]
        nlinarith only [hF _ (j (f r)).property, hmul, he, sq_nonneg e]
      · intro r t hrt
        exact hfinj (j.injective (Subtype.ext (hinj hrt)))
      · rintro q ⟨k, rfl⟩ hq
        have hki : k ≠ i := fun h => hq (congrArg X.pos h)
        refine le_of_sq_le_sq ?_ dist_nonneg
        rw [sub_sq, Real.sq_sqrt (by norm_num)]
        nlinarith only [(hX i).1 k hki, mul_le_mul_of_nonneg_right he1 he, hmul]
  choose e u he hle hu hsep hbad using bad
  obtain ⟨n, hn⟩ := align_star_sequence hk hδ e u he hle hu hsep
  exact hbad n hn

end BallRigidity
