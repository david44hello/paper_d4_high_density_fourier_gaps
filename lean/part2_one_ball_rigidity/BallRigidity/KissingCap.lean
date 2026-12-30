-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import FourierGaps.Reduction

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- A uniform enlargement of the first shell still contains at most
24 neighbors of any site in a separated configuration. -/
theorem kissing_cap (hk : Kissing) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Config), Separated X 0 → ∀ (i : X.Site) (F : Finset X.Site),
      i ∉ F → (∀ j ∈ F, dist (X.pos i) (X.pos j)^2 ≤ 2+η) → F.card ≤ 24 := by
  by_contra hf
  push Not at hf
  -- Choose 25 distinct occurrences and translate their center to zero.
  have bad (n : ℕ) : ∃ u : Fin 25 → E4,
      (∀ a, 2 ≤ ‖u a‖ ^ 2 ∧ ‖u a‖ ^ 2 ≤ 2 + step n) ∧
      ∀ a b, a ≠ b → 2 ≤ dist (u a) (u b) ^ 2 := by
    obtain ⟨X, hX, i, F, hi, hF, hcard⟩ := hf (step n) (step_pos n)
    have he : Nonempty (Fin 25 ↪ ↥F) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨e⟩ := he
    have hsep (j k : X.Site) (hjk : j ≠ k) :
        2 ≤ dist (X.pos j) (X.pos k) ^ 2 := by
      have hd := hX j k hjk
      rw [sub_zero] at hd
      exact (Real.sqrt_le_iff.mp hd).2
    refine ⟨fun a => X.pos (e a).val - X.pos i, ?_, ?_⟩
    · intro a
      have hia : i ≠ (e a).val := by
        intro heq
        apply hi
        rw [heq]
        exact (e a).property
      rw [← dist_eq_norm, dist_comm]
      exact ⟨hsep _ _ hia, hF _ (e a).property⟩
    · intro a b hab
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact hsep _ _ (fun heq => hab (e.injective (Subtype.ext heq)))
  choose u hu hsep using bad
  -- Extract a simultaneous limit of all 25 labeled vectors.
  let K (_ : Fin 25) := Metric.closedBall (0 : E4) 2
  have hc : IsCompact (Set.univ.pi K) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : E4) 2
  have hmem (n : ℕ) : u n ∈ Set.univ.pi K := by
    intro a _
    change u n a ∈ Metric.closedBall (0 : E4) 2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hstep : step n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [(hu n a).2, hstep]
  obtain ⟨v, _, s, hs, hv⟩ := hc.tendsto_subseq hmem
  have ht (a : Fin 25) : Tendsto (fun n => u (s n) a) atTop (𝓝 (v a)) :=
    tendsto_pi_nhds.mp hv a
  have hr : Tendsto (fun n => 2 + step (s n)) atTop (𝓝 (2 + (0 : ℝ))) :=
    tendsto_const_nhds.add (step_zero.comp hs.tendsto_atTop)
  rw [add_zero] at hr
  have hnorm (a : Fin 25) : ‖v a‖ ^ 2 = 2 := by
    have ha := (ht a).norm.pow 2
    exact le_antisymm
      (le_of_tendsto_of_tendsto ha hr (Eventually.of_forall fun n => (hu (s n) a).2))
      (ge_of_tendsto ha (Eventually.of_forall fun n => (hu (s n) a).1))
  have hdist (a b : Fin 25) (hab : a ≠ b) :
      2 ≤ dist (v a) (v b) ^ 2 :=
    ge_of_tendsto (((ht a).dist (ht b)).pow 2)
      (Eventually.of_forall fun n => hsep (s n) a b hab)
  -- Separation prevents any two labels from coalescing in the limit.
  have hinj : Function.Injective v := by
    intro a b heq
    by_contra hab
    have hd := hdist a b hab
    rw [heq, dist_self] at hd
    norm_num at hd
  let F : Finset E4 := Finset.univ.image v
  have hcard : F.card = 25 := by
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
  obtain ⟨O, hO⟩ := hk F (by omega) hnormF hdistF
  have hle : F.card ≤ (d4Shell 1).card := by
    calc
      F.card ≤ ((d4Shell 1).image (fun x => O x)).card := by
        apply Finset.card_le_card
        intro x hx
        have hx' : x ∈ (F : Set E4) := hx
        rw [hO] at hx'
        obtain ⟨y, hy, hyx⟩ := hx'
        exact Finset.mem_image.mpr ⟨y, hy, hyx⟩
      _ ≤ _ := Finset.card_image_le
  rw [hcard, card_d4Shell_one] at hle
  norm_num at hle

end BallRigidity
