-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Limits
public import BallRigidity.RigidShell
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem edge_chart_equiv {X : Config} {e η : ℝ} (hr : Regular X e)
    (he : e ≤ 1/100) (ch : ConcreteChart e η (Set.range X.pos)) :
    ∃ φ : D4 ≃ X.Site, ∀ x : D4, X.pos (φ x) = ch.map x.val := by
  have hX : Function.Injective X.pos := by
    intro i j hij
    by_contra hne
    have hd := (hr i).1 j (Ne.symm hne)
    rw [hij, dist_self] at hd
    linarith only [hd, he]
  have hc : Function.Injective ch.map := by
    intro x y hxy
    have hl := ch.inv_lip x y
    rw [hxy, sub_self, norm_zero] at hl
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hl]))
  have hlift (x : D4) : ∃ i : X.Site, X.pos i = ch.map x.val := by
    change ch.map x.val ∈ Set.range X.pos
    exact (Set.ext_iff.mp ch.image_D4 _).mp ⟨x.val, x.property, rfl⟩
  choose g hg using hlift
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hc
      rw [← hg x, ← hg y, hxy]
    · intro i
      have hi : X.pos i ∈ ch.map '' D4 := by
        rw [ch.image_D4]
        exact Set.mem_range_self i
      obtain ⟨x, hx, hxi⟩ := hi
      exact ⟨⟨x, hx⟩, hX ((hg ⟨x, hx⟩).trans hxi)⟩
  exact ⟨Equiv.ofBijective g hbij, hg⟩

private theorem edge_nonroot_sep {e η : ℝ} {P : Set E4}
    (ch : ConcreteChart e η P) {x y : D4} (hne : y ≠ x)
    (hnr : y.val - x.val ∉ d4Shell 1) :
    9/5 ≤ ‖ch.map y.val - ch.map x.val‖ := by
  have hv : y.val ≠ x.val := fun h => hne (Subtype.ext h)
  have hmem := d4_sub_mem y.property x.property
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ hmem
  have hm0 : m ≠ 0 := by
    intro hz
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
    rw [hm, hz] at hp
    norm_num at hp
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1] at hm
    exact hnr (mem_d4Shell_iff.mpr ⟨hmem, hm⟩)
  have hm2 : 2 ≤ m := by omega
  have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hnorm : 2 ≤ ‖y.val - x.val‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith only [hm, hm2']
  linarith only [hnorm, ch.inv_lip y.val x.val]

theorem near_edge {X : Config} {e η f : ℝ} (h : HasError X e) (he : 0 < e) (he' : e ≤ 1/100)
    (hf : 0 ≤ f) (hf' : f < e) (ch : ConcreteChart e η (Set.range X.pos)) :
    ∃ (x : D4) (r : ↥(d4Shell 1)), f < |‖ch.map (x.val+r.val) - ch.map x.val‖^2 - 2| ∧
      |‖ch.map (x.val+r.val) - ch.map x.val‖^2 - 2| ≤ e := by
  obtain ⟨φ, hφ⟩ := edge_chart_equiv h.1 he' ch
  have hpos (i : X.Site) : X.pos i = ch.map (φ.symm i).val := by
    simpa only [Equiv.apply_symm_apply] using hφ (φ.symm i)
  by_contra hn
  apply h.2 f hf'
  intro i
  obtain ⟨F, hcard, hi, hu⟩ := (h.1 i).2
  let d : X.Site → E4 := fun j => (φ.symm j).val - (φ.symm i).val
  have hd : Function.Injective d := by
    intro j k hjk
    unfold d at hjk
    exact φ.symm.injective (Subtype.ext (sub_left_inj.mp hjk))
  have hdist (j : X.Site) :
      dist (X.pos i) (X.pos j) =
        ‖ch.map (φ.symm j).val - ch.map (φ.symm i).val‖ := by
    rw [dist_comm, dist_eq_norm, hpos i, hpos j]
  have hne (j : X.Site) (hj : j ∈ F) : j ≠ i :=
    fun hji => hi (hji ▸ hj)
  have hfar (j : X.Site) (hji : j ≠ i) (hnr : d j ∉ d4Shell 1) :
      2 + e < dist (X.pos i) (X.pos j) ^ 2 := by
    have hji' : φ.symm j ≠ φ.symm i :=
      fun h' => hji (φ.symm.injective h')
    have hsep := edge_nonroot_sep ch hji' hnr
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/5) hsep 2
    rw [hdist j]
    linarith only [hsq, he']
  -- The 24 distinct witness displacements exhaust the first shell.
  have hsub : F.image d ⊆ d4Shell 1 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    by_contra hnr
    exact (hfar j (hne j hj) hnr).not_ge (hu j hj)
  have heq : F.image d = d4Shell 1 := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    apply le_of_eq
    rw [Finset.card_image_of_injective _ hd, hcard, card_d4Shell_one]
  -- Every root edge has squared error at most e, hence at most f
  -- under the negation of the conclusion.
  have hsmall (j : X.Site) (hr : d j ∈ d4Shell 1) :
      |dist (X.pos i) (X.pos j) ^ 2 - 2| ≤ f := by
    have hj : j ∈ F := by
      rw [← heq] at hr
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hr
      rwa [← hd hkj]
    have hb : |dist (X.pos i) (X.pos j) ^ 2 - 2| ≤ e := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [(h.1 i).1 j (hne j hj)]
      · linarith only [hu j hj]
    apply le_of_not_gt
    intro hgt
    have hstep : (φ.symm i).val + d j = (φ.symm j).val :=
      add_sub_cancel _ _
    rw [hdist j, ← hstep] at hgt hb
    exact hn ⟨φ.symm i, ⟨d j, hr⟩, hgt, hb⟩
  constructor
  · intro j hji
    by_cases hr : d j ∈ d4Shell 1
    · linarith only [(abs_le.mp (hsmall j hr)).1]
    · linarith only [hfar j hji hr, he, hf]
  · refine ⟨F, hcard, hi, ?_⟩
    intro j hj
    have hr : d j ∈ d4Shell 1 := hsub (Finset.mem_image_of_mem d hj)
    linarith only [(abs_le.mp (hsmall j hr)).2]

end BallRigidity
