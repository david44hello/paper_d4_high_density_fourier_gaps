-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

/-- Rescale a 24-point configuration to the unit sphere and cancel
the common scale after applying the orthogonal equivalence. -/
private theorem kissing_exactly_24 (hk : DLMK_Kissing24) (F : Finset E4)
    (hcard : F.card = 24) (hnorm : ∀ v ∈ F, ‖v‖ ^ 2 = 2)
    (hsep : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → 2 ≤ dist v w ^ 2) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, (F : Set E4) = O '' (↑(d4Shell 1) : Set E4) := by
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  let f : E4 → E4 := fun v => (1 / √2 : ℝ) • v
  have hf : Function.Injective f :=
    smul_right_injective E4 (one_div_ne_zero hsqrt.ne')
  have hcard' : (F.image f).card = 24 := by
    rw [Finset.card_image_of_injective _ hf, hcard]
  have hunit : ∀ u ∈ F.image f, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvnorm : ‖v‖ = √2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), hnorm v hv]
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hvnorm, one_div,
      inv_mul_cancel₀ hsqrt.ne']
  have hsep' : ∀ u ∈ F.image f, ∀ v ∈ F.image f, u ≠ v → 1 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy := hsep x hx y hy (fun h => huv (congrArg f h))
    rw [dist_eq_norm] at hxy
    have hle : √2 ≤ ‖x - y‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hxy⟩
    unfold f
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
    calc
      (1 : ℝ) = (√2)⁻¹ * √2 := (inv_mul_cancel₀ hsqrt.ne').symm
      _ ≤ (√2)⁻¹ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt.le)
  obtain ⟨O, hO⟩ := hk (F.image f) hcard' hunit hsep'
  have hroot (r : E4) : r ∈ D4Roots ↔ r ∈ d4Shell 1 := by
    simp only [D4Roots, Set.mem_setOf_eq, mem_d4Shell_iff, Nat.cast_one, mul_one]
  have hcomm (r : E4) : O ((1 / √2 : ℝ) • r) = f (O r) := by
    unfold f
    rw [map_smul]
  refine ⟨O, Set.ext fun v => ?_⟩
  have he := Set.ext_iff.mp hO (f v)
  rw [Finset.mem_coe, Finset.mem_image] at he
  constructor
  · intro hv
    obtain ⟨r, hr, hrv⟩ := he.mp ⟨v, hv, rfl⟩
    exact ⟨r, (hroot r).mp hr, hf ((hcomm r).symm.trans hrv)⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨x, hx, hxr⟩ := he.mpr ⟨r, (hroot r).mpr hr, hcomm r⟩
    rw [← hf hxr]
    exact hx

/-- Every 24-point subset is antipodal. An additional point would
allow an exchange that destroys antipodality. -/
theorem kissing_from_unit (hk : DLMK_Kissing24) : Kissing := by
  intro F hcard hnorm hsep
  have classify (S : Finset E4) (hSF : S ⊆ F) (hS : S.card = 24) :
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, (S : Set E4) = O '' (↑(d4Shell 1) : Set E4) :=
    kissing_exactly_24 hk S hS
      (fun v hv => hnorm v (hSF hv))
      (fun v hv w hw => hsep v (hSF hv) w (hSF hw))
  have antipodal (S : Finset E4) (hSF : S ⊆ F) (hS : S.card = 24)
      (v : E4) (hv : v ∈ S) : -v ∈ S := by
    obtain ⟨O, hO⟩ := classify S hSF hS
    change v ∈ (S : Set E4) at hv
    change -v ∈ (S : Set E4)
    rw [hO] at hv ⊢
    obtain ⟨r, hr, rfl⟩ := hv
    exact ⟨-r, root_neg_mem hr, map_neg O r⟩
  obtain ⟨S, hSF, hS⟩ := Finset.exists_subset_card_eq hcard
  have hFS : F ⊆ S := by
    intro w hw
    by_contra hwS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hne : -v ≠ v := by
      intro he
      have hz : v = 0 := by
        apply smul_right_injective E4 (by norm_num : (2 : ℝ) ≠ 0)
        change (2 : ℝ) • v = (2 : ℝ) • (0 : E4)
        rw [two_smul, smul_zero, ← sub_neg_eq_add, he, sub_self]
      have hn := hnorm v (hSF hv)
      norm_num [hz] at hn
    -- Replace v by w while retaining -v.
    let T : Finset E4 := insert w (S.erase v)
    have hTF : T ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw
      · exact hSF (Finset.mem_erase.mp hx').2
    have hT : T.card = 24 := by
      have hw' : w ∉ S.erase v := fun h => hwS (Finset.mem_erase.mp h).2
      unfold T
      rw [Finset.card_insert_of_notMem hw', Finset.card_erase_of_mem hv]
      omega
    have hneg : -v ∈ T :=
      Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne, antipodal S hSF hS v hv⟩)
    have hvT := antipodal T hTF hT (-v) hneg
    rw [neg_neg] at hvT
    rcases Finset.mem_insert.mp hvT with he | he
    · exact hwS (he ▸ hv)
    · exact (Finset.mem_erase.mp he).1 rfl
  have heq : F = S :=
    Finset.ext fun _ => ⟨fun h => hFS h, fun h => hSF h⟩
  rw [heq]
  exact classify S hSF hS

end BallRigidity
