-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# The primitive axial period
Version 1.00. Parts I §3 and V. Shifting every comb by one index permutes
all occurrences. A single comb rules out any smaller positive period.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config} {b : Frame} {v p : E4}

/-- Each phase may depend on the line. The common integer shift keeps
the transverse label fixed and gives a permutation of the whole configuration. -/
private theorem axial_multiple (hn : NormalFrame v b)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hc : ∀ m, Comb (1 / (2 * covol b))
      (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)) (n : ℤ) :
    IsPeriod X (((n : ℝ) * (2 * covol b)) • v) := by
  choose f hlabel using hf
  choose phase e he using hc
  simp only [one_div, div_inv_eq_mul] at he
  have hmem (m : Fin 3 → ℤ) (i : X.Site) : i ∈ lineSites X b p m ↔ f i = m := by
    constructor
    · intro hi
      exact funext fun k => Int.cast_injective (α := ℝ) ((hlabel i k).symm.trans (hi k))
    · rintro rfl
      exact hlabel i
  let d (m) : ℤ ≃ {i // f i = m} := (e m).trans (Equiv.subtypeEquivRight (hmem m))
  let E := (Equiv.sigmaEquivProdOfEquiv (fun m => (d m).symm)).symm.trans
    (Equiv.sigmaFiberEquiv f)
  have hpos (m) (j : ℤ) : X.pos (E (m,j)) - p =
      shift (reciprocal v b) m + (phase m + (j : ℝ) * (2 * covol b)) • v := by
    change X.pos (e m j).val - p = _
    rw [lineSites_pos hn (e m j), he]
  let τ := Equiv.prodCongr (Equiv.refl (Fin 3 → ℤ)) (Equiv.addRight n)
  refine ⟨(E.symm.trans τ).trans E, ?_⟩
  intro i
  obtain ⟨⟨m,j⟩, rfl⟩ := E.surjective i
  change X.pos (E (τ (E.symm (E (m,j))))) = _
  rw [E.symm_apply_apply]
  change X.pos (E (m,j+n)) = _
  apply sub_left_injective (b := p)
  dsimp only
  rw [add_sub_right_comm, hpos, hpos, Int.cast_add, add_mul, ← add_assoc (phase m),
    add_smul, add_assoc]

/-- All axial periods, with both signs and zero included. -/
theorem axial_period_iff (hn : NormalFrame v b)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hc : ∀ m, Comb (1 / (2 * covol b))
      (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)) (t : ℝ) :
    IsPeriod X (t • v) ↔ ∃ n : ℤ, t = (n : ℝ) * (2 * covol b) := by
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨phase,e,he⟩ := hc 0
    simp only [one_div, div_inv_eq_mul] at he
    have hmem : σ (e 0).val ∈ lineSites X b p 0 := by
      intro k
      rw [hσ, add_sub_right_comm, inner_add_right, (e 0).property k,
        real_inner_smul_right, real_inner_comm v, hn.2.2, mul_zero, add_zero]
    obtain ⟨n,hn'⟩ := e.surjective ⟨_,hmem⟩
    have h := he n
    rw [hn'] at h
    change ⟪v, X.pos (σ (e 0).val) - p⟫_ℝ = _ at h
    rw [hσ, add_sub_right_comm, inner_add_right, he 0, Int.cast_zero, zero_mul, add_zero,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn.1, one_pow, mul_one] at h
    exact ⟨n, add_left_cancel h⟩
  · rintro ⟨n,rfl⟩
    exact axial_multiple hn hf hc n

/-- A period joins two sites. Their checkerboard preimages differ by a
checkerboard vector, even when the identifying isometry moves the origin. -/
theorem rigid_period_sq_even (hr : X.Rigid) {w : E4} (hw : IsPeriod X w) :
    ∃ m : ℕ, ‖w‖ ^ 2 = 2 * (m : ℝ) := by
  obtain ⟨g,e,he⟩ := hr
  obtain ⟨σ,hσ⟩ := hw
  let i := e.symm ⟨0,d4_zero_mem⟩
  obtain ⟨m,hm⟩ := d4_norm_sq_even _ (d4_sub_mem (e (σ i)).property (e i).property)
  rw [← dist_eq_norm, ← g.dist_eq, ← he, ← he, hσ, dist_eq_norm, add_sub_cancel_left] at hm
  exact ⟨m,hm⟩

/-- The data depend only on the axis and the transverse covolume, so the
conclusion survives a change of transverse basis or origin. -/
structure AxialLength (X : Config) (v : E4) (δ : ℝ) : Prop where
  pos : 0 < δ
  bound : δ ≤ threshold
  length : ‖(2 * δ) • v‖ = 2 * δ
  period_iff : ∀ t : ℝ, IsPeriod X (t • v) ↔ ∃ n : ℤ, t = (n : ℝ) * (2 * δ)
  even : ∃ m : ℕ, 4 * δ ^ 2 = 2 * (m : ℝ)

namespace AxialLength
variable {δ : ℝ} (h : AxialLength X v δ)
include h

theorem period : IsPeriod X ((2 * δ) • v) :=
  (h.period_iff _).mpr ⟨1, by rw [Int.cast_one, one_mul]⟩

theorem primitive : IsLeast {t : ℝ | 0 < t ∧ IsPeriod X (t • v)} (2 * δ) := by
  have hp := mul_pos two_pos h.pos
  refine ⟨⟨hp,h.period⟩, ?_⟩
  rintro t ⟨ht,hper⟩
  obtain ⟨n,rfl⟩ := (h.period_iff t).mp hper
  have hn : (0 : ℤ) < n := by exact_mod_cast pos_of_mul_pos_left ht hp.le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact le_mul_of_one_le_left hp.le hn'

theorem sq : ‖(2 * δ) • v‖ ^ 2 = 4 * δ ^ 2 := by
  rw [h.length]
  ring

/-- Part I, §3. Positivity excludes the zero shell. -/
theorem low (hl : δ ≤ 1) : 4 * δ ^ 2 = 2 ∨ 4 * δ ^ 2 = 4 := by
  obtain ⟨m,hm⟩ := h.even
  have hp : (0 : ℝ) < m := by linarith only [hm, pow_pos h.pos 2]
  have hu : (m : ℝ) ≤ 2 := by linarith only [hm, pow_le_pow_left₀ h.pos.le hl 2]
  norm_cast at hp hu
  rw [hm]
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> norm_num

/-- Part V. The closed upper threshold still gives a square strictly below eight. -/
theorem high (hl : 1 < δ) : 4 * δ ^ 2 = 6 := by
  obtain ⟨m,hm⟩ := h.even
  have hp : (2 : ℝ) < m := by
    linarith only [hm, pow_lt_pow_left₀ hl zero_le_one (by decide : 2 ≠ 0)]
  have hu : (m : ℝ) < 4 := by
    linarith only [hm, pow_le_pow_left₀ h.pos.le h.bound 2, threshold_sq, maximumD_bounds.2]
  norm_cast at hp hu
  rw [hm, show m = 3 by omega]
  norm_num

end AxialLength

/-- With rigidity already known, the line combs determine the primitive
axial period and the checkerboard forces its square to be even. -/
theorem axial_length_of_combs (hr : X.Rigid) (hn : NormalFrame v b)
    (hu : covol b ≤ threshold)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hc : ∀ m, Comb (1 / (2 * covol b))
      (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)) :
    AxialLength X v (covol b) := by
  have hp := LayerFrame.covol_pos hn.2.1
  have hlen : ‖(2 * covol b) • v‖ = 2 * covol b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hp), hn.1, mul_one]
  have hper := axial_period_iff hn hf hc
  refine ⟨hp,hu,hlen,hper,?_⟩
  obtain ⟨m,hm⟩ := rigid_period_sq_even hr
    ((hper (2 * covol b)).mpr ⟨1, by rw [Int.cast_one, one_mul]⟩)
  rw [hlen] at hm
  exact ⟨m, by linarith only [hm]⟩

/-- The translation-bounded unit-gap case uses the line rigidity theorem. -/
theorem axial_length_of_gap_combs (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hn : NormalFrame v b) (hu : covol b ≤ threshold)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ))
    (hc : ∀ m, Comb (1 / (2 * covol b))
      (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)) :
    AxialLength X v (covol b) := by
  apply axial_length_of_combs _ hn hu hf hc
  apply full_lines_rigid hg ht
  refine ⟨b,hn.2.1,hu,?_⟩
  intro k i j
  obtain ⟨r,hi⟩ := hf i k
  obtain ⟨s,hj⟩ := hf j k
  exact ⟨r - s, by rw [Int.cast_sub, ← hi, ← hj, ← inner_sub_right, sub_sub_sub_cancel_right]⟩

end Projected
