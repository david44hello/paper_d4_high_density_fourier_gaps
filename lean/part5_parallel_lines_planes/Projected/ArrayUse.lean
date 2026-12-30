-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Array
public import Projected.RowTest
public import Projected.LowRows
public import Projected.Variable

/-!
# Fixed rows after the height tests
Version 1.00. Relabel each row and its columns, retaining the planar occurrence
labels for both branches of the fixed-step comparison in Part III, §§5–6.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

set_option autoImplicit false

namespace RowArray

variable {N : ℕ → ℕ} {C δ d η : ℝ} {a : Pair} {F : Family} {X : Config}

/-- Subtract the integral part of the offset from the new column index to
recover the original column. The second label stays inside the plane. -/
private def reindex (e : ℤ ≃ Live F) (k : ℤ → ℤ) :
    Label × Label ≃ Live F × ℤ × Label where
  toFun w := (e w.1.2, w.1.1 - k w.1.2, w.2)
  invFun w := ((w.2.1 + k (e.symm w.1), e.symm w.1), w.2.2)
  left_inv w := by simp
  right_inv w := by simp

/-- Restrict an enumeration of occurrences to a single transverse label. -/
private def fiberEquiv (E : Label × Label ≃ X.Site) (w : Label) :
    Label ≃ {i : X.Site // (E.symm i).1 = w} where
  toFun z := ⟨E (w, z), by simp⟩
  invFun i := (E.symm i.val).2
  left_inv z := by simp
  right_inv i := by
    apply Subtype.ext
    apply E.symm.injective
    change E.symm (E (w, (E.symm i.val).2)) = E.symm i.val
    rw [E.symm_apply_apply]
    exact Prod.ext i.property.symm rfl

private theorem Valid.relabel (h : Valid N C δ d a F) (he : Represents F X)
    {b z : ℝ} {e : ℤ ≃ Live F}
    (hz : ∀ j : ℤ, height F (e j).val = b * (j : ℝ) + z)
    (t : ℤ → ℝ) (k : ℤ → ℤ)
    (hk : ∀ j, offset F (e j).val = t j + d * (k j : ℝ)) :
    ∃ f : X.Site → Label,
      (∀ i, ⟪a 0, X.pos i - z • a 1⟫_ℝ = d * ((f i).1 : ℝ) + t (f i).2 ∧
            ⟪a 1, X.pos i - z • a 1⟫_ℝ = b * ((f i).2 : ℝ)) ∧
      ∀ w, Bravais X {i | f i = w} a := by
  obtain ⟨E, hE⟩ := he
  let R := (reindex e k).trans E
  have hR (m j : ℤ) (w : Label) :
      X.pos (R ((m,j),w)) = site F (e j).val (m - k j) w :=
    hE (e j) (m - k j) w
  refine ⟨fun i => (R.symm i).1, ?_, ?_⟩
  · intro i
    obtain ⟨⟨⟨m,j⟩,w⟩, rfl⟩ := R.surjective i
    simp only [R.symm_apply_apply, hR]
    have hor (l r : Fin 2) : ⟪a l, basis F (e j).val (m - k j) r⟫_ℝ = 0 :=
      h.hor _ (e j).property _ r l
    simp [site, shift₂, inner_sub_right, inner_add_right, real_inner_smul_right, hor,
      orthonormal_iff_ite.mp h.ortho, h.ortho.norm_eq_one,
      h.across _ (e j).property, h.along _ (e j).property, hz, hk]
    ring
  · rintro ⟨m,j⟩
    exact ⟨_, h.indep (e j).property (m - k j), h.hor _ (e j).property (m - k j),
      point F (e j).val (m - k j), fiberEquiv R (m,j), hR m j⟩

/-- The height tests suffice for the fixed-step limit. At low frequency the
column corrections give an affine grid. At high frequency the individual row
shifts are retained and the layer parameter is exactly `δ * d`. -/
theorem Valid.reduce (h : Valid N C δ d a F) (he : Represents F X)
    (hδ : δ ≤ 1) (hη : 0 < η) (hu : δ * d ≤ 2 - η)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (htb : LineTB (fun i : Live F => height F i.val))
    (hgap : heightGap (fun i : Live F => height F i.val) (fun _ => 1) (δ * d) 1)
    (hw : 1 / d ≤ 24 / 25 →
      heightGap (fun i : Live F => height F i.val)
        (fun i => freq (1 / d) (offset F i.val : ℂ)) 0 (Real.sqrt (1 - (1 / d) ^ 2))) :
    Single X ∨ ∃ u, 0 < u ∧ u ≤ 2 - η ∧ AffineRows X u := by
  have hρ := mul_pos h.δpos h.dpos
  obtain ⟨_, hb₁, _, hqb, e, z, hz, hs⟩ :=
    rowTest (t := fun i : Live F => offset F i.val) h.δpos hδ h.dpos hρ hu
      (sub_lt_self _ hη) htb hgap hw
  have hb := one_div_pos.mpr hρ
  by_cases hlo : 1 / d ≤ 24 / 25
  · left
    obtain ⟨s, hslope⟩ := (hs hlo).2
    choose k hk using hslope
    obtain ⟨f, hf, hB⟩ := h.relabel he hz (fun j => offset F (e 0).val + s * (j : ℝ)) k hk
    have harea : 1 / (1 / (δ * d) * d) ≤ 1 := by
      have hd := h.dpos
      have hδ₀ := h.δpos
      rwa [show 1 / (1 / (δ * d) * d) = δ by field_simp]
    refine lowRows_single (p := z • a 1) (f := f) (t₀ := offset F (e 0).val)
      (s := s) (z₀ := 0) h.ortho h.dpos hb harea ?_ (fun w => .inr (hB w)) ht hg
    intro i
    simpa only [add_zero, add_assoc] using hf i
  · refine Or.inr ⟨δ * d, hρ, hu, ?_⟩
    let t (j : ℤ) := offset F (e j).val
    obtain ⟨f, hf, hB⟩ := h.relabel he hz t (fun _ => 0) (by simp [t])
    let G : Rows X := {
      a := a
      p := z • a 1
      f := f
      t := t
      q := fun _ => 1 / d
      b := 1 / (δ * d)
      ortho := h.ortho
      bpos := hb
      ble := hb₁
      low := fun _ => (lt_of_not_ge hlo).le
      high := fun _ => hqb
      first := fun i => by rw [(hf i).1, div_div_eq_mul_div, div_one, mul_comm d]
      second := fun i => (hf i).2 }
    have hl := G.affine_layers hg (fun m j => hB (m,j))
    change AffineRows X (1 / (1 / (δ * d))) at hl
    rwa [one_div_one_div] at hl

end RowArray
end Projected
