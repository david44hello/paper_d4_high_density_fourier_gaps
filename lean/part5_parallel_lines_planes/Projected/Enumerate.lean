-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PairDual

/-!
# Enumerating a planar coset by reciprocal coordinates
Version 1.00. Change the direct basis and center the labels at any chosen occurrence.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a b c d : Pair}

private theorem shift₂_injective (hb : LinearIndependent ℝ b) :
    Function.Injective (shift₂ b) := by
  intro m n h
  by_contra hne
  apply shift₂_ne_zero hb (sub_ne_zero.mpr hne)
  calc
    shift₂ b (m - n) = shift₂ b m - shift₂ b n := by
      simp only [shift₂, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_smul]
      abel
    _ = 0 := sub_eq_zero.mpr h

/-- Changing the basis of the direct lattice preserves the occurrence bijection. -/
private theorem Coset.reindex_at (h : Coset X S a b) (hc : LinearIndependent ℝ c)
    (hr : Set.range (shift₂ c) = Set.range (shift₂ b)) (i : S) :
    ∃ e : Label ≃ S, ∀ z, X.pos (e z).val - X.pos i.val = shift₂ c z := by
  obtain ⟨hb, _, p, e, he⟩ := h
  obtain ⟨w, rfl⟩ := e.surjective i
  let eb := Equiv.ofInjective (shift₂ b) (shift₂_injective hb)
  let ec := Equiv.ofInjective (shift₂ c) (shift₂_injective hc)
  let er : Set.range (shift₂ c) ≃ Set.range (shift₂ b) :=
    Equiv.subtypeEquivRight (Set.ext_iff.mp hr)
  let f := (ec.trans er).trans eb.symm
  have hf (z : Label) : shift₂ b (f z) = shift₂ c z :=
    Equiv.apply_ofInjective_symm (shift₂_injective hb) (er (ec z))
  refine ⟨(f.trans (Equiv.addRight w)).trans e, fun z => ?_⟩
  change X.pos (e (f z + w)).val - X.pos (e w).val = _
  rw [he, he, ← hf]
  simp only [shift₂, Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
  abel

/-- Any basis of the reciprocal lattice labels the coset relative to any of its sites. -/
theorem Coset.enumerates (h : Coset X S a b) (ha : LinearIndependent ℝ a)
    (hd : InPlane a d) (he : Set.range (shift₂ d) = planeDual a b) (i : S) :
    Enumerates X S (X.pos i.val) d := by
  obtain ⟨c, hc, _, hp, hr⟩ := exists_pair_dual ha hd
  have hb : Set.range (shift₂ b) = planeDual a d :=
    range_shift₂_eq_planeDual_symm ha ⟨h.1, h.2.1⟩ he
  obtain ⟨e, he'⟩ := h.reindex_at hc.1 (hr.trans hb.symm) i
  refine ⟨e, fun z => ?_⟩
  rw [he', real_inner_comm _ (d 0), real_inner_comm _ (d 1)]
  simp [shift₂, inner_add_left, real_inner_smul_left, hp]

end Projected
