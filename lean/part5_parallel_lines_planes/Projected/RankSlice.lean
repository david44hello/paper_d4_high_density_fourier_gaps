-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Rank
import all Projected.ProjectGap

/-!
# Fixing the first physical index
Version 1.00. The projected gap permits a cardinal test. Once the tail
labels are constant, their common character combines with the first mode.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line
open scoped InnerProductSpace Classical

set_option autoImplicit false

namespace Rank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin (n+1) → E} {R r : ℝ} {A : (Fin (n+1) → ℤ) → ℂ}

theorem Gap.slice (h : Gap b R A) (hlift : ∀ s, Near (drop b) r s → ∀ t, Near b R (cons t s))
    (m : ℤ) : Gap (drop b) r (fun k => A (cons m k)) := by
  intro g hg hnear
  let F (z : ℤ × (Fin n → ℤ)) := A (cons z.1 z.2)
  apply cardinal_slice F (fun k => ∏ i, atInt (g i) (k i)) m
  intro f hf
  have hc : ∀ i, HasCompactSupport (cons (V := Test) f g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hf
    | succ j => exact hg j
  have ht (x : Fin (n+1) → ℝ) (hx : ∀ i, x i ∈ tsupport (cons (V := Test) f g i)) : Near b R x := by
    have he : cons (x 0) (fun i : Fin n => x i.succ) = x := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [← he]
    exact hlift _ (hnear _ fun i => hx i.succ) _
  refine ((split n).hasSum_iff.mpr (h (cons (V := Test) f g) hc ht)).congr_fun ?_
  rintro ⟨j,k⟩
  change A (cons j k) * _ = A (cons j k) * ∏ i, atInt (cons (V := Test) f g i) (cons j k i)
  rw [Fin.prod_univ_succ]
  rfl

theorem assemble (η : ℤ → Fin n → ℝ) (hη : ∀ m, Canonical (η m))
    (hA : ∀ z, ‖A z‖ = 1) (he : ∀ m k, A (cons m k) = A (cons m 0) * Mode (η m) k)
    (hgap : ∀ s, Canonical s → ∃ a : ℝ, ∀ t,
      Wave (fun m => if η m = s then A (cons m 0) else 0) t → ∀ k : ℤ, 1/4 < |t - a - (k:ℝ)|) :
    Character A := by
  obtain ⟨hL,t,ht⟩ := label_constant_of_shifted_quarter_gap (L := η)
    (c := fun m => A (cons m 0)) (fun _ => hA _) (by rintro _ ⟨m,rfl⟩; exact hgap _ (hη m))
  obtain ⟨x,hx,hxt⟩ := freq_representative t
  refine ⟨cons x (η 0),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact hη 0 j
  intro z
  obtain ⟨⟨m,k⟩,rfl⟩ := (split n).surjective z
  have h0 : cons (0:ℤ) (0 : Fin n → ℤ) = 0 := by
    funext i
    cases i using Fin.cases <;> rfl
  change A (cons m k) = A 0 * Mode (cons x (η 0)) (cons m k)
  dsimp only at ht
  rw [he,hL,ht m,h0,mul_assoc]
  simp only [Mode,Fin.prod_univ_succ,cons_zero,cons_succ,hxt]

end Rank

end Projected
