-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArcPair
public import Projected.PairDual
public import FourierGaps.SliceMode

/-!
# Affine offsets along a single row
Version 1.00. Part III, §§6–7. Lift the two characters to real slopes and
absorb their integer ambiguities into the enumeration of each planar fiber.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace

set_option autoImplicit false

variable {a y : Pair} {t : ℤ → E4}

private theorem row_phase_to_slope {v : E4}
    (h : MiddleArc (fun m => phase4 (-v) (t m))) :
    ∃ r : ℝ, ∀ m : ℤ, ∃ n : ℤ, ⟪v, t m - t 0⟫_ℝ = (n : ℝ) + r * (m : ℝ) := by
  obtain ⟨r, _, he⟩ := h.character (fun _ => phase_norm _ _)
  refine ⟨-r, fun m => ?_⟩
  have hi : ∃ n : ℤ,
      ⟪-v, t m⟫_ℝ - (⟪-v, t 0⟫_ℝ + r * (m : ℝ)) = (n : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    change phase4 (-v) (t m) = _
    rw [he]
    unfold phase4 freq
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨n, hn⟩ := hi
  refine ⟨-n, ?_⟩
  rw [inner_sub_right, Int.cast_neg, ← hn, inner_neg_left, inner_neg_left]
  ring

private theorem row_pairings_ext (ha : Orthonormal ℝ a) (hy : InPlane a y)
    {x x' : E4} (h₁ : ∀ i, ⟪a i, x⟫_ℝ = ⟪a i, x'⟫_ℝ)
    (h₂ : ∀ i, ⟪y i, x⟫_ℝ = ⟪y i, x'⟫_ℝ) : x = x' := by
  have hi := (pair_volume ha.linearIndependent hy.1 hy.2).1
  apply (latticeTransposeEquiv (pairFrame a y) hi).injective
  ext i
  rw [latticeTransposeEquiv_apply, latticeTransposeEquiv_apply, real_inner_comm _ x,
    real_inner_comm _ x']
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact h₂ 0
  · exact h₂ 1

/-- On a row with common reciprocal basis `y`, the two middle-arc phases give
one horizontal step `s` and a common direct basis `b` for all the fibers. -/
theorem row_atom_affine {X : Config} {p : E4} {d l : ℝ} {f : X.Site → Label} {j : ℤ}
    (ha : Orthonormal ℝ a) (_hd : 0 < d) (hy : InPlane a y)
    (hf : ∀ i, (f i).2 = j →
      ⟪a 0, X.pos i - p⟫_ℝ = d * ((f i).1 : ℝ) ∧ ⟪a 1, X.pos i - p⟫_ℝ = l)
    (ho : ∀ m, ∃ i : {i // f i = (m, j)}, X.pos i.val = t m)
    (hen : ∀ m, Enumerates X {i | f i = (m, j)} (t m) y)
    (hmid : ∀ k, MiddleArc (fun m => phase4 (-(y k)) (t m))) :
    ∃ (o s : E4) (b : Pair), horizontal a s ∧ InPlane a b ∧ area b * area y = 1 ∧
      ∀ m : ℤ, ∃ e : Label ≃ {i // f i = (m, j)}, ∀ z,
        X.pos (e z).val = o + ((m : ℝ) * d) • a 0 + (m : ℝ) • s + shift₂ b z := by
  obtain ⟨b, hb, harea, hdual, _⟩ := exists_pair_dual ha.linearIndependent hy
  choose r n hn using fun k => row_phase_to_slope (hmid k)
  let s := r 0 • b 0 + r 1 • b 1
  have hs : horizontal a s := by
    intro i
    simp [s, inner_add_right, real_inner_smul_right, hb.2 0 i, hb.2 1 i]
  have hpos (m : ℤ) (i : {i // f i = (m, j)}) :
      ⟪a 0, X.pos i.val - p⟫_ℝ = d * (m : ℝ) ∧ ⟪a 1, X.pos i.val - p⟫_ℝ = l := by
    simpa only [i.property] using hf i.val (congrArg Prod.snd i.property)
  obtain ⟨i₀, hi₀⟩ := ho 0
  have hzero := hpos 0 i₀
  rw [hi₀, Int.cast_zero, mul_zero] at hzero
  refine ⟨t 0, s, b, hs, hb, harea, fun m => ?_⟩
  obtain ⟨e, he⟩ := hen m
  let w : Label := (n 0 m, n 1 m)
  refine ⟨(Equiv.subRight w).trans e, fun z => ?_⟩
  change X.pos (e (z - w)).val = _
  rw [add_assoc (t 0), add_assoc (t 0), ← sub_eq_iff_eq_add']
  apply row_pairings_ext ha hy
  · intro k
    have hx := hpos m (e (z - w))
    rw [← sub_sub_sub_cancel_right (X.pos _) (t 0) p, inner_sub_right]
    simp only [shift₂, inner_add_right, real_inner_smul_right, hs k, hb.2 0 k, hb.2 1 k,
      orthonormal_iff_ite.mp ha]
    fin_cases k
    · simp [hx.1, hzero.1, mul_comm]
    · simp [hx.2, hzero.2]
  · intro k
    have hya : ⟪y k, a 0⟫_ℝ = 0 := (real_inner_comm _ _).trans (hy.2 k 0)
    have hyb (i) : ⟪y k, b i⟫_ℝ = if i = k then 1 else 0 :=
      (real_inner_comm _ _).trans (hdual i k)
    rw [← sub_add_sub_cancel (X.pos _) (t m) (t 0), inner_add_right, hn]
    simp only [s, shift₂, inner_add_right, real_inner_smul_right, hya, hyb]
    fin_cases k
    · simp [(he _).1, w]
      ring
    · simp [(he _).2, w]
      ring

end Projected
