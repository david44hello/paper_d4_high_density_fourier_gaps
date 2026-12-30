-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.EndpointComb
public import FourierGaps.Reciprocal

/-!
# Occurrences on a transverse lattice line
Version 1.00. Part I, §2. Count the sites on a closed unit interval
using two open unit balls, then apply the strict and endpoint comb theorems.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

/-- All occurrences with the given transverse coordinates, including repetitions. -/
def lineSites (X : Config) (b : Frame) (p : E4) (m : Fin 3 → ℤ) : Set X.Site :=
  {i | ∀ k, ⟪b k, X.pos i - p⟫_ℝ = (m k : ℝ)}

variable {X : Config} {b : Frame} {p v : E4} {m : Fin 3 → ℤ}

/-- The reciprocal frame gives the common transverse position of the whole fiber. -/
theorem lineSites_pos (h : NormalFrame v b) (i : lineSites X b p m) :
    X.pos i.val - p = shift (reciprocal v b) m + ⟪v, X.pos i.val - p⟫_ℝ • v := by
  let d := X.pos i.val - p - (shift (reciprocal v b) m + ⟪v, X.pos i.val - p⟫_ℝ • v)
  have hd : d ∈ Submodule.span ℝ (Set.range b) := by
    apply (Set.ext_iff.mp (frame_span_eq_of_normal h.2.1 h.1 h.2.2) d).mpr
    change ⟪v, d⟫_ℝ = 0
    simp [d, inner_sub_right, inner_add_right, shift, inner_sum, real_inner_smul_right,
      h.reciprocal_horizontal, h.1]
  have ho : Submodule.span ℝ (Set.range b) ≤ (Submodule.span ℝ ({d} : Set E4)).orthogonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hk : ⟪X.pos i.val - p, b k⟫_ℝ = (m k : ℝ) :=
      (real_inner_comm _ _).trans (i.property k)
    simp [d, inner_sub_left, inner_add_left, hk, shift, sum_inner, real_inner_smul_left,
      h.reciprocal_inner, mul_ite, h.2.2]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho hd)))

/-- A uniform ambient bound of N gives a bound of 2N on every line.
The two balls are centered half a unit to either side of the interval center. -/
theorem lineSites_tb (ht : X.TranslationBounded) (hb : LinearIndependent ℝ b)
    (hv : ‖v‖ = 1) (ho : ∀ k, ⟪v, b k⟫_ℝ = 0) (p : E4) (m : Fin 3 → ℤ) :
    LineTB (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) := by
  obtain ⟨N, hN⟩ := ht
  let center (t : ℝ) := p + (shift (reciprocal v b) m + t • v)
  let W (t : ℝ) : Finset X.Site := (X.translate (-center t)).window 1
  have hmem (i : lineSites X b p m) (t : ℝ) (hi : |⟪v, X.pos i.val - p⟫_ℝ - t| < 1) :
      i.val ∈ W t := by
    apply (Config.mem_window (X := X.translate (-center t))).mpr
    change ‖X.pos i.val + -center t‖ < 1
    dsimp only [center]
    rw [← sub_eq_add_neg, ← sub_sub, lineSites_pos ⟨hv, hb, ho⟩ i,
      add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact hi
  refine ⟨N + N, fun x => ?_⟩
  let s := W (x - 1/2) ∪ W (x + 1/2)
  refine ⟨s.subtype (· ∈ lineSites X b p m), ?_, ?_⟩
  · rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hN _) (hN _)))
  · intro i hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi
    apply Finset.mem_subtype.mpr
    apply Finset.mem_union.mpr
    rcases le_total ⟪v, X.pos i.val - p⟫_ℝ x with h | h
    · exact Or.inl (hmem i _ (abs_lt.mpr ⟨by linarith, by linarith⟩))
    · exact Or.inr (hmem i _ (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- A positive density and a gap strictly larger than half that density
give a single translated progression on the specified line. -/
theorem lineSites_comb (ht : X.TranslationBounded) (h : NormalFrame v b)
    {q r : ℝ} (hq : 0 < q) (hr : q / 2 < r)
    (hg : heightGap (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) (fun _ => 1) q r) :
    Comb q (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) :=
  exact_comb hq hr (lineSites_tb ht h.2.1 h.1 h.2.2 p m) hg

/-- At the critical radius the two progressions may coincide. -/
theorem lineSites_twins (ht : X.TranslationBounded) (h : NormalFrame v b)
    {q : ℝ} (hq : 0 < q)
    (hg : heightGap (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) (fun _ => 1) q (q / 2)) :
    Twins (q / 2) (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) :=
  endpoint_comb hq (lineSites_tb ht h.2.1 h.1 h.2.2 p m) hg

end Projected
