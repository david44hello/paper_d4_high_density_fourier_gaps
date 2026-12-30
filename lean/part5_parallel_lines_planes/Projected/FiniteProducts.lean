-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Definitions
public import Projected.Triple

/-!
# The finite product principle
Version 1.00. Part IV, Section 10. Interpolate each factor on a nonempty
row, find a common column, then repeat on that column.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line

variable {ι : Type*}

/-- At each insertion, keep both the growth bound for the partial product
and an integer where it is nonzero. The empty product has radius zero. -/
private theorem finite_product_persistence {r : ι → ℝ} {F : ι → ℂ → ℂ}
    (s : Finset ι) (hr : ∀ i, 0 ≤ r i) (hF : ∀ i, Growth (r i) (F i))
    (hne : ∀ i, ∃ z, F i z ≠ 0) (hs : ∑ i ∈ s, r i < 1/2) :
    Growth (∑ i ∈ s, r i) (fun z => ∏ i ∈ s, F i z) ∧
      ∃ n : ℤ, (∏ i ∈ s, F i n) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨⟨differentiable_const _, 1, one_pos, by simp⟩, 0, one_ne_zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi] at hs ⊢
    obtain ⟨hG, n, hn⟩ := ih ((le_add_of_nonneg_left (hr i)).trans_lt hs)
    obtain ⟨z, hz⟩ := hne i
    obtain ⟨m, hm, hm'⟩ := product_persistence hs (hF i) hG hz (y := (n : ℂ)) hn
    exact ⟨(hF i).mul hG, m, mul_ne_zero hm hm'⟩

variable [Fintype ι] {c d : ι → ℝ} {a : ι → SeqC}

/-- The centers and norm bounds may vary with the factor. Divide the
spare width into one share per interpolant and one share left over. -/
theorem BoundedArc.finite_intersection (ha : ∀ i, BoundedArc (c i) (d i) (a i))
    (hs : ∑ i, d i < 1/2) (ha' : ∀ i, ∃ n, a i n ≠ 0) :
    ∃ n, ∀ i, a i n ≠ 0 := by
  have hd (i : ι) := (ha i).nonneg (ha' i)
  let ε := (1/2 - ∑ i, d i) / ((Fintype.card ι : ℝ) + 1)
  have hp : 0 < ε := div_pos (sub_pos.mpr hs) (by positivity)
  have ht : ∑ i, (d i + ε) < 1/2 := by
    have he : ((Fintype.card ι : ℝ) + 1) * ε = 1/2 - ∑ i, d i :=
      mul_div_cancel₀ _ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [he, hp]
  have hr (i : ι) : 0 ≤ d i + ε := add_nonneg (hd i) hp.le
  have hlt (i : ι) : d i + ε < 1/2 :=
    (Finset.single_le_sum (f := fun j => d j + ε) (fun j _ => hr j)
      (Finset.mem_univ i)).trans_lt ht
  choose F hF hsample using fun i =>
    (ha i).interpolate_support (hd i) (lt_add_of_pos_right _ hp) (hlt i)
  have hne (i : ι) : ∃ z, F i z ≠ 0 := by
    obtain ⟨n, hn⟩ := ha' i
    exact ⟨(n : ℂ), (hsample i n).mpr hn⟩
  obtain ⟨_, n, hn⟩ := finite_product_persistence Finset.univ hr hF hne ht
  exact ⟨n, fun i => (hsample i n).mp (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))⟩

private theorem finite_zero_of_intersection {α : Type*} {f : ι → α → ℂ}
    (hi : (∀ i, ∃ z, f i z ≠ 0) → ∃ z, ∀ i, f i z ≠ 0)
    (hz : ∀ z, (∏ i, f i z) = 0) : ∃ i, f i = 0 := by
  by_contra! hne
  obtain ⟨z, h⟩ := hi fun i => Function.ne_iff.mp (hne i)
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => h i) (hz z)

theorem BoundedArc.finite_zero (ha : ∀ i, BoundedArc (c i) (d i) (a i))
    (hs : ∑ i, d i < 1/2) (hz : ∀ n, (∏ i, a i n) = 0) : ∃ i, a i = 0 :=
  finite_zero_of_intersection (BoundedArc.finite_intersection ha hs) hz

variable {f : ι → Label → ℂ}

/-- Choose one nonempty row per factor. Their supports meet at a common
column, where all the column slices therefore have nonempty support. -/
theorem SliceArcs.finite_intersection (hf : ∀ i, SliceArcs (d i) (f i))
    (hs : ∑ i, d i < 1/2) (hf' : ∀ i, ∃ z, f i z ≠ 0) :
    ∃ z, ∀ i, f i z ≠ 0 := by
  choose z hz using hf'
  choose c hc using fun i => (hf i).1 (z i).2
  obtain ⟨m, hm⟩ := BoundedArc.finite_intersection
    (a := fun i m => f i (m, (z i).2)) hc hs (fun i => ⟨(z i).1, hz i⟩)
  choose c' hc' using fun i => (hf i).2 m
  obtain ⟨n, hn⟩ := BoundedArc.finite_intersection
    (a := fun i n => f i (m, n)) hc' hs (fun i => ⟨(z i).2, hm i⟩)
  exact ⟨(m, n), hn⟩

/-- Part IV, Section 10. If the sum of the half-widths is below one half,
an identically zero finite product has an identically zero factor. -/
theorem SliceArcs.finite_zero (hf : ∀ i, SliceArcs (d i) (f i))
    (hs : ∑ i, d i < 1/2) (hz : ∀ z, (∏ i, f i z) = 0) : ∃ i, f i = 0 :=
  finite_zero_of_intersection (SliceArcs.finite_intersection hf hs) hz

end Projected
