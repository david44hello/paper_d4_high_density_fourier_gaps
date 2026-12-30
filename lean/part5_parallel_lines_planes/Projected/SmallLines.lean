-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Gram
public import Projected.Shortest
public import Projected.LineGap
public import Projected.Lattice

/-!
# Parallel lines at indexing density through one
Version 1.00. The projected lattice and the unit gap force one arithmetic progression of occurrences on every line.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierGaps.Line
open scoped InnerProductSpace Matrix

variable {X : Config} {v p : E4} {b : Frame}

theorem normal_exists (hi : LinearIndependent ℝ b) : ∃ v, NormalFrame v b := by
  obtain ⟨v,hv,he⟩ := frame_normal hi
  refine ⟨v,hv,hi,fun k => ?_⟩
  have hm : b k ∈ (↑(Submodule.span ℝ (Set.range b)) : Set E4) :=
    Submodule.subset_span (Set.mem_range_self k)
  rw [he] at hm
  exact hm

theorem normal_same {d : Frame} (hn : NormalFrame v b) (hd : LayerFrame.Same b d) :
    NormalFrame v d := by
  have hp : 0 < covol d := hd.1.symm ▸ LayerFrame.covol_pos hn.2.1
  refine ⟨hn.1, LayerFrame.independent hp, fun k => ?_⟩
  have hm := LayerFrame.mem d k
  rw [hd.2] at hm
  obtain ⟨m,he⟩ := hm
  rw [← he]
  simp [shift, inner_sum, real_inner_smul_right, hn.2.2]

theorem transverse_min (hg : X.UnitGap) (ha : ∀ i, IntegralOn X (b i)) :
    MinLength (Set.range (shift b)) 1 := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨m,rfl⟩ hm
  exact gap_minimum hg hm (IntegralOn.shift ha m)

/-- Squared Gram-Schmidt lengths, including the cubic estimate used above density one. -/
theorem length_data (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1) :
    ∃ x y z : ℝ, 1 ≤ x ∧ 3*x/4 ≤ y ∧ 3*y/4 ≤ z ∧ x*y*z = covol b ^ 2 ∧
      x^3 ≤ 2 * covol b ^ 2 ∧
      ∀ w : E4, ∃ n, ‖w - shift b n‖^2 ≤ ⟪v,w⟫_ℝ^2 + (x+y+z)/4 := by
  obtain ⟨a,d,c,he,ha,hd,hmin⟩ := shortest_basis hn.2.1 hm
  have hn' := normal_same hn he
  have hlow : 1 ≤ ‖a‖ := by
    apply hm.2 _ _ (norm_pos_iff.mp ha.1)
    rw [← he.2]
    exact LayerFrame.mem ![a,d,c] 0
  have hcubic := hermite_three hn.2.1 ha
  rw [← he.2] at ha hmin
  obtain ⟨hy,hz⟩ := lengths_bounds hn'.2.1 ha hd hmin
  refine ⟨‖a‖^2, ‖shadow a d‖^2, ‖orthThird a d c‖^2, one_le_pow₀ hlow, hy, hz,
    ?_, ?_, fun w => ?_⟩
  · rw [lengths_product hn'.2.1 (norm_pos_iff.mp ha.1) hd, he.1]
  · rw [← pow_mul]
    exact hcubic
  · obtain ⟨m,hr⟩ := shortest_rounding hn' ha hd w
    have hmem : shift ![a,d,c] m ∈ Set.range (shift b) := by
      rw [← he.2]; exact Set.mem_range_self m
    obtain ⟨n, hen⟩ := hmem
    exact ⟨n, by rw [hen]; exact hr⟩

theorem small_cover (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1)
    (hc : covol b ≤ 1) : StripCovered b v (Real.sqrt (11/48)) := by
  obtain ⟨x,y,z,hx,hy,hz,hvol,_,hr⟩ := length_data hn hm
  have hp := LayerFrame.covol_pos hn.2.1
  have hxyz : x * y * z ≤ 1 := hvol.trans_le (pow_le_one₀ hp.le hc)
  apply stripCovered_of_sq (D := 37/48)
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11/48)]
    norm_num
  intro w
  obtain ⟨n,h⟩ := hr w
  exact ⟨n,h.trans (add_le_add le_rfl (Covering.projected_rounding_le hx hy hz hxyz))⟩

/-- There are no empty fibers. This is the conclusion of Part I, §2,
before the affine phase constraint in §3. -/
theorem small_line_combs (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hn : NormalFrame v b) (hc : covol b ≤ 1)
    (hf : ∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ)) (m : Fin 3 → ℤ) :
    Comb (1 / (2 * covol b)) (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) := by
  have ha (k : Fin 3) : IntegralOn X (b k) := by
    intro i j
    obtain ⟨a,hi⟩ := hf i k
    obtain ⟨d,hj⟩ := hf j k
    exact ⟨a-d, by rw [Int.cast_sub, ← hi, ← hj, ← inner_sub_right, sub_sub_sub_cancel_right]⟩
  exact comb_of_strict_cover hg ht hn hf (small_cover hn (transverse_min hg ha) hc)
    (Covering.line_gap (line_covol_lower hg hn.2.1 ha)) m

/-- The line comparison's limiting hypotheses at the first threshold suffice
for a complete geometric description up to the line shifts. -/
theorem lines_to_combs (hg : X.UnitGap) (ht : X.TranslationBounded) (hl : Lines 1 X) :
    ∃ (b : Frame) (v p : E4), NormalFrame v b ∧ covol b ≤ 1 ∧
      (∀ i k, ∃ n : ℤ, ⟪b k, X.pos i - p⟫_ℝ = (n : ℝ)) ∧
      ∀ m : Fin 3 → ℤ,
        Comb (1 / (2 * covol b)) (fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ) := by
  obtain ⟨b,hi,hc,ha⟩ := hl
  obtain ⟨v,hn⟩ := normal_exists hi
  obtain ⟨j⟩ := gap_site hg
  have hf (i : X.Site) (k : Fin 3) := ha k i j
  exact ⟨b,v,X.pos j,hn,hc,hf,small_line_combs hg ht hn hc hf⟩

end Projected
