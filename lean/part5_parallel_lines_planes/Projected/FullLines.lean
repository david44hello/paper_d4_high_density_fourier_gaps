-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.HighCover
public import Projected.DeepArc
public import Projected.ZeroBox
public import Projected.TwinSpectra

/-!
# The full comparison on parallel lines
Version 1.10. Critical and strict covering give the same affine lattice, so the limiting classification has the closed threshold.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierGaps.Line
open scoped InnerProductSpace Matrix Classical

variable {a b c v p : E4} {X : Config}

private theorem vertical_unit (q t : ℝ) : ‖verticalPhase q t‖ = 1 := by
  simp [verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem Reduced.combs_of_critical (h : Reduced a b c v)
    (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hf : ∀ i j, ∃ n : ℤ, ⟪(![a,b,c] : Frame) j, X.pos i - p⟫_ℝ = (n:ℝ))
    (hc : Critical a b c) : ∀ m,
      Comb (1 / (2 * covol ![a,b,c])) (fun i : lineSites X ![a,b,c] p m => ⟪v,X.pos i.val-p⟫_ℝ) := by
  let d : Frame := ![a,b,c]
  let q := 1 / (2 * covol d)
  let W := q / 2
  have hp : 0 < covol d := LayerFrame.covol_pos h.normal.2.1
  have hq : 0 < q := by unfold q; positivity
  have hw : 0 < W := half_pos hq
  obtain ⟨hs,hr,hz,h4⟩ := h.critical_data hc
  have hR : 1 - W^2 = 1/2 + ‖orthThird a b c‖^2/4 := hr
  have h4' : 4*W < 1 := h4
  apply comb_of_twins hq (twins_of_critical_cover hg ht h.normal hf hs)
  intro t τ htw
  let F (k : ℕ) := fun z : Triple =>
    verticalPhase W (t (labels z)) ^ k + verticalPhase W (t (labels z) + τ (labels z)) ^ k
  have H (k : ℕ) (hk : k ≠ 0) : BoxGap₃ (F k) a b c (1-((k:ℝ)*W)^2) :=
    twin_boxGap hg h.normal hf hw hk t τ htw
  have hzero (k : ℕ) (hk : k ≠ 0) (hl : (k:ℝ) * W < 1)
      (z : ℂ) (he : ∀ m, verticalPhase W (t m)^k + verticalPhase W (t m + τ m)^k = z) :
      z = 0 := by
    have he' : F k = fun _ => z := funext fun j => he (labels j)
    have H' := H k hk
    rw [he'] at H'
    exact H'.const_eq_zero (by nlinarith [show 0 ≤ (k:ℝ)*W by positivity])
  refine ⟨?_, hzero 2 (by decide) (by norm_num; linarith), hzero 4 (by decide) (by norm_num; linarith)⟩
  have H₁ : BoxGap₃ (F 1) a b c (1/2 + ‖orthThird a b c‖^2/4) := by
    rw [← hR]
    simpa only [Nat.cast_one,one_mul] using H 1 (by decide)
  have hbound (z) : ‖F 1 z‖ ≤ 2 := by
    simp only [F,pow_one]
    exact (norm_add_le _ _).trans (by rw [vertical_unit,vertical_unit]; norm_num)
  have hsign := H₁.signed_of_unique hbound (by
    intro s t u s' t' u' he he'
    obtain ⟨i,j,k,hi,hj,hk⟩ := deep_unique hc.1 hc.2.1 hz he he'
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩)
  intro i j
  simpa only [F, Equiv.apply_symm_apply, pow_one] using hsign (labels.symm i) (labels.symm j)

theorem Reduced.all_combs (h : Reduced a b c v)
    (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hf : ∀ i j, ∃ n : ℤ, ⟪(![a,b,c] : Frame) j, X.pos i - p⟫_ℝ = (n:ℝ)) :
    ∀ m, Comb (1 / (2 * covol ![a,b,c])) (fun i : lineSites X ![a,b,c] p m => ⟪v,X.pos i.val-p⟫_ℝ) := by
  rcases h.cover_cases with hcov | hcrit
  · obtain ⟨r,hr,hq⟩ := hcov.strip (LayerFrame.covol_pos h.normal.2.1)
    exact comb_of_strict_cover hg ht h.normal hf hr hq
  · exact h.combs_of_critical hg ht hf hcrit

/-- Keep the normal and covolume of the given frame when passing to a
reduced basis. The period calculation uses this stronger form. -/
theorem reduced_line_combs {d : Frame} (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hn : NormalFrame v d) (hc : covol d ≤ threshold) (hf : ∀ k, IntegralOn X (d k)) :
    ∃ (b : Frame) (y : E4), LayerFrame.Same d b ∧ NormalFrame v b ∧
      (∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - y⟫_ℝ = (n:ℝ)) ∧
      ∀ m, Comb (1 / (2 * covol b)) (fun i : lineSites X b y m => ⟪v,X.pos i.val-y⟫_ℝ) := by
  have hm := transverse_min hg hf
  obtain ⟨a,b,c,he,ha,hb,hs⟩ := shortest_basis hn.2.1 hm
  have hn' := normal_same hn he
  obtain ⟨j⟩ := gap_site hg
  have hf' (i k) : ∃ n : ℤ, ⟪(![a,b,c] : Frame) k, X.pos i - X.pos j⟫_ℝ = (n:ℝ) := by
    have hmem := LayerFrame.mem ![a,b,c] k
    rw [he.2] at hmem
    obtain ⟨n,h⟩ := hmem
    rw [← h]
    exact IntegralOn.shift hf n i j
  refine ⟨_,_,he,hn',hf',?_⟩
  rcases le_or_gt (covol ![a,b,c]) 1 with hlo|hhi
  · exact small_line_combs hg ht hn' hlo hf'
  have h : Reduced a b c v :=
    ⟨hn',by rw [he.2]; exact hm,by rw [he.2]; exact ha,hb,by rw [he.2]; exact hs,hhi,he.1.trans_le hc⟩
  exact h.all_combs hg ht hf'

theorem full_line_step : LineStep := by
  intro X ht hg hl
  obtain ⟨a,b,c,v,p,hn,hu,hf,hm,ha,hb,hs⟩ := select_lines hg hl
  rcases le_or_gt (covol ![a,b,c]) 1 with hlow | hhigh
  · apply small_lines_single hg ht
    refine ⟨![a,b,c],hn.2.1,hlow,?_⟩
    intro k i j
    obtain ⟨r,hi⟩ := hf i k
    obtain ⟨s,hj⟩ := hf j k
    exact ⟨r-s,by rw [Int.cast_sub,← hi,← hj,← inner_sub_right,sub_sub_sub_cancel_right]⟩
  have h : Reduced a b c v := ⟨hn,hm,ha,hb,hs,hhigh,hu⟩
  have hp := LayerFrame.covol_pos h.normal.2.1
  exact single_of_combs hg h.normal hf (by positivity : 0 < 1 / (2 * covol ![a,b,c]))
    (by field_simp) (h.all_combs hg ht hf) h.phase

/-- At the closed limiting indexing density, arbitrary translation-bounded
line patterns satisfying the unit gap are rigid. -/
theorem full_lines_rigid (hg : X.UnitGap) (ht : X.TranslationBounded)
    (hl : Lines threshold X) : X.Rigid :=
  (full_line_step X ht hg hl).rigid hg

/-- Theorem 1, lines. The margin in the transverse density, the permitted
displacement, and the positive Gaussian parameter bound are all absolute.
Only the periodic equality case asserts uniqueness. -/
theorem full_lines : ∃ σ : ℝ, 0 < σ ∧ Stable (competitors (Lines (threshold+σ))) := by
  have h := (lines_limiting threshold).gap (fun _ ht hg hl => full_lines_rigid hg ht hl)
  obtain ⟨k,hk⟩ := stable_at_some_step h
  exact ⟨step k,step_pos k,hk⟩

end Projected
