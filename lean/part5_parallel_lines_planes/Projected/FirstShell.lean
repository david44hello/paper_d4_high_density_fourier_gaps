-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.HalfShell
public import Projected.RankUnique
public import Projected.ShellCoords

/-!
# Uniqueness of the first spectral class
Version 1.00. Part I, Section 3. Both admissible transverse points have
half-integral coordinates. Successive open semicircles exclude two such
classes without choosing a symmetry of the checkerboard.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Matrix Classical

set_option autoImplicit false

variable {b : Frame} {v α β : E4} {q : ℝ}

/-- Two transverse points in the permitted region of the first harmonic
differ by a reciprocal lattice vector when the indexing density is at most one. -/
theorem first_shell_unique (hn : NormalFrame v b) (hm : MinLength (Set.range (shift b)) 1)
    (hq : 0 < q) (hd : q * covol b = 1/2) (hhalf : 1/2 ≤ q)
    (ha : ⟪v,α⟫_ℝ = 0) (hb : ⟪v,β⟫_ℝ = 0)
    (hα : ∀ m, 1-q^2 ≤ ‖α - shift b m‖^2) (hβ : ∀ m, 1-q^2 ≤ ‖β - shift b m‖^2) :
    α - β ∈ Set.range (shift b) := by
  obtain ⟨x,y,z,he,hx,hy,hz⟩ := shortest_basis hn.2.1 hm
  have hn' := normal_same hn he
  let d : Frame := ![x,y,z]
  let ℓ : Fin 3 → ℝ := ![‖x‖^2, ‖shadow x y‖^2, ‖orthThird x y z‖^2]
  have hδ : covol d ≤ 1 := by
    rw [show covol d = covol b from he.1]
    nlinarith [LayerFrame.covol_pos hn.2.1]
  have hue : q = 1 / (2 * covol d) := by
    have hp := LayerFrame.covol_pos hn'.2.1
    rw [eq_div_iff (by unfold d; positivity)]
    rw [show covol d = covol b from he.1]
    linarith
  have hwidth := frame_width hn'.2.1 (by rw [he.2]; exact hm)
    (by rw [he.2]; exact hx) hy (by rw [he.2]; exact hz)
    (hδ.trans one_le_threshold) (Or.inl hδ)
  rw [← hue] at hwidth
  have hr (i : Fin 3) : (∑ j, ℓ j) / 4 - 3/16 * ℓ i < 1 - q^2 := by
    have hl : min (ℓ 0) (min (ℓ 1) (ℓ 2)) ≤ ℓ i := by
      fin_cases i
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    rw [Fin.sum_univ_three]
    have hh : (ℓ 0 + ℓ 1 + ℓ 2)/4 - 3/16 * min (ℓ 0) (min (ℓ 1) (ℓ 2)) < 1 - q^2 := hwidth
    linarith only [hh,hl]
  have lift (w : E4) (hw : ⟪v,w⟫_ℝ = 0)
      (hs : ∀ m, 1-q^2 ≤ ‖w - shift b m‖^2) :
      ∃ s : Fin 3 → ℝ, (∀ i, ∃ k : ℤ, 2*s i = (k:ℝ)) ∧ ¬ Rank.Near d (1-q^2) s ∧
        w = ∑ i, s i • d i := by
    have hw' := dualPoint_double hn hm hq hd hhalf hw hs
    rw [← he.2] at hw'
    obtain ⟨s,h₁,h₂⟩ := shell_coords hw'
    refine ⟨s,h₁,?_,?_⟩
    · rintro ⟨m,hm'⟩
      have hm'' : shift d m ∈ Set.range (shift b) := he.2.subset (Set.mem_range_self m)
      obtain ⟨n,hen⟩ := hm''
      rw [h₂,← hen] at hm'
      exact (hs n).not_gt hm'
    · simpa [Rank.vector,shift,d] using (h₂ 0).symm
  obtain ⟨s,hs,hs',hs''⟩ := lift α ha hα
  obtain ⟨t,ht,ht',ht''⟩ := lift β hb hβ
  have hst (i) : ∃ k : ℤ, 2*(s i-t i) = (k:ℝ) := by
    obtain ⟨j,hj⟩ := hs i
    obtain ⟨k,hk⟩ := ht i
    exact ⟨j-k,by rw [mul_sub,hj,hk,Int.cast_sub]⟩
  have hdata : Rank.Steps 3 d ℓ := shell_steps hn'.2.1
  choose m hm' using hdata.unique_half hr hs' ht' hst
  rw [← he.2,hs'',ht'',← Finset.sum_sub_distrib]
  exact ⟨m,Finset.sum_congr rfl (fun i _ => by rw [← sub_smul,hm'])⟩

end Projected
