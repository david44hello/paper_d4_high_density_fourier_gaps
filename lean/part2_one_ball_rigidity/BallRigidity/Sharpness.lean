-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Basics
public import BallRigidity.StretchMatrix
public import BallRigidity.StretchDual
public import BallRigidity.AffineGap
public import BallRigidity.AffineDistances

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Put t=1+s. The unit determinant stretch has its reciprocal minimum
at least 1-s and its longest first-shell edge has squared length 2t⁶. -/
theorem lattice_witness {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/20) :
    ∃ X : Config, Bravais X ∧ Gap X s ∧ Regular X (2*(1+s)^6-2) ∧
      ∀ e : ℝ, e < 2*(1+s)^6-2 → ¬ Regular X e := by
  have ht : 0 < 1+s := by positivity
  have hm (A B : Matrix (Fin 4) (Fin 4) ℝ) (x : E4) :
      (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
    ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hg : DualGap (stretch (1+s)) s := by
    intro v hv
    rw [← hm, stretch_dual ht]
    exact dual_lower_bound hs hs' v hv
  obtain ⟨X, g, hX, hgap, hpos⟩ := affine_gap (stretch_det ht) hg
  have ht' : 1 ≤ 1+s := by linarith
  exact ⟨X, hX, hgap, affine_distances g _ hpos ht' (by linarith)
    (stretch_bounds ht') (stretch_root _)⟩

/-- The constant 12 cannot be decreased even for one-site lattices. -/
theorem sharp_lattice {e : ℝ} (he : 0 < e) : Sharp (fun X => Regular X e) := by
  intro c hc d hd
  have ht : Tendsto (fun s : ℝ => 2*(1+s)^6-2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => 2*(1+s)^6-2) by fun_prop).tendsto 0
  have hsmall := ht.eventually (gt_mem_nhds he)
  obtain ⟨s, hs, hsd, hs', hse⟩ := (show ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < d ∧ s < 1/20 ∧ 2*(1+s)^6-2 < e from
    eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hd)).and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))).and
      (eventually_nhdsWithin_of_eventually_nhds hsmall)))).exists
  obtain ⟨X, hX, hg, hr, hf⟩ := lattice_witness hs hs'.le
  refine ⟨s, X, hs, hsd, by linarith, hX, hr.mono hse.le, hg, hf _ ?_⟩
  have hlin := one_add_mul_le_pow (show -2 ≤ s by linarith) 6
  norm_num at hlin
  linarith [mul_lt_mul_of_pos_right hc hs]

end BallRigidity
