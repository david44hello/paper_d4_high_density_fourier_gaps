-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PatchUniform
public import BallRigidity.LastCut
public import BallRigidity.ScaleDiff
public import BallRigidity.TelescopeBound
public import BallRigidity.CutInitial
public import BallRigidity.CutExist
public import BallRigidity.EdgeArithmetic
public import BallRigidity.FromEdge

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# Recovering a nearly extremal edge

Start at a cardinal cutoff of the reciprocal lattice. Paired carrier
tests control each difference of consecutive dilates. The common factor
1-φ(Sk) saves S/R on all the scales R beyond S.
-/

set_option maxHeartbeats 800000 in
theorem edge_recovery : EdgeRecovery := by
  obtain ⟨χ, η, φ, a, ha, ha1, hd⟩ := cut_exists
  obtain ⟨K, hK, hpieces⟩ := annular_bounds ha hd
  obtain ⟨B, hB, hlast⟩ := last_cut
  obtain ⟨C, hC, hdecay⟩ := modified_decay (θ := χ) hd.2.2.2.1.2.2.1
  obtain ⟨L, hL, hgrad⟩ := delta_gradient_sum
  obtain ⟨H, hH, hkernel⟩ := smooth_scale φ
  refine ⟨φ, B*C*(1000/a)+2*K+L*H, a/1000, hd.2.2.2.1, by positivity, by positivity, ?_⟩
  intro e δ f N D S he he' hδ hδe hs hsq hsmall θ hθ
  obtain ⟨J, hj, hj', heJ, hstop⟩ := stop_scale (N := N) ha ha1 he hsmall hsq
  obtain ⟨hr, hr1, hr'⟩ := ratio_stop ha hj hstop
  choose ψ hm using fun j => make_modified hd.1.1 φ (ratio N j)
  have hfinal := hlast D he.le hj' (mul_pos hC hr) (hdecay (ψ J) _ hr hr1 (hm J))
  have hall := telescope_bound D ψ (J := J) (E := K*e^2*((N:ℝ)+1)^2*S) hfinal
    (by
      intro j hjlt
      obtain ⟨b, hb⟩ := make_modified hd.2.2.1.1 φ (bandFactor N j)
      have ht : δ*(2:ℝ)^j < a/300 := by
        refine lt_of_le_of_lt ?_ heJ
        exact mul_le_mul hδe (pow_le_pow_right₀ (by norm_num) hjlt.le) (by positivity) he.le
      exact ⟨b, band_step ha hd (hm j) (hm (j+1)) hb D.root.val,
        hpieces D j b he.le (by linarith) hδ ht (hjlt.le.trans hj') hb⟩)
  have hinit := cut_initial ha hd D (hm 0) hall.1
  have hdif := (hgrad D he rfl hs hH hθ (hkernel S (by linarith) θ hθ)).2
  have hbound := hall.2
  rw [hinit] at hbound
  have htri := abs_sub_le ⟪D.u D.vertex,D.root.val⟫_ℝ
    (2 * (∑' x, sumTerm D D.root.val φ S D.root.val x)) (avg D θ D.root.val)
  exact htri.trans ((add_le_add hbound hdif).trans (edge_arithmetic he ha hK hB hC hL hH
    hj' hsq hr'))

theorem sharp_ratio (hk : DLMK_Kissing24) : RatioBound :=
  ratio_from_edge hk edge_recovery

/-- Theorem 1, including the coefficient 12 and lattice sharpness. -/
theorem sharp_local (hk : DLMK_Kissing24) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ LocalLaw e := by
  obtain ⟨a, ha, ha1, h⟩ := local_of_ratio (kissing_from_unit hk) (sharp_ratio hk)
  exact ⟨a, ha, ha1, h a ha le_rfl⟩

end BallRigidity
