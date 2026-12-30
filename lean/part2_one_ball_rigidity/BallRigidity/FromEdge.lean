-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ScaleLimit
public import BallRigidity.StrainBudget
public import BallRigidity.ProbeScale
public import BallRigidity.SmoothScale
public import BallRigidity.DirectionAverage
public import BallRigidity.TraceAverage
public import BallRigidity.Local
public import BallRigidity.KissingBridge

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Recovering one edge is sufficient for the local estimate.
All directional bounds are applied at a finite spatial scale.
The comparison with the dual sphere costs the inverse square of that scale. -/
theorem strain_from_edge (h : EdgeRecovery) : UniformStrain := by
  obtain ⟨φ, L, a, hφ, hL, ha, hedge⟩ := h
  obtain ⟨C, hC, hdecay⟩ := smooth_scale φ
  obtain ⟨K, hK, hsum⟩ := point_sum
  let B := L + 10^17 + 2*10^10*C*K
  have hB : 0 < B := by unfold B; positivity
  have hb : 2*10^10*C*K ≤ B := by unfold B; linarith
  have hb' : 10^17 ≤ B := by unfold B; linarith [mul_pos hC hK]
  have hLB : L ≤ B := by unfold B; linarith [mul_pos hC hK]
  refine ⟨B, min (min a 1) (1/1000), hB, lt_min (lt_min ha zero_lt_one) (by norm_num), ?_⟩
  intro e δ f N D S he hea hδ hd hs hsq hes
  have hea' := (le_min_iff.mp (le_min_iff.mp hea).1).1
  have hes' := le_min_iff.mp (le_min_iff.mp hes).1
  have he1 := (le_min_iff.mp hea).2
  have hs1 : 1 ≤ S := by linarith
  have hS : 0 < S := by linarith
  have hd' : δ ≤ S⁻¹ := by
    rw [← one_div, le_div_iff₀ hS]
    exact (mul_le_mul_of_nonneg_right hd hS.le).trans hes'.2
  obtain ⟨θ, hθ, hp⟩ := scale_probe hφ hs1
  have hk := hdecay S hs1 θ hθ
  obtain ⟨hpSum, hpBound, hu⟩ := hsum D he.le N (by omega)
  obtain ⟨A, hsym, htr, hquad⟩ := tensor_average D θ (gradient_sum D hs1 hC hk hu)
  obtain ⟨h1, h2, h3, h4⟩ := weighted_budgets N hs hC hK hb hb' hpBound
  refine ⟨θ, A, hp, hsym, ?_, ?_, ?_, ?_, (displacement_square D he.le).trans h4⟩
  · rw [htr]
    exact (trace_average D he1 hs hd' hC hp hk hpSum).trans h1
  · intro v hv
    exact le_trans (mul_le_mul_of_nonneg_left
      (phase_loss D he1 hs hd' hC hp hk hpSum hv) (by positivity)) h2
  · intro v hv
    rw [hquad]
    exact (direction_average D he1 hs hδ hd' hC hp hk hpSum hv).trans
      (by gcongr)
  · rw [hquad]
    refine (hedge D he hea' hδ hd hs hsq hes'.1 θ hθ).trans ?_
    gcongr

theorem ratio_from_edge (hk : DLMK_Kissing24) (h : EdgeRecovery) : RatioBound :=
  ratio_of_strain (kissing_from_unit hk) (strain_from_edge h)

end BallRigidity
