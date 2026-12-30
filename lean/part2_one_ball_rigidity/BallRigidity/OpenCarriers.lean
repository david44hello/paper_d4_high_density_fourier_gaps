-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.CarrierSpan

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

theorem local_carriers {y : E4} (hy : y ≠ 0) (w : E4) :
    ∃ U : Set E4, IsOpen U ∧ y ∈ U ∧ w ∈ Submodule.span ℝ {v | ∀ z ∈ U, v ∈ dirs z} := by
  have horth : (Submodule.span ℝ (dirs y))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    apply carrier_total hy
    intro v hv
    have hv' : v ∈ Submodule.span ℝ (dirs y) :=
      Submodule.subset_span hv
    exact Submodule.inner_left_of_mem_orthogonal hv' hu
  have hspan : Submodule.span ℝ (dirs y) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp horth
  have hw : w ∈ Submodule.span ℝ (dirs y) := by
    simp [hspan]
  obtain ⟨T, hT, hwT⟩ := Submodule.mem_span_finite_of_mem_span hw
  let V (v : E4) : Set E4 := {z | ⟪z, v⟫_ℝ < -(37 / 100) * ‖z‖}
  let U : Set E4 := ⋂ v ∈ (T : Set E4), V v
  have hopen : IsOpen U := by
    refine T.finite_toSet.isOpen_biInter (f := V) ?_
    intro v _
    have hleft : Continuous (fun z : E4 => ⟪z, v⟫_ℝ) := by
      fun_prop
    have hright : Continuous (fun z : E4 => -(37 / 100 : ℝ) * ‖z‖) := by
      fun_prop
    exact isOpen_lt hleft hright
  have hyU : y ∈ U := by
    refine Set.mem_iInter.mpr fun v => Set.mem_iInter.mpr fun hv => ?_
    exact (hT hv).2
  have hsub : (T : Set E4) ⊆ {v | ∀ z ∈ U, v ∈ dirs z} := by
    intro v hv z hz
    have hzV : z ∈ V v :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hz v) hv
    exact ⟨(hT hv).1, hzV⟩
  exact ⟨U, hopen, hyU, Submodule.span_mono hsub hwT⟩

end BallRigidity
