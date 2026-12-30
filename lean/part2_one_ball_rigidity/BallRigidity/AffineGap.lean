-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Stretch
public import FourierGaps.LatticePoisson

@[expose] public section
noncomputable section
namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical Matrix SchwartzMap

set_option autoImplicit false

/-- The image of the checkerboard under a continuous linear equivalence. -/
private def affineCheckerboard (L : E4 ≃L[ℝ] E4) : Config where
  Site := D4
  pos v := L (v : E4)
  finite r := by
    let T : E4 →L[ℝ] E4 := L.symm.toContinuousLinearMap
    have hfin : {v : D4 | ‖(v : E4)‖ < ‖T‖ * r + 1}.Finite :=
      checkerboard.finite (‖T‖ * r + 1)
    refine hfin.subset ?_
    intro v hv
    change ‖L (v : E4)‖ < r at hv
    change ‖(v : E4)‖ < ‖T‖ * r + 1
    have hinv : T (L (v : E4)) = (v : E4) := L.symm_apply_apply _
    calc
      ‖(v : E4)‖ = ‖T (L (v : E4))‖ := by rw [hinv]
      _ ≤ ‖T‖ * ‖L (v : E4)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * r := mul_le_mul_of_nonneg_left hv.le (norm_nonneg T)
      _ < ‖T‖ * r + 1 := lt_add_of_pos_right _ zero_lt_one

/-- Transport the singleton motif and the checkerboard basis through L. -/
private theorem affineCheckerboard_bravais (L : E4 ≃L[ℝ] E4) :
    Bravais (affineCheckerboard L) := by
  have h := isPeriodicWith_D4.2.2.2
  have hmem (n : Fin 4 → ℤ) : latticeShift d4BasisVec n ∈ D4 := by
    rw [h]
    exact ⟨0, by simp, n, by simp⟩
  let f : Fin 1 × (Fin 4 → ℤ) → D4 := fun v => ⟨_, hmem v.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, n⟩ ⟨j, m⟩ he
      have heq : latticeShift d4BasisVec n = latticeShift d4BasisVec m :=
        congrArg Subtype.val he
      refine Prod.ext (Subsingleton.elim i j) ?_
      apply intVec_injective
      apply (latticeLinearEquiv d4BasisVec linearIndependent_d4BasisVec).injective
      rw [latticeLinearEquiv_intVec, latticeLinearEquiv_intVec]
      exact heq
    · intro v
      have hv := (Set.ext_iff.mp h (v : E4)).mp v.property
      obtain ⟨p, hp, n, hn⟩ := hv
      simp only [Finset.mem_singleton] at hp
      rw [hp, zero_add] at hn
      exact ⟨(0, n), Subtype.ext hn.symm⟩
  refine ⟨⟨fun i => L (d4BasisVec i), 1, fun _ => 0,
    Equiv.ofBijective f hf, ?_, ?_⟩, rfl⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine Fintype.linearIndependent_iff.mp linearIndependent_d4BasisVec c ?_
    apply L.injective
    simpa only [map_sum, map_smul, map_zero] using hc
  · intro _ n
    change L (latticeShift d4BasisVec n) =
      (0 : E4) + latticeShift (fun i => L (d4BasisVec i)) n
    simp only [zero_add, latticeShift, map_sum, map_smul]

/-- An affine checkerboard of determinant one inherits the gap from its dual. -/
theorem affine_gap {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : F.det = 1)
    {δ : ℝ} (hdual : DualGap F δ) :
    ∃ (X : Config) (e : X.Site ≃ D4), Bravais X ∧ Gap X δ ∧
      ∀ i, X.pos i = F.toEuclideanLin (e i : E4) := by
  have hpos : 0 < F.det := by
    rw [hF]
    exact zero_lt_one
  let L : E4 ≃L[ℝ] E4 := latticeMatrixEquiv F hpos.ne'.isUnit
  refine ⟨affineCheckerboard L, Equiv.refl D4,
    affineCheckerboard_bravais L, ?_, fun _ => rfl⟩
  intro f _ hs
  change HasSum (fun v : D4 => (𝓕 f) (F.toEuclideanLin (v : E4)))
    ((1 / 2 : ℂ) * f 0)
  let g : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L (𝓕 f)
  have hsum : Summable (fun v : D4 => (𝓕 f) (F.toEuclideanLin (v : E4))) := by
    apply Summable.of_norm
    exact summable_D4_norm_schwartz g
  have hp := poisson_D4_schwartz_affine (𝓕 f) F hpos
  have hff (x : E4) : 𝓕 (𝓕 f) x = f (-x) := by
    have he : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
    have hfi := congrArg (fun u : 𝓢(E4, ℂ) => u (-x)) he
    change (𝓕 (𝓕 f)) (- -x) = _ at hfi
    rwa [neg_neg] at hfi
  have hr (v : D4) (hv : v ≠ ⟨0, d4_zero_mem⟩) :
      (𝓕 (𝓕 f)) ((1 / Real.sqrt 2 : ℝ) •
        (F⁻¹)ᵀ.toEuclideanLin (Q0Mat.toEuclideanLin (v : E4))) = 0 := by
    rw [hff]
    by_contra hn
    have hm := hs (subset_tsupport _ (show _ ∈ Function.support f from hn))
    rw [Metric.mem_ball, dist_zero_right, norm_neg] at hm
    exact (not_lt.mpr (hdual v (fun h => hv (Subtype.ext h)))) hm
  have hcoeff : ((1 / (2 * F.det) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_num [hF]
  rw [tsum_eq_single (⟨0, d4_zero_mem⟩ : D4) hr] at hp
  simp only [hcoeff, map_zero, smul_zero, hff, neg_zero] at hp
  rw [← hp]
  exact hsum.hasSum

end BallRigidity
