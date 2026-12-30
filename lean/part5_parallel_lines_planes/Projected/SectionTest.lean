-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Tensor
public import FourierGaps.ExtendLattice

/-!
# Testing just one line of the configuration
Version 1.00. Express the transverse frequency variables in the reciprocal basis and separate all four coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected

open FourierGaps D4GaussianOptimality FourierTransform MeasureTheory
open scoped InnerProductSpace SchwartzMap Classical

/-- The coordinate test and its Fourier transform each select a single integer. -/
def Selector (g : 𝓢(ℝ,ℂ)) (m : ℤ) : Prop :=
  HasCompactSupport g ∧ (∀ n : ℤ, g (n : ℝ) = if n = 0 then 1 else 0) ∧
    (∀ n : ℤ, (𝓕 g) (n : ℝ) = if n = m then 1 else 0)

theorem tensor_in_basis {d : Basis4} (hi : LinearIndependent ℝ d)
    (h : Fin 4 → 𝓢(ℝ,ℂ)) (hc : ∀ k, HasCompactSupport (h k)) :
    ∃ f : 𝓢(E4,ℂ), HasCompactSupport f ∧
      (∀ y : E4, f (latticeLinearEquiv d hi y) = ∏ i, h i (y i)) ∧
      (∀ x : E4, (vol4 d : ℂ)⁻¹ * (𝓕 f) x = ∏ i, (𝓕 (h i)) ⟪d i, x⟫_ℝ) := by
  let e := latticeLinearEquiv d hi
  let F := tensorTest h hc
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm F
  have hfe (y : E4) : f (e y) = F y := by
    change F (e.symm (e y)) = F y
    rw [e.symm_apply_apply]
  refine ⟨f, ?_, hfe, ?_⟩
  · apply HasCompactSupport.intro ((tensorTest_compact h hc).isCompact.image e.continuous)
    intro x hx
    change F (e.symm x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hx ⟨e.symm x, hm, e.apply_symm_apply x⟩
  · intro x
    have eq : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (latticeLinearEquiv d hi) f = F := by
      ext y
      exact hfe y
    have H := fourier_latticeLinearEquiv d hi f x
    rw [eq, volume_real_latticeFundDomain, Complex.real_smul, Complex.ofReal_inv] at H
    refine H.symm.trans ?_
    unfold F
    rw [tensorTest_fourier]
    exact Finset.prod_congr rfl (fun i _ => by rw [latticeTransposeEquiv_apply, real_inner_comm])

variable {v : E4} {b : Frame}

private theorem axial_coord (hn : NormalFrame v b) (hi : LinearIndependent ℝ (extend4 v b)) (y : E4) :
    ⟪v, latticeLinearEquiv (extend4 v b) hi y⟫_ℝ = y 0 := by
  simp [latticeLinearEquiv_apply, Fin.sum_univ_succ, extend4, inner_add_right,
    real_inner_smul_right, hn.1, hn.2.2]

/-- A compact test supported in the axial strip. It takes the prescribed
value at zero and vanishes at all other transverse lattice points. Its
Fourier transform is the desired one-dimensional transform on line m
and vanishes on every other line. -/
theorem section_test (hn : NormalFrame v b) (m : Fin 3 → ℤ)
    (g : Fin 3 → 𝓢(ℝ,ℂ)) (hg : ∀ i, Selector (g i) (m i))
    (φ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport φ) :
    ∃ f : 𝓢(E4,ℂ), HasCompactSupport f ∧ f 0 = φ 0 ∧
      (∀ x ∈ tsupport f, ⟪v,x⟫_ℝ ∈ tsupport φ) ∧
      (∀ n, n ≠ 0 → f (shift b n) = 0) ∧
      ∀ (x : E4) (n : Fin 3 → ℤ), (∀ k, ⟪b k, x⟫_ℝ = (n k : ℝ)) →
        (covol b : ℂ)⁻¹ * (𝓕 f) x = if n = m then (𝓕 φ) ⟪v,x⟫_ℝ else 0 := by
  have hunit : ⟪v,v⟫_ℝ = 1 := by simp [hn.1]
  obtain ⟨hi,hvol⟩ := extend_basis hn (hunit.trans_ne one_ne_zero)
  rw [hunit, abs_one, one_mul] at hvol
  let h : Fin 4 → 𝓢(ℝ,ℂ) := Fin.cons φ g
  have hk : ∀ i, HasCompactSupport (h i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hc
    | succ i => exact (hg i).1
  obtain ⟨f,hfc,hfe,hF⟩ := tensor_in_basis hi h hk
  let e := latticeLinearEquiv (extend4 v b) hi
  have hfe' (y : E4) : f (e y) = φ (y 0) * ∏ i : Fin 3, g i (y i.succ) := by
    rw [show f (e y) = _ from hfe y, Fin.prod_univ_succ]
    rfl
  have hs (n : Fin 3 → ℤ) : f (shift b n) =
      φ 0 * ∏ i, g i (n i : ℝ) := by
    let y : E4 := WithLp.toLp 2 (Fin.cons (0:ℝ) (fun i : Fin 3 => (n i : ℝ)))
    have he : e y = shift b n := by
      simp [e, y, latticeLinearEquiv_apply, Fin.sum_univ_succ, extend4, shift]
    rw [← he, hfe']
    rfl
  refine ⟨f,hfc,?_,?_,?_,?_⟩
  · have he := hs 0
    have hh (i : Fin 3) : g i 0 = 1 := by simpa using (hg i).2.1 0
    simpa [shift, hh] using he
  · change tsupport f ⊆ (fun x => ⟪v,x⟫_ℝ) ⁻¹' tsupport φ
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_const.inner continuous_id))
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    change f (e y) ≠ 0 at hx
    change ⟪v, e y⟫_ℝ ∈ tsupport φ
    rw [axial_coord hn hi]
    rw [hfe'] at hx
    exact subset_tsupport φ (left_ne_zero_of_mul hx)
  · intro n hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    change n k ≠ 0 at hk
    rw [hs, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [(hg k).2.1, ite_eq_right hk]), mul_zero]
  · intro x n hx
    rw [← hvol, hF, Fin.prod_univ_succ]
    simp only [extend4, h, Fin.cons_zero, Fin.cons_succ, hx]
    split_ifs with he
    · subst n
      rw [Finset.prod_eq_one (fun i _ => by rw [(hg i).2.2, ite_eq_left rfl]), mul_one]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp he
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [(hg k).2.2, ite_eq_right hk]), mul_zero]

end Projected
