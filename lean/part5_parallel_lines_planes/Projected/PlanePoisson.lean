-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Cardinal
public import FourierGaps.LatticePoisson
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Poisson summation on a translated planar lattice

Version 1.00. For Part II we use the two coordinates in the chosen horizontal
axes. The integer formula follows from the signed four-dimensional formula
by tensoring with cardinal tests in the two extra coordinates.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap

set_option autoImplicit false

abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-- The point of the standard square lattice indexed by an occurrence label. -/
def planeInt (n : Label) : E₂ := WithLp.toLp 2 ![(n.1 : ℝ), (n.2 : ℝ)]

section Tensor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma deriv_proj_le (f : 𝓢(E, ℂ)) (p : F →L[ℝ] E) (hp : ‖p‖ ≤ 1)
    (x : F) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ p) x‖ ≤ ‖iteratedFDeriv ℝ i f (p x)‖ := by
  rw [p.iteratedFDeriv_comp_right (f.smooth ⊤) x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)

/-- A product of Schwartz functions on independent variables is Schwartz.
The maximum norm on the product lets either factor absorb the polynomial weight. -/
def schwartzExternalProduct (f : 𝓢(E, ℂ)) (g : 𝓢(F, ℂ)) : 𝓢(E × F, ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := ((f.smooth ⊤).comp contDiff_fst).mul ((g.smooth ⊤).comp contDiff_snd)
  decay' k n := by
    let p := ContinuousLinearMap.fst ℝ E F
    let q := ContinuousLinearMap.snd ℝ E F
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (SchwartzMap.seminorm ℝ k i f * SchwartzMap.seminorm ℝ 0 (n-i) g +
       SchwartzMap.seminorm ℝ 0 i f * SchwartzMap.seminorm ℝ k (n-i) g), fun x => ?_⟩
    have h := norm_iteratedFDeriv_mul_le ((f.smooth ⊤).comp p.contDiff)
      ((g.smooth ⊤).comp q.contDiff) x (n := n) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖x‖ ^ k)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hf : ‖iteratedFDeriv ℝ i (f ∘ p) x‖ ≤ ‖iteratedFDeriv ℝ i f x.1‖ :=
      deriv_proj_le f p (ContinuousLinearMap.norm_fst_le ..) x i
    have hg : ‖iteratedFDeriv ℝ (n-i) (g ∘ q) x‖ ≤ ‖iteratedFDeriv ℝ (n-i) g x.2‖ :=
      deriv_proj_le g q (ContinuousLinearMap.norm_snd_le ..) x (n-i)
    rw [Prod.norm_def]
    rcases le_total ‖x.2‖ ‖x.1‖ with hmax | hmax
    · rw [max_eq_left hmax, mul_assoc (n.choose i : ℝ), mul_left_comm,
        ← mul_assoc (‖x.1‖ ^ k)]
      refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
      exact mul_le_mul ((mul_le_mul_of_nonneg_left hf (by positivity)).trans
        (SchwartzMap.le_seminorm ℝ k i f x.1))
        (hg.trans (g.norm_iteratedFDeriv_le_seminorm ℝ _ _)) (by positivity) (by positivity)
    · rw [max_eq_right hmax, mul_assoc (n.choose i : ℝ), mul_left_comm,
        mul_left_comm (‖x.2‖ ^ k)]
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
      exact mul_le_mul (hf.trans (f.norm_iteratedFDeriv_le_seminorm ℝ _ _))
        ((mul_le_mul_of_nonneg_left hg (by positivity)).trans
          (SchwartzMap.le_seminorm ℝ k (n-i) g x.2)) (by positivity) (by positivity)

end Tensor

/-- The tensor test in orthonormal plane coordinates. -/
def planeTensor (φ ψ : Test) : 𝓢(E₂, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
      (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv (schwartzExternalProduct φ ψ)

@[simp] theorem planeTensor_apply (φ ψ : Test) (x : E₂) :
    planeTensor φ ψ x = φ (x 0) * ψ (x 1) := rfl

theorem planeTensor_fourier (φ ψ : Test) (ξ : E₂) :
    (𝓕 (planeTensor φ ψ)) ξ = (𝓕 φ) (ξ 0) * (𝓕 ψ) (ξ 1) := by
  simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← (volume_preserving_piFinTwo (fun _ => ℝ)).symm.integral_comp',
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [planeTensor_apply, PiLp.inner_apply, Fin.sum_univ_two,
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [mul_mul_mul_comm]
  rfl

private def splitFour : E4 ≃L[ℝ] E₂ × E₂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        (WithLp.toLp 2 (fun i : Fin 2 => x (Fin.castAdd 2 i)),
         WithLp.toLp 2 (fun i : Fin 2 => x (Fin.natAdd 2 i)))
      invFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
      left_inv := by intro x; ext i; fin_cases i <;> rfl
      right_inv := by intro p; ext i <;> fin_cases i <;> rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }

private lemma splitFour_integral (f g : E₂ → ℂ) :
    (∫ x : E4, f (splitFour x).1 * g (splitFour x).2) =
      (∫ y, f y) * ∫ z, g z := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding,
      ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding f,
      ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding g,
      ← integral_prod_mul, ← Measure.volume_eq_prod,
      ← (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).integral_comp',
      ← (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) e).symm.integral_comp']
  rfl

private def twoPlanes (f g : 𝓢(E₂, ℂ)) : 𝓢(E4, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ splitFour (schwartzExternalProduct f g)

private theorem twoPlanes_fourier (f g : 𝓢(E₂, ℂ)) (ξ : E4) :
    (𝓕 (twoPlanes f g)) ξ = (𝓕 f) (splitFour ξ).1 * (𝓕 g) (splitFour ξ).2 := by
  simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  rw [← splitFour_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hinner : ⟪x, ξ⟫_ℝ =
      ⟪(splitFour x).1, (splitFour ξ).1⟫_ℝ + ⟪(splitFour x).2, (splitFour ξ).2⟫_ℝ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]
    rfl
  dsimp only
  rw [hinner, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm]
  rfl

private def pairLabels : Label × Label ≃ (Fin 4 → ℤ) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun z := ((z 0, z 1), (z 2, z 3))
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl

private theorem splitFour_int (p : Label × Label) :
    splitFour (intVec (pairLabels p)) = (planeInt p.1, planeInt p.2) := by
  ext i <;> fin_cases i <;> rfl

private theorem restrict_int4 (F : 𝓢(E4, ℂ)) (f : Label → ℂ)
    (h : ∀ p, F (intVec (pairLabels p)) = if p.2 = 0 then f p.1 else 0) :
    Summable f ∧ (∑' z, F (intVec z)) = ∑' n, f n := by
  have hsum : Summable (fun z => F (intVec z)) :=
    Summable.of_norm (by simpa only [add_zero] using summable_int4_norm_schwartz F 0)
  have hs : Summable (fun p => F (intVec (pairLabels p))) :=
    pairLabels.summable_iff.mpr hsum
  have he (n : Label) : (∑' m, F (intVec (pairLabels (n, m)))) = f n := by
    rw [tsum_eq_single (0 : Label) (fun m hm => by simp [h, hm])]
    simp [h]
  refine ⟨hs.prod.congr he, ?_⟩
  rw [← pairLabels.tsum_eq, hs.tsum_prod]
  exact tsum_congr he

private theorem plane_cardinal :
    ∃ g : 𝓢(E₂, ℂ), (∀ m, g (planeInt m) = if m = 0 then 1 else 0) ∧
      (∀ m, (𝓕 g) (planeInt m) = if m = 0 then 1 else 0) := by
  obtain ⟨φ, _, hφ, hF⟩ := cardinal 0
  refine ⟨planeTensor φ φ, ?_, ?_⟩
  · rintro ⟨m,n⟩
    simp [planeInt, hφ, Prod.ext_iff, ite_and]
    split_ifs <;> rfl
  · rintro ⟨m,n⟩
    simp [planeTensor_fourier, planeInt, hF, Prod.ext_iff, ite_and]
    split_ifs <;> rfl

/-- Poisson summation on the integer plane. The auxiliary tensor has only
the zero sample on both grids, so both four-dimensional sums reduce exactly. -/
theorem hasSum_planeInt (f : 𝓢(E₂, ℂ)) :
    HasSum (fun n => f (planeInt n)) (∑' m, (𝓕 f) (planeInt m)) := by
  obtain ⟨g, hg, hG⟩ := plane_cardinal
  have hs := restrict_int4 (twoPlanes f g) (fun n => f (planeInt n)) (by
    intro p
    change f (splitFour (intVec (pairLabels p))).1 * g (splitFour (intVec (pairLabels p))).2 = _
    rw [splitFour_int, hg]
    simp)
  have ht := restrict_int4 (𝓕 (twoPlanes f g)) (fun n => (𝓕 f) (planeInt n)) (by
    intro p
    rw [twoPlanes_fourier, splitFour_int, hG]
    simp)
  rw [← ht.2, ← poisson_Z4_schwartz, hs.2]
  exact hs.1.hasSum

section Lattice

variable (M : Matrix (Fin 2) (Fin 2) ℝ)

/-- The dual point indexed by m, using the inverse transpose of M. -/
def planeDualPoint (m : Label) : E₂ := (M⁻¹)ᵀ.toEuclideanLin (planeInt m)

theorem planeLin_det : LinearMap.det M.toEuclideanLin = M.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem planeLin_inner (y ξ : E₂) :
    ⟪M.toEuclideanLin y, ξ⟫_ℝ = ⟪y, Mᵀ.toEuclideanLin ξ⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, Matrix.transpose_apply,
    Fin.sum_univ_two]
  ring

variable (hM : M.det ≠ 0)

include hM in
theorem planeDual_transpose (m : Label) :
    Mᵀ.toEuclideanLin (planeDualPoint M m) = planeInt m := by
  rw [planeDualPoint, Matrix.transpose_nonsing_inv, Matrix.toEuclideanLin,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact hM.isUnit),
    Matrix.toLpLin_one, LinearMap.id_apply]

private def planeEquiv (hM : M.det ≠ 0) : E₂ ≃L[ℝ] E₂ :=
  (M.toEuclideanLin.equivOfDetNeZero (by rwa [planeLin_det])).toContinuousLinearEquiv

private theorem fourier_planeEquiv (hM : M.det ≠ 0) (f : 𝓢(E₂, ℂ)) (ξ : E₂) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (planeEquiv M hM) f))
      (Mᵀ.toEuclideanLin ξ) = (↑(|M.det|⁻¹) : ℂ) * (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  let H : E₂ → ℂ := fun y =>
    Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y
  have hH : Continuous H := (Continuous.cexp (by fun_prop)).smul f.continuous
  have h := integral_map M.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
    (f := H) (μ := (volume : Measure E₂)) hH.aestronglyMeasurable
  have hd : LinearMap.det M.toEuclideanLin ≠ 0 := by rwa [planeLin_det]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, planeLin_det,
    abs_inv, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul] at h
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [H]
  rw [planeLin_inner]
  rfl

@[simp] theorem planeInt_neg (n : Label) : planeInt (-n) = -planeInt n := by
  ext i
  fin_cases i <;> simp [planeInt]

@[simp] theorem planeDualPoint_neg (m : Label) :
    planeDualPoint M (-m) = -planeDualPoint M m := by
  simp [planeDualPoint]

private theorem fourier_plane_translate (f : 𝓢(E₂, ℂ)) (x ξ : E₂) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-x) f)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure E₂))
    (fun y : E₂ =>
      Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y) (-x)
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
    inner_add_left, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private def planePullback (hM : M.det ≠ 0) (x : E₂) (f : 𝓢(E₂, ℂ)) : 𝓢(E₂, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (planeEquiv M hM)
    (SchwartzMap.compSubConstCLM ℂ (-x) f)

private theorem planePullback_apply (hM : M.det ≠ 0) (x : E₂) (f : 𝓢(E₂, ℂ)) (y : E₂) :
    planePullback M hM x f y = f (x + M.toEuclideanLin y) := by
  change (SchwartzMap.compSubConstCLM ℂ (-x) f) (M.toEuclideanLin y) = _
  rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_comm]

/-- At the negative integer index, Fourier inversion evaluates the test
at the positive dual point and the shift contributes the negative phase. -/
private theorem fourier_planePullback (hM : M.det ≠ 0) (x : E₂) (f : 𝓢(E₂, ℂ)) (m : Label) :
    (𝓕 (planePullback M hM x (𝓕 f))) (planeInt (-m)) =
      (↑(|M.det|⁻¹) : ℂ) * (f (planeDualPoint M m) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ))) := by
  have h := fourier_planeEquiv M hM (SchwartzMap.compSubConstCLM ℂ (-x) (𝓕 f))
    (planeDualPoint M (-m))
  rw [planeDual_transpose M hM, fourier_plane_translate, planeDualPoint_neg,
    inner_neg_right, Complex.ofReal_neg, mul_neg, ← neg_mul, ← neg_mul, ← neg_mul] at h
  have he : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq f
  have hi := congrArg (fun g : 𝓢(E₂, ℂ) => g (planeDualPoint M m)) he
  change (𝓕 (𝓕 f)) (-planeDualPoint M m) = f (planeDualPoint M m) at hi
  rw [hi, mul_comm (Complex.exp _)] at h
  exact h

include hM

/-- Absolute summability on every translate of the image lattice. -/
theorem summable_plane_lattice (x : E₂) (f : 𝓢(E₂, ℂ)) :
    Summable (fun n => f (x + M.toEuclideanLin (planeInt n))) := by
  simpa only [planePullback_apply] using (hasSum_planeInt (planePullback M hM x f)).summable

/-- Planar Poisson summation in the distribution convention. -/
theorem hasSum_planePoisson_schwartz (x : E₂) (f : 𝓢(E₂, ℂ)) :
    HasSum (fun n => (𝓕 f) (x + M.toEuclideanLin (planeInt n)))
      ((↑(|M.det|⁻¹) : ℂ) * ∑' m, f (planeDualPoint M m) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ))) := by
  have h := hasSum_planeInt (planePullback M hM x (𝓕 f))
  rw [← (Equiv.neg Label).tsum_eq] at h
  simp only [planePullback_apply, Equiv.neg_apply, fourier_planePullback, tsum_mul_left] at h
  exact h

/-- The dual series converges absolutely, even for noncompact tests. -/
theorem summable_planePoisson_dual_schwartz (x : E₂) (f : 𝓢(E₂, ℂ)) :
    Summable (fun m => f (planeDualPoint M m) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ))) := by
  have h := (hasSum_planeInt (𝓕 (planePullback M hM x (𝓕 f)))).summable
  have hc : (↑(|M.det|⁻¹) : ℂ) ≠ 0 := by simp [hM]
  apply (summable_mul_left_iff hc).mp
  exact ((Equiv.neg Label).summable_iff.mpr h).congr (fourier_planePullback M hM x f)

/-- Poisson summation for the product tests of a planar fiber, with the
negative Fourier phase at the dual point and density given by the inverse
absolute determinant. No compact support assumption is needed. -/
theorem hasSum_planePoisson (x : E₂) (φ ψ : Test) :
    HasSum (fun n : Label => (𝓕 φ) ((x + M.toEuclideanLin (planeInt n)) 0) *
        (𝓕 ψ) ((x + M.toEuclideanLin (planeInt n)) 1))
      ((↑(|M.det|⁻¹) : ℂ) * ∑' m : Label,
        φ (planeDualPoint M m 0) * ψ (planeDualPoint M m 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ))) := by
  simpa only [planeTensor_fourier, planeTensor_apply] using
    hasSum_planePoisson_schwartz M hM x (planeTensor φ ψ)

theorem summable_planePoisson (x : E₂) (φ ψ : Test) :
    Summable (fun n : Label => (𝓕 φ) ((x + M.toEuclideanLin (planeInt n)) 0) *
      (𝓕 ψ) ((x + M.toEuclideanLin (planeInt n)) 1)) :=
  (hasSum_planePoisson M hM x φ ψ).summable

theorem summable_planePoisson_dual (x : E₂) (φ ψ : Test) :
    Summable (fun m : Label => φ (planeDualPoint M m 0) * ψ (planeDualPoint M m 1) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ))) := by
  simpa only [planeTensor_apply] using
    summable_planePoisson_dual_schwartz M hM x (planeTensor φ ψ)

/-- Equality of the two absolutely convergent series. -/
theorem planePoisson (x : E₂) (φ ψ : Test) :
    (∑' n : Label, (𝓕 φ) ((x + M.toEuclideanLin (planeInt n)) 0) *
        (𝓕 ψ) ((x + M.toEuclideanLin (planeInt n)) 1)) =
      (↑(|M.det|⁻¹) : ℂ) * ∑' m : Label,
        φ (planeDualPoint M m 0) * ψ (planeDualPoint M m 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, planeDualPoint M m⟫_ℝ : ℂ)) :=
  (hasSum_planePoisson M hM x φ ψ).tsum_eq

end Lattice

end Projected
