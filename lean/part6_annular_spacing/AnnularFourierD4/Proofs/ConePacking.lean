-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.TrigBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Solid Spherical Cone Packing on `S³` and `S²` (Section 4)
Version 1.00. Proves via elementary Lebesgue measure + Fubini + Householder reflections that:
* Any set of unit vectors in `ℝ⁴` with pairwise inner product `≤ cos(0.83)` has size `≤ 70`.
* Any set of unit vectors in `ℝ³` with pairwise distance `> 0.90` has size `≤ 18`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.ConePacking

open Real MeasureTheory Filter TrigBounds
open scoped InnerProductSpace Topology ENNReal

/-- Open solid spherical cone in the unit ball of `ℝⁿ` around unit direction `u` with half-angle `θ`. -/
def solidCone {n : ℕ} (u : E n) (θ : ℝ) : Set (E n) :=
  {x | ‖x‖ < 1 ∧ 0 < ‖x‖ ∧ ‖x‖ * Real.cos θ < ⟪x, u⟫_ℝ}

/-- Two cones of half-angle `θ ∈ (0, π/2)` around unit vectors with `⟪u₁, u₂⟫ ≤ cos(2θ)` are disjoint. -/
theorem solidCone_disjoint {n : ℕ} {u₁ u₂ : E n} {θ : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hsep : ⟪u₁, u₂⟫_ℝ ≤ Real.cos (2 * θ)) :
    Disjoint (solidCone u₁ θ) (solidCone u₂ θ) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hx₁ with ⟨_, hxn, h1⟩
  rcases hx₂ with ⟨_, _, h2⟩
  let w : E n := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
  have hc₁ : Real.cos θ < ⟪w, u₁⟫_ℝ := by
    simp only [w, real_inner_smul_left]
    exact (lt_inv_mul_iff₀ hxn).mpr (by linarith)
  have hc₂ : Real.cos θ < ⟪w, u₂⟫_ℝ := by
    simp only [w, real_inner_smul_left]
    exact (lt_inv_mul_iff₀ hxn).mpr (by linarith)
  let c₁ := ⟪w, u₁⟫_ℝ
  let c₂ := ⟪w, u₂⟫_ℝ
  let p₁ : E n := u₁ - c₁ • w
  let p₂ : E n := u₂ - c₂ • w
  have hp₁w : ⟪p₁, w⟫_ℝ = 0 := by
    dsimp only [p₁, c₁]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one,
      real_inner_comm w u₁, sub_self]
  have hp₂w : ⟪p₂, w⟫_ℝ = 0 := by
    dsimp only [p₂, c₂]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one,
      real_inner_comm w u₂, sub_self]
  have hp₁_sq : ‖p₁‖ ^ 2 = 1 - c₁ ^ 2 := by
    have h := norm_sub_sq_real u₁ (c₁ • w)
    rw [hu₁, real_inner_smul_right, real_inner_comm w u₁, norm_smul, hw, Real.norm_eq_abs,
      mul_one, sq_abs] at h
    dsimp only [p₁, c₁] at h ⊢
    linarith
  have hp₂_sq : ‖p₂‖ ^ 2 = 1 - c₂ ^ 2 := by
    have h := norm_sub_sq_real u₂ (c₂ • w)
    rw [hu₂, real_inner_smul_right, real_inner_comm w u₂, norm_smul, hw, Real.norm_eq_abs,
      mul_one, sq_abs] at h
    dsimp only [p₂, c₂] at h ⊢
    linarith
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hp₁_lt : ‖p₁‖ < Real.sin θ := by
    have : ‖p₁‖ ^ 2 < Real.sin θ ^ 2 := by
      rw [hp₁_sq]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg p₁]
  have hp₂_lt : ‖p₂‖ < Real.sin θ := by
    have : ‖p₂‖ ^ 2 < Real.sin θ ^ 2 := by
      rw [hp₂_sq]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg p₂]
  have hu_inner : ⟪u₁, u₂⟫_ℝ = c₁ * c₂ + ⟪p₁, p₂⟫_ℝ := by
    have h1eq : u₁ = c₁ • w + p₁ := by simp [p₁]
    have h2eq : u₂ = c₂ • w + p₂ := by simp [p₂]
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have h11 : ⟪c₁ • w, c₂ • w⟫_ℝ = c₁ * c₂ := by
      rw [real_inner_smul_left, real_inner_smul_right, hww, mul_one]
    have h12 : ⟪c₁ • w, p₂⟫_ℝ = 0 := by
      rw [inner_smul_left, real_inner_comm p₂ w, hp₂w]; simp
    have h21 : ⟪p₁, c₂ • w⟫_ℝ = 0 := by
      rw [inner_smul_right, hp₁w]; simp
    conv_lhs => rw [h1eq, h2eq]
    rw [inner_add_left, inner_add_right, inner_add_right, h11, h12, h21]
    ring
  have hcs : -⟪p₁, p₂⟫_ℝ ≤ ‖p₁‖ * ‖p₂‖ := by
    have := abs_real_inner_le_norm p₁ p₂
    linarith [neg_le_abs ⟪p₁, p₂⟫_ℝ]
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hprod_gt : Real.cos θ ^ 2 < c₁ * c₂ := by nlinarith
  have hprod_lt : ‖p₁‖ * ‖p₂‖ < Real.sin θ ^ 2 := by nlinarith [norm_nonneg p₁, norm_nonneg p₂]
  linarith

/-- Householder reflection linear map across the hyperplane orthogonal to `v`. -/
def reflectMap {n : ℕ} (v : E n) : E n →ₗ[ℝ] E n :=
  LinearMap.id - ((2 / ‖v‖ ^ 2) • LinearMap.smulRight (innerSL ℝ v).toLinearMap v)

theorem reflectMap_norm {n : ℕ} {v : E n} (hv : v ≠ 0) (x : E n) :
    ‖reflectMap v x‖ = ‖x‖ := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsq : ‖reflectMap v x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hdef : reflectMap v x = x - (2 / ‖v‖ ^ 2 * ⟪v, x⟫_ℝ) • v := by
      simp [reflectMap, smul_smul]
    rw [hdef, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm x v]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hv_sq]
    ring
  nlinarith [norm_nonneg (reflectMap v x), norm_nonneg x]

theorem reflectMap_invol {n : ℕ} {v : E n} (hv : v ≠ 0) (x : E n) :
    reflectMap v (reflectMap v x) = x := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hdef : ∀ y, reflectMap v y = y - (2 / ‖v‖ ^ 2 * ⟪v, y⟫_ℝ) • v := fun y => by
    simp [reflectMap, smul_smul]
  rw [hdef, hdef, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : (2 / ‖v‖ ^ 2 * ⟪v, x⟫_ℝ) +
      (2 / ‖v‖ ^ 2 * (⟪v, x⟫_ℝ - 2 / ‖v‖ ^ 2 * ⟪v, x⟫_ℝ * ‖v‖ ^ 2)) = 0 := by
    field_simp [hv_sq]; ring
  rw [sub_sub, ← add_smul, hc, zero_smul, sub_zero]

/-- Householder reflection sending unit vector `e` to unit vector `u` (identity if `u = e`). -/
def unitToUnit {n : ℕ} (e u : E n) (_he : ‖e‖ = 1) (_hu : ‖u‖ = 1) : E n ≃ₗᵢ[ℝ] E n :=
  if h : u = e then LinearIsometryEquiv.refl ℝ (E n)
  else
    let hv : e - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    { toLinearEquiv := LinearEquiv.ofLinearMap (reflectMap (e - u)) (reflectMap (e - u))
        (LinearMap.ext (reflectMap_invol hv)) (LinearMap.ext (reflectMap_invol hv))
      norm_map' := reflectMap_norm hv }

theorem unitToUnit_apply {n : ℕ} (e u : E n) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    unitToUnit e u he hu e = u := by
  unfold unitToUnit
  split_ifs with h
  · exact h.symm
  · change reflectMap (e - u) e = u
    have hdef : reflectMap (e - u) e = e - (2 / ‖e - u‖ ^ 2 * ⟪e - u, e⟫_ℝ) • (e - u) := by
      unfold reflectMap
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]
    rw [hdef]
    have hv_sq : ‖e - u‖ ^ 2 = 2 * (1 - ⟪e, u⟫_ℝ) := by
      rw [norm_sub_sq_real, he, hu]; ring
    have hve : ⟪e - u, e⟫_ℝ = 1 - ⟪e, u⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, real_inner_comm u e]; ring
    have hvne : ‖e - u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))
    have hcoef : 2 / ‖e - u‖ ^ 2 * ⟪e - u, e⟫_ℝ = 1 := by
      rw [hv_sq, hve]
      have h1 : 1 - ⟪e, u⟫_ℝ ≠ 0 := by
        intro hz; apply hvne; rw [hv_sq, hz, mul_zero]
      field_simp [h1]
    rw [hcoef, one_smul, sub_sub_cancel]

/-- Volume of a solid spherical cone is independent of the unit direction `u`. -/
theorem volume_solidCone_eq {n : ℕ} (e u : E n) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (θ : ℝ) :
    volume (solidCone u θ) = volume (solidCone e θ) := by
  have hgen : ∀ (V : E n ≃ₗᵢ[ℝ] E n), V e = u →
      volume (solidCone u θ) = volume (solidCone e θ) := by
    intro V hVe
    let Ve : E n ≃ᵐ E n := V.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving Ve volume volume := V.measurePreserving
    have hpre : Ve ⁻¹' (solidCone u θ) = solidCone e θ := by
      ext x
      simp only [Set.mem_preimage, solidCone, Set.mem_ofPred_eq]
      change (‖V x‖ < 1 ∧ 0 < ‖V x‖ ∧ ‖V x‖ * Real.cos θ < ⟪V x, u⟫_ℝ) ↔ _
      rw [V.norm_map, ← hVe, V.inner_map_map x e]
    rw [← hpre]
    exact (hmp.measure_preimage_equiv (solidCone u θ)).symm
  exact hgen (unitToUnit e u he hu) (unitToUnit_apply e u he hu)

/-- Packing bound on `S^n` from the solid cone volume fraction: if `volume (solidCone e₀ θ) ≥ f * volume (B_1(0))`,
then any `Finset` of unit vectors with pairwise inner product `≤ cos(2θ)` has `(S.card : ℝ) * f ≤ 1`. -/
theorem packing_of_cone_fraction {n : ℕ} (hn : 0 < n) {θ frac : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hfrac : frac * volume.real (Metric.ball (0 : E n) 1) ≤
      volume.real (solidCone (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) θ))
    (S : Finset (E n))
    (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ Real.cos (2 * θ)) :
    (S.card : ℝ) * frac ≤ 1 := by
  let e₀ : E n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hmeas : ∀ u : E n, MeasurableSet (solidCone u θ) := by
    intro u
    unfold solidCone
    have hcn : Continuous (fun x : E n => ‖x‖) := continuous_norm
    have hci : Continuous (fun x : E n => ⟪x, u⟫_ℝ) := continuous_id.inner continuous_const
    exact (isOpen_lt hcn continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const hcn).measurableSet.inter
        (isOpen_lt (hcn.mul continuous_const) hci).measurableSet)
  have hsub : (⋃ u ∈ S, solidCone u θ) ⊆ Metric.ball (0 : E n) 1 := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨u, _, hx1, _, _⟩
    simpa [Metric.mem_ball, dist_zero_right] using hx1
  have hdisj : Set.PairwiseDisjoint (S : Set (E n)) (fun u => solidCone u θ) := by
    intro u hu v hv huv
    exact solidCone_disjoint (hunit u hu) (hunit v hv) hθ0 hθ1 (hsep u hu v hv huv)
  have hvol_le : ∑ u ∈ S, volume (solidCone u θ) ≤ volume (Metric.ball (0 : E n) 1) := by
    rw [← measure_biUnion_finset hdisj (fun u _ => hmeas u)]
    exact measure_mono hsub
  have hvol_eq : ∑ u ∈ S, volume (solidCone u θ) = S.card * volume (solidCone e₀ θ) := by
    calc
      ∑ u ∈ S, volume (solidCone u θ) = ∑ _u ∈ S, volume (solidCone e₀ θ) :=
        Finset.sum_congr rfl fun u hu => volume_solidCone_eq e₀ u he₀ (hunit u hu) θ
      _ = S.card * volume (solidCone e₀ θ) := by simp
  rw [hvol_eq] at hvol_le
  have hball_ne_top : volume (Metric.ball (0 : E n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hball_pos : 0 < volume.real (Metric.ball (0 : E n) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩
  have hreal_le : (S.card : ℝ) * volume.real (solidCone e₀ θ) ≤
      volume.real (Metric.ball (0 : E n) 1) := by
    have := ENNReal.toReal_mono hball_ne_top hvol_le
    simpa [Measure.real, ENNReal.toReal_mul] using this
  have hmul : (S.card : ℝ) * (frac * volume.real (Metric.ball (0 : E n) 1)) ≤
      volume.real (Metric.ball (0 : E n) 1) :=
    (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)).trans hreal_le
  nlinarith

/-! ### 2. Exact solid cone volumes via Fubini slicing in `ℝ³` and `ℝ⁴` -/

/-- Measurable volume-preserving equivalence `E (n + 1) ≃ᵐ ℝ × E n` splitting off coordinate 0. -/
def splitFirstMeas (n : ℕ) : E (n + 1) ≃ᵐ ℝ × E n :=
  ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

theorem measurePreserving_splitFirstMeas (n : ℕ) :
    MeasurePreserving (splitFirstMeas n) volume (volume.prod volume) := by
  unfold splitFirstMeas
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)).trans ?_
  exact (MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm

/-- Slice formula for the solid spherical cone around `e₀` in `ℝ^{n+1}`:
its volume equals `∫⁻ t in (0, 1), volume (B(0, min √(1 - t²) (t tan θ)))`. -/
theorem volume_solidCone_slice (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    volume (solidCone (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) θ) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        volume (Metric.ball (0 : E n) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ))) := by
  let e₀ : E (n + 1) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  let S : Set (ℝ × E n) := (splitFirstMeas n).symm ⁻¹' solidCone e₀ θ
  have hmp := measurePreserving_splitFirstMeas n
  have hvol : volume (solidCone e₀ θ) = (volume.prod volume) S := by
    rw [← hmp.symm.measure_preimage_equiv]
  have hmeasS : MeasurableSet S := by
    apply (splitFirstMeas n).symm.measurable
    unfold solidCone
    have hcn : Continuous (fun x : E (n + 1) => ‖x‖) := continuous_norm
    exact ((isOpen_lt hcn continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const hcn).measurableSet.inter
        (isOpen_lt (hcn.mul continuous_const)
          ((continuous_id : Continuous fun x : E (n + 1) => x).inner continuous_const)).measurableSet))
  rw [hvol, Measure.prod_apply hmeasS]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hfiber : ∀ t : ℝ, Prod.mk t ⁻¹' S =
      if t ∈ Set.Ioo (0 : ℝ) 1 then
        Metric.ball (0 : E n) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ))
      else ∅ := by
    intro t
    ext y
    have hsym0 : (splitFirstMeas n).symm (t, y) 0 = t := by
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 t (WithLp.ofLp y) 0 = t
      simp
    have hsymS : ∀ j : Fin n, (splitFirstMeas n).symm (t, y) j.succ = y j := by
      intro j
      change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 t (WithLp.ofLp y) j.succ = y j
      simp
    have hnorm_sq : ‖(splitFirstMeas n).symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hsym0]
      simp_rw [hsymS, Real.norm_eq_abs, sq_abs]
    have hinner : ⟪(splitFirstMeas n).symm (t, y), e₀⟫_ℝ = t := by
      dsimp only [e₀]
      rw [EuclideanSpace.inner_single_right, one_mul, hsym0, conj_trivial]
    simp only [Set.mem_preimage, S, solidCone, Set.mem_ofPred_eq, hinner]
    split_ifs with ht
    · rcases ht with ⟨ht0, ht1⟩
      simp only [Metric.mem_ball, dist_zero_right, lt_min_iff]
      constructor
      · rintro ⟨h1, _, h3⟩
        have hsq1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by
          rw [← hnorm_sq]; nlinarith [norm_nonneg ((splitFirstMeas n).symm (t, y))]
        have hsq2 : (t ^ 2 + ‖y‖ ^ 2) * Real.cos θ ^ 2 < t ^ 2 := by
          have := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
          rw [mul_pow, hnorm_sq] at this; exact this
        refine ⟨?_, ?_⟩
        · rw [Real.lt_sqrt (norm_nonneg y)]; linarith
        · have hyt : ‖y‖ ^ 2 < (t * Real.tan θ) ^ 2 := by
            rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
            have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
            rw [← mul_div_assoc, lt_div_iff₀ hcos2]
            linarith
          nlinarith [norm_nonneg y, mul_pos ht0 htan_pos]
      · rintro ⟨hy1, hy2⟩
        have hsq1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by
          have := (Real.lt_sqrt (norm_nonneg y)).mp hy1; linarith
        have hnorm_lt : ‖(splitFirstMeas n).symm (t, y)‖ < 1 := by
          nlinarith [norm_nonneg ((splitFirstMeas n).symm (t, y))]
        have hnorm_pos : 0 < ‖(splitFirstMeas n).symm (t, y)‖ := by
          nlinarith [norm_nonneg ((splitFirstMeas n).symm (t, y)), sq_nonneg ‖y‖]
        have hcone : ‖(splitFirstMeas n).symm (t, y)‖ * Real.cos θ < t := by
          have hyt : ‖y‖ ^ 2 < (t * Real.tan θ) ^ 2 := by
            nlinarith [norm_nonneg y, mul_pos ht0 htan_pos]
          rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq] at hyt
          have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
          have hyt' : ‖y‖ ^ 2 * Real.cos θ ^ 2 < t ^ 2 * (1 - Real.cos θ ^ 2) := by
            rwa [← mul_div_assoc, lt_div_iff₀ hcos2] at hyt
          have hsq2 : (‖(splitFirstMeas n).symm (t, y)‖ * Real.cos θ) ^ 2 < t ^ 2 := by
            rw [mul_pow, hnorm_sq]; linarith
          nlinarith [norm_nonneg ((splitFirstMeas n).symm (t, y))]
        exact ⟨hnorm_lt, hnorm_pos, hcone⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hcos_pos.le) h3
      have hsq1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by
        rw [← hnorm_sq]; nlinarith [norm_nonneg ((splitFirstMeas n).symm (t, y))]
      have ht1 : t < 1 := by nlinarith [sq_nonneg ‖y‖]
      exact ht ⟨ht0, ht1⟩
  simp_rw [hfiber]
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · simp [ht]
  · simp [ht]

/-- Exact solid cone volume in `ℝ³`: `vol₃(solidCone e₀ θ) = (2π / 3) (1 - cos θ)`. -/
theorem volume_solidCone_fin_three {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    volume.real (solidCone (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) θ) =
      (2 * π / 3) * (1 - Real.cos θ) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_lt : Real.cos θ < 1 := by
    have : Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
    simpa using this
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hslice := volume_solidCone_slice 2 hθ0 hθ1
  have hball2 : ∀ r : ℝ, 0 ≤ r →
      volume (Metric.ball (0 : E 2) r) = ENNReal.ofReal (π * r ^ 2) := by
    intro r hr
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr 2), mul_comm]
  let g : ℝ → ℝ := fun t => π * (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ)) ^ 2
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t => mul_nonneg Real.pi_pos.le (sq_nonneg _)
  have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      volume (Metric.ball (0 : E 2) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ))) =
        ENNReal.ofReal (g t) := by
    intro t ht
    apply hball2
    exact le_min (Real.sqrt_nonneg _) (mul_nonneg ht.1.le htan_pos.le)
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_const.mul ((Continuous.min
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      (continuous_id.mul continuous_const)).pow 2)
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hvol_real : volume.real (solidCone (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) θ) =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [Measure.real, hslice]
    have hcongr : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        volume (Metric.ball (0 : E 2) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ)))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g t) :=
      setLIntegral_congr_fun measurableSet_Ioo hg_eq
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall hg_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hg_nonneg),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hvol_real, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (Real.cos θ)) (hg_cont.intervalIntegrable (Real.cos θ) 1)]
  have h1 : ∫ t in (0 : ℝ)..Real.cos θ, g t = (π / 3) * Real.sin θ ^ 2 * Real.cos θ := by
    have heq : Set.EqOn g (fun t => π * Real.tan θ ^ 2 * t ^ 2) (Set.uIcc 0 (Real.cos θ)) := by
      intro t ht
      rw [Set.uIcc_of_le hcos_pos.le] at ht
      have hmin : t * Real.tan θ ≤ Real.sqrt (1 - t ^ 2) := by
        rw [Real.le_sqrt (mul_nonneg ht.1 htan_pos.le) (by nlinarith [ht.1, ht.2, hcos_lt])]
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
        have : t ^ 2 ≤ Real.cos θ ^ 2 := by nlinarith [ht.1, ht.2]
        rw [← mul_div_assoc, le_sub_iff_add_le]
        have hfrac : (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
          field_simp; ring
        rw [show t ^ 2 * (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + t ^ 2 =
            t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1) by ring, hfrac, mul_one_div,
          div_le_one hcos2]
        exact this
      simp only [g, min_eq_right hmin, mul_pow]; ring
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.cos θ),
        HasDerivAt (fun u : ℝ => π * Real.tan θ ^ 2 * (u ^ 3 / 3))
          (π * Real.tan θ ^ 2 * t ^ 2) t := fun t _ => by
      exact (((hasDerivAt_pow 3 t).div_const 3).const_mul (π * Real.tan θ ^ 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t => π * Real.tan θ ^ 2 * t ^ 2).intervalIntegrable _ _)]
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, mul_zero, sub_zero,
      Real.tan_eq_sin_div_cos, div_pow]
    have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    field_simp [hcos_ne]
  have h2 : ∫ t in Real.cos θ..1, g t = π * (2 / 3 - Real.cos θ + Real.cos θ ^ 3 / 3) := by
    have heq : Set.EqOn g (fun t => π * (1 - t ^ 2)) (Set.uIcc (Real.cos θ) 1) := by
      intro t ht
      rw [Set.uIcc_of_le hcos_lt.le] at ht
      have hmin : Real.sqrt (1 - t ^ 2) ≤ t * Real.tan θ := by
        have ht0 : 0 ≤ t := hcos_pos.le.trans ht.1
        rw [Real.sqrt_le_left (mul_nonneg ht0 htan_pos.le)]
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
        have : Real.cos θ ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hcos_pos]
        rw [sub_le_iff_le_add]
        have hfrac : (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
          field_simp; ring
        rw [show t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) + t ^ 2 =
            t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1) by ring, hfrac, mul_one_div,
          one_le_div hcos2]
        exact this
      simp only [g, min_eq_left hmin, Real.sq_sqrt (by nlinarith [ht.1, ht.2, hcos_pos] : 0 ≤ 1 - t ^ 2)]
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ t ∈ Set.uIcc (Real.cos θ) 1,
        HasDerivAt (fun u : ℝ => π * (u - u ^ 3 / 3)) (π * (1 - t ^ 2)) t := fun t _ => by
      exact (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 3)).const_mul π).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t => π * (1 - t ^ 2)).intervalIntegrable _ _)]
    ring
  rw [h1, h2, show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  ring

/-- **Section 4 `S²` packing bound:** at most 18 unit vectors in `ℝ³` can have pairwise chord
distance strictly greater than `0.90`. -/
theorem s2_cap_packing_le_18 (S : Finset (E 3))
    (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (0.90 : ℝ) < dist u v) :
    S.card ≤ 18 := by
  let θ : ℝ := Real.arcsin (0.45 : ℝ)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (by norm_num)
  have hθ1 : θ < π / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hsinθ : Real.sin θ = 0.45 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcosθ : Real.cos θ = Real.sqrt (1 - (0.45 : ℝ) ^ 2) := by
    rw [Real.cos_arcsin]
  have hcos2θ : Real.cos (2 * θ) = 1 - 2 * (0.45 : ℝ) ^ 2 := by
    rw [Real.cos_two_mul', Real.cos_sq', hsinθ]; ring
  have hinner : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ Real.cos (2 * θ) := by
    intro u hu v hv huv
    have hd := hsep u hu v hv huv
    rw [dist_eq_norm] at hd
    have hsq : (0.90 : ℝ) ^ 2 < ‖u - v‖ ^ 2 := by nlinarith
    rw [norm_sub_sq_real, hunit u hu, hunit v hv] at hsq
    rw [hcos2θ]
    linarith
  have hvol3 : volume.real (Metric.ball (0 : E 3) 1) = 4 * π / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hfrac : (1 - Real.sqrt (1 - (0.45 : ℝ) ^ 2)) / 2 * volume.real (Metric.ball (0 : E 3) 1) ≤
      volume.real (solidCone (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) θ) := by
    rw [volume_solidCone_fin_three hθ0 hθ1, hvol3, hcosθ]
    linarith
  have hpack := packing_of_cone_fraction (n := 3) (by norm_num) hθ0 hθ1 hfrac S hunit hinner
  have hgt := s2_cap_fraction_gt
  have hlt19 : (S.card : ℝ) < 19 := by
    by_contra hge; push Not at hge
    have : (19 : ℝ) * (1 / 19) < (S.card : ℝ) * ((1 - Real.sqrt (1 - (0.45 : ℝ) ^ 2)) / 2) := by
      nlinarith
    linarith
  have hnat : S.card < 19 := by exact_mod_cast hlt19
  omega

/-- Exact solid cone volume in `ℝ⁴`: `vol₄(solidCone e₀ θ) = (π / 2) (θ - sin(2θ) / 2)`. -/
theorem volume_solidCone_fin_four {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    volume.real (solidCone (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) θ) =
      (π / 2) * (θ - Real.sin (2 * θ) / 2) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos θ < 1 := by
    have : Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
    simpa using this
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
  have hslice := volume_solidCone_slice 3 hθ0 hθ1
  have hball3 : ∀ r : ℝ, 0 ≤ r →
      volume (Metric.ball (0 : E 3) r) = ENNReal.ofReal ((4 * π / 3) * r ^ 3) := by
    intro r hr
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
    congr 1; ring
  let g : ℝ → ℝ := fun t => (4 * π / 3) * (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ)) ^ 3
  have hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t := fun t ht =>
    mul_nonneg (by positivity) (pow_nonneg (le_min (Real.sqrt_nonneg _) (mul_nonneg ht.1.le htan_pos.le)) 3)
  have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      volume (Metric.ball (0 : E 3) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ))) =
        ENNReal.ofReal (g t) := by
    intro t ht
    apply hball3
    exact le_min (Real.sqrt_nonneg _) (mul_nonneg ht.1.le htan_pos.le)
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_const.mul ((Continuous.min
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      (continuous_id.mul continuous_const)).pow 3)
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable 0 1
  have hvol_real : volume.real (solidCone (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) θ) =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [Measure.real, hslice]
    have hcongr : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        volume (Metric.ball (0 : E 3) (min (Real.sqrt (1 - t ^ 2)) (t * Real.tan θ)))) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g t) :=
      setLIntegral_congr_fun measurableSet_Ioo hg_eq
    have hae : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nonneg)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hae,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hae),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hvol_real, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (Real.cos θ)) (hg_cont.intervalIntegrable (Real.cos θ) 1)]
  have h1 : ∫ t in (0 : ℝ)..Real.cos θ, g t = (π / 3) * Real.sin θ ^ 3 * Real.cos θ := by
    have heq : Set.EqOn g (fun t => (4 * π / 3) * Real.tan θ ^ 3 * t ^ 3) (Set.uIcc 0 (Real.cos θ)) := by
      intro t ht
      rw [Set.uIcc_of_le hcos_pos.le] at ht
      have hmin : t * Real.tan θ ≤ Real.sqrt (1 - t ^ 2) := by
        rw [Real.le_sqrt (mul_nonneg ht.1 htan_pos.le) (by nlinarith [ht.1, ht.2, hcos_lt])]
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
        have : t ^ 2 ≤ Real.cos θ ^ 2 := by nlinarith [ht.1, ht.2]
        rw [← mul_div_assoc, le_sub_iff_add_le]
        have hfrac : (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
          field_simp; ring
        rw [show t ^ 2 * (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + t ^ 2 =
            t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1) by ring, hfrac, mul_one_div,
          div_le_one hcos2]
        exact this
      simp only [g, min_eq_right hmin, mul_pow]; ring
    rw [intervalIntegral.integral_congr heq]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.cos θ),
        HasDerivAt (fun u : ℝ => (π / 3) * Real.tan θ ^ 3 * u ^ 4)
          ((4 * π / 3) * Real.tan θ ^ 3 * t ^ 3) t := fun t _ => by
      exact ((hasDerivAt_pow 4 t).const_mul ((π / 3) * Real.tan θ ^ 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun t => (4 * π / 3) * Real.tan θ ^ 3 * t ^ 3).intervalIntegrable _ _)]
    simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero, sub_zero, Real.tan_eq_sin_div_cos, div_pow]
    have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    field_simp [hcos_ne]
  have h2 : ∫ t in Real.cos θ..1, g t =
      (π / 2) * θ - (π / 2) * Real.cos θ * Real.sin θ - (π / 3) * Real.cos θ * Real.sin θ ^ 3 := by
    have heq : Set.EqOn g (fun t => (4 * π / 3) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))
        (Set.uIcc (Real.cos θ) 1) := by
      intro t ht
      rw [Set.uIcc_of_le hcos_lt.le] at ht
      have ht0 : 0 ≤ t := hcos_pos.le.trans ht.1
      have hmin : Real.sqrt (1 - t ^ 2) ≤ t * Real.tan θ := by
        rw [Real.sqrt_le_left (mul_nonneg ht0 htan_pos.le)]
        rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        have hcos2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos_pos
        have : Real.cos θ ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hcos_pos]
        rw [sub_le_iff_le_add]
        have hfrac : (1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1 = 1 / Real.cos θ ^ 2 := by
          field_simp; ring
        rw [show t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) + t ^ 2 =
            t ^ 2 * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2 + 1) by ring, hfrac, mul_one_div,
          one_le_div hcos2]
        exact this
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hcos_pos]
      dsimp only [g]
      rw [min_eq_left hmin, pow_succ, pow_two, Real.mul_self_sqrt h1t]
    rw [intervalIntegral.integral_congr heq]
    let F : ℝ → ℝ := fun t => (4 * π / 3) *
      ((1 / 4 : ℝ) * t * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) +
       (3 / 8 : ℝ) * t * Real.sqrt (1 - t ^ 2) - (3 / 8 : ℝ) * Real.arccos t)
    have hF_cont : ContinuousOn F (Set.Icc (Real.cos θ) 1) := by
      unfold F
      exact (continuous_const.mul (((((continuous_const.mul continuous_id).mul
        (continuous_const.sub (continuous_pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).add
        ((continuous_const.mul continuous_id).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))).sub
        (continuous_const.mul Real.continuous_arccos))).continuousOn
    have hF_deriv : ∀ t ∈ Set.Ioo (Real.cos θ) 1,
        HasDerivAt F ((4 * π / 3) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hcos_pos]
      have hsq_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      have hd_sub : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      have hd_sqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
          (-t / Real.sqrt (1 - t ^ 2)) t := by
        exact (hd_sub.sqrt h1t.ne').congr_deriv (by field_simp [hsq_ne])
      have hd_arccos : HasDerivAt Real.arccos (-(Real.sqrt (1 - t ^ 2))⁻¹) t :=
        (Real.hasDerivAt_arccos (by linarith [ht.1, hcos_pos]) ht.2.ne).congr_deriv (by rw [one_div])
      have hd1 : HasDerivAt (fun u : ℝ => (1 / 4 : ℝ) * u * (1 - u ^ 2) * Real.sqrt (1 - u ^ 2))
          ((1 / 4) * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) +
           (1 / 4) * t * (-2 * t) * Real.sqrt (1 - t ^ 2) +
           (1 / 4) * t * (1 - t ^ 2) * (-t / Real.sqrt (1 - t ^ 2))) t := by
        have ha : HasDerivAt (fun u : ℝ => (1 / 4 : ℝ) * u) (1 / 4) t := by
          simpa using (hasDerivAt_id' t).const_mul (1 / 4 : ℝ)
        have hb := ha.mul hd_sub
        have hc := hb.mul hd_sqrt
        exact hc.congr_deriv (by dsimp only [Pi.mul_apply]; ring)
      have hd2 : HasDerivAt (fun u : ℝ => (3 / 8 : ℝ) * u * Real.sqrt (1 - u ^ 2))
          ((3 / 8) * Real.sqrt (1 - t ^ 2) + (3 / 8) * t * (-t / Real.sqrt (1 - t ^ 2))) t := by
        have ha : HasDerivAt (fun u : ℝ => (3 / 8 : ℝ) * u) (3 / 8) t := by
          simpa using (hasDerivAt_id' t).const_mul (3 / 8 : ℝ)
        exact (ha.mul hd_sqrt).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun u : ℝ => (3 / 8 : ℝ) * Real.arccos u)
          ((3 / 8) * (-(Real.sqrt (1 - t ^ 2))⁻¹)) t := hd_arccos.const_mul (3 / 8)
      refine (((hd1.add hd2).sub hd3).const_mul (4 * π / 3)).congr_deriv ?_
      have hsq2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
      field_simp [hsq_ne]
      nlinarith [hsq2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcos_lt.le hF_cont hF_deriv
      ((by fun_prop : Continuous fun t => (4 * π / 3) * ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))).intervalIntegrable _ _)]
    have hF1 : F 1 = 0 := by
      simp [F, Real.arccos_one]
    have hFcos : F (Real.cos θ) =
        (π / 3) * Real.cos θ * Real.sin θ ^ 3 + (π / 2) * Real.cos θ * Real.sin θ - (π / 2) * θ := by
      dsimp only [F]
      have h1c : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := (Real.sin_sq θ).symm
      rw [h1c, Real.sqrt_sq hsin_pos.le, Real.arccos_cos hθ0.le (by linarith [Real.pi_pos])]
      ring
    rw [hF1, hFcos]
    ring
  rw [h1, h2, Real.sin_two_mul]
  ring

/-- **Section 4 `S³` packing bound:** at most 70 unit vectors in `ℝ⁴` can have pairwise inner
product at most `cos(0.83)`. -/
theorem s3_cap_packing_le_70 (S : Finset (E4))
    (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_ℝ ≤ Real.cos (0.83 : ℝ)) :
    S.card ≤ 70 := by
  let θ : ℝ := 0.415
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < π / 2 := by linarith [pi_gt_314159]
  have h2θ : 2 * θ = 0.83 := by norm_num [θ]
  have hvol4 : volume.real (Metric.ball (0 : E4) 1) = π ^ 2 / 2 := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
    norm_num
    rw [show (Real.sqrt π) ^ 4 = π ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]]
    exact ENNReal.toReal_ofReal (by positivity)
  have hfrac : (0.415 - Real.sin (0.83 : ℝ) / 2) / π * volume.real (Metric.ball (0 : E4) 1) ≤
      volume.real (solidCone (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) θ) := by
    rw [volume_solidCone_fin_four hθ0 hθ1, hvol4, h2θ]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    apply le_of_eq
    field_simp [hpi]
    ring
  have hpack := packing_of_cone_fraction (n := 4) (by norm_num) hθ0 hθ1 hfrac S hunit
    (fun u hu v hv huv => by rw [h2θ]; exact hsep u hu v hv huv)
  have hgt := s3_cap_fraction_gt
  have hlt70 : (S.card : ℝ) < 70 := by
    by_contra hge; push Not at hge
    have : (70 : ℝ) * (1 / 70) < (S.card : ℝ) * ((0.415 - Real.sin (0.83 : ℝ) / 2) / π) := by
      nlinarith
    linarith
  have hnat : S.card < 70 := by exact_mod_cast hlt70
  omega

end AnnularFourierD4.ConePacking
