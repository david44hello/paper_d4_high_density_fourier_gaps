-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.TrigBounds
public import AnnularFourierD4.Proofs.Geometry4D
public import AnnularFourierD4.Proofs.ConePacking
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Four-Dimensional Volume of a Triple Ball Intersection
Version 1.00. Proves that for any two points `v, w ∈ ℝ⁴` with `1 ≤ ‖v‖, ‖w‖ ≤ 1.14` and
`√3/2 ≤ ‖v - w‖ ≤ 1.14`, the triple intersection `B̄_{0.57}(0) ∩ B̄_{0.57}(v) ∩ B̄_{0.57}(w)` has
four-dimensional Lebesgue volume strictly less than `6 * (0.01721)^3`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.TripleBallVol

open Real MeasureTheory Filter TrigBounds Geometry4D
open scoped InnerProductSpace Topology ENNReal

/-- Layer-cake integral in `ℝ²`: for any `ρ ≥ 0`,
`∫⁻ z : E 2, ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2) = ENNReal.ofReal ((π / 3) * ρ ^ 3)`. -/
theorem lintegral_radial_sq_fin_two {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ z : E 2, ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2) =
      ENNReal.ofReal ((π / 3) * ρ ^ 3) := by
  rcases hρ.eq_or_lt with rfl | hρpos
  · have hzero : ∀ z : E 2, (max 0 (0 - ‖z‖ ^ 2)) ^ 2 = 0 := by
      intro z
      rw [max_eq_left (by nlinarith [sq_nonneg ‖z‖])]
      norm_num
    simp [hzero]
  let f : E 2 → ℝ := fun z => (max 0 (ρ - ‖z‖ ^ 2)) ^ 2
  have hf_meas : Measurable f := by
    unfold f
    exact (measurable_const.max (measurable_const.sub (continuous_norm.measurable.pow_const 2))).pow_const 2
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z => sq_nonneg _
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall hf_nonneg) hf_meas.aemeasurable]
  have hset : ∀ t : ℝ, 0 < t →
      volume {z : E 2 | t < f z} =
        if t < ρ ^ 2 then ENNReal.ofReal (π * (ρ - Real.sqrt t)) else 0 := by
    intro t ht
    split_ifs with hlt
    · have hsub : 0 < ρ - Real.sqrt t := by
        have : Real.sqrt t < ρ := by rw [Real.sqrt_lt' hρpos]; exact hlt
        linarith
      have heq : {z : E 2 | t < f z} = Metric.ball (0 : E 2) (Real.sqrt (ρ - Real.sqrt t)) := by
        ext z
        simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, f]
        constructor
        · intro hz
          have hpos_m : 0 < max 0 (ρ - ‖z‖ ^ 2) := by
            by_contra hle; push Not at hle
            have hm0 : max 0 (ρ - ‖z‖ ^ 2) = 0 := le_antisymm hle (le_max_left _ _)
            rw [hm0] at hz; norm_num at hz; linarith
          have hgt : Real.sqrt t < max 0 (ρ - ‖z‖ ^ 2) := by
            rw [Real.sqrt_lt' hpos_m]; exact hz
          have hρz : Real.sqrt t < ρ - ‖z‖ ^ 2 := by
            rcases le_or_gt (ρ - ‖z‖ ^ 2) 0 with hle | hpos'
            · rw [max_eq_left hle] at hpos_m; exact absurd hpos_m (lt_irrefl 0)
            · rwa [max_eq_right hpos'.le] at hgt
          rw [Real.lt_sqrt (norm_nonneg z)]; linarith
        · intro hz
          have hsq : ‖z‖ ^ 2 < ρ - Real.sqrt t := (Real.lt_sqrt (norm_nonneg z)).mp hz
          have hgt : Real.sqrt t < ρ - ‖z‖ ^ 2 := by linarith
          have hgt' : Real.sqrt t < max 0 (ρ - ‖z‖ ^ 2) := lt_of_lt_of_le hgt (le_max_right _ _)
          have := pow_lt_pow_left₀ hgt' (Real.sqrt_nonneg t) two_ne_zero
          rwa [Real.sq_sqrt ht.le] at this
      rw [heq, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt hsub.le, ← ENNReal.ofReal_mul hsub.le, mul_comm]
    · push Not at hlt
      have hempty : {z : E 2 | t < f z} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
        have hle : max 0 (ρ - ‖z‖ ^ 2) ≤ ρ := max_le hρpos.le (by nlinarith [sq_nonneg ‖z‖])
        have hsq : (max 0 (ρ - ‖z‖ ^ 2)) ^ 2 ≤ ρ ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) hle 2
        linarith
      rw [hempty, measure_empty]
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), volume {z : E 2 | t < f z}) =
      ∫⁻ t in Set.Ioo (0 : ℝ) (ρ ^ 2), ENNReal.ofReal (π * (ρ - Real.sqrt t)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), hset t ht]
      by_cases hlt : t < ρ ^ 2
      · rw [if_pos hlt, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨ht, hlt⟩)]
      · rw [if_neg hlt, Set.indicator_of_notMem (fun h => hlt (Set.mem_Ioo.mp h).2)]
    · rw [Set.indicator_of_notMem (fun h => ht (Set.mem_Ioi.mp h)),
        Set.indicator_of_notMem (fun h => ht (Set.mem_Ioo.mp h).1)]
  rw [hcongr]
  have hg_cont : Continuous (fun t : ℝ => π * (ρ - Real.sqrt t)) :=
    continuous_const.mul (continuous_const.sub Real.continuous_sqrt)
  have hg_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) (ρ ^ 2), 0 ≤ π * (ρ - Real.sqrt t) := by
    intro t ht
    apply mul_nonneg Real.pi_pos.le
    have : Real.sqrt t < ρ := by rw [Real.sqrt_lt' hρpos]; exact ht.2
    linarith
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (ρ ^ 2))] (fun t => π * (ρ - Real.sqrt t)) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nonneg)
  have hint_eq : ∫ t in Set.Ioo (0 : ℝ) (ρ ^ 2), π * (ρ - Real.sqrt t) = (π / 3) * ρ ^ 3 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sq_nonneg ρ)]
    let F : ℝ → ℝ := fun t => π * (ρ * t - (2 / 3 : ℝ) * t * Real.sqrt t)
    have hF_cont : ContinuousOn F (Set.Icc 0 (ρ ^ 2)) := by
      unfold F
      exact (continuous_const.mul ((continuous_const.mul continuous_id).sub
        ((continuous_const.mul continuous_id).mul Real.continuous_sqrt))).continuousOn
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (ρ ^ 2), HasDerivAt F (π * (ρ - Real.sqrt t)) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hd1 : HasDerivAt (fun u : ℝ => ρ * u) ρ t := by
        simpa using (hasDerivAt_id' t).const_mul ρ
      have hd2 : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u * Real.sqrt u) (Real.sqrt t) t := by
        have ha : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u) (2 / 3) t := by
          simpa using (hasDerivAt_id' t).const_mul (2 / 3 : ℝ)
        have hb : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
          simpa using Real.hasDerivAt_sqrt ht0.ne'
        refine (ha.mul hb).congr_deriv ?_
        have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        field_simp [hsq_ne]
        nlinarith [hsq2]
      exact (hd1.sub hd2).const_mul π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sq_nonneg ρ) hF_cont hF_deriv
      (hg_cont.intervalIntegrable 0 (ρ ^ 2))]
    simp only [F, mul_zero, zero_mul, Real.sqrt_zero, sub_zero, Real.sqrt_sq hρpos.le]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hae,
    hint_eq]

/-- Area of the standard right triangle `{(y₁, y₂) : 0 ≤ y₁, 0 ≤ y₂, λ₁ y₁ + λ₂ y₂ ≤ 1}` in `ℝ²`
equals `1 / (2 λ₁ λ₂)` for `λ₁, λ₂ > 0`. -/
theorem right_triangle_volume {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ l1 * p.1 + l2 * p.2 ≤ 1} =
      ENNReal.ofReal (1 / (2 * l1 * l2)) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ l1 * p.1 + l2 * p.2 ≤ 1}
  have hmeasS : MeasurableSet S := by
    unfold S
    exact (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)) continuous_const).measurableSet)
  change (volume.prod volume) S = ENNReal.ofReal (1 / (2 * l1 * l2))
  rw [Measure.prod_apply hmeasS]
  have hfiber : ∀ x : ℝ, Prod.mk x ⁻¹' S =
      if x ∈ Set.Icc (0 : ℝ) (1 / l1) then Set.Icc (0 : ℝ) ((1 - l1 * x) / l2) else ∅ := by
    intro x
    ext y
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq]
    split_ifs with hx
    · simp only [Set.mem_Icc]
      constructor
      · rintro ⟨_, hy0, hle⟩
        exact ⟨hy0, (le_div_iff₀ hl2).mpr (by linarith)⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨hx.1, hy0, ?_⟩
        have := (le_div_iff₀ hl2).mp hy1
        linarith
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx0, hy0, hle⟩
      apply hx
      refine ⟨hx0, (le_div_iff₀ hl1).mpr ?_⟩
      nlinarith
  simp_rw [hfiber]
  have hcongr : (∫⁻ x : ℝ, volume (if x ∈ Set.Icc (0 : ℝ) (1 / l1) then
        Set.Icc (0 : ℝ) ((1 - l1 * x) / l2) else ∅)) =
      ∫⁻ x in Set.Icc (0 : ℝ) (1 / l1), ENNReal.ofReal ((1 - l1 * x) / l2) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / l1)
    · rw [if_pos hx, Set.indicator_of_mem hx, Real.volume_Icc, sub_zero]
    · rw [if_neg hx, Set.indicator_of_notMem hx, measure_empty]
  rw [hcongr]
  have hg_cont : Continuous (fun x : ℝ => (1 - l1 * x) / l2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).div_const l2
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / l1))] (fun x => (1 - l1 * x) / l2) := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have : l1 * x ≤ 1 := by
      have := (le_div_iff₀ hl1).mp hx.2; linarith
    exact div_nonneg (by linarith) hl2.le
  have hint_eq : ∫ x in Set.Icc (0 : ℝ) (1 / l1), (1 - l1 * x) / l2 = 1 / (2 * l1 * l2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / l1)]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / l1),
        HasDerivAt (fun u : ℝ => (u - l1 * u ^ 2 / 2) / l2) ((1 - l1 * x) / l2) x := fun x _ => by
      exact (((hasDerivAt_id' x).sub (((hasDerivAt_pow 2 x).const_mul l1).div_const 2)).div_const l2).congr_deriv
        (by field_simp [hl2.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hg_cont.intervalIntegrable 0 (1 / l1))]
    field_simp [hl1.ne', hl2.ne']
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc hae, hint_eq]

/-- Volume of the half-plane triangle `{p : E 2 | -⟪p, u₀⟫ ≤ r, -⟪p, u₁⟫ ≤ r, -⟪p, u₂⟫ ≤ r}`
for unit vectors `u₀, u₁, u₂` with positive barycentric relation `l0 • u₀ + l1 • u₁ + l2 • u₂ = 0`
(`l0 + l1 + l2 = 1`) and `1 - ⟪u₁, u₂⟫² > 0`, for any `r ≥ 0`. -/
theorem halfplane_triangle_volume_le {u₀ u₁ u₂ : E 2} {l0 l1 l2 r : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hl0 : 0 < l0) (hl1 : 0 < l1) (hl2 : 0 < l2) (hsum : l0 + l1 + l2 = 1)
    (hbary : l0 • u₀ + l1 • u₁ + l2 • u₂ = 0)
    (hsin2 : 0 < 1 - ⟪u₁, u₂⟫_ℝ ^ 2) (hr : 0 ≤ r) :
    volume {p : E 2 | -⟪p, u₀⟫_ℝ ≤ r ∧ -⟪p, u₁⟫_ℝ ≤ r ∧ -⟪p, u₂⟫_ℝ ≤ r} ≤
      ENNReal.ofReal (r ^ 2 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2))) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![u₁ 0, u₁ 1], ![u₂ 0, u₂ 1]]
  have hdet_sq : M.det ^ 2 = 1 - ⟪u₁, u₂⟫_ℝ ^ 2 := by
    have hdet : M.det = u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 := by
      simp [M, Matrix.det_fin_two]
    have h1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u₁
      rw [hu₁, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs] using this.symm
    have h2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u₂
      rw [hu₂, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs] using this.symm
    have h12 : ⟪u₁, u₂⟫_ℝ = u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [hdet, h12]
    nlinarith [h1, h2]
  have hdet_abs : |M.det| = Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq]
  have hdet_ne : M.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hdet_sq; linarith
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin M
  have hL_det : LinearMap.det L = M.det := Matrix.det_mulVecLin M
  have hL_ne : LinearMap.det L ≠ 0 := by rwa [hL_det]
  have hL_apply : ∀ (p : E 2),
      L (WithLp.ofLp p) 0 = ⟪p, u₁⟫_ℝ ∧ L (WithLp.ofLp p) 1 = ⟪p, u₂⟫_ℝ := by
    intro p
    constructor
    · simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
    · simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
  -- For any p in T, (r + L p 0, r + L p 1) lies in r • R_tri
  let Rtri : Set (Fin 2 → ℝ) :=
    {y | 0 ≤ y 0 + r ∧ 0 ≤ y 1 + r ∧ l1 * (y 0 + r) + l2 * (y 1 + r) ≤ r}
  have hsub : {p : E 2 | -⟪p, u₀⟫_ℝ ≤ r ∧ -⟪p, u₁⟫_ℝ ≤ r ∧ -⟪p, u₂⟫_ℝ ≤ r} ⊆
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (L ⁻¹' Rtri) := by
    intro p hp
    rcases hp with ⟨h0, h1, h2⟩
    change L (WithLp.ofLp p) ∈ Rtri
    have ⟨hl0', hl1'⟩ := hL_apply p
    refine ⟨by linarith, by linarith, ?_⟩
    have hcomb : l1 * ⟪p, u₁⟫_ℝ + l2 * ⟪p, u₂⟫_ℝ = l0 * (-⟪p, u₀⟫_ℝ) := by
      have hi : ⟪p, l0 • u₀ + l1 • u₁ + l2 • u₂⟫_ℝ = 0 := by rw [hbary, inner_zero_right]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right] at hi
      linarith
    rw [hl0', hl1']
    nlinarith [mul_le_mul_of_nonneg_left h0 hl0.le]
  -- Measure of Rtri in Fin 2 → ℝ:
  have hRtri_vol : volume Rtri = ENNReal.ofReal (r ^ 2 / (2 * l1 * l2)) := by
    -- Translate by (-r, -r) using volume_preserving, then map (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))
    have he2 : MeasurePreserving e2 volume (volume.prod volume) := by
      unfold e2
      refine (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
      exact (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ)
    let Rprod : Set (ℝ × ℝ) := {q | 0 ≤ q.1 + r ∧ 0 ≤ q.2 + r ∧ l1 * (q.1 + r) + l2 * (q.2 + r) ≤ r}
    have hpre : Rtri = e2 ⁻¹' Rprod := by
      ext y
      change (0 ≤ y 0 + r ∧ 0 ≤ y 1 + r ∧ l1 * (y 0 + r) + l2 * (y 1 + r) ≤ r) ↔
        (0 ≤ y 0 + r ∧ 0 ≤ y (Fin.succAbove 0 0) + r ∧
          l1 * (y 0 + r) + l2 * (y (Fin.succAbove 0 0) + r) ≤ r)
      rfl
    rw [hpre, he2.measure_preimage_equiv]
    let Rshift : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ l1 * q.1 + l2 * q.2 ≤ r}
    let eShift : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (Homeomorph.addRight (r, r)).toMeasurableEquiv
    have hsh : Rprod = eShift ⁻¹' Rshift := by
      ext ⟨a, b⟩; simp [Rprod, Rshift, eShift]
    rw [hsh]
    change (volume.prod volume) (eShift ⁻¹' Rshift) = _
    have hadd_mp : MeasurePreserving eShift (volume.prod volume) (volume.prod volume) :=
      measurePreserving_add_right (volume.prod volume) (r, r)
    rw [hadd_mp.measure_preimage_equiv]
    rcases hr.eq_or_lt with rfl | hrpos
    · have hsub0 : Rshift ⊆ Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 0 := by
        rintro ⟨a, b⟩ ⟨ha, hb, hle⟩
        have ha0 : a = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        simp [ha0, hb0]
      have h0 : (volume.prod volume) Rshift = 0 := by
        refine measure_mono_null hsub0 ?_
        rw [Measure.prod_prod, Real.volume_Icc, sub_self, ENNReal.ofReal_zero, zero_mul]
      simp [h0]
    · have heqR : Rshift = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (l1 / r) * q.1 + (l2 / r) * q.2 ≤ 1} := by
        ext ⟨a, b⟩
        simp only [Rshift, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨ha, hb, hle⟩
          refine ⟨ha, hb, ?_⟩
          have : (l1 / r) * a + (l2 / r) * b = (l1 * a + l2 * b) / r := by ring
          rw [this, div_le_one hrpos]; exact hle
        · rintro ⟨ha, hb, hle⟩
          refine ⟨ha, hb, ?_⟩
          have : (l1 * a + l2 * b) / r ≤ 1 := by
            have h1 : (l1 / r) * a + (l2 / r) * b = (l1 * a + l2 * b) / r := by ring
            linarith
          exact (div_le_one hrpos).mp this
      rw [heqR]
      change volume {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (l1 / r) * q.1 + (l2 / r) * q.2 ≤ 1} = _
      rw [right_triangle_volume (div_pos hl1 hrpos) (div_pos hl2 hrpos)]
      congr 1; field_simp [hrpos.ne', hl1.ne', hl2.ne']
  calc
    volume {p : E 2 | -⟪p, u₀⟫_ℝ ≤ r ∧ -⟪p, u₁⟫_ℝ ≤ r ∧ -⟪p, u₂⟫_ℝ ≤ r}
        ≤ volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (L ⁻¹' Rtri)) := measure_mono hsub
    _ = volume (L ⁻¹' Rtri) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv _
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * volume Rtri :=
        Measure.addHaar_preimage_linearMap volume hL_ne Rtri
    _ = ENNReal.ofReal (r ^ 2 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u₁, u₂⟫_ℝ ^ 2))) := by
        rw [abs_inv, hL_det, hdet_abs, hRtri_vol, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Measurable volume-preserving split `E4 ≃ᵐ E 2 × E 2` separating the first two and last two coordinates. -/
def split22 : E4 ≃ᵐ E 2 × E 2 where
  toFun y := (WithLp.toLp 2 ![y 0, y 1], WithLp.toLp 2 ![y 2, y 3])
  invFun pq := WithLp.toLp 2 ![pq.1 0, pq.1 1, pq.2 0, pq.2 1]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv pq := by rcases pq with ⟨p, q⟩; ext i <;> fin_cases i <;> rfl
  measurable_toFun := by
    have h1 : Continuous fun y : E4 => WithLp.toLp 2 ![y 0, y 1] :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i <;> exact PiLp.continuous_apply 2 _ _)
    have h2 : Continuous fun y : E4 => WithLp.toLp 2 ![y 2, y 3] :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i <;> exact PiLp.continuous_apply 2 _ _)
    exact (h1.prodMk h2).measurable
  measurable_invFun := by
    have h : Continuous fun pq : E 2 × E 2 => WithLp.toLp 2 ![pq.1 0, pq.1 1, pq.2 0, pq.2 1] :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
        (continuous_pi fun i => by
          fin_cases i
          · exact (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_snd
          · exact (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_snd)
    exact h.measurable

theorem measurePreserving_split22 : MeasurePreserving split22 volume (volume.prod volume) := by
  let p2 : Fin 4 → Prop := fun i => i.1 < 2
  let eLeft : {i : Fin 4 // p2 i} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.1, i.2⟩
      invFun := fun j => ⟨⟨j.1, by omega⟩, j.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun j => by ext; rfl }
  let eRight : {i : Fin 4 // ¬ p2 i} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.1 - 2, by have := i.1.2; have := i.2; dsimp only [p2] at *; omega⟩
      invFun := fun j => ⟨⟨j.1 + 2, by omega⟩, by dsimp only [p2]; omega⟩
      left_inv := fun i => by ext; dsimp only [p2] at *; have := i.2; omega
      right_inv := fun j => by ext; simp }
  let m1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))
  let m2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p2
  let m3 := (measurePreserving_piCongrLeft (fun _ : Fin 2 => (volume : Measure ℝ)) eLeft).prod
    (measurePreserving_piCongrLeft (fun _ : Fin 2 => (volume : Measure ℝ)) eRight)
  let m4 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have hcomp := (m4.comp m3).comp (m2.comp m1)
  have heq : (fun y : E4 =>
      (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eLeft)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p2
            ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm y)).1)),
       ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) eRight)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p2
            ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm y)).2)))) = (split22 : E4 → E 2 × E 2) := by
    funext y
    apply Prod.ext <;> (ext j; fin_cases j <;> rfl)
  exact heq ▸ hcomp

theorem triple_ball_area_ident {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < B + C - A) (hy : 0 < C + A - B) (hz : 0 < A + B - C)
    (hHpos : 0 < heron4 A B C) :
    let H := heron4 A B C
    let l1 := B * (C + A - B) / H
    let l2 := C * (A + B - C) / H
    1 / (2 * l1 * l2 * Real.sqrt (H * (B + C - A) ^ 2 / (4 * B ^ 2 * C ^ 2))) =
      Real.sqrt H / (B + C - A) + Real.sqrt H / (C + A - B) + Real.sqrt H / (A + B - C) := by
  intro H l1 l2
  have hsqrt_eq : Real.sqrt (H * (B + C - A) ^ 2 / (4 * B ^ 2 * C ^ 2)) =
      Real.sqrt H * (B + C - A) / (2 * B * C) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hHpos.le,
      Real.sqrt_sq hx.le, show 4 * B ^ 2 * C ^ 2 = (2 * B * C) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_eq]
  dsimp only [l1, l2]
  have hsqH : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHpos.le
  have hsym := heron4_eq_symm A B C
  field_simp [hHpos.ne', hx.ne', hy.ne', hz.ne', hB.ne', hC.ne', (Real.sqrt_pos.mpr hHpos).ne']
  have hdiv : H ^ 2 / Real.sqrt H = H * Real.sqrt H := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hHpos).ne', mul_assoc, ← sq, hsqH]; ring
  rw [hdiv]
  dsimp only [H]
  rw [hsym]
  ring

theorem one_sub_circum_inner_sq {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hHpos : 0 < heron4 A B C) :
    1 - (1 - A / (2 * (A * B * C / heron4 A B C))) ^ 2 =
      heron4 A B C * (B + C - A) ^ 2 / (4 * B ^ 2 * C ^ 2) := by
  have hHne : heron4 A B C ≠ 0 := hHpos.ne'
  field_simp [hHne, hA.ne', hB.ne', hC.ne']
  unfold heron4
  ring

/-- Construct an explicit linear isometry `repr : E4 ≃ₗᵢ[ℝ] E4` mapping two linearly independent
vectors `v, w` into the `(0, 1)` coordinate plane (`(repr v) 2 = (repr v) 3 = (repr w) 2 = (repr w) 3 = 0`)
via two Householder reflections (zero `OrthonormalBasis` overhead!). -/
theorem exists_isometry_for_plane {v w : E4} (hv_ne : v ≠ 0)
    (hHpos : 0 < heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2)) :
    ∃ repr : E4 ≃ₗᵢ[ℝ] E4,
      (split22 (repr v)).2 = 0 ∧ (split22 (repr w)).2 = 0 := by
  let e0 : E4 := ‖v‖⁻¹ • v
  have he0 : ‖e0‖ = 1 := by simp [e0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  let wperp : E4 := w - ⟪w, e0⟫_ℝ • e0
  have hwperp_ne : wperp ≠ 0 := by
    intro hz
    let α := ⟪w, e0⟫_ℝ
    have hw_eq : w = α • e0 := sub_eq_zero.mp hz
    have hve0 : ⟪v, e0⟫_ℝ = ‖v‖ := by
      dsimp only [e0]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hv_ne]
    have hgram : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 = 0 := by
      rw [hw_eq, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right, hve0]
      ring
    have hH0 := heron4_eq_gram v w
    rw [hgram, mul_zero] at hH0
    exact hHpos.ne' hH0
  let e1 : E4 := ‖wperp‖⁻¹ • wperp
  have he1 : ‖e1‖ = 1 := by simp [e1, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwperp_ne)]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    have hwp : ⟪e0, wperp⟫_ℝ = 0 := by
      dsimp only [wperp]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he0, one_pow,
        mul_one, real_inner_comm w e0, sub_self]
    dsimp only [e1]; rw [real_inner_smul_right, hwp, mul_zero]
  let std0 : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hstd0 : ‖std0‖ = 1 := by
    have hsq : ‖std0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [std0]
    nlinarith [norm_nonneg std0]
  let V₁ : E4 ≃ₗᵢ[ℝ] E4 := ConePacking.unitToUnit e0 std0 he0 hstd0
  have hV₁_e0 : V₁ e0 = std0 := ConePacking.unitToUnit_apply e0 std0 he0 hstd0
  have hV₁_e1_0 : (V₁ e1) 0 = 0 := by
    have h1 : ⟪V₁ e1, std0⟫_ℝ = 0 := by
      rw [← hV₁_e0, V₁.inner_map_map, real_inner_comm e0 e1, he01]
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
    exact h1
  let y1 : E 3 := WithLp.toLp 2 ![(V₁ e1) 1, (V₁ e1) 2, (V₁ e1) 3]
  have hy1 : ‖y1‖ = 1 := by
    have hsq : ‖y1‖ ^ 2 = 1 := by
      have h4 : ‖V₁ e1‖ ^ 2 = 1 := by rw [V₁.norm_map, he1, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, hV₁_e1_0] at h4
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [y1] using h4
    nlinarith [norm_nonneg y1]
  let std0_3 : E 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hstd0_3 : ‖std0_3‖ = 1 := by
    have hsq : ‖std0_3‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [std0_3]
    nlinarith [norm_nonneg std0_3]
  let W₂ : E 3 ≃ₗᵢ[ℝ] E 3 := ConePacking.unitToUnit y1 std0_3 hy1 hstd0_3
  let liftW : (E 3 ≃ₗᵢ[ℝ] E 3) → (E4 ≃ₗᵢ[ℝ] E4) := fun W =>
    { toLinearEquiv :=
        { toFun := fun x => WithLp.toLp 2 (Fin.cons (x 0) (WithLp.ofLp (W (WithLp.toLp 2 ![x 1, x 2, x 3]))))
          invFun := fun x => WithLp.toLp 2 (Fin.cons (x 0) (WithLp.ofLp (W.symm (WithLp.toLp 2 ![x 1, x 2, x 3]))))
          map_add' := fun a b => by
            have h1 : WithLp.toLp 2 ![(a + b) 1, (a + b) 2, (a + b) 3] =
                WithLp.toLp 2 ![a 1, a 2, a 3] + WithLp.toLp 2 ![b 1, b 2, b 3] := by
              ext i; fin_cases i <;> rfl
            rw [h1, map_add]; ext i; fin_cases i <;> rfl
          map_smul' := fun c a => by
            have h1 : WithLp.toLp 2 ![(c • a) 1, (c • a) 2, (c • a) 3] =
                c • WithLp.toLp 2 ![a 1, a 2, a 3] := by ext i; fin_cases i <;> rfl
            rw [h1, map_smul]; ext i; fin_cases i <;> rfl
          left_inv := fun a => by
            have h1 : WithLp.toLp 2 ![W (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W (WithLp.toLp 2 ![a 1, a 2, a 3]) 2] =
                W (WithLp.toLp 2 ![a 1, a 2, a 3]) := by ext i; fin_cases i <;> rfl
            ext i; fin_cases i
            · rfl
            · change (W.symm (WithLp.toLp 2 ![W (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 0 = a 1
              rw [h1, W.symm_apply_apply]; rfl
            · change (W.symm (WithLp.toLp 2 ![W (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 1 = a 2
              rw [h1, W.symm_apply_apply]; rfl
            · change (W.symm (WithLp.toLp 2 ![W (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 2 = a 3
              rw [h1, W.symm_apply_apply]; rfl
          right_inv := fun a => by
            have h1 : WithLp.toLp 2 ![W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 2] =
                W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) := by ext i; fin_cases i <;> rfl
            ext i; fin_cases i
            · rfl
            · change (W (WithLp.toLp 2 ![W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 0 = a 1
              rw [h1, W.apply_symm_apply]; rfl
            · change (W (WithLp.toLp 2 ![W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 1 = a 2
              rw [h1, W.apply_symm_apply]; rfl
            · change (W (WithLp.toLp 2 ![W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 0,
                W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 1, W.symm (WithLp.toLp 2 ![a 1, a 2, a 3]) 2])) 2 = a 3
              rw [h1, W.apply_symm_apply]; rfl }
      norm_map' := fun a => by
        let fa : E4 := WithLp.toLp 2 (Fin.cons (a 0) (WithLp.ofLp (W (WithLp.toLp 2 ![a 1, a 2, a 3]))))
        have hsq : ‖fa‖ ^ 2 = ‖a‖ ^ 2 := by
          have hW : ‖W (WithLp.toLp 2 ![a 1, a 2, a 3])‖ ^ 2 = ‖WithLp.toLp 2 ![a 1, a 2, a 3]‖ ^ 2 := by
            rw [W.norm_map]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hW
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] at hW
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          change ‖a 0‖ ^ 2 + ‖W (WithLp.toLp 2 ![a 1, a 2, a 3]) 0‖ ^ 2 +
              ‖W (WithLp.toLp 2 ![a 1, a 2, a 3]) 1‖ ^ 2 + ‖W (WithLp.toLp 2 ![a 1, a 2, a 3]) 2‖ ^ 2 =
            ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 + ‖a 2‖ ^ 2 + ‖a 3‖ ^ 2
          linarith [hW]
        exact (sq_eq_sq₀ (norm_nonneg fa) (norm_nonneg a)).mp hsq }
  let repr : E4 ≃ₗᵢ[ℝ] E4 := V₁.trans (liftW W₂)
  have hrepr_e0 : (split22 (repr e0)).2 = 0 := by
    have h0 : WithLp.toLp 2 ![(V₁ e0) 1, (V₁ e0) 2, (V₁ e0) 3] = (0 : E 3) := by
      rw [hV₁_e0]; ext i; fin_cases i <;> simp [std0]
    ext j; fin_cases j
    · change (W₂ (WithLp.toLp 2 ![(V₁ e0) 1, (V₁ e0) 2, (V₁ e0) 3])) 1 = 0; rw [h0, map_zero]; rfl
    · change (W₂ (WithLp.toLp 2 ![(V₁ e0) 1, (V₁ e0) 2, (V₁ e0) 3])) 2 = 0; rw [h0, map_zero]; rfl
  have hrepr_e1 : (split22 (repr e1)).2 = 0 := by
    have hW1 : W₂ y1 = std0_3 := ConePacking.unitToUnit_apply y1 std0_3 hy1 hstd0_3
    ext j; fin_cases j
    · change (W₂ y1) 1 = 0; rw [hW1]; simp [std0_3]
    · change (W₂ y1) 2 = 0; rw [hW1]; simp [std0_3]
  have hlin2 : ∀ (a b : ℝ), (split22 (repr (a • e0 + b • e1))).2 = 0 := fun a b => by
    have h02 : (repr e0) 2 = 0 := congrArg (fun z : E 2 => z 0) hrepr_e0
    have h03 : (repr e0) 3 = 0 := congrArg (fun z : E 2 => z 1) hrepr_e0
    have h12 : (repr e1) 2 = 0 := congrArg (fun z : E 2 => z 0) hrepr_e1
    have h13 : (repr e1) 3 = 0 := congrArg (fun z : E 2 => z 1) hrepr_e1
    ext j; fin_cases j
    · change (repr (a • e0 + b • e1)) 2 = 0; simp [map_add, map_smul, h02, h12]
    · change (repr (a • e0 + b • e1)) 3 = 0; simp [map_add, map_smul, h03, h13]
  refine ⟨repr, ?_, ?_⟩
  · have hv_eq : v = ‖v‖ • e0 + (0 : ℝ) • e1 := by
      simp [e0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    rw [hv_eq]; exact hlin2 _ _
  · have hw_eq : w = ⟪w, e0⟫_ℝ • e0 + ‖wperp‖ • e1 := by
      simp [e1, wperp, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hwperp_ne)]
    rw [hw_eq]; exact hlin2 _ _

/-- Helper: given `v, w ∈ E4` with `heron4 ‖v-w‖² ‖w‖² ‖v‖² > 0` and `rcSq = A*B*C/H > 0`,
construct an orthonormal-frame measure-preserving split `Φ : E4 ≃ᵐ E 2 × E 2` and planar unit
vectors `u0, u1, u2 : E 2` such that the triple ball intersection maps into the half-plane
triangle slice set. -/
theorem triple_ball_plane_frame {v w : E4}
    (hHpos : 0 < heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2))
    (hv_ne : v ≠ 0) (hw_ne : w ≠ 0) (hvw_ne : v - w ≠ 0)
    (hrc_hi : (‖v - w‖ ^ 2 * ‖w‖ ^ 2 * ‖v‖ ^ 2 / heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2)) ≤ (0.57 : ℝ) ^ 2)
    (hA_lt : ‖v - w‖ ^ 2 < ‖w‖ ^ 2 + ‖v‖ ^ 2)
    (hB_lt : ‖w‖ ^ 2 < ‖v‖ ^ 2 + ‖v - w‖ ^ 2)
    (hC_lt : ‖v‖ ^ 2 < ‖v - w‖ ^ 2 + ‖w‖ ^ 2) :
    let A := ‖v - w‖ ^ 2
    let B := ‖w‖ ^ 2
    let C := ‖v‖ ^ 2
    let H := heron4 A B C
    let l0 := A * (B + C - A) / H
    let l1 := B * (C + A - B) / H
    let l2 := C * (A + B - C) / H
    let rcSq := A * B * C / H
    let ρ := (0.57 : ℝ) ^ 2 - rcSq
    ∃ (Φ : E4 ≃ᵐ E 2 × E 2) (u0 u1 u2 : E 2),
      MeasurePreserving Φ volume (volume.prod volume) ∧
      ‖u1‖ = 1 ∧ ‖u2‖ = 1 ∧
      l0 • u0 + l1 • u1 + l2 • u2 = 0 ∧
      1 - ⟪u1, u2⟫_ℝ ^ 2 = H * (B + C - A) ^ 2 / (4 * B ^ 2 * C ^ 2) ∧
      (Metric.closedBall (0 : E4) 0.57 ∩ Metric.closedBall v 0.57 ∩ Metric.closedBall w 0.57) ⊆
        Φ ⁻¹' {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
          -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * Real.sqrt rcSq) ∧
          -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * Real.sqrt rcSq) ∧
          -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * Real.sqrt rcSq)} := by
  intro A B C H l0 l1 l2 rcSq ρ
  have hApos : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hvw_ne)
  have hBpos : 0 < B := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hCpos : 0 < C := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hrc_pos : 0 < rcSq := by dsimp only [rcSq]; positivity
  let rc := Real.sqrt rcSq
  have hrc_gt0 : 0 < rc := Real.sqrt_pos.mpr hrc_pos
  have hrc_sq_eq : rc ^ 2 = rcSq := Real.sq_sqrt hrc_pos.le
  let O : E4 := l1 • v + l2 • w
  obtain ⟨hl_sum, hOsq, hOvsq, hOwsq, hbary⟩ := circumcenter_barycentric hHpos
  have hl0 : 0 < l0 := by
    have h1 : 0 < B + C - A := by linarith
    dsimp only [l0]; positivity
  have hl1 : 0 < l1 := by
    have h1 : 0 < C + A - B := by linarith
    dsimp only [l1]; positivity
  have hl2 : 0 < l2 := by
    have h1 : 0 < A + B - C := by linarith
    dsimp only [l2]; positivity
  obtain ⟨repr, hrepr_v, hrepr_w⟩ := exists_isometry_for_plane hv_ne hHpos
  let Φ : E4 ≃ᵐ E 2 × E 2 :=
    ((Homeomorph.addRight (-O)).toMeasurableEquiv.trans repr.toHomeomorph.toMeasurableEquiv).trans split22
  have hΦ_mp : MeasurePreserving Φ volume (volume.prod volume) := by
    have h1 : MeasurePreserving (Homeomorph.addRight (-O)).toMeasurableEquiv volume volume :=
      measurePreserving_add_right volume (-O)
    have h2 : MeasurePreserving repr.toHomeomorph.toMeasurableEquiv volume volume :=
      repr.measurePreserving
    exact (h1.trans h2).trans measurePreserving_split22
  let proj2 : E4 → E 2 := fun y => (split22 (repr y)).1
  have hproj2_zero_snd : ∀ y ∈ Submodule.span ℝ ({v, w} : Set E4), (split22 (repr y)).2 = 0 := by
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    rcases hy with ⟨α, β, rfl⟩
    have hv2 : (repr v) 2 = 0 := congrArg (fun z : E 2 => z 0) hrepr_v
    have hv3 : (repr v) 3 = 0 := congrArg (fun z : E 2 => z 1) hrepr_v
    have hw2 : (repr w) 2 = 0 := congrArg (fun z : E 2 => z 0) hrepr_w
    have hw3 : (repr w) 3 = 0 := congrArg (fun z : E 2 => z 1) hrepr_w
    ext j; fin_cases j
    · change (repr (α • v + β • w)) 2 = 0; simp [map_add, map_smul, hv2, hw2]
    · change (repr (α • v + β • w)) 3 = 0; simp [map_add, map_smul, hv3, hw3]
  have hv_span : v ∈ Submodule.span ℝ ({v, w} : Set E4) := Submodule.subset_span (by simp)
  have hw_span : w ∈ Submodule.span ℝ ({v, w} : Set E4) := Submodule.subset_span (by simp)
  have hO_span : O ∈ Submodule.span ℝ ({v, w} : Set E4) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv_span) (Submodule.smul_mem _ _ hw_span)
  let u0 : E 2 := rc⁻¹ • proj2 (-O)
  let u1 : E 2 := rc⁻¹ • proj2 (v - O)
  let u2 : E 2 := rc⁻¹ • proj2 (w - O)
  have hproj2_inner : ∀ x y : E4, y ∈ Submodule.span ℝ ({v, w} : Set E4) →
      ⟪(split22 (repr x)).1, proj2 y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y hy
    have hsnd : (split22 (repr y)).2 = 0 := hproj2_zero_snd y hy
    have h4 : ⟪repr x, repr y⟫_ℝ = ⟪x, y⟫_ℝ := repr.inner_map_map x y
    rw [← h4, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    have h2 : (repr y) 2 = 0 := congrArg (fun z : E 2 => z 0) hsnd
    have h3 : (repr y) 3 = 0 := congrArg (fun z : E 2 => z 1) hsnd
    simp [proj2, split22, h2, h3]
  have hproj2_norm_sq : ∀ y ∈ Submodule.span ℝ ({v, w} : Set E4), ‖proj2 y‖ ^ 2 = ‖y‖ ^ 2 := fun y hy => by
    rw [← real_inner_self_eq_norm_sq, hproj2_inner y y hy, real_inner_self_eq_norm_sq]
  have hu1_norm : ‖u1‖ = 1 := by
    have hsq : ‖proj2 (v - O)‖ ^ 2 = rc ^ 2 := by
      rw [hproj2_norm_sq (v - O) (Submodule.sub_mem _ hv_span hO_span), norm_sub_rev, hOvsq, hrc_sq_eq]
    have hp : ‖proj2 (v - O)‖ = rc := by nlinarith [norm_nonneg (proj2 (v - O))]
    dsimp only [u1]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc_gt0.le), hp, inv_mul_cancel₀ hrc_gt0.ne']
  have hu2_norm : ‖u2‖ = 1 := by
    have hsq : ‖proj2 (w - O)‖ ^ 2 = rc ^ 2 := by
      rw [hproj2_norm_sq (w - O) (Submodule.sub_mem _ hw_span hO_span), norm_sub_rev, hOwsq, hrc_sq_eq]
    have hp : ‖proj2 (w - O)‖ = rc := by nlinarith [norm_nonneg (proj2 (w - O))]
    dsimp only [u2]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc_gt0.le), hp, inv_mul_cancel₀ hrc_gt0.ne']
  have hbary_u : l0 • u0 + l1 • u1 + l2 • u2 = 0 := by
    have h4 : l0 • (-O) + l1 • (v - O) + l2 • (w - O) = 0 := by
      have : l0 • (-O) + l1 • (v - O) + l2 • (w - O) = (l1 • v + l2 • w) - (l0 + l1 + l2) • O := by module
      rw [this, hl_sum, one_smul]; exact sub_self O
    have hlin : ∀ a b : E4, proj2 (a + b) = proj2 a + proj2 b := fun a b => by
      ext j; fin_cases j <;> simp [proj2, split22]
    have hsm : ∀ (c : ℝ) (a : E4), proj2 (c • a) = c • proj2 a := fun c a => by
      ext j; fin_cases j <;> simp [proj2, split22]
    have h0 : proj2 0 = 0 := by ext j; fin_cases j <;> simp [proj2, split22]
    have hcomb : rc • (l0 • u0 + l1 • u1 + l2 • u2) = proj2 (l0 • (-O) + l1 • (v - O) + l2 • (w - O)) := by
      simp only [u0, u1, u2, hlin, hsm, smul_add, smul_smul]
      rw [show rc * (l0 * rc⁻¹) = l0 by field_simp [hrc_gt0.ne'],
          show rc * (l1 * rc⁻¹) = l1 by field_simp [hrc_gt0.ne'],
          show rc * (l2 * rc⁻¹) = l2 by field_simp [hrc_gt0.ne']]
    rw [h4, h0] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_left hrc_gt0.ne'
  have hu12_inner : ⟪u1, u2⟫_ℝ = 1 - A / (2 * rcSq) := by
    have hinner : ⟪u1, u2⟫_ℝ = rcSq⁻¹ * ⟪v - O, w - O⟫_ℝ := by
      dsimp only [u1, u2]
      rw [real_inner_smul_left, real_inner_smul_right, hproj2_inner _ _ (Submodule.sub_mem _ hw_span hO_span)]
      rw [← mul_assoc, ← mul_inv, ← sq, hrc_sq_eq]
    have hvw_O : ⟪v - O, w - O⟫_ℝ = rcSq - A / 2 := by
      have hsub := norm_sub_sq_real (v - O) (w - O)
      rw [show (v - O) - (w - O) = v - w by abel, norm_sub_rev v O, norm_sub_rev w O,
        hOvsq, hOwsq] at hsub
      dsimp only [A]; linarith
    rw [hinner, hvw_O]; field_simp [hrc_pos.ne']
  have h1_sub_u12 : 1 - ⟪u1, u2⟫_ℝ ^ 2 = H * (B + C - A) ^ 2 / (4 * B ^ 2 * C ^ 2) := by
    rw [hu12_inner]
    exact one_sub_circum_inner_sq hApos hBpos hCpos hHpos
  refine ⟨Φ, u0, u1, u2, hΦ_mp, hu1_norm, hu2_norm, hbary_u, h1_sub_u12, ?_⟩
  intro x hx
  rcases hx with ⟨⟨hx0, hxv⟩, hxw⟩
  have hx0' : ‖x‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx0
    exact pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have hxv' : ‖x - v‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hxv
    exact pow_le_pow_left₀ (norm_nonneg _) hxv 2
  have hxw' : ‖x - w‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hxw
    exact pow_le_pow_left₀ (norm_nonneg _) hxw 2
  let p := (Φ x).1
  let z := (Φ x).2
  have hΦ_fst : p = (split22 (repr (x - O))).1 := by
    change (split22 (repr (x + -O))).1 = _
    rw [sub_eq_add_neg]
  have hΦ_snd : z = (split22 (repr (x - O))).2 := by
    change (split22 (repr (x + -O))).2 = _
    rw [sub_eq_add_neg]
  have hnorm_split : ‖p‖ ^ 2 + ‖z‖ ^ 2 = ‖x - O‖ ^ 2 := by
    have h1 : ‖repr (x - O)‖ ^ 2 = ‖x - O‖ ^ 2 := by rw [repr.norm_map]
    have h4 : ‖repr (x - O)‖ ^ 2 = ‖repr (x - O) 0‖ ^ 2 + ‖repr (x - O) 1‖ ^ 2 +
        ‖repr (x - O) 2‖ ^ 2 + ‖repr (x - O) 3‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hp_sq : ‖p‖ ^ 2 = ‖repr (x - O) 0‖ ^ 2 + ‖repr (x - O) 1‖ ^ 2 := by
      rw [hΦ_fst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    have hz_sq : ‖z‖ ^ 2 = ‖repr (x - O) 2‖ ^ 2 + ‖repr (x - O) 3‖ ^ 2 := by
      rw [hΦ_snd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    linarith [h1, h4, hp_sq, hz_sq]
  have hz_le : ‖z‖ ^ 2 ≤ ρ := by
    have hb := hbary x; dsimp only [ρ]; nlinarith [sq_nonneg ‖p‖]
  have hr_eq : max 0 (ρ - ‖z‖ ^ 2) = ρ - ‖z‖ ^ 2 := max_eq_right (by linarith)
  refine ⟨hz_le, ?_, ?_, ?_⟩
  · change -⟪p, u0⟫_ℝ ≤ max 0 (ρ - ‖z‖ ^ 2) / (2 * rc)
    rw [hr_eq, le_div_iff₀ (by positivity)]
    have hinner : ⟪p, u0⟫_ℝ = rc⁻¹ * ⟪x - O, -O⟫_ℝ := by
      rw [hΦ_fst]; dsimp only [u0]
      rw [real_inner_smul_right, hproj2_inner _ _ (Submodule.neg_mem _ hO_span)]
    have hexp : ‖x‖ ^ 2 = ‖x - O‖ ^ 2 - 2 * ⟪x - O, -O⟫_ℝ + rcSq := by
      have := norm_sub_sq_real (x - O) (-O)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hOsq] at this; exact this
    rw [hinner, show -(rc⁻¹ * ⟪x - O, -O⟫_ℝ) * (2 * rc) = -2 * ⟪x - O, -O⟫_ℝ by field_simp [hrc_gt0.ne']]
    dsimp only [ρ]; linarith [sq_nonneg ‖p‖]
  · change -⟪p, u1⟫_ℝ ≤ max 0 (ρ - ‖z‖ ^ 2) / (2 * rc)
    rw [hr_eq, le_div_iff₀ (by positivity)]
    have hinner : ⟪p, u1⟫_ℝ = rc⁻¹ * ⟪x - O, v - O⟫_ℝ := by
      rw [hΦ_fst]; dsimp only [u1]
      rw [real_inner_smul_right, hproj2_inner _ _ (Submodule.sub_mem _ hv_span hO_span)]
    have hexp : ‖x - v‖ ^ 2 = ‖x - O‖ ^ 2 - 2 * ⟪x - O, v - O⟫_ℝ + rcSq := by
      have := norm_sub_sq_real (x - O) (v - O)
      rw [show (x - O) - (v - O) = x - v by abel, norm_sub_rev v O, hOvsq] at this; exact this
    rw [hinner, show -(rc⁻¹ * ⟪x - O, v - O⟫_ℝ) * (2 * rc) = -2 * ⟪x - O, v - O⟫_ℝ by field_simp [hrc_gt0.ne']]
    dsimp only [ρ]; linarith [sq_nonneg ‖p‖]
  · change -⟪p, u2⟫_ℝ ≤ max 0 (ρ - ‖z‖ ^ 2) / (2 * rc)
    rw [hr_eq, le_div_iff₀ (by positivity)]
    have hinner : ⟪p, u2⟫_ℝ = rc⁻¹ * ⟪x - O, w - O⟫_ℝ := by
      rw [hΦ_fst]; dsimp only [u2]
      rw [real_inner_smul_right, hproj2_inner _ _ (Submodule.sub_mem _ hw_span hO_span)]
    have hexp : ‖x - w‖ ^ 2 = ‖x - O‖ ^ 2 - 2 * ⟪x - O, w - O⟫_ℝ + rcSq := by
      have := norm_sub_sq_real (x - O) (w - O)
      rw [show (x - O) - (w - O) = x - w by abel, norm_sub_rev w O, hOwsq] at this; exact this
    rw [hinner, show -(rc⁻¹ * ⟪x - O, w - O⟫_ℝ) * (2 * rc) = -2 * ⟪x - O, w - O⟫_ℝ by field_simp [hrc_gt0.ne']]
    dsimp only [ρ]; linarith [sq_nonneg ‖p‖]

/-- Measurability of the 4D slice set in `E 2 × E 2`. -/
theorem triple_ball_Tset_measurable (u0 u1 u2 : E 2) (rc ρ : ℝ) :
    MeasurableSet
      {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
        -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} := by
  have hc_z : Continuous (fun pq : E 2 × E 2 => ‖pq.2‖ ^ 2) := (continuous_norm.comp continuous_snd).pow 2
  have hc_r : Continuous (fun pq : E 2 × E 2 => max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)) :=
    (continuous_const.max (continuous_const.sub hc_z)).div_const _
  have h0 : MeasurableSet {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ} := (isClosed_le hc_z continuous_const).measurableSet
  have h1 : MeasurableSet {pq : E 2 × E 2 | -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} :=
    (isClosed_le (continuous_fst.inner continuous_const).neg hc_r).measurableSet
  have h2 : MeasurableSet {pq : E 2 × E 2 | -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} :=
    (isClosed_le (continuous_fst.inner continuous_const).neg hc_r).measurableSet
  have h3 : MeasurableSet {pq : E 2 × E 2 | -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} :=
    (isClosed_le (continuous_fst.inner continuous_const).neg hc_r).measurableSet
  exact h0.inter (h1.inter (h2.inter h3))

/-- Fiberwise 2D volume bound for each `z`-slice of the 4D slice set. -/
theorem triple_ball_slice_bound {u0 u1 u2 : E 2} {l0 l1 l2 rcSq rc ρ : ℝ}
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1)
    (hl0 : 0 < l0) (hl1 : 0 < l1) (hl2 : 0 < l2) (hl_sum : l0 + l1 + l2 = 1)
    (hbary_u : l0 • u0 + l1 • u1 + l2 • u2 = 0)
    (hsin2_pos : 0 < 1 - ⟪u1, u2⟫_ℝ ^ 2)
    (hrc_pos : 0 < rcSq) (hrc_gt0 : 0 < rc) (hrc_sq_eq : rc ^ 2 = rcSq)
    (harea_le : 1 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u1, u2⟫_ℝ ^ 2)) ≤ 7) (z : E 2) :
    volume ((fun p : E 2 => (p, z)) ⁻¹'
      {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
        -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)}) ≤
      ENNReal.ofReal (7 / (4 * rcSq)) * ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2) := by
  by_cases hz : ‖z‖ ^ 2 ≤ ρ
  · let r := max 0 (ρ - ‖z‖ ^ 2) / (2 * rc)
    have hr0 : 0 ≤ r := by positivity
    have hfib : (fun p : E 2 => (p, z)) ⁻¹'
        {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
          -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} =
        {p : E 2 | -⟪p, u0⟫_ℝ ≤ r ∧ -⟪p, u1⟫_ℝ ≤ r ∧ -⟪p, u2⟫_ℝ ≤ r} := by
      ext p; simp [r, hz]
    rw [hfib]
    refine (halfplane_triangle_volume_le hu1 hu2 hl0 hl1 hl2 hl_sum hbary_u
      hsin2_pos hr0).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hrew : r ^ 2 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u1, u2⟫_ℝ ^ 2)) =
        (1 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u1, u2⟫_ℝ ^ 2))) / (4 * rcSq) *
          (max 0 (ρ - ‖z‖ ^ 2)) ^ 2 := by
      dsimp only [r]
      rw [div_pow, mul_pow, hrc_sq_eq]; ring
    rw [hrew]
    gcongr
  · have hemp : (fun p : E 2 => (p, z)) ⁻¹'
        {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
          -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} = ∅ := by
      ext p; simp [hz]
    rw [hemp, measure_empty]
    exact bot_le

/-- Volume bound for the 4D slice set in `E 2 × E 2` over opaque real parameters
(preventing nested `let`-expansion during kernel replay). -/
theorem triple_ball_slice_volume_le {u0 u1 u2 : E 2} {l0 l1 l2 rcSq rc ρ : ℝ}
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1)
    (hl0 : 0 < l0) (hl1 : 0 < l1) (hl2 : 0 < l2) (hl_sum : l0 + l1 + l2 = 1)
    (hbary_u : l0 • u0 + l1 • u1 + l2 • u2 = 0)
    (hsin2_pos : 0 < 1 - ⟪u1, u2⟫_ℝ ^ 2)
    (hrc_pos : 0 < rcSq) (hrc_gt0 : 0 < rc) (hrc_sq_eq : rc ^ 2 = rcSq) (hρ : 0 ≤ ρ)
    (harea_le : 1 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u1, u2⟫_ℝ ^ 2)) ≤ 7) :
    (volume.prod volume)
      {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
        -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
        -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)} ≤
      ENNReal.ofReal ((7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3)) := by
  rw [Measure.prod_apply_symm (triple_ball_Tset_measurable u0 u1 u2 rc ρ)]
  have hmeas_rad : Measurable (fun z : E 2 => ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.max (measurable_const.sub (continuous_norm.measurable.pow_const 2))).pow_const 2)
  calc
    ∫⁻ z : E 2, volume ((fun p => (p, z)) ⁻¹'
        {pq : E 2 × E 2 | ‖pq.2‖ ^ 2 ≤ ρ ∧
          -⟪pq.1, u0⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u1⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc) ∧
          -⟪pq.1, u2⟫_ℝ ≤ max 0 (ρ - ‖pq.2‖ ^ 2) / (2 * rc)})
        ≤ ∫⁻ z : E 2, ENNReal.ofReal (7 / (4 * rcSq)) * ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2) :=
      lintegral_mono (triple_ball_slice_bound hu1 hu2 hl0 hl1 hl2 hl_sum hbary_u hsin2_pos hrc_pos hrc_gt0 hrc_sq_eq harea_le)
    _ = ENNReal.ofReal (7 / (4 * rcSq)) * ∫⁻ z : E 2, ENNReal.ofReal ((max 0 (ρ - ‖z‖ ^ 2)) ^ 2) :=
      lintegral_const_mul _ hmeas_rad
    _ = ENNReal.ofReal (7 / (4 * rcSq)) * ENNReal.ofReal ((π / 3) * ρ ^ 3) := by
      rw [lintegral_radial_sq_fin_two hρ]
    _ = ENNReal.ofReal ((7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3)) :=
      (ENNReal.ofReal_mul (by positivity)).symm

/-- Final real-measure arithmetic bound from opaque `rcSq` and `ρ`. -/
theorem triple_ball_final_arith {S : Set E4} {rcSq ρ : ℝ}
    (hrc_lo : 4 / 13 ≤ rcSq) (hρ : 0 ≤ ρ) (hρ_lt : ρ < 0.01721)
    (hvol_S : volume S ≤ ENNReal.ofReal ((7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3))) :
    volume.real S < 6 * (0.01721 : ℝ) ^ 3 := by
  have hrc_pos : 0 < rcSq := by linarith
  have hreal_S : volume.real S ≤ (7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3) := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have hρ_cube : ρ ^ 3 < (0.01721 : ℝ) ^ 3 := pow_lt_pow_left₀ hρ_lt hρ (by norm_num)
  have hcoeff : (7 / (4 * rcSq)) * (π / 3) < 6 := by
    have h1 : (7 / (4 * rcSq)) * (π / 3) ≤ (7 * π) / (12 * (4 / 13)) := by
      have : (7 / (4 * rcSq)) * (π / 3) = (7 * π) / (12 * rcSq) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    exact h1.trans_lt vol_coeff_lt_six
  have hfinal : (7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3) < 6 * (0.01721 : ℝ) ^ 3 := by
    calc
      (7 / (4 * rcSq)) * ((π / 3) * ρ ^ 3) = ((7 / (4 * rcSq)) * (π / 3)) * ρ ^ 3 := by ring
      _ ≤ ((7 / (4 * rcSq)) * (π / 3)) * (0.01721 : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hρ_cube.le (by positivity)
      _ < 6 * (0.01721 : ℝ) ^ 3 := mul_lt_mul_of_pos_right hcoeff (by positivity)
  exact hreal_S.trans_lt hfinal

/-- **Section 4 Triple-Ball Volume Bound:**
For any two vectors `v, w ∈ ℝ⁴` with `1 ≤ ‖v‖, ‖w‖ ≤ 1.14` and `√3 / 2 ≤ ‖v - w‖ ≤ 1.14`,
the triple intersection of closed balls of radius `R = 0.57` centered at `0, v, w` has
four-dimensional volume strictly less than `6 * (0.01721)^3`. -/
theorem triple_ball_intersection_vol_lt {v w : E4}
    (hv1 : 1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 1.14)
    (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 1.14)
    (hvw1 : Real.sqrt 3 / 2 ≤ ‖v - w‖) (hvw2 : ‖v - w‖ ≤ 1.14) :
    volume.real (Metric.closedBall (0 : E4) 0.57 ∩ Metric.closedBall v 0.57 ∩
      Metric.closedBall w 0.57) < 6 * (0.01721 : ℝ) ^ 3 := by
  let S : Set E4 := Metric.closedBall (0 : E4) 0.57 ∩ Metric.closedBall v 0.57 ∩
    Metric.closedBall w 0.57
  rcases S.eq_empty_or_nonempty with hemp | ⟨p₀, ⟨hp0, hpv⟩, hpw⟩
  · change volume.real S < _
    rw [hemp, measureReal_empty]
    norm_num
  -- Nonempty triple intersection: extract acute circumcenter O and r_c² ∈ [4/13, 0.57²]
  let A := ‖v - w‖ ^ 2
  let B := ‖w‖ ^ 2
  let C := ‖v‖ ^ 2
  have hA1 : 3 / 4 ≤ A := by
    have : (Real.sqrt 3 / 2) ^ 2 ≤ ‖v - w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvw1 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
    dsimp only [A]; linarith
  have hA2 : A ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvw2 2
  have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
  have hB2 : B ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw2 2
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith
  have hC2 : C ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv2 2
  obtain ⟨hHpos, hrc_lo⟩ := circumradius_sq_ge_four_thirteenths hA1 (by linarith) hB1 (by linarith)
    hC1 (by linarith)
  let H := heron4 A B C
  let l0 := A * (B + C - A) / H
  let l1 := B * (C + A - B) / H
  let l2 := C * (A + B - C) / H
  let O : E4 := l1 • v + l2 • w
  let rcSq := A * B * C / H
  obtain ⟨hl_sum, hOsq, hOvsq, hOwsq, hbary⟩ := circumcenter_barycentric hHpos
  have hl0 : 0 < l0 := by
    have hApos : 0 < A := by linarith
    have h1 : 0 < B + C - A := by linarith
    dsimp only [l0]; positivity
  have hl1 : 0 < l1 := by
    have hBpos : 0 < B := by linarith
    have h1 : 0 < C + A - B := by linarith
    dsimp only [l1]; positivity
  have hl2 : 0 < l2 := by
    have hCpos : 0 < C := by linarith
    have h1 : 0 < A + B - C := by linarith
    dsimp only [l2]; positivity
  have hrc_hi : rcSq ≤ (0.57 : ℝ) ^ 2 := by
    have h0' : ‖p₀‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hp0
      exact pow_le_pow_left₀ (norm_nonneg _) hp0 2
    have hv' : ‖p₀ - v‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hpv
      exact pow_le_pow_left₀ (norm_nonneg _) hpv 2
    have hw' : ‖p₀ - w‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hpw
      exact pow_le_pow_left₀ (norm_nonneg _) hpw 2
    have hcomb := hbary p₀
    nlinarith [sq_nonneg ‖p₀ - O‖]
  have hrc_pos : 0 < rcSq := by linarith
  have hrc_gt0 : 0 < Real.sqrt rcSq := Real.sqrt_pos.mpr hrc_pos
  have hrc_sq_eq : Real.sqrt rcSq ^ 2 = rcSq := Real.sq_sqrt hrc_pos.le
  obtain ⟨_, _, _, _, _, _, htan_lt, _, _⟩ :=
    acute_angle_bounds hA1 hA2 hB1 hB2 hC1 hC2 hrc_hi
  have hv_ne : v ≠ 0 := by intro hz; rw [hz, norm_zero] at hv1; linarith
  have hw_ne : w ≠ 0 := by intro hz; rw [hz, norm_zero] at hw1; linarith
  have hvw_ne : v - w ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hvw1
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  obtain ⟨Φ, u0, u1, u2, hΦ_mp, hu1_norm, hu2_norm, hbary_u, h1_sub_u12, hS_sub⟩ :=
    triple_ball_plane_frame hHpos hv_ne hw_ne hvw_ne hrc_hi (by linarith) (by linarith) (by linarith)
  have hsin2_pos : 0 < 1 - ⟪u1, u2⟫_ℝ ^ 2 := by
    rw [h1_sub_u12]
    have : 0 < B + C - A := by linarith
    have : 0 < B := by linarith
    have : 0 < C := by linarith
    positivity
  have harea_le : 1 / (2 * l1 * l2 * Real.sqrt (1 - ⟪u1, u2⟫_ℝ ^ 2)) ≤ 7 := by
    rw [h1_sub_u12, triple_ball_area_ident (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hHpos]
    exact htan_lt.le
  have hρ : 0 ≤ (0.57 : ℝ) ^ 2 - rcSq := by linarith
  have hρ_lt : (0.57 : ℝ) ^ 2 - rcSq < 0.01721 := by linarith
  have hvol_T := triple_ball_slice_volume_le hu1_norm hu2_norm hl0 hl1 hl2 hl_sum hbary_u
    hsin2_pos hrc_pos hrc_gt0 hrc_sq_eq hρ harea_le
  have hvol_S : volume S ≤ ENNReal.ofReal ((7 / (4 * rcSq)) * ((π / 3) * ((0.57 : ℝ) ^ 2 - rcSq) ^ 3)) :=
    (measure_mono hS_sub).trans ((hΦ_mp.measure_preimage_equiv _).trans_le hvol_T)
  exact triple_ball_final_arith hrc_lo hρ hρ_lt hvol_S

end AnnularFourierD4.TripleBallVol
