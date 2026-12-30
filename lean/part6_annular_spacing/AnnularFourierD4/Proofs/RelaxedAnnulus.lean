-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import AnnularFourierD4.Proofs.Projections
public import AnnularFourierD4.Proofs.LimitTools

/-!
# Section 6: Relaxed Annular Spacing and Theorem 2
Version 1.00. Proves `theorem2_relaxed_annulus_optimality` (Theorem 2 of the paper):
for any `0 < β < 1`, given companion inputs 309-K and 309-G, there exist `ε, a_* > 0` such that
every `ε`-displacement `X` of a half-density translation-bounded `Y` satisfying `RelaxedAnnular Y β ε`
beats or equals `D₄` for all `0 < a ≤ a_*`, with periodic equality forcing rigidity.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.RelaxedAnnulus

open Real MeasureTheory Filter FourierTransform Sampling Projections FiberDescent LimitTools
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Openness of `Good`, measurability/integrability of `defect`, and nonnegativity of `strain`/`remainder` -/

private theorem good_cube_bound {x : E4} (hx : Metric.infDist x originCube ≤ 20) : ‖x‖ < 23 := by
  have hne : originCube.Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_lt_one⟩⟩
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp (hx.trans_lt (by norm_num : (20 : ℝ) < 21))
  have hsq : ‖y‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 4, ‖y i‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hy i).1]; nlinarith [(hy i).1, (hy i).2]
      _ = 4 := by norm_num
  have hy2 : ‖y‖ ≤ 2 := by nlinarith [sq_nonneg (‖y‖ - 2)]
  have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_zero_right] using dist_triangle x y (0 : E4)
  linarith

private theorem good_margin (ι : Type) (p : ι → E4)
    (hf : ∀ r : ℝ, {i : ι | ‖p i‖ < r}.Finite) (A : Set ι)
    (hA : ∀ i : ι, Metric.infDist (p i) originCube ≤ 20 → i ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : E4, ‖u‖ < ε →
      ∀ i : ι, Metric.infDist (p i + u) originCube ≤ 20 → i ∈ A := by
  let S : Set ι := {i | ‖p i‖ < 24 ∧ i ∉ A}
  have hS : S.Finite := (hf 24).subset fun _ hi => hi.1
  let U : ι → Set E4 := fun i => {u | 20 < Metric.infDist (p i + u) originCube}
  have hopen : IsOpen (⋂ i ∈ S, U i) := hS.isOpen_biInter fun i _ =>
    isOpen_lt continuous_const ((Metric.continuous_infDist_pt originCube).comp (continuous_const.add continuous_id))
  have hzero : (0 : E4) ∈ ⋂ i ∈ S, U i :=
    Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => by
      change 20 < Metric.infDist (p i + 0) originCube; rw [add_zero]
      exact lt_of_not_ge fun h => hi.2 (hA i h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨min ε 1, lt_min hε one_pos, fun u hu i hi => ?_⟩
  obtain ⟨huε, hu1⟩ := lt_min_iff.mp hu
  by_contra hmiss
  have hiS : i ∈ S := ⟨by
    calc ‖p i‖ = ‖p i + u - u‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖p i + u‖ + ‖u‖ := norm_sub_le _ _
      _ < 23 + 1 := add_lt_add (good_cube_bound hi) hu1
      _ = 24 := by norm_num, hmiss⟩
  have huU : u ∈ U i := Set.mem_iInter.mp (Set.mem_iInter.mp (hball (by simpa [Metric.mem_ball, dist_zero_right] using huε)) i) hiS
  exact (not_lt_of_ge hi) huU

theorem open_good (X : Config) (θ : ℝ) : IsOpen {t : E4 | Config.Good (X.translate t) θ} := by
  refine Metric.isOpen_iff.mpr fun t ht => ?_
  obtain ⟨g, A, B, e, hA, hB, he⟩ := ht
  have hg_fin : ∀ r : ℝ, {v : D4 | ‖g (v : E4)‖ < r}.Finite := fun r =>
    (checkerboard.finite (r + ‖g 0‖)).subset fun (v : D4) hv => by
      change ‖(v : E4)‖ < r + ‖g 0‖
      calc ‖(v : E4)‖ = dist (v : E4) 0 := (dist_zero_right _).symm
        _ = dist (g (v : E4)) (g 0) := (g.dist_eq _ _).symm
        _ ≤ ‖g (v : E4)‖ + ‖g 0‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ < r + ‖g 0‖ := by linarith [show ‖g (v : E4)‖ < r from hv]
  obtain ⟨r, hr, hAr⟩ := good_margin X.Site (fun i => X.pos i + t) (X.translate t).finite A hA
  obtain ⟨s, hs, hBs⟩ := good_margin D4 (fun v => g (v : E4)) hg_fin B hB
  refine ⟨min r s, lt_min hr hs, fun t' ht' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ht'
  obtain ⟨htr, hts⟩ := lt_min_iff.mp ht'
  have hshift : ∀ x : E4, x + t' = x + t + (t' - t) := fun x => by abel
  refine ⟨g.trans (IsometryEquiv.addRight (t' - t)), A, B, e,
    fun i hi => by change Metric.infDist (X.pos i + t') originCube ≤ 20 at hi; rw [hshift] at hi; exact hAr _ htr i hi,
    fun v hv => hBs _ hts v hv,
    fun i => by change dist (X.pos i.val + t') (g (e i).val.val + (t' - t)) < θ; rw [hshift, dist_add_right]; exact he i⟩

theorem presentation_translationBounded {X : Config} (P : Presentation X) : X.TranslationBounded := by
  let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (basisMatEquiv P.basis P.independent).toContinuousLinearEquiv
  have heL_shift : ∀ n : Fin 4 → ℤ, eL (fun r => (n r : ℝ)) = latticeShift P.basis n := fun n => by
    change basisMatEquiv P.basis P.independent (fun r => (n r : ℝ)) = latticeShift P.basis n
    rw [basisMatEquiv_apply]; rfl
  obtain ⟨K, hK⟩ := exists_nat_gt (‖eL.symm.toContinuousLinearMap‖ * 1)
  refine ⟨P.size * (2 * K + 3) ^ 4, fun t => ?_⟩
  let f : Fin P.size → Finset (Fin 4 → ℤ) := fun j =>
    let v := eL.symm (-(P.motif j + t))
    Fintype.piFinset fun r : Fin 4 => Finset.Icc (⌊v r⌋ - (K : ℤ) - 1) (⌊v r⌋ + (K : ℤ) + 1)
  let S : Finset (Fin P.size × (Fin 4 → ℤ)) := Finset.univ.sigma f |>.map
    ⟨fun x => (x.1, x.2), fun a b h => by rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases h; rfl⟩
  have hsub : ((X.translate t).window 1).map P.label.symm.toEmbedding ⊆ S := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    have hi : ‖X.pos i + t‖ < 1 := (Set.Finite.mem_toFinset ((X.translate t).finite 1)).mp hi
    set p := P.label.symm i
    have hpos : X.pos i = P.motif p.1 + latticeShift P.basis p.2 := by
      have := P.sites p.1 p.2; simpa [p] using this
    rw [hpos] at hi
    have hdiff : ‖eL.symm (latticeShift P.basis p.2 + (P.motif p.1 + t))‖ ≤ (K : ℝ) := by
      calc
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖latticeShift P.basis p.2 + (P.motif p.1 + t)‖ :=
            eL.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * 1 := mul_le_mul_of_nonneg_left
            (by rw [show latticeShift P.basis p.2 + (P.motif p.1 + t) =
              P.motif p.1 + latticeShift P.basis p.2 + t by abel]; exact hi.le) (norm_nonneg _)
        _ ≤ (K : ℝ) := hK.le
    refine Finset.mem_map.mpr ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
    have h1 : eL.symm (latticeShift P.basis p.2 + (P.motif p.1 + t)) =
        (fun s => (p.2 s : ℝ)) - eL.symm (-(P.motif p.1 + t)) := by
      rw [map_add, ← heL_shift p.2, eL.symm_apply_apply, map_neg, sub_neg_eq_add]
    have hnorm_r : |(p.2 r : ℝ) - eL.symm (-(P.motif p.1 + t)) r| ≤ (K : ℝ) := by
      have := (norm_le_pi_norm (eL.symm (latticeShift P.basis p.2 + (P.motif p.1 + t))) r).trans hdiff
      rwa [h1, Pi.sub_apply, Real.norm_eq_abs] at this
    have hfl1 : (⌊eL.symm (-(P.motif p.1 + t)) r⌋ : ℝ) ≤ eL.symm (-(P.motif p.1 + t)) r := Int.floor_le _
    have hfl2 : eL.symm (-(P.motif p.1 + t)) r < (⌊eL.symm (-(P.motif p.1 + t)) r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have ha := abs_le.mp hnorm_r
    exact ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; linarith),
           (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)⟩
  have hcardS : S.card = P.size * (2 * K + 3) ^ 4 := by
    rw [Finset.card_map, Finset.card_sigma]
    have hfcard : ∀ j : Fin P.size, (f j).card = (2 * K + 3) ^ 4 := fun j => by
      simp [f, Fintype.card_piFinset, Int.card_Icc]
      have : ∀ a : ℤ, (a + (K : ℤ) + 1 + 1 - (a - (K : ℤ) - 1)).toNat = 2 * K + 3 := fun a => by omega
      simp [this]
    simp [hfcard]
  have hle : ((X.translate t).window 1).card ≤ S.card := by
    have hcm : (((X.translate t).window 1).map P.label.symm.toEmbedding).card = ((X.translate t).window 1).card :=
      Finset.card_map _
    exact hcm ▸ Finset.card_le_card hsub
  rwa [hcardS] at hle

theorem defect_integrable_of_presentation {X : Config} (P : Presentation X) (θ : ℝ) :
    Integrable (fun t => Config.defect (X.translate t) θ) P.law := by
  let D := latticeFundDomain P.basis
  have hD_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ D, ‖t‖ ≤ R := by
    refine ⟨∑ i : Fin 4, ‖P.basis i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
    rcases ht with ⟨c, hc, rfl⟩
    calc
      ‖∑ i : Fin 4, c i • P.basis i‖ ≤ ∑ i : Fin 4, ‖c i • P.basis i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ‖P.basis i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_of_nonneg (hc i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i).2.le
  obtain ⟨R, hR0, hR⟩ := hD_bdd
  have hD_fin : volume D ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono fun t ht => by
        rw [Metric.mem_ball, dist_zero_right]; exact (hR t ht).trans_lt (by linarith : R < R + 1))
  let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (basisMatEquiv P.basis P.independent).toContinuousLinearEquiv
  have heL_apply : ∀ c : Fin 4 → ℝ, eL c = ∑ i : Fin 4, c i • P.basis i :=
    basisMatEquiv_apply P.basis P.independent
  have hD_pre : D = eL.symm ⁻¹' (Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
    ext t; constructor
    · rintro ⟨c, hc, rfl⟩
      rw [Set.mem_preimage, ← heL_apply c, eL.symm_apply_apply]
      exact fun i _ => hc i
    · intro ht
      exact ⟨eL.symm t, fun i => ht i (Set.mem_univ i), by rw [← heL_apply, eL.apply_symm_apply]⟩
  have hD_meas : MeasurableSet D := by
    rw [hD_pre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage eL.symm.continuous.measurable
  have hD_pos : volume D ≠ 0 := by
    let U : Set E4 := eL.symm ⁻¹' (Set.univ.pi fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1)
    have hU_open : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage eL.symm.continuous
    have hU_ne : U.Nonempty := ⟨eL (fun _ => (1 / 2 : ℝ)), by
      simp only [U, Set.mem_preimage, eL.symm_apply_apply, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
      intro _; constructor <;> norm_num⟩
    have hU_sub : U ⊆ D := by
      rw [hD_pre]; intro t ht i hi
      exact Set.Ioo_subset_Ico_self (ht i hi)
    exact (lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)).ne'
  have hlaw_fin : IsFiniteMeasure P.law := by
    unfold Presentation.law
    exact ⟨by
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hD_pos hD_fin]
      exact ENNReal.one_lt_top⟩
  -- On D, population (X.translate t) equals the finite sum over S = X.window (R + 3) of indicator(originCube)(X.pos i + t)!
  let S : Finset X.Site := X.window (R + 3)
  have hpop_eq : ∀ t ∈ D, (Config.population (X.translate t) : ℝ) =
      ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t) := by
    intro t ht
    have hsub : {i : X.Site | X.pos i + t ∈ originCube} =
        ((S.filter fun i => X.pos i + t ∈ originCube) : Set X.Site) := by
      ext i
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, S, ConfigD.mem_window, iff_and_self]
      intro hmem
      have hsq : ‖X.pos i + t‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin 4, ‖(X.pos i + t) r‖ ^ 2 ≤ ∑ _r : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hmem r).1]; nlinarith [(hmem r).1, (hmem r).2]
          _ = 4 := by norm_num
      have h2 : ‖X.pos i + t‖ ≤ 2 := by nlinarith [norm_nonneg (X.pos i + t)]
      calc ‖X.pos i‖ = ‖(X.pos i + t) - t‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
        _ ≤ 2 + R := add_le_add h2 (hR t ht)
        _ < R + 3 := by linarith
    change ({i : X.Site | X.pos i + t ∈ originCube}.ncard : ℝ) = _
    rw [hsub, Set.ncard_coe_finset, Finset.sum_indicator_eq_sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have horig_meas : MeasurableSet originCube := by
    have heq : originCube = (WithLp.ofLp : E4 → Fin 4 → ℝ) ⁻¹' (Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext x; simp [originCube, Set.mem_pi]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable
  let f_pop : E4 → ℝ := fun t => ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t)
  have hf_meas : Measurable f_pop := Finset.measurable_sum S fun i _ =>
    (measurable_const.indicator horig_meas).comp (measurable_const.add measurable_id)
  let g_def : E4 → ℝ := fun t => if Config.Good (X.translate t) θ then 0 else 1 + f_pop t ^ 2
  have hg_meas : Measurable g_def :=
    Measurable.ite (open_good X θ).measurableSet measurable_const (measurable_const.add (hf_meas.pow_const 2))
  have hae : (fun t => Config.defect (X.translate t) θ) =ᵐ[P.law] g_def := by
    have hlaw_ae : ∀ᵐ t ∂P.law, t ∈ D := by
      rw [ae_iff, Presentation.law, smul_apply, smul_eq_mul,
        show {a : E4 | ¬ a ∈ D} = Dᶜ from rfl, Measure.restrict_apply hD_meas.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hlaw_ae] with t ht
    simp only [Config.defect, g_def, f_pop, hpop_eq t ht]
  have hg_bound : ∀ t : E4, ‖g_def t‖ ≤ 1 + (S.card : ℝ) ^ 2 := fun t => by
    have hf_nn : 0 ≤ f_pop t := Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hf_le : f_pop t ≤ (S.card : ℝ) := by
      calc f_pop t ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              by_cases h : X.pos i + t ∈ originCube <;> simp [h]
        _ = (S.card : ℝ) := by simp
    dsimp only [g_def]
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  exact (Integrable.of_bound hg_meas.aestronglyMeasurable (1 + (S.card : ℝ) ^ 2)
    (Eventually.of_forall hg_bound)).congr hae.symm

theorem strain_nonneg {X : Config} (P : Presentation X) (θ : ℝ) : 0 ≤ P.strain θ := by
  unfold Presentation.strain Presentation.mean
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun t => ?_)
  dsimp only [Config.strain]
  split_ifs
  · refine mul_nonneg (by norm_num) (tsum_nonneg fun i => ?_)
    split_ifs
    · apply Real.sSup_nonneg
      rintro s ⟨F, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rfl
  · rfl

theorem remainder_nonneg {θ : ℝ} (hG : Input309G θ) {X : Config} (P : Presentation X)
    (hHD : X.HalfDensity) {T : ℝ} (hT : T₀ ≤ T) : 0 ≤ P.remainder T :=
  (hG.residual_expansion X P hHD T hT).nonneg fun ξ =>
    mul_nonneg (mul_nonneg (by norm_num) (hG.residual_nonneg T hT _ (sq_nonneg _))) (sq_nonneg _)

/-! ### 2. Countable unit-ball probe family and Parseval decay -/

/-- Countable family of compactly supported Schwartz probes in `B₁(0)`:
index `0` is the positive probe `φ₀`; index `m + 1` is a radial cutoff equal to `1` on
`B_{1 - 2/(m+4)}(0)` and supported in `B_{1 - 1/(m+4)}(0)`. -/
def unitBallProbe (φ₀ : 𝓢(E4, ℂ)) : ℕ → 𝓢(E4, ℂ)
  | 0 => φ₀
  | m + 1 => bumpAt (0 : E4) (r₁ := 1 - 2 / ((m : ℝ) + 4)) (r₂ := 1 - 1 / ((m : ℝ) + 4))
      (by have hpos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
          rw [sub_pos, div_lt_one hpos]; linarith)
      (by have hpos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
          linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hpos])

theorem unitBallProbe_support_radius {φ₀ : 𝓢(E4, ℂ)}
    (hφ₀_supp : tsupport (φ₀ : E4 → ℂ) ⊆ Metric.ball (0 : E4) (1 / 40)) (m : ℕ) :
    tsupport (unitBallProbe φ₀ m : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (1 - 1 / ((m : ℝ) + 4)) := by
  cases m with
  | zero =>
    exact hφ₀_supp.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  | succ m =>
    simp only [unitBallProbe]
    exact (bumpAt_tsupport_subset 0 _ _).trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by
        have h1 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
        have hle : 1 / ((m : ℝ) + 1 + 4) ≤ 1 / ((m : ℝ) + 4) := one_div_le_one_div_of_le h1 (by linarith)
        push_cast; linarith)))

theorem unitBallProbe_hasCompactSupport {φ₀ : 𝓢(E4, ℂ)}
    (hφ₀_comp : HasCompactSupport (φ₀ : E4 → ℂ)) (m : ℕ) :
    HasCompactSupport (unitBallProbe φ₀ m : E4 → ℂ) := by
  cases m with
  | zero => exact hφ₀_comp
  | succ m => simp only [unitBallProbe]; exact bumpAt_hasCompactSupport 0 _ _

theorem unitBallProbe_covers (φ₀ : 𝓢(E4, ℂ)) {f : 𝓢(E4, ℂ)}
    (hfc : HasCompactSupport (f : E4 → ℂ)) (hfs : tsupport (f : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1) :
    ∃ m : ℕ, (∀ ξ : E4, unitBallProbe φ₀ (m + 1) (-ξ) * f ξ = f ξ) ∧
      unitBallProbe φ₀ (m + 1) 0 = 1 := by
  -- Compact tsupport f ⊆ B₁(0) has maximum norm < 1!
  have hex_r : ∃ r : ℝ, r < 1 ∧ ∀ ξ ∈ tsupport (f : E4 → ℂ), ‖ξ‖ ≤ r := by
    by_cases hemp : (tsupport (f : E4 → ℂ)).Nonempty
    · obtain ⟨ξ₀, hξ₀, hmax⟩ := hfc.exists_isMaxOn hemp continuous_norm.continuousOn
      have hlt : ‖ξ₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hfs hξ₀
      exact ⟨‖ξ₀‖, hlt, fun ξ hξ => hmax hξ⟩
    · exact ⟨0, one_pos, fun ξ hξ => absurd ⟨ξ, hξ⟩ hemp⟩
  obtain ⟨r, hr1, hr⟩ := hex_r
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (1 - r))
  refine ⟨m, fun ξ => ?_, ?_⟩
  · by_cases hξ : ξ ∈ tsupport (f : E4 → ℂ)
    · have hnorm : ‖-ξ‖ ≤ 1 - 2 / ((m : ℝ) + 4) := by
        rw [norm_neg]
        have h1 : 2 / ((m : ℝ) + 4) < 1 - r := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ (by linarith : 0 < 1 - r)).mp hm
          nlinarith
        linarith [hr ξ hξ]
      rw [unitBallProbe, bumpAt_eq_one 0 _ _ (by simpa [dist_zero_right] using hnorm), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]
  · rw [unitBallProbe, bumpAt_eq_one 0 _ _ (by
      rw [dist_self]
      have : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      rw [sub_nonneg, div_le_one this]; linarith)]

/-- Parseval exponential-decay bound: for any compactly supported `φ : 𝓢(E4, ℂ)` with
`tsupport φ ⊆ closedBall 0 r` (`0 ≤ r < 1`) and any `η > 0`, for sufficiently large `T ≥ T₀`,
`∫ t, discrepancyError φ (W.translate t) ∂P.law ≤ η * P.remainder T` uniformly over all
periodic half-density `(W, P)`. -/
theorem parseval_le_eta_remainder {θ : ℝ} (hG : Input309G θ)
    (φ : 𝓢(E4, ℂ)) (hφ_comp : HasCompactSupport (φ : E4 → ℂ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hφ_supp : tsupport (φ : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) r)
    {η : ℝ} (hη : 0 < η) :
    ∃ T_cut : ℝ, T₀ ≤ T_cut ∧
      ∀ T ≥ T_cut, ∀ (W : Config) (P : Presentation W), W.HalfDensity →
        (∫ t, discrepancyError φ (W.translate t) ∂P.law) ≤ η * P.remainder T := by
  obtain ⟨B, hB⟩ := φ.decay' 0 0
  let M : ℝ := (max B 0) ^ 2 + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hφ_le : ∀ ξ : E4, ‖φ ξ‖ ^ 2 ≤ M := fun ξ => by
    have h1 : ‖φ ξ‖ ≤ max B 0 := by
      have := hB ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    dsimp only [M]; nlinarith [norm_nonneg (φ ξ)]
  obtain ⟨c₁, c₂, T₂, hc₁, hc₂, hT₂, hgrow⟩ := hG.residual_growth (r ^ 2) (sq_nonneg r) (by nlinarith)
  have hsw_nn : 0 ≤ spatialWeight := integral_nonneg fun _ => by positivity
  -- Choose T_cut ≥ T₂ so (spatialWeight / 4) * M ≤ η * (1/2) * c₁ * exp (c₂ * T_cut)
  let A : ℝ := (spatialWeight * M + 1) / (2 * η * c₁)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let T_cut : ℝ := max T₂ (Real.log A / c₂ + 1)
  refine ⟨T_cut, hT₂.trans (le_max_left _ _), fun T hT W P hHD => ?_⟩
  have hT_T₂ : T₂ ≤ T := (le_max_left _ _).trans hT
  have hT_T₀ : T₀ ≤ T := hT₂.trans hT_T₂
  have hexp_ge : A ≤ Real.exp (c₂ * T) := by
    have h1 : Real.log A ≤ c₂ * T := by
      have := (le_max_right T₂ (Real.log A / c₂ + 1)).trans hT
      have h2 := mul_le_mul_of_nonneg_left this hc₂.le
      rw [mul_add, mul_div_cancel₀ _ hc₂.ne'] at h2
      linarith
    calc A = Real.exp (Real.log A) := (Real.exp_log hA_pos).symm
      _ ≤ Real.exp (c₂ * T) := Real.exp_le_exp.mpr h1
  have hcoef : spatialWeight / 4 * M ≤ η * ((1 / 2 : ℝ) * (c₁ * Real.exp (c₂ * T))) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 2 * η * c₁)
    dsimp only [A] at h1
    rw [mul_div_cancel₀ _ (by positivity : 2 * η * c₁ ≠ 0)] at h1
    linarith
  have hpars := (hG.periodic_parseval W P hHD φ hφ_comp).2
  have hrem := (hG.residual_expansion W P hHD T hT_T₀).mul_left η
  refine hasSum_le (fun ξ => ?_) hpars hrem
  by_cases hmem : ξ.val ∈ Metric.closedBall (0 : E4) r
  · have hnorm_sq : ‖ξ.val‖ ^ 2 ≤ r ^ 2 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact pow_le_pow_left₀ (norm_nonneg _) hmem 2
    have hres := hgrow T hT_T₂ (‖ξ.val‖ ^ 2) (sq_nonneg _) hnorm_sq
    calc
      (spatialWeight / 4 * ‖φ ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2
          ≤ (spatialWeight / 4 * M) * ‖P.amplitude ξ.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ_le ξ.val)
          (div_nonneg hsw_nn (by norm_num : (0 : ℝ) ≤ 4))) (sq_nonneg _)
      _ ≤ (η * ((1 / 2 : ℝ) * (c₁ * Real.exp (c₂ * T)))) * ‖P.amplitude ξ.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ ≤ η * ((1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2) := by
        rw [mul_assoc η]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hres (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg _)) hη.le
  · have hzero : φ ξ.val = 0 := image_eq_zero_of_notMem_tsupport fun hm => hmem (hφ_supp hm)
    rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
    exact mul_nonneg hη.le (mul_nonneg (mul_nonneg (by norm_num) (hG.residual_nonneg T hT_T₀ _ (sq_nonneg _))) (sq_nonneg _))

/-! ### 3. Theorem 2: High-density Gaussian optimality under relaxed annular spacing -/

set_option maxHeartbeats 400000 in
/-- **Theorem 2 (`theorem2_relaxed_annulus_optimality`):**
Fix `0 < β < 1`. Given companion inputs 309-K and 309-G, there exist `ε, a_* > 0` such that
every `ε`-displacement `X` of a translation-bounded half-density configuration `Y` with
`RelaxedAnnular Y β ε` satisfies `Comparison X a` for all `0 < a ≤ a_*`. -/
theorem theorem2_relaxed_annulus_optimality
    (hK : Input309K_LinesProjection) {θ : ℝ} (hG : Input309G θ)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ε aStar : ℝ, 0 < ε ∧ 0 < aStar ∧
      ∀ (Y X : Config),
        Y.TranslationBounded → Y.HalfDensity → RelaxedAnnular Y β ε → Y.Displaced X ε →
        ∀ a : ℝ, 0 < a → a ≤ aStar → Comparison X a := by
  -- Set up positive probe φ₀, population bound K₁, and countable unit-ball probes
  obtain ⟨φ₀, c_p, hc_p, hφ₀_comp, hφ₀_supp, hφ₀_nn, hφ₀_lo⟩ := exists_positive_probe
  obtain ⟨K_p, hK_p, hprobe⟩ := probe_count_general hc_p (fun x => (hφ₀_nn x).2) hφ₀_lo
  obtain ⟨C_p, hC_p, hpoly_W⟩ := window_poly_bound_of_probe hK_p hprobe
  obtain ⟨c₀, C₀, T₁, hc₀, hC₀, hT₁, hsigned⟩ := hG.signed_estimate
  let K₁ : ℝ := K_p * 2 ^ 8 + 1
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hpop_bound : ∀ W : Config, W.TranslationBounded →
      1 + (Config.population W : ℝ) ^ 2 ≤ K₁ * (1 + discrepancyError φ₀ W) := fun W hTB => by
    have h1 := hprobe W hTB 0
    rw [neg_zero] at h1
    simp only [norm_zero, add_zero] at h1
    have htr : W.translate 0 = W := by
      cases W; simp [ConfigD.translate]
    rw [htr] at h1
    have h2 : (Config.population W : ℝ) ≤ ((W.window 3).card : ℝ) := by exact_mod_cast population_le_window_three W
    have h3 : (Config.population W : ℝ) ^ 2 ≤ ((W.window 3).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    have herr : 0 ≤ discrepancyError φ₀ W := integral_nonneg fun _ => by positivity
    dsimp only [K₁]; nlinarith
  let φ : ℕ → 𝓢(E4, ℂ) := unitBallProbe φ₀
  -- For each j : ℕ, choose T_thr(j) ≥ max T₁ T₀ so Parseval bounds ALL probes m ≤ j by 1 / (4 K₁ C₀ (j+2)³)
  have hex_T : ∀ j : ℕ, ∃ T_j : ℝ, T₁ ≤ T_j ∧
      ∀ T ≥ T_j, ∀ m ≤ j, ∀ (W : Config) (P : Presentation W), W.HalfDensity →
        (∫ t, discrepancyError (φ m) (W.translate t) ∂P.law) ≤
          (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder T := by
    intro j
    have hper : ∀ m : ℕ, ∃ Tm : ℝ, T₀ ≤ Tm ∧
        ∀ T ≥ Tm, ∀ (W : Config) (P : Presentation W), W.HalfDensity →
          (∫ t, discrepancyError (φ m) (W.translate t) ∂P.law) ≤
            (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder T := fun m =>
      parseval_le_eta_remainder hG (φ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)
        (by have hpos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
            rw [sub_nonneg, div_le_one hpos]; linarith)
        (by have hpos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
            linarith [one_div_pos.mpr hpos])
        (unitBallProbe_support_radius hφ₀_supp m) (by positivity)
    let T_j : ℝ := max T₁ ((Finset.range (j + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
      fun m => (hper m).choose)
    refine ⟨T_j, le_max_left _ _, fun T hT m hmj W P hHD => ?_⟩
    have hle : (hper m).choose ≤ T :=
      (Finset.le_sup' (f := fun m => (hper m).choose) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj))).trans
        ((le_max_right _ _).trans hT)
    exact (hper m).choose_spec.2 T hle W P hHD
  -- Proof by contradiction!
  by_contra hfail; push Not at hfail
  -- For each j : ℕ, extract counterexample (Y_j, X_j, a_j) at ε_j = 1/(j+1), aStar_j = π² / (T_j + 1)!
  have hex_ce : ∀ j : ℕ, ∃ (Y X : Config) (a : ℝ),
      Y.TranslationBounded ∧ Y.HalfDensity ∧ RelaxedAnnular Y β (1 / ((j : ℝ) + 1)) ∧
      Y.Displaced X (1 / ((j : ℝ) + 1)) ∧ 0 < a ∧ (hex_T j).choose ≤ scale a ∧ Counterexample X a := by
    intro j
    let ε_j : ℝ := 1 / ((j : ℝ) + 1)
    let T_j : ℝ := (hex_T j).choose
    have hT_j_pos : 0 < T_j := lt_of_lt_of_le (by
      have h200 : (200 : ℝ) ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
      linarith [(hex_T j).choose_spec.1]) (le_refl T_j)
    let a_j : ℝ := Real.pi ^ 2 / T_j
    obtain ⟨Y, X, hYTB, hYHD, hYRA, hYX, a, ha0, ha_le, hnotC⟩ :=
      hfail ε_j a_j (by positivity) (by positivity)
    have hTa : T_j ≤ scale a := by
      unfold scale
      rw [le_div_iff₀ ha0]
      have := mul_le_mul_of_nonneg_left ha_le hT_j_pos.le
      dsimp only [a_j] at this
      rwa [mul_div_cancel₀ _ hT_j_pos.ne'] at this
    have hCE : Counterexample X a := by
      unfold Comparison at hnotC
      rw [hG.checkerboard_energy a ha0] at hnotC
      by_cases hlt : X.energy a < reference a
      · exact Or.inl hlt
      · push Not at hlt
        right
        have hnot_eq : ¬ (X.Periodic → X.energy a = reference a → X.Rigid) := fun h => hnotC ⟨rfl, hlt, h⟩
        push Not at hnot_eq
        exact hnot_eq
    exact ⟨Y, X, a, hYTB, hYHD, hYRA, hYX, ha0, hTa, hCE⟩
  choose Y X a hY_TB hY_HD hY_RA hYX ha_pos hTa hCE using hex_ce
  -- For each j : ℕ, extract the bad nonexceptional translate W'_j and matching v_j via collar + select_translation!
  have hex_sel : ∀ j : ℕ, ∃ (W' : Config) (v : E4) (d R : ℝ) (M_Y : ℕ),
      W'.TranslationBounded ∧ (∀ t : E4, (((Y j).translate t).window 1).card ≤ M_Y) ∧
      R = 10 * ((j : ℝ) + (M_Y : ℝ) + 1) ∧
      0 < d ∧ |d - 1| ≤ 1 / ((j : ℝ) + 1) ∧
      ¬ Config.Good W' θ ∧
      (∀ m ≤ j, discrepancyError (φ m) W' < 1 / ((j : ℝ) + 1)) ∧
      LocalCopy ((X j).translate v) W' d R := by
    intro j
    obtain ⟨M_Y, hMY⟩ := hY_TB j
    let R_j : ℝ := 10 * ((j : ℝ) + (M_Y : ℝ) + 1)
    let δ_j : ℝ := min (1 / ((j : ℝ) + 1)) (1 / (4 * K₁ * C₀ * ((j : ℝ) + 1)))
    have hX_HD : (X j).HalfDensity := displaced_halfDensity (hYX j) (hY_HD j)
    have hT0_le : T₀ ≤ scale (a j) := hT₁.trans ((hex_T j).choose_spec.1.trans (hTa j))
    obtain ⟨W, P, q, d, gain, hW_HD, hgain0, hgain_rig, hbetter, hd0, hd1, hq0, hq_int, hq_mean, hcopy⟩ :=
      hG.collar (X j) (a j) hX_HD (ha_pos j) hT0_le (hCE j) R_j δ_j (by positivity) (by positivity)
    have hT1_le : T₁ ≤ scale (a j) := (hex_T j).choose_spec.1.trans (hTa j)
    have ⟨hsig_ineq, hrig_zero⟩ := hsigned (scale (a j)) hT1_le W P hW_HD
    have hS0 : 0 ≤ P.strain θ := strain_nonneg P θ
    have hJ0 : 0 ≤ P.remainder (scale (a j)) := remainder_nonneg hG P hW_HD hT0_le
    obtain ⟨hb_pos, _, hJ_le, hgain_le⟩ := positive_bad_mass hc₀ hC₀ hS0 hJ0 hgain0 hsig_ineq hbetter
      (fun hb0 hs0 => hgain_rig (hrig_zero hb0 hs0))
    let e_fun : E4 → ℝ := fun t => ∑ m ∈ Finset.range (j + 1), discrepancyError (φ m) (W.translate t)
    have he_nn : ∀ t, 0 ≤ e_fun t := fun t => Finset.sum_nonneg fun m _ => integral_nonneg fun _ => by positivity
    have he_int : Integrable e_fun P.law :=
      integrable_finsetSum _ fun m _ => (hG.periodic_parseval W P hW_HD (φ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).1
    have he_mean : ∫ t, e_fun t ∂P.law ≤ (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 2)) * P.remainder (scale (a j)) := by
      dsimp only [e_fun]
      rw [integral_finsetSum _ fun m _ => (hG.periodic_parseval W P hW_HD (φ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).1]
      have hterm : ∀ m ∈ Finset.range (j + 1),
          (∫ t, discrepancyError (φ m) (W.translate t) ∂P.law) ≤
            (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder (scale (a j)) := fun m hm =>
        (hex_T j).choose_spec.2 (scale (a j)) (hTa j) m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) W P hW_HD
      calc
        _ ≤ ∑ _m ∈ Finset.range (j + 1), (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder (scale (a j)) :=
          Finset.sum_le_sum hterm
        _ = ((j : ℝ) + 1) * ((1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder (scale (a j))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ((j : ℝ) + 2) * ((1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 3)) * P.remainder (scale (a j))) := by
          gcongr; linarith
        _ = (1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 2)) * P.remainder (scale (a j)) := by
          have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hK₁_pos.ne', hC₀.ne', hj2]
    have hsmall : K₁ * ((∫ t, q t ∂P.law) + (1 + (1 / ((j : ℝ) + 1))⁻¹) * (∫ t, e_fun t ∂P.law)) < P.badMass θ := by
      have h1 : K₁ * (∫ t, q t ∂P.law) ≤ (1 / 4) * P.badMass θ := by
        have hq1 : ∫ t, q t ∂P.law ≤ (1 / (4 * K₁ * C₀ * ((j : ℝ) + 1))) * gain :=
          hq_mean.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hgain0)
        have hq2 : (1 / (4 * K₁ * C₀ * ((j : ℝ) + 1))) * gain ≤ (1 / (4 * K₁ * C₀)) * (C₀ * P.badMass θ) := by
          have hinv : 1 / (4 * K₁ * C₀ * ((j : ℝ) + 1)) ≤ 1 / (4 * K₁ * C₀) :=
            one_div_le_one_div_of_le (by positivity)
              (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
          exact (mul_le_mul_of_nonneg_right hinv hgain0).trans (mul_le_mul_of_nonneg_left hgain_le (by positivity))
        have hq3 : K₁ * ((1 / (4 * K₁ * C₀)) * (C₀ * P.badMass θ)) = (1 / 4) * P.badMass θ := by
          field_simp [hK₁_pos.ne', hC₀.ne']
        nlinarith only [hq1, hq2, hq3, hK₁_pos]
      have h2 : K₁ * ((1 + (1 / ((j : ℝ) + 1))⁻¹) * (∫ t, e_fun t ∂P.law)) ≤ (1 / 4) * P.badMass θ := by
        have hinv : 1 + (1 / ((j : ℝ) + 1))⁻¹ = (j : ℝ) + 2 := by rw [one_div, inv_inv]; ring
        rw [hinv]
        have he1 : ((j : ℝ) + 2) * (∫ t, e_fun t ∂P.law) ≤
            ((j : ℝ) + 2) * ((1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 2)) * (C₀ * P.badMass θ)) :=
          mul_le_mul_of_nonneg_left (he_mean.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))) (by positivity)
        have he2 : K₁ * (((j : ℝ) + 2) * ((1 / (4 * K₁ * C₀ * ((j : ℝ) + 2) ^ 2)) * (C₀ * P.badMass θ))) =
            (1 / (4 * ((j : ℝ) + 2))) * P.badMass θ := by
          have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hK₁_pos.ne', hC₀.ne', hj2]
        have he3 : (1 / (4 * ((j : ℝ) + 2))) * P.badMass θ ≤ (1 / 4) * P.badMass θ := by
          refine mul_le_mul_of_nonneg_right ?_ hb_pos.le
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) j])
        nlinarith only [he1, he2, he3, hK₁_pos]
      linarith only [h1, h2, hb_pos]
    have hW_TB : W.TranslationBounded := presentation_translationBounded P
    have hb_pt : ∀ t : E4, 1 + (Config.population (W.translate t) : ℝ) ^ 2 ≤ K₁ * (1 + e_fun t) := fun t => by
      have h1 := hpop_bound (W.translate t) (hW_TB.translate t)
      have hle : discrepancyError φ₀ (W.translate t) ≤ e_fun t := by
        change discrepancyError (φ 0) (W.translate t) ≤ ∑ m ∈ Finset.range (j + 1), discrepancyError (φ m) (W.translate t)
        exact Finset.single_le_sum (f := fun m => discrepancyError (φ m) (W.translate t))
          (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos j))
      nlinarith only [h1, hle, hK₁_pos]
    obtain ⟨t, hbad, hqt, het⟩ := select_translation P hK₁_pos (by positivity : 0 < 1 / ((j : ℝ) + 1))
      he_nn hq0 (defect_integrable_of_presentation P θ) he_int hq_int hb_pt hsmall
    obtain ⟨v, hv_copy⟩ := hcopy t hqt
    refine ⟨W.translate t, v, d, R_j, M_Y, hW_TB.translate t, hMY, rfl, hd0,
      hd1.trans (min_le_left _ _), hbad, fun m hmj => ?_, hv_copy⟩
    have hle : discrepancyError (φ m) (W.translate t) ≤ e_fun t :=
      Finset.single_le_sum (f := fun m => discrepancyError (φ m) (W.translate t))
        (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmj))
    exact hle.trans_lt het
  choose W' v d R M_Y hW'_TB hMY hR_eq hd_pos hd_close hW'_bad hW'_err hcopy using hex_sel
  -- Uniform polynomial window bound on W' j
  have hW'_poly : ∀ j r : ℕ, (((W' j).window r).card : ℝ) ≤ C_p * (1 + (r : ℝ)) ^ 8 := fun j r =>
    hpoly_W (W' j) (hW'_TB j) ((hW'_err j 0 (Nat.zero_le j)).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))) r
  -- Pass to a vaguely convergent subsequence W' ∘ s → Z
  have hW'_unif : ∀ r : ℕ, ∃ N : ℕ, ∀ j : ℕ, ((W' j).window (r : ℝ)).card ≤ N := fun r => by
    obtain ⟨N, hN⟩ := exists_nat_gt (C_p * (1 + (r : ℝ)) ^ 8)
    exact ⟨N, fun j => by exact_mod_cast (hW'_poly j r).trans hN.le⟩
  obtain ⟨s, Z, hs_mono, hW_vague⟩ := vague_compact_counting hW'_unif
  have hs_tend : Tendsto s atTop atTop := hs_mono.tendsto_atTop
  -- Translate X' k := (X (s k)).translate (v (s k)), Y' k := (Y (s k)).translate (v (s k))
  let X' : ℕ → Config := fun k => (X (s k)).translate (v (s k))
  let Y' : ℕ → Config := fun k => (Y (s k)).translate (v (s k))
  have hd_tend : Tendsto (fun k => d (s k)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs_tend
    filter_upwards [h0.eventually (gt_mem_nhds hη)] with k hk
    rw [Real.dist_eq]; exact (hd_close (s k)).trans_lt hk
  have hR_tend : Tendsto (fun k => R (s k)) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [hs_tend.eventually (eventually_ge_atTop N)] with k hk
    rw [hR_eq (s k)]
    have : (N : ℝ) ≤ (s k : ℝ) := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) (M_Y (s k))]
  have hX_vague : ConfigD.Vague X' Z := undo_dilation hW_vague hd_tend hR_tend fun k => hcopy (s k)
  have hY_vague : ConfigD.Vague Y' Z := by
    have hε0 : Tendsto (fun k : ℕ => 1 / ((s k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs_tend
    refine vague_displaced hX_vague hε0 fun k => ?_
    obtain ⟨e, he⟩ := hYX (s k)
    refine ⟨e, fun i => ?_⟩
    change dist ((Y (s k)).pos i + v (s k)) ((X (s k)).pos (e i) + v (s k)) ≤ 1 / ((s k : ℝ) + 1)
    rw [dist_add_right]; exact he i
  -- Uniform polynomial window bound on Y' k (for ALL k, r : ℕ, via collar radius R_j = 10(j + M_Y + 1)!)
  let C_Y : ℝ := max (C_p * 4 ^ 8) (5 ^ 4)
  have hC_Y : 0 < C_Y := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hY_poly : ∀ k r : ℕ, (((Y' k).window r).card : ℝ) ≤ C_Y * (1 + (r : ℝ)) ^ 8 := by
    intro k r
    let j := s k
    by_cases hsmall : (r : ℝ) ≤ R j / 4
    · -- Inside the collar: transfer from W' j via LocalCopy and displacement ≤ 1!
      have hd_le2 : d j ≤ 2 := by
        have := (abs_le.mp (hd_close j)).2
        have hinv : 1 / ((j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      -- Every site of Y' k in B_r(0) maps to a site of X' k in B_{r+1}(0), whose d j-dilation lies in B_{2(r+1)}(0)
      have hcard_YX : ((Y' k).window (r : ℝ)).card ≤ ((X' k).window ((r : ℝ) + 1)).card := by
        obtain ⟨e, he⟩ := hYX j
        have hsub : ((Y' k).window (r : ℝ)).map e.toEmbedding ⊆ (X' k).window ((r : ℝ) + 1) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          have hi' : ‖(Y' k).pos i‖ < (r : ℝ) := (Set.Finite.mem_toFinset ((Y' k).finite (r : ℝ))).mp hi
          refine (Set.Finite.mem_toFinset ((X' k).finite ((r : ℝ) + 1))).mpr ?_
          change ‖(X' k).pos (e i)‖ < (r : ℝ) + 1
          have hd_i : dist ((Y' k).pos i) ((X' k).pos (e i)) ≤ 1 := by
            change dist ((Y j).pos i + v j) ((X j).pos (e i) + v j) ≤ 1
            rw [dist_add_right]
            have h1j : 1 / ((j : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
            exact (he i).trans h1j
          have ht : ‖(X' k).pos (e i)‖ ≤ dist ((Y' k).pos i) ((X' k).pos (e i)) + ‖(Y' k).pos i‖ := by
            rw [dist_comm]; simpa [dist_zero_right] using dist_triangle ((X' k).pos (e i)) ((Y' k).pos i) 0
          linarith only [hi', hd_i, ht]
        have hcm : (((Y' k).window (r : ℝ)).map e.toEmbedding).card = ((Y' k).window (r : ℝ)).card :=
          Finset.card_map _
        exact hcm ▸ Finset.card_le_card hsub
      let r1 : ℝ := 2 * ((r : ℝ) + 1)
      have hr1_R : r1 + 1 ≤ R j := by
        have hR10 : (10 : ℝ) ≤ R j := by
          rw [hR_eq j]; linarith only [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (M_Y j)]
        dsimp only [r1]; linarith
      let g : E4 → ℝ := fun x => max 0 (min 1 (r1 + 1 - ‖x‖))
      have hg : Continuous g := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
      have hg0 : ∀ x : E4, r1 + 1 ≤ ‖x‖ → g x = 0 := fun x hx =>
        max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))
      have hg1 : ∀ x : E4, ‖x‖ < r1 → g x = 1 := fun x hx => by
        dsimp only [g]; rw [min_eq_left (by linarith : (1 : ℝ) ≤ r1 + 1 - ‖x‖), max_eq_right zero_le_one]
      have hcard_XW : (((X' k).window ((r : ℝ) + 1)).card : ℝ) ≤ (((W' j).window ((2 * r + 3 : ℕ) : ℝ)).card : ℝ) := by
        have hlhs : (((X' k).window ((r : ℝ) + 1)).card : ℝ) ≤ ∑' i : (X' k).Site, g (d j • (X' k).pos i) := by
          have hfin_s : Summable (fun i : (X' k).Site => g (d j • (X' k).pos i)) := by
            refine summable_of_ne_finset_zero (s := (X' k).window ((r1 + 1) / d j)) fun i hi => ?_
            apply hg0
            have hge : (r1 + 1) / d j ≤ ‖(X' k).pos i‖ := le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h)
            rw [norm_smul, Real.norm_of_nonneg (hd_pos j).le]
            exact (div_le_iff₀ (hd_pos j)).mp hge |>.trans_eq (mul_comm _ _)
          have hle_sum : ∑ i ∈ (X' k).window ((r : ℝ) + 1), g (d j • (X' k).pos i) ≤
              ∑' i : (X' k).Site, g (d j • (X' k).pos i) :=
            hfin_s.sum_le_tsum _ fun _ _ => le_max_left _ _
          have h1 : (((X' k).window ((r : ℝ) + 1)).card : ℝ) = ∑ i ∈ (X' k).window ((r : ℝ) + 1), g (d j • (X' k).pos i) := by
            rw [Finset.sum_congr rfl fun i hi => (hg1 _ (by
              rw [norm_smul, Real.norm_of_nonneg (hd_pos j).le]
              have hlt : ‖(X' k).pos i‖ < (r : ℝ) + 1 := ConfigD.mem_window.mp hi
              dsimp only [r1]; nlinarith [hd_pos j])), Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
        rw [← hcopy j g hg (fun x hx => hg0 x (hr1_R.trans hx))] at hlhs
        have hrhs : ∑' i : (W' j).Site, g ((W' j).pos i) ≤ (((W' j).window ((2 * r + 3 : ℕ) : ℝ)).card : ℝ) := by
          have hr1_eq : r1 + 1 = ((2 * r + 3 : ℕ) : ℝ) := by dsimp only [r1]; push_cast; ring
          rw [tsum_eq_sum (s := (W' j).window ((2 * r + 3 : ℕ) : ℝ)) fun i hi =>
            hg0 _ (by rw [hr1_eq]; exact le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h))]
          calc _ ≤ ∑ _i ∈ (W' j).window ((2 * r + 3 : ℕ) : ℝ), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => max_le zero_le_one (min_le_left _ _)
            _ = _ := by simp
        exact hlhs.trans hrhs
      have h1 : (((Y' k).window (r : ℝ)).card : ℝ) ≤ (((W' j).window ((2 * r + 3 : ℕ) : ℝ)).card : ℝ) :=
        (Nat.cast_le.mpr hcard_YX).trans hcard_XW
      have h2 := hW'_poly j (2 * r + 3)
      have h3 : (1 + ((2 * r + 3 : ℕ) : ℝ)) ^ 8 ≤ (4 * (1 + (r : ℝ))) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 8
      calc
        (((Y' k).window (r : ℝ)).card : ℝ) ≤ C_p * (4 * (1 + (r : ℝ))) ^ 8 :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hC_p.le)
        _ = (C_p * 4 ^ 8) * (1 + (r : ℝ)) ^ 8 := by rw [mul_pow]; ring
        _ ≤ C_Y * (1 + (r : ℝ)) ^ 8 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · -- Outside the collar: r > R j / 4 ≥ 2.5 * M_Y j, so M_Y j ≤ r! Cover B_r(0) by (4r + 1)^4 unit balls!
      push Not at hsmall
      have hMY_le : (M_Y j : ℝ) ≤ (r : ℝ) := by
        rw [hR_eq j] at hsmall; linarith only [hsmall, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (M_Y j)]
      let G : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ))
      have hcov : (Y' k).window (r : ℝ) ⊆ G.biUnion fun z => ((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).window 1 := by
        intro i hi
        have hlt : ‖(Y' k).pos i‖ < (r : ℝ) := ConfigD.mem_window.mp hi
        let z : Fin 4 → ℤ := fun a => ⌊2 * (Y' k).pos i a⌋
        refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr ?_
          have ha : |(Y' k).pos i a| < (r : ℝ) := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ((Y' k).pos i) a).trans_lt hlt
          have hfl1 : (z a : ℝ) ≤ 2 * (Y' k).pos i a := Int.floor_le _
          have hfl2 : 2 * (Y' k).pos i a < (z a : ℝ) + 1 := Int.lt_floor_add_one _
          have hlo : (-(2 * (r : ℤ)) : ℤ) ≤ z a := by
            have h1 : (-(2 * (r : ℤ)) - 1 : ℤ) < z a := by
              exact_mod_cast (by push_cast; linarith [(abs_lt.mp ha).1] : ((-(2 * (r : ℤ)) - 1 : ℤ) : ℝ) < (z a : ℝ))
            omega
          have hhi : z a ≤ 2 * (r : ℤ) := (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [(abs_lt.mp ha).2])
          exact ⟨hlo, hhi⟩
        · refine (Set.Finite.mem_toFinset (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).finite 1)).mpr ?_
          change ‖(Y' k).pos i + -(1 / 2 : ℝ) • intVec z‖ < 1
          have hsq_lt : ‖(Y' k).pos i + -(1 / 2 : ℝ) • intVec z‖ ^ 2 < 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hlt_a : ∀ a : Fin 4, ‖((Y' k).pos i + -(1 / 2 : ℝ) • intVec z) a‖ ^ 2 < 1 / 4 := fun a => by
              have hfl1 : (z a : ℝ) ≤ 2 * (Y' k).pos i a := Int.floor_le _
              have hfl2 : 2 * (Y' k).pos i a < (z a : ℝ) + 1 := Int.lt_floor_add_one _
              change ‖(Y' k).pos i a + -(1 / 2 : ℝ) * (z a : ℝ)‖ ^ 2 < 1 / 4
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; nlinarith
            calc ∑ a : Fin 4, ‖((Y' k).pos i + -(1 / 2 : ℝ) • intVec z) a‖ ^ 2
                < ∑ _a : Fin 4, (1 / 4 : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hlt_a a
              _ = 1 := by norm_num
          nlinarith only [hsq_lt, norm_nonneg ((Y' k).pos i + -(1 / 2 : ℝ) • intVec z)]
      have hcard_each : ∀ z ∈ G, (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).window 1).card ≤ M_Y j := fun z _ => by
        have hcard_eq : (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).window 1).card =
            (((Y j).translate (v j + -(1 / 2 : ℝ) • intVec z)).window 1).card := by
          refine Finset.card_bij (fun (i : (Y j).Site) _ => i)
            (fun i hi => by
              have hi' : ‖(Y j).pos i + v j + -(1 / 2 : ℝ) • intVec z‖ < 1 :=
                (Set.Finite.mem_toFinset (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).finite 1)).mp hi
              exact (Set.Finite.mem_toFinset (((Y j).translate (v j + -(1 / 2 : ℝ) • intVec z)).finite 1)).mpr
                (by change ‖(Y j).pos i + (v j + -(1 / 2 : ℝ) • intVec z)‖ < 1; rwa [← add_assoc]))
            (fun _ _ _ _ h => h)
            (fun i hi => ⟨i, by
              have hi' : ‖(Y j).pos i + (v j + -(1 / 2 : ℝ) • intVec z)‖ < 1 :=
                (Set.Finite.mem_toFinset (((Y j).translate (v j + -(1 / 2 : ℝ) • intVec z)).finite 1)).mp hi
              exact (Set.Finite.mem_toFinset (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).finite 1)).mpr
                (by change ‖(Y j).pos i + v j + -(1 / 2 : ℝ) • intVec z‖ < 1; rwa [add_assoc]), rfl⟩)
        rw [hcard_eq]; exact hMY j _
      have hcard_le : (((Y' k).window (r : ℝ)).card : ℝ) ≤ (G.card : ℝ) * (M_Y j : ℝ) := by
        have h1 : ((Y' k).window (r : ℝ)).card ≤ ∑ z ∈ G, (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).window 1).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have h2 : (∑ z ∈ G, (((Y' k).translate (-(1 / 2 : ℝ) • intVec z)).window 1).card) ≤ G.card * M_Y j := by
          simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hcard_each
        exact_mod_cast h1.trans h2
      have hG_card : (G.card : ℝ) ≤ (5 * (1 + (r : ℝ))) ^ 4 := by
        have h1 : G.card = (4 * r + 1) ^ 4 := by
          simp only [G, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Int.card_Icc]
          congr 1; omega
        rw [h1]; push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) r]) 4
      calc
        (((Y' k).window (r : ℝ)).card : ℝ)
            ≤ (5 * (1 + (r : ℝ))) ^ 4 * (1 + (r : ℝ)) :=
          hcard_le.trans (mul_le_mul hG_card (by linarith only [hMY_le]) (Nat.cast_nonneg _) (by positivity))
        _ = 5 ^ 4 * (1 + (r : ℝ)) ^ 5 := by rw [mul_pow]; ring
        _ ≤ 5 ^ 4 * (1 + (r : ℝ)) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) r])
            (by norm_num : 5 ≤ 8)) (by positivity)
        _ ≤ C_Y * (1 + (r : ℝ)) ^ 8 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Window bound on Z (for schwartz_vague_limit)
  let C_lim : ℝ := max (C_p * 2 ^ 8) (C_Y * 2 ^ 8)
  have hC_lim : 0 < C_lim := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hZ_poly : ∀ r : ℕ, ((Z.window r).card : ℝ) ≤ C_lim * (1 + (r : ℝ)) ^ 8 := fun r => by
    apply window_bound_limit hW_vague
    refine Eventually.of_forall fun k => ?_
    have h1 := hW'_poly (s k) (r + 1)
    push_cast at h1 ⊢
    calc
      (((W' (s k)).window ((r : ℝ) + 1)).card : ℝ) ≤ C_p * (2 * (1 + (r : ℝ))) ^ 8 :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 8) hC_p.le)
      _ = (C_p * 2 ^ 8) * (1 + (r : ℝ)) ^ 8 := by rw [mul_pow]; ring
      _ ≤ C_lim * (1 + (r : ℝ)) ^ 8 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- 1) Z.TranslationBounded from bounded_limit_of_probe
  have hZ_TB : Z.TranslationBounded := by
    have he0 : Tendsto (fun k => discrepancyError φ₀ (W' (s k))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => integral_nonneg fun _ => by positivity)
        (fun k => (hW'_err (s k) 0 (Nat.zero_le _)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs_tend
    exact bounded_limit_of_probe hW_vague hK_p hprobe (fun k => hW'_TB (s k)) he0
  -- 2) Z.UnitGap from pairing_le_discrepancy + schwartz_vague_limit on W' ∘ s → Z
  have hZ_Gap : Z.UnitGap := by
    intro f hfc hfs
    obtain ⟨m, hcov, hφ0_1⟩ := unitBallProbe_covers φ₀ hfc hfs
    obtain ⟨C_f, hCf, hpair⟩ := pairing_le_discrepancy (φ (m + 1)) f hcov (Or.inr hφ0_1)
    obtain ⟨hsum, hlim⟩ := schwartz_vague_limit hW_vague hC_lim
      (fun k r => (hW'_poly (s k) r).trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right hC_p.le (by norm_num : (1 : ℝ) ≤ 2 ^ 8)).trans (le_max_left _ _)) (by positivity)))
      hZ_poly (𝓕 f)
    have hdiff0 : Tendsto (fun k => (∑' i : (W' (s k)).Site, (𝓕 f) ((W' (s k)).pos i)) - (1 / 2 : ℂ) * f 0)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq_tend : Tendsto (fun k => C_f * Real.sqrt (1 / ((s k : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs_tend
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h0).const_mul C_f
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsq_tend
      filter_upwards [hs_tend.eventually (eventually_ge_atTop (m + 1))] with k hk
      exact (hpair (W' (s k)) (hW'_TB (s k))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hW'_err (s k) (m + 1) hk).le) hCf)
    have hzero := tendsto_nhds_unique (hlim.sub_const ((1 / 2 : ℂ) * f 0)) hdiff0
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl, ← sub_eq_zero.mp hzero]
    exact hsum.hasSum
  -- 3) AnnularSpaced Z from schwartz_vague_limit on Y' ∘ s → Z + RelaxedAnnular (Y (s k))!
  have hZ_Sp : AnnularSpaced Z := by
    intro ξ₁ h₁ ξ₂ h₂ hne
    by_contra hlt; push Not at hlt
    let η : ℝ := min (min ((1 - β) / 2) (min ((4 / 3 - ‖ξ₁‖) / 2) ((4 / 3 - ‖ξ₂‖) / 2)))
      (min (dist ξ₁ ξ₂ / 4) ((sigmaConst - dist ξ₁ ξ₂) / 4))
    have hη_pos : 0 < η := by
      have hdpos : 0 < dist ξ₁ ξ₂ := dist_pos.mpr hne
      dsimp only [η]
      refine lt_min (lt_min (by linarith) (lt_min (by linarith [h₁.2.2]) (by linarith [h₂.2.2])))
        (lt_min (by linarith) (by linarith))
    have hball1_sub : Metric.ball ξ₁ η ⊆ openAnnulus β := fun ζ hζ => by
      have h1 : dist ζ ξ₁ < (1 - β) / 2 := (Metric.mem_ball.mp hζ).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : dist ζ ξ₁ < (4 / 3 - ‖ξ₁‖) / 2 := (Metric.mem_ball.mp hζ).trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have htri1 : ‖ξ₁‖ - ‖ζ‖ ≤ dist ζ ξ₁ := by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      have htri2 : ‖ζ‖ - ‖ξ₁‖ ≤ dist ζ ξ₁ := by rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      exact ⟨by linarith [h₁.2.1], by linarith [h₁.2.2]⟩
    have hball2_sub : Metric.ball ξ₂ η ⊆ openAnnulus β := fun ζ hζ => by
      have h1 : dist ζ ξ₂ < (1 - β) / 2 := (Metric.mem_ball.mp hζ).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : dist ζ ξ₂ < (4 / 3 - ‖ξ₂‖) / 2 := (Metric.mem_ball.mp hζ).trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htri1 : ‖ξ₂‖ - ‖ζ‖ ≤ dist ζ ξ₂ := by rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      have htri2 : ‖ζ‖ - ‖ξ₂‖ ≤ dist ζ ξ₂ := by rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      exact ⟨by linarith [h₂.2.1], by linarith [h₂.2.2]⟩
    obtain ⟨f₁, hf₁c, hf₁s, hf₁ne⟩ := h₁.1 (Metric.ball ξ₁ η) Metric.isOpen_ball (Metric.mem_ball_self hη_pos)
    obtain ⟨f₂, hf₂c, hf₂s, hf₂ne⟩ := h₂.1 (Metric.ball ξ₂ η) Metric.isOpen_ball (Metric.mem_ball_self hη_pos)
    have hY_poly' : ∀ k r : ℕ, (((Y' k).window r).card : ℝ) ≤ C_lim * (1 + (r : ℝ)) ^ 8 := fun k r =>
      (hY_poly k r).trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right hC_Y.le (by norm_num : (1 : ℝ) ≤ 2 ^ 8)).trans (le_max_right _ _)) (by positivity))
    have hlim1 := (schwartz_vague_limit hY_vague hC_lim hY_poly' hZ_poly (𝓕 f₁)).2
    have hlim2 := (schwartz_vague_limit hY_vague hC_lim hY_poly' hZ_poly (𝓕 f₂)).2
    have hev1 : ∀ᶠ k in atTop, ∑' i : (Y' k).Site, (𝓕 f₁) ((Y' k).pos i) ≠ 0 :=
      hlim1.eventually (isOpen_ne.mem_nhds hf₁ne)
    have hev2 : ∀ᶠ k in atTop, ∑' i : (Y' k).Site, (𝓕 f₂) ((Y' k).pos i) ≠ 0 :=
      hlim2.eventually (isOpen_ne.mem_nhds hf₂ne)
    have hev3 : ∀ᶠ k in atTop, 1 / ((s k : ℝ) + 1) < dist ξ₁ ξ₂ / 2 :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs_tend).eventually
        (gt_mem_nhds (half_pos (dist_pos.mpr hne)))
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hex1 : ∃ ζ₁ ∈ (Y' k).fourierSupport ∩ openAnnulus β, dist ζ₁ ξ₁ < η := by
      by_contra hnone; push Not at hnone
      apply hk1
      apply tsum_fourier_eq_zero_of_disjoint_support ((hY_TB (s k)).translate (v (s k))) f₁ hf₁c
      rw [Set.disjoint_left]; intro ζ hζ hζS
      exact (not_lt.mpr (hnone ζ ⟨hζS, hball1_sub (hf₁s hζ)⟩)) (hf₁s hζ)
    have hex2 : ∃ ζ₂ ∈ (Y' k).fourierSupport ∩ openAnnulus β, dist ζ₂ ξ₂ < η := by
      by_contra hnone; push Not at hnone
      apply hk2
      apply tsum_fourier_eq_zero_of_disjoint_support ((hY_TB (s k)).translate (v (s k))) f₂ hf₂c
      rw [Set.disjoint_left]; intro ζ hζ hζS
      exact (not_lt.mpr (hnone ζ ⟨hζS, hball2_sub (hf₂s hζ)⟩)) (hf₂s hζ)
    obtain ⟨ζ₁, hζ₁, hd1⟩ := hex1
    obtain ⟨ζ₂, hζ₂, hd2⟩ := hex2
    have hRA_k : RelaxedAnnular (Y' k) β (1 / ((s k : ℝ) + 1)) := by
      intro a ha b hb; rw [ConfigD.fourierSupport_translate] at ha hb; exact hY_RA (s k) a ha b hb
    have hη_d : η ≤ dist ξ₁ ξ₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_s : η ≤ (sigmaConst - dist ξ₁ ξ₂) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    rcases hRA_k ζ₁ hζ₁ ζ₂ hζ₂ with hclose | hfar
    · have htri : dist ξ₁ ξ₂ ≤ dist ξ₁ ζ₁ + dist ζ₁ ζ₂ + dist ζ₂ ξ₂ :=
        (dist_triangle ξ₁ ζ₂ ξ₂).trans (add_le_add (dist_triangle ξ₁ ζ₁ ζ₂) le_rfl)
      rw [dist_comm ξ₁ ζ₁] at htri; linarith
    · have htri : dist ζ₁ ζ₂ ≤ dist ζ₁ ξ₁ + dist ξ₁ ξ₂ + dist ξ₂ ζ₂ :=
        (dist_triangle ζ₁ ξ₂ ζ₂).trans (add_le_add (dist_triangle ζ₁ ξ₁ ξ₂) le_rfl)
      rw [dist_comm ξ₂ ζ₂] at htri; linarith
  -- 4) Theorem 1 forces Z.Rigid, contradicting ¬ Config.Good (W' (s k)) θ via good_of_rigid_limit!
  have hZ_rig : Z.Rigid := theorem1_exact_gap_rigidity hK hZ_TB hZ_Gap hZ_Sp
  obtain ⟨k, hk⟩ := (good_of_rigid_limit hW_vague hZ_rig hG.θ_pos).exists
  exact hW'_bad (s k) hk

end AnnularFourierD4.RelaxedAnnulus
