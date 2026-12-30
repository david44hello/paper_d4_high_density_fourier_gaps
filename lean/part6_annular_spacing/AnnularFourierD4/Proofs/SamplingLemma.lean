-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import AnnularFourierD4.Proofs.SamplingMain
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Section 2 Final Assembly: The Sampling Lemma
Version 1.00. Proves the Sampling Lemma of Section 2 via smooth `L²(Ω)` approximation,
the explicit pointwise-inverse operator `Minv`, and Fubini with the band-limited probability
density `ψ`: if `volume.real Ω > q` and each point of `Ω` has at most one partner in `Ω`
separated by a nonzero frequency in `F = supp μ̂ ∩ B_D(0)`, then some nonzero `v ∈ F` is
saturated on `μ`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Sampling

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical Pointwise

/-- Smooth Urysohn cutoff on a compact subset `K` of an open set `Ω ⊆ ℝⁿ`:
exists `ψ : E n → ℝ` smooth (`ContDiff ℝ ∞`), valued in `[0, 1]`, equal to `1` on `K`,
with compact support contained in `Ω`. -/
theorem exists_smooth_cutoff_on_compact {n : ℕ} {K Ω : Set (E n)}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hsub : K ⊆ Ω) :
    ∃ ψ : E n → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) := by
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω := fun x hx =>
    Metric.isOpen_iff.mp hΩ x (hsub hx)
  let cover : (x : K) → Set (E n) := fun x => Metric.ball x.1 ((hloc x.1 x.2).choose / 3)
  obtain ⟨S, hScov⟩ := hK.elim_finite_subcover cover (fun _ => Metric.isOpen_ball) (fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [(hloc x hx).choose_spec.1])⟩)
  let η : (x : K) → E n → ℝ := fun x =>
    let r := (hloc x.1 x.2).choose
    let b : ContDiffBump (0 : ℝ) :=
      { rIn := (r / 3) ^ 2
        rOut := (r / 2) ^ 2
        rIn_pos := pow_pos (by linarith [(hloc x.1 x.2).choose_spec.1]) 2
        rIn_lt_rOut := pow_lt_pow_left₀ (by linarith [(hloc x.1 x.2).choose_spec.1])
          (by linarith [(hloc x.1 x.2).choose_spec.1]) (by norm_num) }
    fun y => b (‖y - x.1‖ ^ 2)
  have hη_smooth : ∀ x : K, ContDiff ℝ ∞ (η x) := fun x => by
    dsimp only [η]
    exact ContDiffBump.contDiff _ |>.comp
      ((Function.hasTemperateGrowth_norm_sq (E n)).1.comp (contDiff_id.sub contDiff_const))
  have hη_bounds : ∀ (x : K) (y : E n), 0 ≤ η x y ∧ η x y ≤ 1 := fun x y => by
    dsimp only [η]; exact ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
  have hη_one : ∀ (x : K) (y : E n), y ∈ cover x → η x y = 1 := fun x y hy => by
    dsimp only [η]
    apply ContDiffBump.one_of_mem_closedBall
    have hlt : ‖y - x.1‖ < (hloc x.1 x.2).choose / 3 := by
      simpa [cover, Metric.mem_ball, dist_eq_norm] using hy
    have hsq : ‖y - x.1‖ ^ 2 ≤ ((hloc x.1 x.2).choose / 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (sq_nonneg (‖y - x.1‖ : ℝ))] using hsq
  have hη_tsupp : ∀ x : K, tsupport (η x) ⊆ Metric.closedBall x.1 ((hloc x.1 x.2).choose / 2) := fun x => by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    simp only [Function.mem_support, ne_eq, η] at hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt; push Not at hgt
    apply hy
    apply ContDiffBump.zero_of_le_dist
    have hsq : ((hloc x.1 x.2).choose / 2) ^ 2 ≤ ‖y - x.1‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [(hloc x.1 x.2).choose_spec.1]) hgt.le 2
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (‖y - x.1‖ : ℝ))] using hsq
  let ψ : E n → ℝ := fun y => 1 - ∏ x ∈ S, (1 - η x y)
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    unfold ψ
    refine contDiff_const.sub ?_
    have hprod_cd : ∀ (T : Finset K), ContDiff ℝ ∞ (fun y : E n => ∏ x ∈ T, (1 - η x y)) := fun T => by
      induction T using Finset.cons_induction with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | cons a s has ih =>
        simp_rw [Finset.prod_cons]
        exact (contDiff_const.sub (hη_smooth a)).mul ih
    exact hprod_cd S
  have hψ_bounds : ∀ y : E n, 0 ≤ ψ y ∧ ψ y ≤ 1 := by
    intro y
    have hprod_nn : 0 ≤ ∏ x ∈ S, (1 - η x y) :=
      Finset.prod_nonneg fun x _ => by linarith [(hη_bounds x y).2]
    have hprod_le1 : ∏ x ∈ S, (1 - η x y) ≤ 1 := by
      have hgen : ∀ (T : Finset K), ∏ x ∈ T, (1 - η x y) ≤ 1 := fun T => by
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.prod_cons]
          have h1 : 0 ≤ 1 - η a y := by linarith [(hη_bounds a y).2]
          have h2 : 1 - η a y ≤ 1 := by linarith [(hη_bounds a y).1]
          have h3 : 0 ≤ ∏ x ∈ s, (1 - η x y) := Finset.prod_nonneg fun x _ => by linarith [(hη_bounds x y).2]
          nlinarith
      exact hgen S
    exact ⟨by dsimp only [ψ]; linarith, by dsimp only [ψ]; linarith⟩
  have hψ_one : ∀ y ∈ K, ψ y = 1 := by
    intro y hy
    have hmem := hScov hy
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨x, hxS, hyx⟩
    have hzero : ∏ z ∈ S, (1 - η z y) = 0 :=
      Finset.prod_eq_zero hxS (by rw [hη_one x y hyx, sub_self])
    simp [ψ, hzero]
  have hψ_supp_sub : tsupport ψ ⊆ ⋃ x ∈ S, Metric.closedBall x.1 ((hloc x.1 x.2).choose / 2) := by
    have hclosed : IsClosed (⋃ x ∈ S, Metric.closedBall x.1 ((hloc x.1 x.2).choose / 2)) :=
      isClosed_biUnion_finset fun x _ => Metric.isClosed_closedBall
    refine closure_minimal (fun y hy => ?_) hclosed
    simp only [Function.mem_support, ne_eq, ψ] at hy
    by_contra hnot
    apply hy
    have hall : ∀ x ∈ S, η x y = 0 := by
      intro x hxS
      have hnx : y ∉ tsupport (η x) := fun hm =>
        hnot (Set.mem_biUnion hxS (hη_tsupp x hm))
      exact image_eq_zero_of_notMem_tsupport hnx
    have hprod1 : ∏ x ∈ S, (1 - η x y) = 1 :=
      Finset.prod_eq_one fun x hxS => by rw [hall x hxS, sub_zero]
    rw [hprod1, sub_self]
  have hψ_comp : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (S.isCompact_biUnion fun x _ => isCompact_closedBall _ _)
      (isClosed_tsupport _) hψ_supp_sub
  have hψ_Ω : tsupport ψ ⊆ Ω := by
    refine hψ_supp_sub.trans ?_
    intro y hy
    simp only [Set.mem_iUnion] at hy
    rcases hy with ⟨x, _, hyx⟩
    exact (hloc x.1 x.2).choose_spec.2
      (Metric.closedBall_subset_ball (by linarith [(hloc x.1 x.2).choose_spec.1]) hyx)
  exact ⟨ψ, hψ_smooth, hψ_comp, hψ_Ω, hψ_bounds, hψ_one⟩

/-- Smooth compactly supported `L²(Ω)` approximation: every bounded measurable `f : E n → ℂ`
supported in a bounded open set `Ω ⊆ B_{D/2}(0)` can be approximated arbitrarily closely in
`L²(volume)` by a Schwartz function `g : 𝓢(E n, ℂ)` with `HasCompactSupport g` and `tsupport g ⊆ Ω`. -/
theorem exists_schwartz_approx_on_open {n : ℕ} {D : ℝ} (hD : 0 < D)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ Metric.ball (0 : E n) (D / 2))
    {f : E n → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hf_bound : ∀ t, ‖f t‖ ≤ Cf) (hf_zero : ∀ t ∉ Ω, f t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E n, ℂ),
      HasCompactSupport (g : E n → ℂ) ∧ tsupport (g : E n → ℂ) ⊆ Ω ∧
      ∫ t : E n, ‖g t - f t‖ ^ 2 ≤ ε ^ 2 := by
  have hΩ_fin : volume Ω ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hΩ_sub)
  have hex_K : ∃ K : Set (E n), IsCompact K ∧ K ⊆ Ω ∧
      Cf ^ 2 * volume.real (Ω \ K) ≤ (ε / 2) ^ 2 := by
    by_cases hemp : Ωᶜ = ∅
    · have hΩu : Ω = Set.univ := Set.compl_empty_iff.mp hemp
      refine ⟨Set.univ, ?_, hΩu ▸ Set.Subset.rfl, by simp [hΩu]; positivity⟩
      exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 (D / 2)) isClosed_univ
        (hΩu ▸ hΩ_sub.trans Metric.ball_subset_closedBall)
    · have hΩc_ne : Ωᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      let K : ℕ → Set (E n) := fun m => {t : E n | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist t Ωᶜ}
      have hK_sub : ∀ m, K m ⊆ Ω := fun m t ht => by
        by_contra hnot
        have h0 : Metric.infDist t Ωᶜ = 0 := Metric.infDist_zero_of_mem hnot
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
        change ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist t Ωᶜ at ht; linarith
      have hK_comp : ∀ m, IsCompact (K m) := fun m =>
        IsCompact.of_isClosed_subset (isCompact_closedBall 0 (D / 2))
          (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
          ((hK_sub m).trans (hΩ_sub.trans Metric.ball_subset_closedBall))
      have hdiff_anti : Antitone (fun m => Ω \ K m) := fun m₁ m₂ hle t ht =>
        ⟨ht.1, fun hm2 => ht.2 ((inv_anti₀ (by positivity : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ))
          (by exact_mod_cast Nat.add_le_add_right hle 1)).trans hm2)⟩
      have hdiff_iInter : (⋂ m : ℕ, Ω \ K m) = ∅ := by
        ext t
        simp only [Set.mem_iInter, Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_forall]
        by_cases ht : t ∈ Ω
        · have hpos : 0 < Metric.infDist t Ωᶜ :=
            (hΩ_open.isClosed_compl.notMem_iff_infDist_pos hΩc_ne).mp (by simpa using ht)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
          refine ⟨m, fun h => h.2 ?_⟩
          simpa [K, one_div] using hm.le
        · exact ⟨0, fun h => ht h.1⟩
      have htend : Tendsto (fun m => volume (Ω \ K m)) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop (μ := volume)
          (fun m => (hΩ_open.sdiff (hK_comp m).isClosed).nullMeasurableSet) hdiff_anti
          ⟨0, ne_top_of_le_ne_top hΩ_fin (measure_mono Set.diff_subset)⟩
        rw [hdiff_iInter, measure_empty] at h1
        exact h1
      have htend_real : Tendsto (fun m => Cf ^ 2 * volume.real (Ω \ K m)) atTop (𝓝 0) := by
        have hto : Tendsto (fun m => volume.real (Ω \ K m)) atTop (𝓝 0) := by
          have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
          exact h1.congr fun m => rfl
        simpa using hto.const_mul (Cf ^ 2)
      obtain ⟨m, hm⟩ := (htend_real.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))).exists
      exact ⟨K m, hK_comp m, hK_sub m, hm.le⟩
  obtain ⟨K, hK_comp, hK_sub, hK_vol⟩ := hex_K
  obtain ⟨ψ, hψ_smooth, hψ_comp, hψ_Ω, hψ_bounds, hψ_one⟩ :=
    exists_smooth_cutoff_on_compact hK_comp hΩ_open hK_sub
  let fK : E n → ℂ := K.indicator f
  have hfK_memLp : MemLp fK 2 volume := by
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    refine MemLp.mono' (g := K.indicator (fun _ => Cf)) ?_ (hf_meas.indicator hK_meas) ?_
    · exact memLp_indicator_const 2 hK_meas.nullMeasurableSet Cf (Or.inr hK_comp.measure_lt_top.ne)
    · refine Filter.Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ K
      · simp [fK, ht, hf_bound t]
      · simp [fK, ht]
  obtain ⟨h, hh_comp, hh_smooth, hh_dist⟩ :=
    hfK_memLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) (by linarith : 0 < ε / 2)
  let gFun : E n → ℂ := fun t => (ψ t : ℂ) * h t
  have hg_smooth : ContDiff ℝ ∞ gFun :=
    (Complex.ofRealCLM.contDiff.comp hψ_smooth).mul hh_smooth
  have hg_tsupp : tsupport gFun ⊆ tsupport ψ := by
    refine closure_minimal (fun t ht => ?_) (isClosed_tsupport _)
    simp only [Function.mem_support, ne_eq, gFun, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at ht
    exact subset_closure ht.1
  have hg_comp : HasCompactSupport gFun :=
    IsCompact.of_isClosed_subset hψ_comp (isClosed_tsupport _) hg_tsupp
  let g : 𝓢(E n, ℂ) := hg_comp.toSchwartzMap hg_smooth
  refine ⟨g, hg_comp, hg_tsupp.trans hψ_Ω, ?_⟩
  have hpt_le : ∀ t : E n, ‖g t - fK t‖ ≤ ‖fK t - h t‖ := by
    intro t
    change ‖(ψ t : ℂ) * h t - fK t‖ ≤ ‖fK t - h t‖
    by_cases ht : t ∈ K
    · rw [hψ_one t ht, Complex.ofReal_one, one_mul, norm_sub_rev]
    · simp only [fK, Set.indicator_of_notMem ht, sub_zero, zero_sub, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hψ_bounds t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bounds t).2
  have hL2_gK : ∫ t : E n, ‖g t - fK t‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hg_memLp : MemLp (fun t => g t - fK t) 2 volume := (g.memLp 2 (by norm_num) volume).sub hfK_memLp
    have hnorm_le : eLpNorm (fun t => g t - fK t) 2 volume ≤ ENNReal.ofReal (ε / 2) :=
      (eLpNorm_mono_ae hg_memLp.aestronglyMeasurable (Filter.Eventually.of_forall hpt_le)).trans hh_dist
    have hsq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hsq
    have hint_eq : (∫ t : E n, ‖g t - fK t‖ ^ 2) = (eLpNorm (fun t => g t - fK t) 2 volume).toReal ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_memLp.aestronglyMeasurable]
      have hcongr : (∫⁻ t : E n, ‖g t - fK t‖ₑ ^ (2 : ℝ)) =
          ∫⁻ t : E n, ENNReal.ofReal (‖g t - fK t‖ ^ 2) :=
        lintegral_congr fun t => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal,
            enorm_eq_nnnorm]
      have h1 : (∫⁻ t : E n, ‖g t - fK t‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal (∫ t : E n, ‖g t - fK t‖ ^ 2) := by
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_memLp.norm.integrable_sq
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2r, h1, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
        ← Real.rpow_natCast ((∫ t : E n, ‖g t - fK t‖ ^ 2) ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
      norm_num
    rw [hint_eq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hsq 2
  have hf_memLp : MemLp f 2 volume := by
    refine MemLp.mono' (g := Ω.indicator (fun _ => Cf))
      (memLp_indicator_const 2 hΩ_open.measurableSet.nullMeasurableSet Cf (Or.inr hΩ_fin)) hf_meas
      (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ω
    · simp [ht, hf_bound t]
    · simp [ht, hf_zero t ht]
  have hL2_Kf : ∫ t : E n, ‖fK t - f t‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hmeas_diff : MeasurableSet (Ω \ K) := hΩ_open.measurableSet.diff hK_comp.isClosed.measurableSet
    have hle : ∀ t : E n, ‖fK t - f t‖ ^ 2 ≤ (Ω \ K).indicator (fun _ => Cf ^ 2) t := by
      intro t
      by_cases htK : t ∈ K
      · simp [fK, htK]
      · by_cases htΩ : t ∈ Ω
        · simp only [fK, Set.indicator_of_notMem htK, zero_sub, norm_neg,
            Set.indicator_of_mem (show t ∈ Ω \ K from ⟨htΩ, htK⟩)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hf_bound t) 2
        · simp [fK, htK, hf_zero t htΩ, show t ∉ Ω \ K from fun h => htΩ h.1]
    have hint1 : Integrable (fun t : E n => ‖fK t - f t‖ ^ 2) := (hfK_memLp.sub hf_memLp).norm.integrable_sq
    have hint2 : Integrable ((Ω \ K).indicator (fun _ : E n => Cf ^ 2)) :=
      integrable_indicator_iff hmeas_diff |>.mpr
        (integrableOn_const (hs := ne_top_of_le_ne_top hΩ_fin (measure_mono Set.diff_subset)))
    calc
      ∫ t : E n, ‖fK t - f t‖ ^ 2
          ≤ ∫ t : E n, (Ω \ K).indicator (fun _ => Cf ^ 2) t := integral_mono hint1 hint2 hle
      _ = Cf ^ 2 * volume.real (Ω \ K) := by
        rw [integral_indicator_const _ hmeas_diff, smul_eq_mul, mul_comm]
      _ ≤ (ε / 2) ^ 2 := hK_vol
  have h1 := Real.sqrt_le_sqrt hL2_gK
  have h2 := Real.sqrt_le_sqrt hL2_Kf
  rw [Real.sqrt_sq (by positivity)] at h1 h2
  have hg_memLp : MemLp (fun t => g t - fK t) 2 volume := (g.memLp 2 (by norm_num) volume).sub hfK_memLp
  have hKf_memLp : MemLp (fun t => fK t - f t) 2 volume := hfK_memLp.sub hf_memLp
  have htri : ∀ t : E n, ‖g t - f t‖ ^ 2 ≤ ‖g t - fK t‖ ^ 2 + 2 * (‖g t - fK t‖ * ‖fK t - f t‖) + ‖fK t - f t‖ ^ 2 := by
    intro t
    have hsub : ‖g t - f t‖ ≤ ‖g t - fK t‖ + ‖fK t - f t‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (g t - fK t) (fK t - f t)
    nlinarith [norm_nonneg (g t - f t), norm_nonneg (g t - fK t), norm_nonneg (fK t - f t)]
  have hprod_int : Integrable (fun t : E n => ‖g t - fK t‖ * ‖fK t - f t‖) :=
    hg_memLp.norm.integrable_mul hKf_memLp.norm
  have hholder : ∫ t : E n, ‖g t - fK t‖ * ‖fK t - f t‖ ≤
      Real.sqrt (∫ t : E n, ‖g t - fK t‖ ^ 2) * Real.sqrt (∫ t : E n, ‖fK t - f t‖ ^ 2) := by
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun t => norm_nonneg (g t - fK t))
      (Filter.Eventually.of_forall fun t => norm_nonneg (fK t - f t))
      (by simpa using hg_memLp.norm) (by simpa using hKf_memLp.norm)
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
  have hint_gf : Integrable (fun t : E n => ‖g t - f t‖ ^ 2) :=
    ((g.memLp 2 (by norm_num) volume).sub hf_memLp).norm.integrable_sq
  have hcs : ∫ t : E n, ‖g t - f t‖ ^ 2 ≤
      (Real.sqrt (∫ t : E n, ‖g t - fK t‖ ^ 2) + Real.sqrt (∫ t : E n, ‖fK t - f t‖ ^ 2)) ^ 2 := by
    have hi1 : Integrable (fun t : E n => ‖g t - fK t‖ ^ 2) := hg_memLp.norm.integrable_sq
    have hi2 : Integrable (fun t : E n => 2 * (‖g t - fK t‖ * ‖fK t - f t‖)) := hprod_int.const_mul 2
    have hi3 : Integrable (fun t : E n => ‖fK t - f t‖ ^ 2) := hKf_memLp.norm.integrable_sq
    calc
      ∫ t : E n, ‖g t - f t‖ ^ 2
          ≤ ∫ t : E n, (‖g t - fK t‖ ^ 2 + 2 * (‖g t - fK t‖ * ‖fK t - f t‖) + ‖fK t - f t‖ ^ 2) :=
        integral_mono hint_gf ((hi1.add hi2).add hi3) htri
      _ = (∫ t : E n, ‖g t - fK t‖ ^ 2) + 2 * (∫ t : E n, ‖g t - fK t‖ * ‖fK t - f t‖) +
            (∫ t : E n, ‖fK t - f t‖ ^ 2) := by
        rw [integral_add (f := fun t => ‖g t - fK t‖ ^ 2 + 2 * (‖g t - fK t‖ * ‖fK t - f t‖))
              (g := fun t => ‖fK t - f t‖ ^ 2) (hi1.add hi2) hi3,
            integral_add (f := fun t => ‖g t - fK t‖ ^ 2)
              (g := fun t => 2 * (‖g t - fK t‖ * ‖fK t - f t‖)) hi1 hi2,
            integral_const_mul]
      _ ≤ (Real.sqrt (∫ t : E n, ‖g t - fK t‖ ^ 2) + Real.sqrt (∫ t : E n, ‖fK t - f t‖ ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        linarith
  exact hcs.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- **The Sampling Lemma (Section 2):**
In dimension `n`, let `X` be a translation-bounded counting measure with `X̂ = q δ₀` on `B_r(0)`
(`q, r > 0`). Let `Ω ⊆ B_{D/2}(0)` be open with `volume.real Ω > q`. Suppose `X.fourierSupport ∩ B_D(0)`
is finite and each `t ∈ Ω` has at most one partner `s ∈ Ω \ {t}` with `t - s ∈ X.fourierSupport ∩ B_D(0)`.
Then some nonzero `v ∈ X.fourierSupport ∩ B_D(0)` is saturated on `X`. -/
theorem sampling_lemma {n : ℕ} {X : ConfigD n} {q r D : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hD : 0 < D)
    (hTB : X.TranslationBounded) (hGap : X.FourierGap q r)
    {Ω : Set (E n)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ Metric.ball (0 : E n) (D / 2))
    (hΩ_vol : q < volume.real Ω)
    (hfin : (X.fourierSupport ∩ Metric.ball (0 : E n) D).Finite)
    (hone : ∀ t ∈ Ω, ∀ s₁ ∈ Ω, ∀ s₂ ∈ Ω, s₁ ≠ t → s₂ ≠ t →
      t - s₁ ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D →
      t - s₂ ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D → s₁ = s₂) :
    ∃ v ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D, v ≠ 0 ∧ X.Saturated v := by
  let F : Finset (E n) := hfin.toFinset
  have hF : (F : Set (E n)) = X.fourierSupport ∩ Metric.ball (0 : E n) D := hfin.coe_toFinset
  obtain ⟨c, f₀, _, h0F, hc0, hsymm, hexp, hf₀_nonneg, hpsi_sum, hpsi_eq, hcv_le, hsat⟩ :=
    finite_ball_delta_expansion hq hr hD hTB hGap F hF
  by_contra hnone
  push Not at hnone
  have hlt_q : ∀ v ∈ F, v ≠ 0 → ‖c v‖ < q := by
    intro v hvF hv0
    rcases (hcv_le v hvF).eq_or_lt with heq | hlt
    · exfalso
      exact hnone v (by rw [← hF]; exact hvF) hv0 (hsat v hvF heq)
    · exact hlt
  have hdet_pos : ∀ v ∈ F, v ≠ 0 → 0 < q ^ 2 - ‖c v‖ ^ 2 := fun v hvF hv0 => by
    have := hlt_q v hvF hv0; nlinarith [norm_nonneg (c v)]
  have huniq : ∀ t ∈ Ω, ∀ v₁ ∈ F, ∀ v₂ ∈ F, v₁ ≠ 0 → v₂ ≠ 0 →
      t - v₁ ∈ Ω → t - v₂ ∈ Ω → v₁ = v₂ := by
    intro t ht v₁ hv₁ v₂ hv₂ h10 h20 ht1 ht2
    have hv1' : t - (t - v₁) ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D := by
      rw [sub_sub_cancel, ← hF]; exact hv₁
    have hv2' : t - (t - v₂) ∈ X.fourierSupport ∩ Metric.ball (0 : E n) D := by
      rw [sub_sub_cancel, ← hF]; exact hv₂
    have hne1 : t - v₁ ≠ t := fun h => h10 (by have := congrArg (fun z => t - z) h; simpa using this)
    have hne2 : t - v₂ ≠ t := fun h => h20 (by have := congrArg (fun z => t - z) h; simpa using this)
    have heq := hone t ht (t - v₁) ht1 (t - v₂) ht2 hne1 hne2 hv1' hv2'
    have := congrArg (fun z => t - z) heq
    simpa [sub_sub_cancel] using this
  let M : (E n → ℂ) → (E n → ℂ) := fun f t => if t ∈ Ω then ∑ v ∈ F, c v * f (t - v) else 0
  let Minv : (E n → ℂ) → (E n → ℂ) := fun f t =>
    if t ∈ Ω then
      if h : ∃ v ∈ F, v ≠ 0 ∧ t - v ∈ Ω then
        let v := h.choose
        (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f t - c v * f (t - v))
      else ((q⁻¹ : ℝ) : ℂ) * f t
    else 0
  have hM_Minv : ∀ (f : E n → ℂ), (∀ t ∉ Ω, f t = 0) → ∀ t : E n, M (Minv f) t = f t := by
    intro f hf0 t
    dsimp only [M]
    by_cases ht : t ∈ Ω
    · rw [if_pos ht]
      by_cases hmatch : ∃ v ∈ F, v ≠ 0 ∧ t - v ∈ Ω
      · let v := hmatch.choose
        have hvF : v ∈ F := hmatch.choose_spec.1
        have hv0 : v ≠ 0 := hmatch.choose_spec.2.1
        have htv : t - v ∈ Ω := hmatch.choose_spec.2.2
        have hnvF : -v ∈ F := (hsymm v hvF).1
        have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
        have hmatch_tv : ∃ w ∈ F, w ≠ 0 ∧ (t - v) - w ∈ Ω :=
          ⟨-v, hnvF, hnv0, by simpa [sub_neg_eq_add] using ht⟩
        have hw_eq : hmatch_tv.choose = -v :=
          huniq (t - v) htv _ hmatch_tv.choose_spec.1 (-v) hnvF hmatch_tv.choose_spec.2.1 hnv0
            hmatch_tv.choose_spec.2.2 (by simpa [sub_neg_eq_add] using ht)
        have hsum_two : ∑ w ∈ F, c w * Minv f (t - w) = c 0 * Minv f t + c v * Minv f (t - v) := by
          have hsub : ∀ w ∈ F, w ≠ 0 → w ≠ v → c w * Minv f (t - w) = 0 := by
            intro w hwF hw0 hwv
            have hnot : t - w ∉ Ω := fun htw => hwv (huniq t ht w hwF v hvF hw0 hv0 htw htv)
            simp [Minv, hnot]
          rw [← Finset.add_sum_erase F _ h0F, sub_zero]
          congr 1
          rw [Finset.sum_eq_single v]
          · intro w hwF' hwv
            exact hsub w (Finset.mem_of_mem_erase hwF') (Finset.ne_of_mem_erase hwF') hwv
          · intro hno; exact absurd (Finset.mem_erase.mpr ⟨hv0, hvF⟩) hno
        rw [hsum_two, hc0]
        have hMinv_t : Minv f t =
            (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f t - c v * f (t - v)) := by
          simp only [Minv, if_pos ht, dif_pos hmatch]; rfl
        have hMinv_tv : Minv f (t - v) =
            (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f (t - v) - star (c v) * f t) := by
          change (if t - v ∈ Ω then
            if h : ∃ w ∈ F, w ≠ 0 ∧ (t - v) - w ∈ Ω then
              (((q ^ 2 - ‖c h.choose‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f (t - v) - c h.choose * f ((t - v) - h.choose))
            else ((q⁻¹ : ℝ) : ℂ) * f (t - v) else 0) = _
          rw [if_pos htv, dif_pos hmatch_tv, hw_eq, (hsymm v hvF).2, norm_star, sub_neg_eq_add, sub_add_cancel]
        rw [hMinv_t, hMinv_tv]
        have hcv_mul : c v * star (c v) = ((‖c v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        calc
          (q : ℂ) * ((((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f t - c v * f (t - v))) +
              c v * ((((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * f (t - v) - star (c v) * f t))
              = (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((q : ℂ) ^ 2 - c v * star (c v)) * f t) := by ring
          _ = (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((q ^ 2 - ‖c v‖ ^ 2 : ℝ) : ℂ) * f t) := by
              rw [hcv_mul]; push_cast; ring
          _ = f t := by
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hdet_pos v hvF hv0).ne',
                Complex.ofReal_one, one_mul]
      · have hsum_one : ∑ w ∈ F, c w * Minv f (t - w) = (q : ℂ) * Minv f t := by
          rw [Finset.sum_eq_single 0]
          · rw [sub_zero, hc0]
          · intro w hwF hw0
            have hnot : t - w ∉ Ω := fun htw => hmatch ⟨w, hwF, hw0, htw⟩
            simp [Minv, hnot]
          · intro hno; exact absurd h0F hno
        rw [hsum_one]
        simp only [Minv, if_pos ht, dif_neg hmatch, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hq.ne', Complex.ofReal_one, one_mul]
    · rw [if_neg ht, hf0 t ht]
  -- Sampling inequality for smooth compactly supported g with tsupport g ⊆ Ω
  have hsmooth_ineq : ∀ (i₀ : X.Site) (g : 𝓢(E n, ℂ)),
      HasCompactSupport (g : E n → ℂ) → tsupport (g : E n → ℂ) ⊆ Ω →
      ‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, X.pos i₀⟫_ℝ : ℂ))‖ ^ 2 ≤
        (∫ t : E n, M g t * star (g t)).re := by
    intro i₀ g hg_comp hg_supp
    let gt := conjReflSchwartz g
    let auto_neg : 𝓢(E n, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g gt
    let auto : 𝓢(E n, ℂ) :=
      auto_neg.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E n))
    have hauto_apply : ∀ ξ : E n, auto ξ = ∫ t : E n, g (t - ξ) * star (g t) := by
      intro ξ
      change auto_neg (-ξ) = _
      unfold auto_neg
      rw [SchwartzMap.convolution_apply]
      change (∫ y : E n, g y * star (g (-(-ξ - y)))) = _
      have h1 : ∀ y : E n, g y * star (g (-(-ξ - y))) = g y * star (g (y + ξ)) := by
        intro y; congr 2; abel
      simp_rw [h1]
      have := integral_add_right_eq_self (μ := (volume : Measure (E n)))
        (fun t : E n => g (t - ξ) * star (g t)) ξ
      simpa [add_sub_cancel_right] using this
    have hauto_supp_sub : tsupport (auto : E n → ℂ) ⊆ tsupport (g : E n → ℂ) - tsupport (g : E n → ℂ) := by
      have hKdiff : IsCompact (tsupport (g : E n → ℂ) - tsupport (g : E n → ℂ)) := by
        have heq : tsupport (g : E n → ℂ) - tsupport (g : E n → ℂ) =
            (fun pq : E n × E n => pq.1 - pq.2) '' (tsupport (g : E n → ℂ) ×ˢ tsupport (g : E n → ℂ)) := by
          ext ξ; simp [Set.mem_sub, Set.mem_image, Set.mem_prod]
        rw [heq]
        exact (hg_comp.prod hg_comp).image (continuous_fst.sub continuous_snd)
      refine closure_minimal (fun ξ hξ => ?_) hKdiff.isClosed
      simp only [Function.mem_support, ne_eq, hauto_apply] at hξ
      by_contra hnot; apply hξ
      have hz : ∀ t : E n, g (t - ξ) * star (g t) = 0 := by
        intro t
        by_cases ht : t ∈ tsupport (g : E n → ℂ)
        · by_cases hts : t - ξ ∈ tsupport (g : E n → ℂ)
          · exact absurd ⟨t, ht, t - ξ, hts, by abel⟩ hnot
          · rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport ht, star_zero, mul_zero]
      simp_rw [hz]; exact integral_zero _ _
    have hauto_supp : tsupport (auto : E n → ℂ) ⊆ Metric.ball (0 : E n) D := by
      refine hauto_supp_sub.trans ?_
      rintro ξ ⟨a, ha, b, hb, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have ha' : ‖a‖ < D / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hΩ_sub (hg_supp ha)
      have hb' : ‖b‖ < D / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hΩ_sub (hg_supp hb)
      calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        _ < D := by linarith
    have hauto_comp : HasCompactSupport (auto : E n → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 D) (isClosed_tsupport _)
        (hauto_supp.trans Metric.ball_subset_closedBall)
    have hauto_fourier : ∀ x : E n,
        (𝓕 auto) x = ((‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, x⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have h1 : (𝓕 auto) x = (𝓕 auto_neg) (-x) := by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
        conv_lhs => rw [← integral_neg_eq_self]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        change Complex.exp (((-2 * Real.pi * ⟪-ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • auto_neg (-(-ξ)) = _
        simp only [neg_neg, inner_neg_left, inner_neg_right]
      rw [h1]
      dsimp only [auto_neg]
      rw [SchwartzMap.fourier_convolution]
      change (𝓕 g) (-x) * (𝓕 gt) (-x) = _
      rw [fourier_conjReflSchwartz g (-x), Complex.star_def, Complex.mul_conj']
      have harg_eq : (𝓕 g) (-x) = ∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, x⟫_ℝ : ℂ)) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [smul_eq_mul, inner_neg_right, mul_neg, neg_mul, neg_neg, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        ring
      rw [harg_eq]
      push_cast; rfl
    have hsum_eq := hexp auto hauto_comp hauto_supp
    have hsum_r : Summable (fun i : X.Site =>
        ‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ))‖ ^ 2) := by
      have h := (hTB.summable_schwartz (𝓕 auto)).map Complex.reCLM Complex.reCLM.continuous
      refine h.congr fun i => ?_
      change ((𝓕 auto) (X.pos i)).re = _
      rw [hauto_fourier, Complex.ofReal_re]
    have hsum_re : ∑' i : X.Site,
        ‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ))‖ ^ 2 =
        (∑ v ∈ F, c v * auto v).re := by
      have hcast : ∑' i : X.Site, (𝓕 auto) (X.pos i) =
          ((∑' i : X.Site, ‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hauto_fourier]
        exact (Complex.ofRealCLM.map_tsum hsum_r).symm
      rw [hcast] at hsum_eq
      exact (congrArg Complex.re hsum_eq).trans rfl
    have hterm_le : ‖∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, X.pos i₀⟫_ℝ : ℂ))‖ ^ 2 ≤
        (∑ v ∈ F, c v * auto v).re := by
      rw [← hsum_re]
      exact hsum_r.le_tsum i₀ (fun _ _ => sq_nonneg _)
    have hrhs_eq : ∑ v ∈ F, c v * auto v = ∫ t : E n, M g t * star (g t) := by
      simp_rw [hauto_apply, ← integral_const_mul]
      rw [← integral_finsetSum F]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [M]
        by_cases ht : t ∈ Ω
        · rw [if_pos ht, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
        · rw [if_neg ht, zero_mul]
          have hgt0 : g t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht (hg_supp hm))
          simp [hgt0]
      · intro v _
        have hint : Integrable (fun t : E n => g (t - v) * star (g t)) := by
          obtain ⟨Cg, hCg⟩ := g.decay' 0 0
          refine ((g.integrable (μ := volume)).norm.const_mul (max Cg 0)).mono' ?_
            (Filter.Eventually.of_forall fun t => ?_)
          · exact ((g.continuous.comp (continuous_id.sub continuous_const)).mul
              (continuous_star.comp g.continuous)).aestronglyMeasurable
          · rw [norm_mul, norm_star]
            have h1 : ‖g (t - v)‖ ≤ max Cg 0 := by
              have := hCg (t - v); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
              exact this.trans (le_max_left Cg 0)
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        exact hint.const_mul (c v)
    rw [← hrhs_eq]
    exact hterm_le
  -- Uniform bounds and measurability of E_x and Minv (E_x x)
  let E_x : E n → E n → ℂ := fun x t =>
    if t ∈ Ω then Complex.exp (-2 * Real.pi * Complex.I * (⟪t, x⟫_ℝ : ℂ)) else 0
  have hEx_bound : ∀ x t, ‖E_x x t‖ ≤ 1 := fun x t => by
    dsimp only [E_x]
    split_ifs
    · rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪t, x⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪t, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · simp
  let C_inv : ℝ := max (q⁻¹) (F.sup' ⟨0, h0F⟩ fun v =>
    if hv : v ≠ 0 then (q + ‖c v‖) / (q ^ 2 - ‖c v‖ ^ 2) else 0)
  have hC_inv_pos : 0 < C_inv := lt_of_lt_of_le (inv_pos.mpr hq) (le_max_left _ _)
  have hMinv_bound : ∀ x t, ‖Minv (E_x x) t‖ ≤ C_inv := by
    intro x t
    dsimp only [Minv]
    split_ifs with ht hmatch
    · let v := hmatch.choose
      have hvF : v ∈ F := hmatch.choose_spec.1
      have hv0 : v ≠ 0 := hmatch.choose_spec.2.1
      have hdpos := hdet_pos v hvF hv0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)]
      have hnum : ‖(q : ℂ) * E_x x t - c v * E_x x (t - v)‖ ≤ q + ‖c v‖ := by
        calc
          ‖(q : ℂ) * E_x x t - c v * E_x x (t - v)‖
              ≤ ‖(q : ℂ) * E_x x t‖ + ‖c v * E_x x (t - v)‖ := norm_sub_le _ _
          _ = q * ‖E_x x t‖ + ‖c v‖ * ‖E_x x (t - v)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
          _ ≤ q * 1 + ‖c v‖ * 1 := add_le_add (mul_le_mul_of_nonneg_left (hEx_bound x t) hq.le)
              (mul_le_mul_of_nonneg_left (hEx_bound x (t - v)) (norm_nonneg _))
          _ = q + ‖c v‖ := by ring
      have hle_sup : (q + ‖c v‖) / (q ^ 2 - ‖c v‖ ^ 2) ≤ C_inv := by
        refine le_trans ?_ (le_max_right _ _)
        have := Finset.le_sup' (f := fun w => if hw : w ≠ 0 then (q + ‖c w‖) / (q ^ 2 - ‖c w‖ ^ 2) else 0) hvF
        simpa [dif_pos hv0] using this
      calc
        (q ^ 2 - ‖c v‖ ^ 2)⁻¹ * ‖(q : ℂ) * E_x x t - c v * E_x x (t - v)‖
            ≤ (q ^ 2 - ‖c v‖ ^ 2)⁻¹ * (q + ‖c v‖) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hdpos.le)
        _ = (q + ‖c v‖) / (q ^ 2 - ‖c v‖ ^ 2) := by ring
        _ ≤ C_inv := hle_sup
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
      calc q⁻¹ * ‖E_x x t‖ ≤ q⁻¹ * 1 := mul_le_mul_of_nonneg_left (hEx_bound x t) (inv_nonneg.mpr hq.le)
        _ = q⁻¹ := mul_one _
        _ ≤ C_inv := le_max_left _ _
    · rw [norm_zero]; exact hC_inv_pos.le
  have hMinv_meas : ∀ x : E n, Measurable (Minv (E_x x)) := by
    intro x
    have hEx_m : Measurable (E_x x) := by
      unfold E_x
      exact Measurable.ite hΩ_open.measurableSet (Continuous.cexp (by fun_prop)).measurable measurable_const
    have hrewrite : Minv (E_x x) = fun t =>
        (if t ∈ Ω then
          (∑ v ∈ F.erase 0, if t - v ∈ Ω then
            (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((q : ℂ) * E_x x t - c v * E_x x (t - v)) else 0) +
          (if ∀ v ∈ F.erase 0, t - v ∉ Ω then ((q⁻¹ : ℝ) : ℂ) * E_x x t else 0)
        else 0) := by
      funext t
      dsimp only [Minv]
      by_cases ht : t ∈ Ω
      · rw [if_pos ht, if_pos ht]
        by_cases hmatch : ∃ v ∈ F, v ≠ 0 ∧ t - v ∈ Ω
        · rw [dif_pos hmatch]
          let v := hmatch.choose
          have hvF : v ∈ F := hmatch.choose_spec.1
          have hv0 : v ≠ 0 := hmatch.choose_spec.2.1
          have htv : t - v ∈ Ω := hmatch.choose_spec.2.2
          have hnot_all : ¬ (∀ w ∈ F.erase 0, t - w ∉ Ω) := fun hall =>
            hall v (Finset.mem_erase.mpr ⟨hv0, hvF⟩) htv
          rw [if_neg hnot_all, add_zero, Finset.sum_eq_single v]
          · rw [if_pos htv]
          · intro w hwF' hwv
            have hntw : t - w ∉ Ω := fun htw =>
              hwv (huniq t ht w (Finset.mem_of_mem_erase hwF') v hvF (Finset.ne_of_mem_erase hwF') hv0 htw htv)
            rw [if_neg hntw]
          · intro hno; exact absurd (Finset.mem_erase.mpr ⟨hv0, hvF⟩) hno
        · rw [dif_neg hmatch]
          have hall : ∀ w ∈ F.erase 0, t - w ∉ Ω := fun w hw htw =>
            hmatch ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, htw⟩
          rw [if_pos hall, Finset.sum_eq_zero (fun w hw => by rw [if_neg (hall w hw)]), zero_add]
      · rw [if_neg ht, if_neg ht]
    rw [hrewrite]
    refine Measurable.ite hΩ_open.measurableSet (Measurable.add ?_ ?_) measurable_const
    · refine Finset.measurable_sum _ fun v _ => ?_
      exact Measurable.ite (hΩ_open.preimage (continuous_id.sub continuous_const)).measurableSet
        (measurable_const.mul ((measurable_const.mul hEx_m).sub
          (measurable_const.mul (hEx_m.comp (measurable_id.sub measurable_const))))) measurable_const
    · have hmeas_all : MeasurableSet {t : E n | ∀ v ∈ F.erase 0, t - v ∉ Ω} := by
        have : {t : E n | ∀ v ∈ F.erase 0, t - v ∉ Ω} =
            ⋂ v ∈ F.erase 0, ((fun t => t - v) ⁻¹' Ω)ᶜ := by ext t; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun v _ =>
          (hΩ_open.preimage (continuous_id.sub continuous_const)).measurableSet.compl
      exact Measurable.ite hmeas_all (measurable_const.mul hEx_m) measurable_const
  have hΩ_fin : volume Ω ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hΩ_sub)
  -- Key diagonal bound: for every site i₀, (∫ t, Minv (E_x (X.pos i₀)) t * star (E_x (X.pos i₀) t)).re ≤ 1!
  have hdiag_le_one : ∀ i₀ : X.Site,
      (∫ t : E n, Minv (E_x (X.pos i₀)) t * star (E_x (X.pos i₀) t)).re ≤ 1 := by
    intro i₀
    let x₀ := X.pos i₀
    let f := Minv (E_x x₀)
    let val : ℂ := ∫ t : E n, f t * star (E_x x₀ t)
    by_cases hval_pos : val.re ≤ 0
    · linarith
    push Not at hval_pos
    let CM : ℝ := ∑ v ∈ F, ‖c v‖
    have hCM : 0 ≤ CM := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hV : 0 ≤ volume.real Ω := ENNReal.toReal_nonneg
    have hf_memLp : MemLp f 2 volume := by
      refine MemLp.mono' (g := Ω.indicator (fun _ => C_inv))
        (memLp_indicator_const 2 hΩ_open.measurableSet.nullMeasurableSet C_inv (Or.inr hΩ_fin))
        (hMinv_meas x₀).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ω
      · rw [Set.indicator_of_mem ht]; exact hMinv_bound x₀ t
      · simp [f, Minv, ht]
    have hf_L2_le : Real.sqrt (∫ t : E n, ‖f t‖ ^ 2) ≤ C_inv * Real.sqrt (volume.real Ω) := by
      have h1 : ∫ t : E n, ‖f t‖ ^ 2 ≤ C_inv ^ 2 * volume.real Ω := by
        have hint_ind : Integrable (Ω.indicator (fun _ : E n => C_inv ^ 2)) :=
          integrable_indicator_iff hΩ_open.measurableSet |>.mpr (integrableOn_const (hs := hΩ_fin))
        calc
          ∫ t : E n, ‖f t‖ ^ 2 ≤ ∫ t : E n, Ω.indicator (fun _ => C_inv ^ 2) t := by
            refine integral_mono hf_memLp.norm.integrable_sq hint_ind fun t => ?_
            by_cases ht : t ∈ Ω
            · rw [Set.indicator_of_mem ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hMinv_bound x₀ t) 2
            · simp [f, Minv, ht]
          _ = C_inv ^ 2 * volume.real Ω := by
            rw [integral_indicator_const _ hΩ_open.measurableSet, smul_eq_mul, mul_comm]
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (sq_nonneg C_inv), Real.sqrt_sq hC_inv_pos.le] at hsq
      exact hsq
    -- For every small ε > 0 with ε * √(vol Ω) ≤ val.re, show (val.re - ε √V)² ≤ val.re + CM * ε * (2 C_inv √V + ε)
    have happrox : ∀ ε : ℝ, 0 < ε → ε * Real.sqrt (volume.real Ω) ≤ val.re →
        (val.re - ε * Real.sqrt (volume.real Ω)) ^ 2 ≤
          val.re + CM * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε)) := by
      intro ε hε hε_small
      obtain ⟨g, hg_comp, hg_supp, hg_L2⟩ := exists_schwartz_approx_on_open hD hΩ_open hΩ_sub
        (hMinv_meas x₀).aestronglyMeasurable hC_inv_pos.le (hMinv_bound x₀)
        (fun t ht => by simp [f, Minv, ht]) hε
      have hgf_sqrt : Real.sqrt (∫ t : E n, ‖g t - f t‖ ^ 2) ≤ ε := by
        have := Real.sqrt_le_sqrt hg_L2; rwa [Real.sqrt_sq hε.le] at this
      have hmem_gf : MemLp (fun t : E n => g t - f t) 2 volume := (g.memLp 2 (by norm_num) volume).sub hf_memLp
      have hg_sqrt : Real.sqrt (∫ t : E n, ‖g t‖ ^ 2) ≤ C_inv * Real.sqrt (volume.real Ω) + ε := by
        have hcs : ∫ t : E n, ‖g t - f t‖ * ‖f t‖ ≤
            Real.sqrt (∫ t : E n, ‖g t - f t‖ ^ 2) * Real.sqrt (∫ t : E n, ‖f t‖ ^ 2) := by
          have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
            Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (by simpa using hmem_gf.norm) (by simpa using hf_memLp.norm)
          simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
        have hsq : ∫ t : E n, ‖g t‖ ^ 2 ≤ (C_inv * Real.sqrt (volume.real Ω) + ε) ^ 2 := by
          have hpt : ∀ t : E n, ‖g t‖ ^ 2 ≤ ‖f t‖ ^ 2 + 2 * (‖g t - f t‖ * ‖f t‖) + ‖g t - f t‖ ^ 2 := by
            intro t
            have : ‖g t‖ ≤ ‖f t‖ + ‖g t - f t‖ := by
              simpa [add_sub_cancel] using norm_add_le (f t) (g t - f t)
            nlinarith [norm_nonneg (g t), norm_nonneg (f t), norm_nonneg (g t - f t)]
          have hi1 : Integrable (fun t : E n => ‖f t‖ ^ 2) := hf_memLp.norm.integrable_sq
          have hi2 : Integrable (fun t : E n => 2 * (‖g t - f t‖ * ‖f t‖)) :=
            (hmem_gf.norm.integrable_mul hf_memLp.norm).const_mul 2
          have hi3 : Integrable (fun t : E n => ‖g t - f t‖ ^ 2) := hmem_gf.norm.integrable_sq
          calc
            ∫ t : E n, ‖g t‖ ^ 2
                ≤ ∫ t : E n, (‖f t‖ ^ 2 + 2 * (‖g t - f t‖ * ‖f t‖) + ‖g t - f t‖ ^ 2) :=
              integral_mono (g.memLp 2 (by norm_num) volume).norm.integrable_sq ((hi1.add hi2).add hi3) hpt
            _ = (∫ t : E n, ‖f t‖ ^ 2) + 2 * (∫ t : E n, ‖g t - f t‖ * ‖f t‖) + (∫ t : E n, ‖g t - f t‖ ^ 2) := by
              rw [integral_add (f := fun t => ‖f t‖ ^ 2 + 2 * (‖g t - f t‖ * ‖f t‖))
                    (g := fun t => ‖g t - f t‖ ^ 2) (hi1.add hi2) hi3,
                  integral_add (f := fun t => ‖f t‖ ^ 2)
                    (g := fun t => 2 * (‖g t - f t‖ * ‖f t‖)) hi1 hi2,
                  integral_const_mul]
            _ ≤ (Real.sqrt (∫ t : E n, ‖f t‖ ^ 2) + Real.sqrt (∫ t : E n, ‖g t - f t‖ ^ 2)) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
                Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; linarith
            _ ≤ (C_inv * Real.sqrt (volume.real Ω) + ε) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have hineq := hsmooth_ineq i₀ g hg_comp hg_supp
      have hlhs_eq : (∫ t : E n, g t * Complex.exp (2 * Real.pi * Complex.I * (⟪t, x₀⟫_ℝ : ℂ))) =
          ∫ t : E n, g t * star (E_x x₀ t) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Ω
        · simp only [E_x, if_pos ht, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
            map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          congr 1; congr 1; ring
        · have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport (fun hm => ht (hg_supp hm))
          simp [hgt]
      rw [hlhs_eq] at hineq
      -- Bound |∫ g * star E_x - val| ≤ ε * √V
      have hdiff_E : ‖(∫ t : E n, g t * star (E_x x₀ t)) - val‖ ≤ ε * Real.sqrt (volume.real Ω) := by
        have hEx_meas : Measurable (E_x x₀) :=
          Measurable.ite hΩ_open.measurableSet (Continuous.cexp (by fun_prop)).measurable measurable_const
        have hint_gE : Integrable (fun t : E n => g t * star (E_x x₀ t)) := by
          refine (g.integrable (μ := volume)).norm.mono'
            (g.continuous.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable hEx_meas.aestronglyMeasurable))
            (Filter.Eventually.of_forall fun t => by rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) (hEx_bound x₀ t))
        have hint_fE : Integrable (fun t : E n => f t * star (E_x x₀ t)) := by
          refine (integrable_indicator_iff hΩ_open.measurableSet |>.mpr
            (integrableOn_const (hs := hΩ_fin) (C := C_inv))).mono'
            ((hMinv_meas x₀).aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable hEx_meas.aestronglyMeasurable))
            (Filter.Eventually.of_forall fun t => by
              by_cases ht : t ∈ Ω
              · rw [Set.indicator_of_mem ht, norm_mul, norm_star]
                exact (mul_le_of_le_one_right (norm_nonneg _) (hEx_bound x₀ t)).trans (hMinv_bound x₀ t)
              · simp [f, Minv, ht])
        dsimp only [val]
        rw [← integral_sub hint_gE hint_fE]
        have hmem_E : MemLp (fun t : E n => Ω.indicator (fun _ => (1 : ℝ)) t) 2 volume :=
          memLp_indicator_const 2 hΩ_open.measurableSet.nullMeasurableSet 1 (Or.inr hΩ_fin)
        have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
          Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
          (by simpa using hmem_gf.norm) (by simpa using hmem_E)
        simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
        have hvol_ind : ∫ t : E n, (Ω.indicator (fun _ => (1 : ℝ)) t) ^ 2 = volume.real Ω := by
          have : (fun t : E n => (Ω.indicator (fun _ => (1 : ℝ)) t) ^ 2) = Ω.indicator (fun _ => (1 : ℝ)) := by
            funext t; by_cases ht : t ∈ Ω <;> simp [ht]
          rw [this, integral_indicator_const _ hΩ_open.measurableSet, smul_eq_mul, mul_one]
        rw [hvol_ind] at hcs
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono : ∫ t : E n, ‖g t * star (E_x x₀ t) - f t * star (E_x x₀ t)‖ ≤
            ∫ t : E n, ‖g t - f t‖ * Ω.indicator (fun _ => (1 : ℝ)) t := by
          refine integral_mono (hint_gE.sub hint_fE).norm (hmem_gf.norm.integrable_mul hmem_E) fun t => ?_
          rw [← sub_mul, norm_mul, norm_star]
          by_cases ht : t ∈ Ω
          · rw [Set.indicator_of_mem ht, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (hEx_bound x₀ t)
          · simp [E_x, ht]
        exact hmono.trans (hcs.trans (mul_le_mul_of_nonneg_right hgf_sqrt (Real.sqrt_nonneg _)))
      -- Bound |(∫ M g * star g) - (∫ M f * star f)| ≤ CM * ε * (2 C_inv √V + ε)
      have hMf_re : (∫ t : E n, M f t * star (f t)).re = val.re := by
        have hMf : ∀ t : E n, M f t = E_x x₀ t := hM_Minv (E_x x₀) (fun t ht => by simp [E_x, ht])
        simp_rw [hMf]
        have hconj : (∫ t : E n, E_x x₀ t * star (f t)) = star val := by
          dsimp only [val]
          rw [Complex.star_def, ← integral_conj]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          simp [mul_comm]
        rw [hconj, Complex.star_def, Complex.conj_re]
      -- Expand ∫ M h * star h = ∑ v ∈ F, c v * ∫ h(t - v) * star (h t) for both g and f
      have hM_expand : ∀ (u : E n → ℂ), MemLp u 2 volume → (∀ t ∉ Ω, u t = 0) →
          ∫ t : E n, M u t * star (u t) = ∑ v ∈ F, c v * ∫ t : E n, u (t - v) * star (u t) := by
        intro u hu_mem hu0
        have hint_v : ∀ v : E n, Integrable (fun t : E n => c v * (u (t - v) * star (u t))) := by
          intro v
          have hu_sh : MemLp (fun t : E n => u (t - v)) 2 volume :=
            hu_mem.comp_measurePreserving (measurePreserving_sub_right volume v)
          have hst : MemLp (fun t : E n => star (u t)) 2 volume :=
            hu_mem.mono (continuous_star.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t => le_of_eq (norm_star (u t)))
          exact (hu_sh.integrable_mul hst).const_mul (c v)
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum F (fun v _ => hint_v v)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [M]
        by_cases ht : t ∈ Ω
        · rw [if_pos ht, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
        · rw [if_neg ht, zero_mul, Finset.sum_eq_zero]
          intro v _; simp [hu0 t ht]
      have hdiff_M : (∫ t : E n, M g t * star (g t)).re - val.re ≤
          CM * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε)) := by
        rw [← hMf_re, hM_expand g (g.memLp 2 (by norm_num) volume) (fun t ht => image_eq_zero_of_notMem_tsupport (fun hm => ht (hg_supp hm))),
          hM_expand f hf_memLp (fun t ht => by simp [f, Minv, ht])]
        have hre_le : (∑ v ∈ F, c v * ∫ t : E n, g (t - v) * star (g t)).re -
            (∑ v ∈ F, c v * ∫ t : E n, f (t - v) * star (f t)).re ≤
            ‖(∑ v ∈ F, c v * ∫ t : E n, g (t - v) * star (g t)) -
              (∑ v ∈ F, c v * ∫ t : E n, f (t - v) * star (f t))‖ := by
          simpa using Complex.re_le_norm ((∑ v ∈ F, c v * ∫ t : E n, g (t - v) * star (g t)) -
            (∑ v ∈ F, c v * ∫ t : E n, f (t - v) * star (f t)))
        refine hre_le.trans ?_
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le F _).trans ?_
        have hterm_v : ∀ v ∈ F,
            ‖c v * (∫ t : E n, g (t - v) * star (g t)) - c v * (∫ t : E n, f (t - v) * star (f t))‖ ≤
            ‖c v‖ * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε)) := by
          intro v _
          rw [← mul_sub, norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hg_sh : MemLp (fun t : E n => g (t - v)) 2 volume :=
            (g.memLp 2 (by norm_num) volume).comp_measurePreserving (measurePreserving_sub_right volume v)
          have hf_sh : MemLp (fun t : E n => f (t - v)) 2 volume :=
            hf_memLp.comp_measurePreserving (measurePreserving_sub_right volume v)
          have hgf_sh : MemLp (fun t : E n => g (t - v) - f (t - v)) 2 volume := hg_sh.sub hf_sh
          have hg_st : MemLp (fun t : E n => star (g t)) 2 volume :=
            (g.memLp 2 (by norm_num) volume).mono (continuous_star.comp_aestronglyMeasurable g.continuous.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t => le_of_eq (norm_star (g t)))
          have hf_st : MemLp (fun t : E n => star (f t)) 2 volume :=
            hf_memLp.mono (continuous_star.comp_aestronglyMeasurable (hMinv_meas x₀).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun t => le_of_eq (norm_star (f t)))
          rw [← integral_sub (f := fun t => g (t - v) * star (g t)) (g := fun t => f (t - v) * star (f t))
            (hg_sh.integrable_mul hg_st) (hf_sh.integrable_mul hf_st)]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hpt : ∀ t : E n, ‖g (t - v) * star (g t) - f (t - v) * star (f t)‖ ≤
              ‖g (t - v) - f (t - v)‖ * ‖g t‖ + ‖f (t - v)‖ * ‖g t - f t‖ := by
            intro t
            have h1 : g (t - v) * star (g t) - f (t - v) * star (f t) =
                (g (t - v) - f (t - v)) * star (g t) + f (t - v) * star (g t - f t) := by
              rw [star_sub]; ring
            rw [h1]
            exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_star, norm_star])
          have h1_int := hgf_sh.norm.integrable_mul (g.memLp 2 (by norm_num) volume).norm
          have h2_int := hf_sh.norm.integrable_mul hmem_gf.norm
          have hmono : ∫ t : E n, ‖g (t - v) * star (g t) - f (t - v) * star (f t)‖ ≤
              (∫ t : E n, ‖g (t - v) - f (t - v)‖ * ‖g t‖) + (∫ t : E n, ‖f (t - v)‖ * ‖g t - f t‖) := by
            rw [← integral_add (f := fun t => ‖g (t - v) - f (t - v)‖ * ‖g t‖)
                  (g := fun t => ‖f (t - v)‖ * ‖g t - f t‖) h1_int h2_int]
            exact integral_mono ((hg_sh.integrable_mul hg_st).sub (hf_sh.integrable_mul hf_st)).norm
              (h1_int.add h2_int) hpt
          have hcs1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
            Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (by simpa using hgf_sh.norm) (by simpa using (g.memLp 2 (by norm_num) volume).norm)
          have hcs2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
            Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (by simpa using hf_sh.norm) (by simpa using hmem_gf.norm)
          simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs1 hcs2
          have hsh_gf : ∫ t : E n, ‖g (t - v) - f (t - v)‖ ^ 2 = ∫ t : E n, ‖g t - f t‖ ^ 2 :=
            integral_sub_right_eq_self (fun t : E n => ‖g t - f t‖ ^ 2) v
          have hsh_f : ∫ t : E n, ‖f (t - v)‖ ^ 2 = ∫ t : E n, ‖f t‖ ^ 2 :=
            integral_sub_right_eq_self (fun t : E n => ‖f t‖ ^ 2) v
          rw [hsh_gf] at hcs1
          rw [hsh_f] at hcs2
          have hb1 : Real.sqrt (∫ t : E n, ‖g t - f t‖ ^ 2) * Real.sqrt (∫ t : E n, ‖g t‖ ^ 2) ≤
              ε * (C_inv * Real.sqrt (volume.real Ω) + ε) :=
            mul_le_mul hgf_sqrt hg_sqrt (Real.sqrt_nonneg _) hε.le
          have hb2 : Real.sqrt (∫ t : E n, ‖f t‖ ^ 2) * Real.sqrt (∫ t : E n, ‖g t - f t‖ ^ 2) ≤
              (C_inv * Real.sqrt (volume.real Ω)) * ε :=
            mul_le_mul hf_L2_le hgf_sqrt (Real.sqrt_nonneg _) (by positivity)
          linarith
        calc
          ∑ v ∈ F, ‖c v * (∫ t : E n, g (t - v) * star (g t)) - c v * (∫ t : E n, f (t - v) * star (f t))‖
              ≤ ∑ v ∈ F, ‖c v‖ * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε)) :=
            Finset.sum_le_sum hterm_v
          _ = CM * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε)) := by
            rw [← Finset.sum_mul]
      have hre_sub : val.re - ε * Real.sqrt (volume.real Ω) ≤ ‖∫ t : E n, g t * star (E_x x₀ t)‖ := by
        have h1 : val.re - (∫ t : E n, g t * star (E_x x₀ t)).re ≤ ε * Real.sqrt (volume.real Ω) := by
          have := Complex.re_le_norm (val - ∫ t : E n, g t * star (E_x x₀ t))
          rw [norm_sub_rev] at this
          simpa using this.trans hdiff_E
        have h2 := Complex.re_le_norm (∫ t : E n, g t * star (E_x x₀ t))
        linarith
      exact (pow_le_pow_left₀ (by linarith) hre_sub 2).trans (hineq.trans (by linarith))
    -- Pass ε → 0⁺ to get val.re ^ 2 ≤ val.re, hence val.re ≤ 1!
    have hval_sq : val.re ^ 2 ≤ val.re := by
      let lhsF : ℝ → ℝ := fun ε => (val.re - ε * Real.sqrt (volume.real Ω)) ^ 2
      let rhsF : ℝ → ℝ := fun ε => val.re + CM * (ε * (2 * C_inv * Real.sqrt (volume.real Ω) + ε))
      have hl : Tendsto lhsF (𝓝[>] 0) (𝓝 (val.re ^ 2)) := by
        have hcont : Continuous lhsF := by unfold lhsF; fun_prop
        simpa [lhsF] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hr' : Tendsto rhsF (𝓝[>] 0) (𝓝 val.re) := by
        have hcont : Continuous rhsF := by unfold rhsF; fun_prop
        simpa [rhsF] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, lhsF ε ≤ rhsF ε := by
        have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * Real.sqrt (volume.real Ω) < val.re := by
          have hc : Continuous (fun ε : ℝ => ε * Real.sqrt (volume.real Ω)) := by fun_prop
          exact (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hval_pos)))
        filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsm
        exact happrox ε hε hsm.le
      exact le_of_tendsto_of_tendsto hl hr' hev
    nlinarith
  -- Step 5: Weighted Fubini integration against ψ(X.pos i) = ((𝓕 f₀)(X.pos i)).re ≥ 0!
  -- At every t ∈ Ω, ∑' i, ψ(X.pos i) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)) = 1!
  let ψ : X.Site → ℝ := fun i => ((𝓕 f₀) (X.pos i)).re
  have hψ_nn : ∀ i, 0 ≤ ψ i := fun i => (hf₀_nonneg _).2
  have hψ_sum : Summable ψ := (hTB.summable_schwartz (𝓕 f₀)).map Complex.reCLM Complex.reCLM.continuous
  have hpt_one : ∀ t ∈ Ω,
      ∑' i : X.Site, (ψ i : ℂ) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)) = 1 := by
    intro t ht
    by_cases hmatch : ∃ v ∈ F, v ≠ 0 ∧ t - v ∈ Ω
    · let v := hmatch.choose
      have hvF : v ∈ F := hmatch.choose_spec.1
      have hv0 : v ≠ 0 := hmatch.choose_spec.2.1
      have htv : t - v ∈ Ω := hmatch.choose_spec.2.2
      have hnvF : -v ∈ F := (hsymm v hvF).1
      have hterm : ∀ i : X.Site,
          (ψ i : ℂ) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)) =
          (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) *
            ((q : ℂ) * (ψ i : ℂ) - c v * ((ψ i : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪-v, X.pos i⟫_ℝ : ℂ)))) := by
        intro i
        have hMinv_i : Minv (E_x (X.pos i)) t =
            (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) *
              ((q : ℂ) * E_x (X.pos i) t - c v * E_x (X.pos i) (t - v)) := by
          simp only [Minv, if_pos ht, dif_pos hmatch]; rfl
        rw [hMinv_i]
        have hE1 : E_x (X.pos i) t * star (E_x (X.pos i) t) = 1 := by
          simp only [E_x, if_pos ht, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
            map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          have : -2 * (Real.pi : ℂ) * Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ) +
              -2 * (Real.pi : ℂ) * -Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
        have hE2 : E_x (X.pos i) (t - v) * star (E_x (X.pos i) t) =
            Complex.exp (-2 * Real.pi * Complex.I * (⟪-v, X.pos i⟫_ℝ : ℂ)) := by
          simp only [E_x, if_pos ht, if_pos htv, Complex.star_def, ← Complex.exp_conj, map_mul,
            map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          congr 1
          simp only [inner_sub_left, inner_neg_left, Complex.ofReal_sub, Complex.ofReal_neg]
          ring
        calc
          (ψ i : ℂ) * ((((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) *
              ((q : ℂ) * E_x (X.pos i) t - c v * E_x (X.pos i) (t - v)) * star (E_x (X.pos i) t))
              = (((q ^ 2 - ‖c v‖ ^ 2)⁻¹ : ℝ) : ℂ) *
                  ((q : ℂ) * (ψ i : ℂ) * (E_x (X.pos i) t * star (E_x (X.pos i) t)) -
                   c v * ((ψ i : ℂ) * (E_x (X.pos i) (t - v) * star (E_x (X.pos i) t)))) := by ring
          _ = _ := by rw [hE1, hE2, mul_one]
      simp_rw [hterm]
      rw [tsum_mul_left]
      have hs1 : Summable (fun i : X.Site => (q : ℂ) * (ψ i : ℂ)) :=
        (Complex.ofRealCLM.summable hψ_sum).mul_left (q : ℂ)
      have hs2 : Summable (fun i : X.Site => c v * ((ψ i : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪-v, X.pos i⟫_ℝ : ℂ)))) := by
        refine (Summable.of_norm_bounded (g := fun i => ‖c v‖ * ψ i) (hψ_sum.mul_left ‖c v‖) fun i => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn i),
          show -2 * (Real.pi : ℂ) * Complex.I * (⟪-v, X.pos i⟫_ℝ : ℂ) =
            ((-2 * Real.pi * ⟪-v, X.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left, hpsi_eq (-v) hnvF, (hsymm v hvF).2]
      have hsum_cast : ∑' i : X.Site, (ψ i : ℂ) = (q : ℂ) := by
        have hcast := Complex.ofRealCLM.map_tsum hψ_sum
        change ((∑' i : X.Site, ψ i : ℝ) : ℂ) = ∑' i : X.Site, (ψ i : ℂ) at hcast
        rw [← hcast, hpsi_sum]
      rw [hsum_cast, Complex.star_def, Complex.mul_conj', ← sq]
      rw [show (q : ℂ) ^ 2 - (‖c v‖ : ℂ) ^ 2 = ((q ^ 2 - ‖c v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hdet_pos v hvF hv0).ne', Complex.ofReal_one]
    · have hterm : ∀ i : X.Site,
          (ψ i : ℂ) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)) =
          ((q⁻¹ : ℝ) : ℂ) * (ψ i : ℂ) := by
        intro i
        have hMinv_i : Minv (E_x (X.pos i)) t = ((q⁻¹ : ℝ) : ℂ) * E_x (X.pos i) t := by
          simp only [Minv, if_pos ht, dif_neg hmatch]
        have hE1 : E_x (X.pos i) t * star (E_x (X.pos i) t) = 1 := by
          simp only [E_x, if_pos ht, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
            map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
          have : -2 * (Real.pi : ℂ) * Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ) +
              -2 * (Real.pi : ℂ) * -Complex.I * (⟪t, X.pos i⟫_ℝ : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
        rw [hMinv_i]
        calc (ψ i : ℂ) * (((q⁻¹ : ℝ) : ℂ) * E_x (X.pos i) t * star (E_x (X.pos i) t))
            = ((q⁻¹ : ℝ) : ℂ) * (ψ i : ℂ) * (E_x (X.pos i) t * star (E_x (X.pos i) t)) := by ring
          _ = ((q⁻¹ : ℝ) : ℂ) * (ψ i : ℂ) := by rw [hE1, mul_one]
      simp_rw [hterm]
      rw [tsum_mul_left]
      have hsum_cast : ∑' i : X.Site, (ψ i : ℂ) = (q : ℂ) := by
        have hcast := Complex.ofRealCLM.map_tsum hψ_sum
        change ((∑' i : X.Site, ψ i : ℝ) : ℂ) = ∑' i : X.Site, (ψ i : ℂ) at hcast
        rw [← hcast, hpsi_sum]
      rw [hsum_cast, ← Complex.ofReal_mul, inv_mul_cancel₀ hq.ne', Complex.ofReal_one]
  -- Integrate the pointwise identity over Ω and swap ∑' i and ∫ t!
  have hcount : Countable X.Site := by
    have hU : (Set.univ : Set X.Site) = ⋃ k : ℕ, (X.window k : Set X.Site) := by
      ext i; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, ConfigD.mem_window, true_iff]
      exact exists_nat_gt ‖X.pos i‖
    exact Set.countable_univ_iff.mp (hU ▸ Set.countable_iUnion fun k => (X.window k).countable_toSet)
  let Fterm : X.Site → E n → ℝ := fun i t =>
    ψ i * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)).re
  have hFterm_bound : ∀ i t, ‖Fterm i t‖ ≤ Ω.indicator (fun _ => ψ i * C_inv) t := by
    intro i t
    dsimp only [Fterm]
    by_cases ht : t ∈ Ω
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn i)]
      apply mul_le_mul_of_nonneg_left _ (hψ_nn i)
      calc
        |(Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)).re|
            ≤ ‖Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)‖ := Complex.abs_re_le_norm _
        _ = ‖Minv (E_x (X.pos i)) t‖ * ‖E_x (X.pos i) t‖ := by rw [norm_mul, norm_star]
        _ ≤ C_inv * 1 := mul_le_mul (hMinv_bound _ _) (hEx_bound _ _) (norm_nonneg _) hC_inv_pos.le
        _ = C_inv := mul_one _
    · simp [Minv, ht]
  have hFterm_int : ∀ i : X.Site, Integrable (Fterm i) := by
    intro i
    have hEx_m : Measurable (E_x (X.pos i)) :=
      Measurable.ite hΩ_open.measurableSet (Continuous.cexp (by fun_prop)).measurable measurable_const
    have hm : AEStronglyMeasurable (Fterm i) volume :=
      (measurable_const.mul (Complex.continuous_re.measurable.comp
        ((hMinv_meas (X.pos i)).mul (continuous_star.measurable.comp hEx_m)))).aestronglyMeasurable
    refine (integrable_indicator_iff hΩ_open.measurableSet |>.mpr
      (integrableOn_const (hs := hΩ_fin) (C := ψ i * C_inv))).mono' hm
      (Filter.Eventually.of_forall (hFterm_bound i))
  have hFterm_sum : Summable (fun i : X.Site => ∫ t : E n, ‖Fterm i t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
      ((hψ_sum.mul_right C_inv).mul_right (volume.real Ω))
    have hint_ind : Integrable (Ω.indicator (fun _ : E n => ψ i * C_inv)) :=
      integrable_indicator_iff hΩ_open.measurableSet |>.mpr (integrableOn_const (hs := hΩ_fin))
    calc
      ∫ t : E n, ‖Fterm i t‖ ≤ ∫ t : E n, Ω.indicator (fun _ => ψ i * C_inv) t :=
        integral_mono (hFterm_int i).norm hint_ind (hFterm_bound i)
      _ = ψ i * C_inv * volume.real Ω := by
        rw [integral_indicator_const _ hΩ_open.measurableSet, smul_eq_mul, mul_comm]
  have hswap := integral_tsum_of_summable_integral_norm hFterm_int hFterm_sum
  have hlhs_vol : ∫ t : E n, ∑' i : X.Site, Fterm i t = volume.real Ω := by
    have hcongr : (fun t : E n => ∑' i : X.Site, Fterm i t) = Ω.indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ω
      · rw [Set.indicator_of_mem ht]
        have hsum_c : Summable (fun i : X.Site =>
            (ψ i : ℂ) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t))) := by
          refine Summable.of_norm_bounded (g := fun i => ψ i * C_inv) (hψ_sum.mul_right C_inv) fun i => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hψ_nn i)]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_right (norm_nonneg _) (hEx_bound _ _)).trans (hMinv_bound _ _)) (hψ_nn i)
        have hre := Complex.reCLM.map_tsum hsum_c
        rw [hpt_one t ht] at hre
        change (1 : ℂ).re = ∑' i : X.Site, ((ψ i : ℂ) * (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t))).re at hre
        rw [Complex.one_re] at hre
        rw [hre]
        refine tsum_congr fun i => by simp [Fterm, Complex.mul_re]
      · simp [Fterm, Minv, ht]
    rw [hcongr, integral_indicator_const _ hΩ_open.measurableSet, smul_eq_mul, mul_one]
  have hrhs_le_q : ∑' i : X.Site, ∫ t : E n, Fterm i t ≤ q := by
    have hterm_le : ∀ i : X.Site, ∫ t : E n, Fterm i t ≤ ψ i := by
      intro i
      dsimp only [Fterm]
      rw [integral_const_mul]
      have hre_int : ∫ t : E n, (Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)).re =
          (∫ t : E n, Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)).re := by
        have hint_c : Integrable (fun t : E n => Minv (E_x (X.pos i)) t * star (E_x (X.pos i) t)) := by
          have hEx_m : Measurable (E_x (X.pos i)) :=
            Measurable.ite hΩ_open.measurableSet (Continuous.cexp (by fun_prop)).measurable measurable_const
          refine (integrable_indicator_iff hΩ_open.measurableSet |>.mpr
            (integrableOn_const (hs := hΩ_fin) (C := C_inv))).mono'
            ((hMinv_meas (X.pos i)).aestronglyMeasurable.mul
              (continuous_star.comp_aestronglyMeasurable hEx_m.aestronglyMeasurable))
            (Filter.Eventually.of_forall fun t => by
              by_cases ht : t ∈ Ω
              · rw [Set.indicator_of_mem ht, norm_mul, norm_star]
                exact (mul_le_of_le_one_right (norm_nonneg _) (hEx_bound _ _)).trans (hMinv_bound _ _)
              · simp [Minv, ht])
        exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c
      rw [hre_int]
      exact mul_le_of_le_one_right (hψ_nn i) (hdiag_le_one i)
    have hsum_int : Summable (fun i : X.Site => ∫ t : E n, Fterm i t) :=
      Summable.of_norm_bounded hFterm_sum (fun i => norm_integral_le_integral_norm _)
    rw [← hpsi_sum]
    exact Summable.tsum_le_tsum hterm_le hsum_int hψ_sum
  linarith [hlhs_vol, hswap, hrhs_le_q]

end AnnularFourierD4.Sampling
