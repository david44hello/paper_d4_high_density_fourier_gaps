-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Sec5

/-!
# Section 4: Fewest Directions for a Minimizing Probability on U

Proves the normalized (`s = 1`) classification of support line counts `{6, 9, 10, 11, 12}`
and tetrahedral 6-line minimizers for even probabilities on `U` with `λ̂ ≥ -1/3`.
Combined with Theorem 2 (support on `sU`), this immediately implies `section4_proposition`.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Shell Symmetry Invariance -/

lemma isShellSymmetry_refl : IsShellSymmetry (LinearIsometryEquiv.refl ℝ E4) := by
  simp [IsShellSymmetry]

lemma isShellSymmetry_symm {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    IsShellSymmetry g.symm := by
  rw [IsShellSymmetry] at hg ⊢
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hg] at hy
    rcases hy with ⟨z, hz, hyz⟩
    simpa [← hyz] using hz
  · intro hx
    have hxg : g x ∈ (shellU : Set E4) := by
      rw [← hg]
      exact ⟨x, hx, rfl⟩
    exact ⟨g x, hxg, g.symm_apply_apply x⟩

lemma isShellSymmetry_mem {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) {u : E4} (hu : u ∈ shellU) :
    g u ∈ shellU := by
  have : g u ∈ g '' (shellU : Set E4) := ⟨u, hu, rfl⟩
  rw [hg] at this
  exact this

lemma isShellSymmetry_preimage_compl {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    (g : E4 → E4) ⁻¹' (shellU : Set E4)ᶜ = (shellU : Set E4)ᶜ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe]
  constructor
  · intro h hx
    exact h (isShellSymmetry_mem hg hx)
  · intro h hgx
    have := isShellSymmetry_mem (isShellSymmetry_symm hg) hgx
    rw [g.symm_apply_apply] at this
    exact h this

lemma map_real_singleton_sym {lam : Measure E4} (g : E4 ≃ₗᵢ[ℝ] E4) (u : E4) :
    (lam.map g).real {u} = lam.real {g.symm u} := by
  rw [Measure.real, Measure.real, Measure.map_apply g.continuous.measurable (measurableSet_singleton u)]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h => by rw [← h, g.symm_apply_apply], fun h => by rw [h, g.apply_symm_apply]⟩

lemma fourierCos_map_sym {lam : Measure E4} (g : E4 ≃ₗᵢ[ℝ] E4) (ξ : E4) :
    fourierCos (lam.map g) ξ = fourierCos lam (g.symm ξ) := by
  rw [fourierCos, fourierCos]
  have hcont : Continuous (fun y : E4 => Real.cos (2 * Real.pi * ⟪ξ, y⟫_ℝ)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id))
  rw [integral_map g.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hin : ⟪ξ, g x⟫_ℝ = ⟪g.symm ξ, x⟫_ℝ := by
    calc ⟪ξ, g x⟫_ℝ = ⟪g (g.symm ξ), g x⟫_ℝ := by rw [g.apply_symm_apply]
      _ = ⟪g.symm ξ, x⟫_ℝ := g.inner_map_map (g.symm ξ) x
  rw [hin]

lemma isNormalizedShellOpt_map {lam : Measure E4} (hopt : IsNormalizedShellOpt lam)
    {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    IsNormalizedShellOpt (lam.map g) := by
  rcases hopt with ⟨⟨hprob, heven⟩, hsupp, hadm⟩
  have hm : Measurable (g : E4 → E4) := g.continuous.measurable
  have hprob_map : IsProbabilityMeasure (lam.map g) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp
  have heven_map : (lam.map g).map (fun x : E4 => -x) = lam.map g := by
    rw [Measure.map_map measurable_neg hm]
    have hcomm : (fun x : E4 => -x) ∘ (g : E4 → E4) = (g : E4 → E4) ∘ (fun x : E4 => -x) :=
      funext fun x => (map_neg g x).symm
    rw [hcomm, ← Measure.map_map hm measurable_neg, heven]
  refine ⟨⟨hprob_map, heven_map⟩, ?_, ?_⟩
  · rw [Measure.map_apply hm shellU.measurableSet.compl, isShellSymmetry_preimage_compl hg, hsupp]
  · refine ⟨fun ξ => ?_, lam.map g, ⟨hprob_map, heven_map⟩, fun _ => rfl⟩
    rw [weightOf, fourierCos_map_sym]
    exact hadm.1 (g.symm ξ)

lemma supportLineCount_map (lam : Measure E4) {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    supportLineCount 1 (lam.map g) = supportLineCount 1 lam := by
  rw [supportLineCount, supportLineCount]
  congr 1
  refine Finset.card_bij (fun u _ => g.symm u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, one_smul] at hu ⊢
    rw [map_real_singleton_sym] at hu
    exact ⟨isShellSymmetry_mem (isShellSymmetry_symm hg) hu.1, hu.2⟩
  · intro u₁ _ u₂ _ h
    exact g.symm.injective h
  · intro v hv
    rw [Finset.mem_filter, one_smul] at hv
    refine ⟨g v, ?_, g.symm_apply_apply v⟩
    rw [Finset.mem_filter, one_smul, map_real_singleton_sym, g.symm_apply_apply]
    exact ⟨isShellSymmetry_mem hg hv.1, hv.2⟩

/-! ## 2. Reference Tetrahedron Edges and `tetrahedralMeasure` -/

private def refTetEdgeSet : Finset E4 :=
  {stdBasis 0, -(stdBasis 0), stdBasis 1, -(stdBasis 1)} ∪
  (Finset.univ.filter (fun ε : Fin 4 → Bool => ε 2 = ε 3)).image halfSignVec

private lemma refTetEdges_eq : refTetEdges = refTetEdgeSet := by
  ext u
  simp only [refTetEdges, refTetVertices, refTetEdgeSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hne⟩, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · left; right; left; ext i; fin_cases i <;> simp [stdBasis]
    · right
      refine ⟨![false, false, false, false], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign] <;> norm_num
    · right
      refine ⟨![false, true, false, false], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · left; left; ext i; fin_cases i <;> simp [stdBasis]
    · exact absurd rfl hne
    · right
      refine ⟨![true, false, false, false], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · right
      refine ⟨![true, true, false, false], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · right
      refine ⟨![true, true, true, true], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign] <;> norm_num
    · right
      refine ⟨![false, true, true, true], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · exact absurd rfl hne
    · left; right; right; left; ext i; fin_cases i <;> simp [stdBasis]
    · right
      refine ⟨![true, false, true, true], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · right
      refine ⟨![false, false, true, true], rfl, ?_⟩
      ext i; fin_cases i <;> simp [halfSignVec, boolSign, stdBasis] <;> norm_num
    · left; right; right; right; ext i; fin_cases i <;> simp [stdBasis]
    · exact absurd rfl hne
  · intro hu
    let h : E4 := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
    rcases hu with (rfl | rfl | rfl | rfl) | ⟨ε, hε, rfl⟩
    · refine ⟨(stdBasis 0, 0), ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, ?_⟩, by simp⟩
      intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [stdBasis] at this
    · refine ⟨(0, stdBasis 0), ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, ?_⟩, by simp⟩
      intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [stdBasis] at this
    · refine ⟨(h, h - stdBasis 1), ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩, sub_sub_cancel h (stdBasis 1)⟩
      intro heq; have := congrArg (fun v : E4 => v 1) heq; simp [h, stdBasis] at this; linarith
    · refine ⟨(h - stdBasis 1, h), ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩, ?_⟩
      · intro heq; have := congrArg (fun v : E4 => v 1) heq; simp [h, stdBasis] at this
      · ext i; simp [h, stdBasis]
    · cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3
      all_goals
        try (rw [h2, h3] at hε; cases hε)
      · refine ⟨(0, h), ⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [h] at this
        · ext i; fin_cases i <;> simp [h, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(h - stdBasis 1, stdBasis 0), ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl)⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 2) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(0, h - stdBasis 1), ⟨⟨Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(h, stdBasis 0), ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 2) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(stdBasis 0, h), ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 2) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(h - stdBasis 1, 0), ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(stdBasis 0, h - stdBasis 1), ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 2) heq; simp [h, stdBasis] at this
        · ext i; fin_cases i <;> simp [h, stdBasis, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num
      · refine ⟨(h, 0), ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩, ?_⟩, ?_⟩
        · intro heq; have := congrArg (fun v : E4 => v 0) heq; simp [h] at this
        · ext i; fin_cases i <;> simp [h, halfSignVec, h0, h1, h2, h3, boolSign] <;> norm_num

private lemma tetrahedralMeasure_eq_map (g : E4 ≃ₗᵢ[ℝ] E4) :
    tetrahedralMeasure 1 g = (tetrahedralMeasure 1 (LinearIsometryEquiv.refl ℝ E4)).map g := by
  ext S hS
  rw [Measure.map_apply g.continuous.measurable hS]
  simp only [tetrahedralMeasure, smul_apply, measure_finset_sum_apply, smul_eq_mul,
    one_smul, LinearIsometryEquiv.coe_refl, id_eq]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (g.continuous.measurable hS)]
  simp [Set.indicator_apply]

private lemma tetrahedralMeasure_refl_eq_missingDir :
    tetrahedralMeasure 1 (LinearIsometryEquiv.refl ℝ E4) =
      missingDirMeasure ![0, 0, 1] ![0, 0, 1] := by
  ext S hS
  rw [tetrahedralMeasure, refTetEdges_eq]
  simp only [smul_apply, measure_finset_sum_apply, smul_eq_mul, one_smul,
    LinearIsometryEquiv.coe_refl, id_eq, missingDirMeasure, add_apply]
  have hdisj : Disjoint
      ({stdBasis 0, -(stdBasis 0), stdBasis 1, -(stdBasis 1)} : Finset E4)
      ((Finset.univ.filter (fun ε : Fin 4 → Bool => ε 2 = ε 3)).image halfSignVec) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 : u ∈ shellAxes := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      · exact Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      · exact Finset.mem_image.mpr ⟨(1, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      · exact Finset.mem_image.mpr ⟨(1, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
    have h2 : u ∈ shellHalfSigns := by
      rcases Finset.mem_image.mp hu2 with ⟨ε, _, rfl⟩
      exact Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp shellAxes_disjoint_shellHalfSigns h1 h2
  rw [refTetEdgeSet, Finset.sum_union hdisj, mul_add]
  have h12 : (12 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 12) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
    norm_num
  congr 1
  · have hnodup :
        ({stdBasis 0, -(stdBasis 0), stdBasis 1, -(stdBasis 1)} : Finset E4).sum (fun u => Measure.dirac u S) =
        Measure.dirac (stdBasis 0) S + Measure.dirac (-(stdBasis 0)) S +
        Measure.dirac (stdBasis 1) S + Measure.dirac (-(stdBasis 1)) S := by
      have hne01 : stdBasis 0 ≠ -(stdBasis 0) := stdBasis_ne_neg_stdBasis 0 0
      have hne02 : stdBasis 0 ≠ stdBasis 1 := fun h => by have := stdBasis_injective h; norm_num at this
      have hne03 : stdBasis 0 ≠ -(stdBasis 1) := stdBasis_ne_neg_stdBasis 0 1
      have hne12 : -(stdBasis 0) ≠ stdBasis 1 := (stdBasis_ne_neg_stdBasis 1 0).symm
      have hne13 : -(stdBasis 0) ≠ -(stdBasis 1) := fun h => hne02 (neg_inj.mp h)
      have hne23 : stdBasis 1 ≠ -(stdBasis 1) := stdBasis_ne_neg_stdBasis 1 1
      rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
      ring
    rw [hnodup, Fin.sum_univ_three]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
    norm_num [h12]
    ring
  · rw [Finset.sum_image (fun a _ b _ h => halfSignVec_injective h), Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, zero_mul, zero_add, one_mul]
    cases h2 : ε 2 <;> cases h3 : ε 3 <;> simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
    · norm_num; rw [h12]
    · norm_num
    · norm_num
    · norm_num; rw [h12]

private lemma missingDirParams_tet : MissingDirParams (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, 1] := by
  refine ⟨fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; norm_num
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · rw [Fin.sum_univ_three]; norm_num

private lemma tetrahedralMeasure_isNormalizedShellOpt {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    IsNormalizedShellOpt (tetrahedralMeasure 1 g) := by
  rw [tetrahedralMeasure_eq_map g, tetrahedralMeasure_refl_eq_missingDir]
  have hopt_refl : IsNormalizedShellOpt (missingDirMeasure ![0, 0, 1] ![0, 0, 1]) :=
    ((section5_proposition_proof.1 _).mpr ⟨![0, 0, 1], ![0, 0, 1], missingDirParams_tet, rfl⟩).1
  exact isNormalizedShellOpt_map hopt_refl hg

/-! ## 3. Direct Evaluation of `missingDirMeasure` on Singletons & Support Line Counts -/

private lemma missingDirMeasure_real_stdBasis {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) (i : Fin 3) :
    (missingDirMeasure β b).real {stdBasis i.castSucc} = (1 - β i) / 12 := by
  have hβ_le : β i ≤ 1 := by
    have hsum := hp.2.1
    rw [Fin.sum_univ_three] at hsum
    have h0 := hp.1 0; have h1 := hp.1 1; have h2 := hp.1 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  rw [Measure.real, missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
    measure_finset_sum_apply]
  have hhs : (∑ ε : Fin 4 → Bool,
      (ENNReal.ofReal ((1 + ∑ j : Fin 3, b j * boolSign (ε j.castSucc) * boolSign (ε 3)) / 24) •
        Measure.dirac (halfSignVec ε)) {stdBasis i.castSucc}) = 0 := by
    refine Finset.sum_eq_zero fun ε _ => ?_
    have hne : stdBasis i.castSucc ≠ halfSignVec ε := by
      intro heq
      have h1 : stdBasis i.castSucc ∈ shellAxes :=
        Finset.mem_image.mpr ⟨(i.castSucc, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      have h2 : halfSignVec ε ∈ shellHalfSigns :=
        Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
      rw [heq] at h1
      exact Finset.disjoint_left.mp shellAxes_disjoint_shellHalfSigns h1 h2
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  rw [hhs, add_zero, Finset.sum_eq_single i]
  · simp only [smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
      Set.indicator_of_notMem (show -(stdBasis i.castSucc) ∉ ({stdBasis i.castSucc} : Set E4) from
        fun h => stdBasis_ne_neg_stdBasis i.castSucc i.castSucc (Set.mem_singleton_iff.mp h).symm),
      add_zero, mul_one]
    exact ENNReal.toReal_ofReal (by linarith)
  · intro j _ hji
    have hne1 : stdBasis i.castSucc ≠ stdBasis j.castSucc := fun h =>
      hji (Fin.castSucc_injective _ (stdBasis_injective h)).symm
    have hne2 : stdBasis i.castSucc ≠ -(stdBasis j.castSucc) :=
      stdBasis_ne_neg_stdBasis i.castSucc j.castSucc
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne1, hne2]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma missingDirMeasure_real_neg_stdBasis {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) (i : Fin 3) :
    (missingDirMeasure β b).real {-(stdBasis i.castSucc)} = (1 - β i) / 12 := by
  have hopt := ((section5_proposition_proof.1 _).mpr ⟨β, b, hp, rfl⟩).1
  rw [even_real_singleton_neg hopt.1.2 (stdBasis i.castSucc)]
  exact missingDirMeasure_real_stdBasis hp i

private lemma missingDirMeasure_real_stdBasis3 {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    (missingDirMeasure β b).real {stdBasis 3} = 0 ∧
    (missingDirMeasure β b).real {-(stdBasis 3)} = 0 := by
  have h := (section5_proposition_proof.1 _).mpr ⟨β, b, hp, rfl⟩
  have h1 : (missingDirMeasure β b).real {stdBasis 3} = 0 := by
    rw [Measure.real, h.2]; simp
  have h2 : (missingDirMeasure β b).real {-(stdBasis 3)} = 0 := by
    rw [even_real_singleton_neg h.1.1.2 (stdBasis 3), h1]
  exact ⟨h1, h2⟩

private lemma missingDirParams_sum_abs_le_one_local {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    ∑ i : Fin 3, |b i| ≤ 1 := by
  have hterm : ∀ i : Fin 3, 2 * |b i| ≤ (if β i = 0 then 0 else (b i) ^ 2 / β i) + β i := by
    intro i
    by_cases h : β i = 0
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hp.2.2.1 i h, h]; simp
    · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
      have hpos : 0 < β i := lt_of_le_of_ne (hp.1 i) (Ne.symm h)
      have hsq : 0 ≤ (|b i| - β i) ^ 2 / β i := by positivity
      have heq : (|b i| - β i) ^ 2 / β i = (b i) ^ 2 / β i - 2 * |b i| + β i := by
        rw [sub_sq, sq_abs]; field_simp [hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith [hp.2.1, hp.2.2.2]

private lemma missingDirMeasure_real_halfSign {β b : Fin 3 → ℝ} (hp : MissingDirParams β b)
    (ε : Fin 4 → Bool) :
    (missingDirMeasure β b).real {halfSignVec ε} =
      (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24 := by
  have hnn : 0 ≤ (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24 := by
    have hge : -(∑ i : Fin 3, |b i|) ≤ ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      cases ε i.castSucc <;> cases ε 3 <;> simp [boolSign] <;> linarith [neg_abs_le (b i), le_abs_self (b i)]
    linarith [missingDirParams_sum_abs_le_one_local hp]
  rw [Measure.real, missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
    measure_finset_sum_apply]
  have hax : (∑ i : Fin 3,
      (ENNReal.ofReal ((1 - β i) / 12) •
        (Measure.dirac (stdBasis i.castSucc) + Measure.dirac (-(stdBasis i.castSucc))))
        {halfSignVec ε}) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : halfSignVec ε ∈ shellHalfSigns := Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
    have hne1 : halfSignVec ε ≠ stdBasis i.castSucc := fun heq => by
      have h1 : stdBasis i.castSucc ∈ shellAxes :=
        Finset.mem_image.mpr ⟨(i.castSucc, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      rw [← heq] at h1
      exact Finset.disjoint_left.mp shellAxes_disjoint_shellHalfSigns h1 h2
    have hne2 : halfSignVec ε ≠ -(stdBasis i.castSucc) := fun heq => by
      have h1 : -(stdBasis i.castSucc) ∈ shellAxes :=
        Finset.mem_image.mpr ⟨(i.castSucc, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
      rw [← heq] at h1
      exact Finset.disjoint_left.mp shellAxes_disjoint_shellHalfSigns h1 h2
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne1, hne2]
  rw [hax, zero_add, Finset.sum_eq_single ε]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    exact ENNReal.toReal_ofReal hnn
  · intro δ _ hδε
    have hne : halfSignVec ε ≠ halfSignVec δ := fun h => hδε (halfSignVec_injective h).symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  · intro h; exact absurd (Finset.mem_univ ε) h

private lemma supportLineCount_missingDir {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    supportLineCount 1 (missingDirMeasure β b) =
      ((Finset.univ.filter (fun i : Fin 3 => β i < 1)).card * 2 +
       (Finset.univ.filter (fun ε : Fin 4 → Bool =>
         0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))).card) / 2 := by
  rw [supportLineCount]
  congr 1
  have hsplit : (shellU.filter (fun u => 0 < (missingDirMeasure β b).real {(1 : ℝ) • u})).card =
      (shellAxes.filter (fun u => 0 < (missingDirMeasure β b).real {u})).card +
      (shellHalfSigns.filter (fun u => 0 < (missingDirMeasure β b).real {u})).card := by
    simp only [one_smul]
    change ((shellAxes ∪ shellHalfSigns).filter _).card = _
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) shellAxes_disjoint_shellHalfSigns)]
  rw [hsplit]
  congr 1
  · symm
    have hprod : (Finset.univ.filter (fun i : Fin 3 => β i < 1)).card * 2 =
        ((Finset.univ.filter (fun i : Fin 3 => β i < 1)) ×ˢ (Finset.univ : Finset Bool)).card := by
      rw [Finset.card_product]; simp
    rw [hprod]
    refine Finset.card_bij (fun p _ => signedAxisVec p.1.castSucc p.2) ?_ ?_ ?_
    · rintro ⟨i, sg⟩ hp_mem
      rw [Finset.mem_product, Finset.mem_filter] at hp_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨(i.castSucc, sg), Finset.mem_univ _, rfl⟩, ?_⟩
      cases sg
      · simp only [signedAxisVec, boolSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
        rw [missingDirMeasure_real_neg_stdBasis hp i]; linarith [hp_mem.1.2]
      · simp only [signedAxisVec, boolSign, ↓reduceIte, one_smul]
        rw [missingDirMeasure_real_stdBasis hp i]; linarith [hp_mem.1.2]
    · rintro ⟨i₁, s₁⟩ _ ⟨i₂, s₂⟩ _ h
      have h' : signedAxisVec (i₁.castSucc, s₁).1 (i₁.castSucc, s₁).2 =
          signedAxisVec (i₂.castSucc, s₂).1 (i₂.castSucc, s₂).2 := h
      rcases Prod.mk.inj (signedAxisVec_injective h') with ⟨hi, hs⟩
      exact Prod.ext (Fin.castSucc_injective _ hi) hs
    · intro u hu
      rw [Finset.mem_filter] at hu
      rcases Finset.mem_image.mp hu.1 with ⟨⟨j, sg⟩, _, rfl⟩
      have hj3 : j ≠ 3 := by
        rintro rfl
        cases sg
        · simp only [signedAxisVec, boolSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul] at hu
          linarith [(missingDirMeasure_real_stdBasis3 hp).2]
        · simp only [signedAxisVec, boolSign, ↓reduceIte, one_smul] at hu
          linarith [(missingDirMeasure_real_stdBasis3 hp).1]
      let i : Fin 3 := ⟨j.val, by omega⟩
      have hi_eq : i.castSucc = j := Fin.ext rfl
      refine ⟨(i, sg), ?_, by rw [hi_eq]⟩
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [← hi_eq] at hu
      cases sg
      · simp only [signedAxisVec, boolSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul] at hu
        rw [missingDirMeasure_real_neg_stdBasis hp i] at hu; linarith
      · simp only [signedAxisVec, boolSign, ↓reduceIte, one_smul] at hu
        rw [missingDirMeasure_real_stdBasis hp i] at hu; linarith
  · rw [shellHalfSigns, Finset.filter_image, Finset.card_image_of_injective _ halfSignVec_injective]
    congr 1
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, missingDirMeasure_real_halfSign hp ε]
    constructor <;> intro h <;> linarith

private lemma supportLineCount_tetrahedralMeasure {g : E4 ≃ₗᵢ[ℝ] E4} (hg : IsShellSymmetry g) :
    supportLineCount 1 (tetrahedralMeasure 1 g) = 6 := by
  rw [tetrahedralMeasure_eq_map g, supportLineCount_map _ hg, tetrahedralMeasure_refl_eq_missingDir,
    supportLineCount_missingDir missingDirParams_tet]
  have h1 : (Finset.univ.filter (fun i : Fin 3 => (![0, 0, 1] : Fin 3 → ℝ) i < 1)).card = 2 := by
    have : Finset.univ.filter (fun i : Fin 3 => (![0, 0, 1] : Fin 3 → ℝ) i < 1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [this]; decide
  have h2 : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
      0 < 1 + ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * boolSign (ε i.castSucc) * boolSign (ε 3))).card = 8 := by
    have heq : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
        0 < 1 + ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * boolSign (ε i.castSucc) * boolSign (ε 3))) =
        Finset.univ.filter (fun ε : Fin 4 → Bool => ε 2 = ε 3) := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, zero_mul, zero_add, one_mul]
      cases ε 2 <;> cases ε 3 <;> simp [boolSign] <;> norm_num
    rw [heq]; decide
  rw [h1, h2]

/-! ## 4. Explicit Witnesses for Line Counts `6, 9, 10, 11, 12` -/

private lemma exists_lineCount_9 :
    ∃ lam : Measure E4, IsNormalizedShellOpt lam ∧ supportLineCount 1 lam = 9 := by
  let β : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  let b : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  have hp : MissingDirParams β b := by
    refine ⟨fun i => by fin_cases i <;> norm_num [β], ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [β]
    · intro i hi; fin_cases i <;> simp [β, b] at hi ⊢
    · rw [Fin.sum_univ_three]; norm_num [β, b]
  refine ⟨missingDirMeasure β b, ((section5_proposition_proof.1 _).mpr ⟨β, b, hp, rfl⟩).1, ?_⟩
  rw [supportLineCount_missingDir hp]
  have h1 : (Finset.univ.filter (fun i : Fin 3 => β i < 1)).card = 3 := by
    have : Finset.univ.filter (fun i : Fin 3 => β i < 1) = Finset.univ := by
      ext i; fin_cases i <;> simp [β] <;> norm_num
    rw [this]; decide
  have h2 : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
      0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))).card = 12 := by
    have heq : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
        0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))) =
        Finset.univ.filter (fun ε : Fin 4 → Bool => ε 1 = ε 3 ∨ ε 2 = ε 3) := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, zero_mul, zero_add]
      cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> simp [boolSign] <;> norm_num
    rw [heq]; decide
  rw [h1, h2]

private lemma exists_lineCount_10 :
    ∃ lam : Measure E4, IsNormalizedShellOpt lam ∧ supportLineCount 1 lam = 10 := by
  let β : Fin 3 → ℝ := ![0, 0, 1]
  let b : Fin 3 → ℝ := ![0, 0, 0]
  have hp : MissingDirParams β b := by
    refine ⟨fun i => by fin_cases i <;> norm_num [β], ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [β]
    · intro i _; fin_cases i <;> simp [b]
    · rw [Fin.sum_univ_three]; norm_num [β, b]
  refine ⟨missingDirMeasure β b, ((section5_proposition_proof.1 _).mpr ⟨β, b, hp, rfl⟩).1, ?_⟩
  rw [supportLineCount_missingDir hp]
  have h1 : (Finset.univ.filter (fun i : Fin 3 => β i < 1)).card = 2 := by
    have : Finset.univ.filter (fun i : Fin 3 => β i < 1) = {0, 1} := by
      ext i; fin_cases i <;> simp [β]
    rw [this]; decide
  have h2 : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
      0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))).card = 16 := by
    have heq : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
        0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))) = Finset.univ := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      norm_num
    rw [heq]; decide
  rw [h1, h2]

private lemma exists_lineCount_12 :
    ∃ lam : Measure E4, IsNormalizedShellOpt lam ∧ supportLineCount 1 lam = 12 := by
  have hsupp : uniformShell (shellU : Set E4)ᶜ = 0 := by
    rw [uniformShell, Measure.smul_apply, measure_finset_sum_apply, smul_eq_mul]
    have hsum : (∑ u ∈ shellU, Measure.dirac u (shellU : Set E4)ᶜ) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Measure.dirac_apply' _ shellU.measurableSet.compl]
      simp [hu]
    rw [hsum, mul_zero]
  have hopt : IsNormalizedShellOpt uniformShell := by
    refine ⟨uniformShell_isEvenProb, hsupp, ?_⟩
    have heq : weightOf uniformShell = shellH := funext fun ξ => by
      rw [weightOf, shellH, fourierCos_uniformShell]
    rw [heq]
    exact shellH_admissible
  refine ⟨uniformShell, hopt, ?_⟩
  rw [supportLineCount]
  have hfilt : shellU.filter (fun u => 0 < uniformShell.real {(1 : ℝ) • u}) = shellU := by
    ext u
    simp only [Finset.mem_filter, one_smul, and_iff_left_iff_imp]
    intro hu
    rw [Measure.real, uniformShell, Measure.smul_apply, measure_finset_sum_apply, smul_eq_mul,
      Finset.sum_eq_single u]
    · rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
      simp only [Set.indicator_of_mem (Set.mem_singleton u), Pi.one_apply, mul_one]
      rw [ENNReal.toReal_inv]; norm_num
    · intro v _ hvu
      rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
      simp [hvu]
    · intro h; exact absurd hu h
  rw [hfilt, shellU_card]

/-! ## 5. Three Classes of `U` and Explicit Symmetries Sending Each Class to `shellAxes` -/

private def signProd (ε : Fin 4 → Bool) : ℝ :=
  boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)

private def classP : Finset E4 :=
  (Finset.univ.filter (fun ε : Fin 4 → Bool => signProd ε = 1)).image halfSignVec

private def classN : Finset E4 :=
  (Finset.univ.filter (fun ε : Fin 4 → Bool => signProd ε = -1)).image halfSignVec

private def flip3 : E4 ≃ₗᵢ[ℝ] E4 :=
  signedPerm (Equiv.refl _) ![true, true, true, false]

private lemma flip3_isShellSymmetry : IsShellSymmetry flip3 :=
  signedPerm_isShellSymmetry _ _

private lemma classP_disjoint_classN : Disjoint classP classN := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_image.mp hu1 with ⟨ε₁, hε₁, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨ε₂, hε₂, h⟩
  have heq : ε₂ = ε₁ := halfSignVec_injective h
  subst heq
  rw [Finset.mem_filter] at hε₁ hε₂
  linarith [hε₁.2, hε₂.2]

private lemma shellHalfSigns_eq_classP_union_classN : shellHalfSigns = classP ∪ classN := by
  ext u
  simp only [shellHalfSigns, classP, classN, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ε, rfl⟩
    have hpm : signProd ε = 1 ∨ signProd ε = -1 := by
      simp only [signProd]; cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> simp [boolSign]
    rcases hpm with h | h
    · exact Or.inl ⟨ε, h, rfl⟩
    · exact Or.inr ⟨ε, h, rfl⟩
  · rintro (⟨ε, _, rfl⟩ | ⟨ε, _, rfl⟩) <;> exact ⟨ε, rfl⟩

private lemma hadamard4_mem_classP_iff (u : E4) :
    u ∈ classP ↔ hadamard4 u ∈ shellAxes := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨ε, hε, rfl⟩
    rw [Finset.mem_filter] at hε
    have hsp := hε.2
    simp only [signProd] at hsp
    simp only [shellAxes, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3
    all_goals
      try (simp [h0, h1, h2, h3, boolSign] at hsp; norm_num at hsp)
    · refine ⟨0, false, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨2, false, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨1, false, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨3, false, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨3, true, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨1, true, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨2, true, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
    · refine ⟨0, true, ?_⟩; ext i; fin_cases i <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign, h0, h1, h2, h3] <;> norm_num
  · intro hu
    have hu_eq : u = hadamard4 (hadamard4 u) := (hadamard4.left_inv u).symm
    rw [hu_eq]
    rcases Finset.mem_image.mp hu with ⟨⟨i, sg⟩, _, hax⟩
    rw [← hax]
    simp only [classP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases i <;> cases sg
    · refine ⟨![false, false, false, false], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![true, true, true, true], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![false, true, false, true], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![true, false, true, false], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![false, false, true, true], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![true, true, false, false], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![false, true, true, false], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num
    · refine ⟨![true, false, false, true], by simp [signProd, boolSign], ?_⟩
      ext k; fin_cases k <;> simp [hadamard4, hadamard4Fun, halfSignVec, signedAxisVec, stdBasis, boolSign] <;> norm_num

private lemma flip3_mem_classP_iff (u : E4) :
    u ∈ classN ↔ flip3 u ∈ classP := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨ε, hε, rfl⟩
    rw [Finset.mem_filter] at hε
    simp only [classP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => if i = 3 then !(ε 3) else ε i, ?_, ?_⟩
    · simp only [signProd] at hε ⊢
      cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
        (simp [h0, h1, h2, h3, boolSign] at hε ⊢; try linarith)
    · ext i; cases h3 : ε 3 <;> fin_cases i <;>
        (simp [flip3, signedPerm, signedPermFun, halfSignVec, boolSign, h3]; first | rfl | ring)
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨ε, hε, hflip⟩
    rw [Finset.mem_filter] at hε
    have hu_eq : u = flip3 (flip3 u) := by
      ext i; fin_cases i <;> simp [flip3, signedPerm, signedPermFun, boolSign]
    rw [hu_eq, ← hflip]
    simp only [classN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => if i = 3 then !(ε 3) else ε i, ?_, ?_⟩
    · simp only [signProd] at hε ⊢
      cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;>
        (simp [h0, h1, h2, h3, boolSign] at hε ⊢; try linarith)
    · ext i; cases h3 : ε 3 <;> fin_cases i <;>
        (simp [flip3, signedPerm, signedPermFun, halfSignVec, boolSign, h3]; first | rfl | ring)

private lemma card_active_class_via_sym {lam : Measure E4} {C : Finset E4} {g : E4 ≃ₗᵢ[ℝ] E4}
    (hC : ∀ u : E4, u ∈ C ↔ g u ∈ shellAxes) :
    (C.filter (fun u => 0 < lam.real {u})).card =
      (shellAxes.filter (fun v => 0 < (lam.map g).real {v})).card := by
  refine Finset.card_bij (fun u _ => g u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    rw [map_real_singleton_sym, g.symm_apply_apply]
    exact ⟨(hC u).mp hu.1, hu.2⟩
  · intro u₁ _ u₂ _ h
    exact g.injective h
  · intro v hv
    rw [Finset.mem_filter, map_real_singleton_sym] at hv
    refine ⟨g.symm v, ?_, g.apply_symm_apply v⟩
    rw [Finset.mem_filter]
    refine ⟨(hC (g.symm v)).mpr ?_, hv.2⟩
    rw [g.apply_symm_apply]; exact hv.1

/-! ## 6. Axial Active Count and Two-Line Classification via Section 5 -/

private lemma activeAxes_card_eq_two_mul {lam : Measure E4} (hopt : IsNormalizedShellOpt lam) :
    (shellAxes.filter (fun u => 0 < lam.real {u})).card =
      2 * (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card := by
  rw [shellAxes, Finset.filter_image, Finset.card_image_of_injective _ signedAxisVec_injective]
  have hprod : (Finset.univ : Finset (Fin 4 × Bool)).filter
        (fun p => 0 < lam.real {signedAxisVec p.1 p.2}) =
      (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})) ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨i, sg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    cases sg
    · simp only [signedAxisVec, boolSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
      rw [even_real_singleton_neg hopt.1.2 (stdBasis i)]
    · simp only [signedAxisVec, boolSign, ↓reduceIte, one_smul]
  rw [hprod, Finset.card_product]
  simp [mul_comm]

private lemma activeAxes_ge_two {lam : Measure E4} (hopt : IsNormalizedShellOpt lam) :
    2 ≤ (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card := by
  by_contra hlt
  have hle1 : (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card ≤ 1 := by omega
  have hM0 := (normalizedShellOpt_three_classes hopt).1
  have hsum_le : (∑ i : Fin 4, 2 * lam.real {stdBasis i}) ≤ 1 / 6 := by
    have hfilt : (∑ i : Fin 4, 2 * lam.real {stdBasis i}) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i}),
          2 * lam.real {stdBasis i} := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp : 0 < lam.real {stdBasis i}
      · simp [hp]
      · have h0 : lam.real {stdBasis i} = 0 := le_antisymm (not_lt.mp hp) ENNReal.toReal_nonneg
        simp [hp, h0]
    rw [hfilt]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i}),
            2 * lam.real {stdBasis i}
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i}), (1 / 6 : ℝ) :=
          Finset.sum_le_sum fun i _ => normalizedShellOpt_axis_le hopt i
      _ = ((Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card : ℝ) * (1 / 6) := by
          simp
      _ ≤ 1 * (1 / 6) := by
          have : ((Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          linarith
      _ = 1 / 6 := one_mul _
  linarith

private lemma perm_send_two_three {i₀ i₁ : Fin 4} (hne : i₀ ≠ i₁) :
    ∃ σ : Equiv.Perm (Fin 4), σ 2 = i₀ ∧ σ 3 = i₁ := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 i₀
  let j₁ : Fin 4 := τ₁.symm i₁
  have hj1_ne2 : j₁ ≠ 2 := by
    intro h
    apply hne
    have : τ₁ j₁ = τ₁ 2 := congrArg τ₁ h
    simp [τ₁, j₁] at this
    exact this.symm
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 3 j₁
  refine ⟨τ₂.trans τ₁, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₂]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj1_ne2.symm]
    simp [τ₁]
  · simp [τ₂, j₁]

private lemma missingDir_flip3_neg :
    missingDirMeasure ![0, 0, 1] ![0, 0, -1] =
      (missingDirMeasure ![0, 0, 1] ![0, 0, 1]).map flip3 := by
  have hp_neg : MissingDirParams (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, -1] := by
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num
    · intro i hi; fin_cases i <;> simp at hi ⊢
    · rw [Fin.sum_univ_three]; norm_num
  have hopt1 : IsNormalizedShellOpt (missingDirMeasure ![0, 0, 1] ![0, 0, -1]) :=
    ((section5_proposition_proof.1 _).mpr ⟨![0, 0, 1], ![0, 0, -1], hp_neg, rfl⟩).1
  have hopt2 : IsNormalizedShellOpt ((missingDirMeasure ![0, 0, 1] ![0, 0, 1]).map flip3) :=
    isNormalizedShellOpt_map
      (((section5_proposition_proof.1 _).mpr ⟨![0, 0, 1], ![0, 0, 1], missingDirParams_tet, rfl⟩).1)
      flip3_isShellSymmetry
  have := hopt1.1.1
  have := hopt2.1.1
  rw [measure_eq_sum_dirac_of_shellU hopt1.2.1, measure_eq_sum_dirac_of_shellU hopt2.2.1]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 2
  rw [map_real_singleton_sym]
  have hflip3_symm : ∀ v : E4, flip3.symm v = flip3 v := fun v => by
    apply flip3.injective
    rw [flip3.apply_symm_apply]
    ext i; fin_cases i <;> simp [flip3, signedPerm, signedPermFun, boolSign]
  rw [hflip3_symm]
  rcases Finset.mem_union.mp hu with hax | hhs
  · rcases Finset.mem_image.mp hax with ⟨⟨i, sg⟩, _, rfl⟩
    fin_cases i <;> cases sg <;> simp only [signedAxisVec, boolSign, Bool.false_eq_true,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_smul, neg_smul]
    · have hfl : flip3 (-(stdBasis 0)) = -(stdBasis 0) := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_neg_stdBasis hp_neg 0
      have h2 := missingDirMeasure_real_neg_stdBasis missingDirParams_tet 0
      simpa using h1.trans h2.symm
    · have hfl : flip3 (stdBasis 0) = stdBasis 0 := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_stdBasis hp_neg 0
      have h2 := missingDirMeasure_real_stdBasis missingDirParams_tet 0
      simpa using h1.trans h2.symm
    · have hfl : flip3 (-(stdBasis 1)) = -(stdBasis 1) := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_neg_stdBasis hp_neg 1
      have h2 := missingDirMeasure_real_neg_stdBasis missingDirParams_tet 1
      simpa using h1.trans h2.symm
    · have hfl : flip3 (stdBasis 1) = stdBasis 1 := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_stdBasis hp_neg 1
      have h2 := missingDirMeasure_real_stdBasis missingDirParams_tet 1
      simpa using h1.trans h2.symm
    · have hfl : flip3 (-(stdBasis 2)) = -(stdBasis 2) := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_neg_stdBasis hp_neg 2
      have h2 := missingDirMeasure_real_neg_stdBasis missingDirParams_tet 2
      simpa using h1.trans h2.symm
    · have hfl : flip3 (stdBasis 2) = stdBasis 2 := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl]
      have h1 := missingDirMeasure_real_stdBasis hp_neg 2
      have h2 := missingDirMeasure_real_stdBasis missingDirParams_tet 2
      simpa using h1.trans h2.symm
    · have hfl : flip3 (-(stdBasis 3)) = stdBasis 3 := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl, (missingDirMeasure_real_stdBasis3 hp_neg).2,
        (missingDirMeasure_real_stdBasis3 missingDirParams_tet).1]
    · have hfl : flip3 (stdBasis 3) = -(stdBasis 3) := by
        ext k; fin_cases k <;> simp [flip3, signedPerm, signedPermFun, stdBasis, boolSign]
      rw [hfl, (missingDirMeasure_real_stdBasis3 hp_neg).1,
        (missingDirMeasure_real_stdBasis3 missingDirParams_tet).2]
  · rcases Finset.mem_image.mp hhs with ⟨ε, _, rfl⟩
    have hfl : flip3 (halfSignVec ε) = halfSignVec (fun i => if i = 3 then !(ε 3) else ε i) := by
      ext k; cases h3 : ε 3 <;> fin_cases k <;>
        (simp [flip3, signedPerm, signedPermFun, halfSignVec, boolSign, h3]; first | rfl | ring)
    rw [hfl, missingDirMeasure_real_halfSign hp_neg, missingDirMeasure_real_halfSign missingDirParams_tet]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, zero_mul, zero_add, one_mul,
      Fin.reduceEq, ↓reduceIte]
    cases ε 2 <;> cases ε 3 <;> simp [boolSign]

/-- If a normalized optimizer has exactly 2 active axial lines, then either it has `10` support
lines, or it equals `tetrahedralMeasure 1 g` for some `IsShellSymmetry g` (6 support lines). -/
private lemma two_active_axes_dichotomy {lam : Measure E4} (hopt : IsNormalizedShellOpt lam)
    (h2 : (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card = 2) :
    supportLineCount 1 lam = 10 ∨
      ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ lam = tetrahedralMeasure 1 g := by
  have hzero_card : (Finset.univ.filter (fun i : Fin 4 => ¬ 0 < lam.real {stdBasis i})).card = 2 := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i}))
        (Finset.univ.filter (fun i : Fin 4 => ¬ 0 < lam.real {stdBasis i})) :=
      Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
    have hunion :
        (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})) ∪
        (Finset.univ.filter (fun i : Fin 4 => ¬ 0 < lam.real {stdBasis i})) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have htot : (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card +
        (Finset.univ.filter (fun i : Fin 4 => ¬ 0 < lam.real {stdBasis i})).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
    omega
  have hgt1 : 1 < (Finset.univ.filter (fun i : Fin 4 => ¬ 0 < lam.real {stdBasis i})).card := by omega
  obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp hgt1
  rw [Finset.mem_filter] at hi₀ hi₁
  obtain ⟨σ, hσ2, hσ3⟩ := perm_send_two_three hne
  let gperm : E4 ≃ₗᵢ[ℝ] E4 := signedPerm σ (fun _ => true)
  have hgperm : IsShellSymmetry gperm := signedPerm_isShellSymmetry _ _
  let μ : Measure E4 := lam.map gperm
  have hμ_opt : IsNormalizedShellOpt μ := isNormalizedShellOpt_map hopt hgperm
  have hsymm_std : ∀ j : Fin 4, gperm.symm (stdBasis j) = stdBasis (σ j) := by
    intro j
    ext k
    change boolSign true * stdBasis j (σ.symm k) = stdBasis (σ j) k
    simp only [boolSign, ↓reduceIte, one_mul, stdBasis, WithLp.ofLp_toLp]
    by_cases h : k = σ j
    · subst h; simp
    · have h' : σ.symm k ≠ j := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
      simp [h, h']
  have hμ2_real : μ.real {stdBasis 2} = 0 := by
    rw [map_real_singleton_sym, hsymm_std 2, hσ2]
    exact le_antisymm (not_lt.mp hi₀.2) ENNReal.toReal_nonneg
  have hμ3_real : μ.real {stdBasis 3} = 0 := by
    rw [map_real_singleton_sym, hsymm_std 3, hσ3]
    exact le_antisymm (not_lt.mp hi₁.2) ENNReal.toReal_nonneg
  have hμ3_zero : μ {stdBasis 3} = 0 := by
    have := hμ_opt.1.1
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hμ3_real
    exact hμ3_real.resolve_right (measure_ne_top μ {stdBasis 3})
  obtain ⟨β, b, hp, hμ_eq⟩ := (section5_proposition_proof.1 μ).mp ⟨hμ_opt, hμ3_zero⟩
  have hβ2 : β 2 = 1 := by
    have h2' := missingDirMeasure_real_stdBasis hp 2
    rw [← hμ_eq] at h2'
    change μ.real {stdBasis 2} = (1 - β 2) / 12 at h2'
    linarith
  have hβ0 : β 0 = 0 := by
    have hsum := hp.2.1; rw [Fin.sum_univ_three] at hsum
    linarith [hp.1 0, hp.1 1]
  have hβ1 : β 1 = 0 := by
    have hsum := hp.2.1; rw [Fin.sum_univ_three] at hsum
    linarith [hp.1 0, hp.1 1]
  have hb0 : b 0 = 0 := hp.2.2.1 0 hβ0
  have hb1 : b 1 = 0 := hp.2.2.1 1 hβ1
  have hβ_eq : β = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [hβ0, hβ1, hβ2]
  have hb2_bounds : -1 ≤ b 2 ∧ b 2 ≤ 1 := by
    have hq := hp.2.2.2
    rw [Fin.sum_univ_three, hβ0, hβ1, hβ2] at hq
    norm_num at hq
    exact abs_le.mp hq
  have hb_eq : b = ![0, 0, b 2] := by
    ext i; fin_cases i <;> simp [hb0, hb1]
  have hlam_eq : lam = μ.map gperm.symm := by
    simp only [μ]
    rw [Measure.map_map gperm.symm.continuous.measurable gperm.continuous.measurable]
    have : (gperm.symm : E4 → E4) ∘ (gperm : E4 → E4) = id := funext fun x => gperm.symm_apply_apply x
    rw [this, Measure.map_id]
  by_cases ht1 : b 2 = 1
  · right
    refine ⟨gperm.symm, isShellSymmetry_symm hgperm, ?_⟩
    rw [hlam_eq, hμ_eq, hβ_eq, hb_eq, ht1, ← tetrahedralMeasure_refl_eq_missingDir,
      ← tetrahedralMeasure_eq_map]
  · by_cases htm1 : b 2 = -1
    · right
      refine ⟨flip3.trans gperm.symm, isShellSymmetry_trans flip3_isShellSymmetry (isShellSymmetry_symm hgperm), ?_⟩
      rw [hlam_eq, hμ_eq, hβ_eq, hb_eq, htm1, missingDir_flip3_neg, ← tetrahedralMeasure_refl_eq_missingDir,
        Measure.map_map gperm.symm.continuous.measurable flip3.continuous.measurable,
        tetrahedralMeasure_eq_map (flip3.trans gperm.symm)]
      rfl
    · left
      have ht_lt : -1 < b 2 ∧ b 2 < 1 :=
        ⟨lt_of_le_of_ne hb2_bounds.1 (Ne.symm htm1), lt_of_le_of_ne hb2_bounds.2 ht1⟩
      have hcnt : supportLineCount 1 lam = supportLineCount 1 μ := (supportLineCount_map lam hgperm).symm
      rw [hcnt, hμ_eq, supportLineCount_missingDir hp]
      have h1 : (Finset.univ.filter (fun i : Fin 3 => β i < 1)).card = 2 := by
        have : Finset.univ.filter (fun i : Fin 3 => β i < 1) = {0, 1} := by
          ext i; fin_cases i <;> simp [hβ0, hβ1, hβ2]
        rw [this]; decide
      have h2' : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
          0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))).card = 16 := by
        have heq : (Finset.univ.filter (fun ε : Fin 4 → Bool =>
            0 < 1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3))) = Finset.univ := by
          ext ε
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three, hb0, hb1,
            zero_mul, zero_add, Fin.reduceCastSucc]
          cases ε 2 <;> cases ε 3 <;> simp [boolSign] <;> linarith
        rw [heq]; decide
      rw [h1, h2']

/-! ## 7. Main Theorem: Normalized Section 4 Classification -/

/-- Normalized (`s = 1`) Section 4 classification on `U`:
1. The possible support line counts of `IsNormalizedShellOpt` measures are `{6, 9, 10, 11, 12}`.
2. A normalized optimizer has 6 support lines iff it is `tetrahedralMeasure 1 g` for some
   orthogonal symmetry `g` of `U`. -/
theorem section4_normalized_proof :
    ({k : ℕ | ∃ lam : Measure E4,
        IsNormalizedShellOpt lam ∧ supportLineCount 1 lam = k} =
      ({6, 9, 10, 11, 12} : Set ℕ)) ∧
    (∀ lam : Measure E4, IsNormalizedShellOpt lam →
      (supportLineCount 1 lam = 6 ↔
        ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ lam = tetrahedralMeasure 1 g)) := by
  have hmain : ∀ lam : Measure E4, IsNormalizedShellOpt lam →
      (supportLineCount 1 lam ∈ ({9, 10, 11, 12} : Set ℕ)) ∨
        ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ lam = tetrahedralMeasure 1 g := by
    intro lam hopt
    let gP : E4 ≃ₗᵢ[ℝ] E4 := hadamard4
    let gN : E4 ≃ₗᵢ[ℝ] E4 := flip3.trans hadamard4
    have hgP : IsShellSymmetry gP := hadamard4_isShellSymmetry
    have hgN : IsShellSymmetry gN := isShellSymmetry_trans flip3_isShellSymmetry hadamard4_isShellSymmetry
    have hoptP : IsNormalizedShellOpt (lam.map gP) := isNormalizedShellOpt_map hopt hgP
    have hoptN : IsNormalizedShellOpt (lam.map gN) := isNormalizedShellOpt_map hopt hgN
    set k0 := (Finset.univ.filter (fun i : Fin 4 => 0 < lam.real {stdBasis i})).card
    set kP := (Finset.univ.filter (fun i : Fin 4 => 0 < (lam.map gP).real {stdBasis i})).card
    set kN := (Finset.univ.filter (fun i : Fin 4 => 0 < (lam.map gN).real {stdBasis i})).card
    have hk0_ge : 2 ≤ k0 := activeAxes_ge_two hopt
    have hkP_ge : 2 ≤ kP := activeAxes_ge_two hoptP
    have hkN_ge : 2 ≤ kN := activeAxes_ge_two hoptN
    have hk0_le : k0 ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
    have hkP_le : kP ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
    have hkN_le : kN ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
    by_cases h2_0 : k0 = 2
    · rcases two_active_axes_dichotomy hopt h2_0 with h10 | ⟨g, hg, rfl⟩
      · exact Or.inl (by simp [h10])
      · exact Or.inr ⟨g, hg, rfl⟩
    · by_cases h2_P : kP = 2
      · rcases two_active_axes_dichotomy hoptP h2_P with h10 | ⟨g, hg, hEq⟩
        · rw [supportLineCount_map lam hgP] at h10
          exact Or.inl (by simp [h10])
        · right
          refine ⟨g.trans gP.symm, isShellSymmetry_trans hg (isShellSymmetry_symm hgP), ?_⟩
          have hlam_eq : lam = (lam.map gP).map gP.symm := by
            rw [Measure.map_map gP.symm.continuous.measurable gP.continuous.measurable]
            have : (gP.symm : E4 → E4) ∘ (gP : E4 → E4) = id := funext fun x => gP.symm_apply_apply x
            rw [this, Measure.map_id]
          rw [hlam_eq, hEq, tetrahedralMeasure_eq_map g, tetrahedralMeasure_eq_map (g.trans gP.symm),
            Measure.map_map gP.symm.continuous.measurable g.continuous.measurable]
          rfl
      · by_cases h2_N : kN = 2
        · rcases two_active_axes_dichotomy hoptN h2_N with h10 | ⟨g, hg, hEq⟩
          · rw [supportLineCount_map lam hgN] at h10
            exact Or.inl (by simp [h10])
          · right
            refine ⟨g.trans gN.symm, isShellSymmetry_trans hg (isShellSymmetry_symm hgN), ?_⟩
            have hlam_eq : lam = (lam.map gN).map gN.symm := by
              rw [Measure.map_map gN.symm.continuous.measurable gN.continuous.measurable]
              have : (gN.symm : E4 → E4) ∘ (gN : E4 → E4) = id := funext fun x => gN.symm_apply_apply x
              rw [this, Measure.map_id]
            rw [hlam_eq, hEq, tetrahedralMeasure_eq_map g, tetrahedralMeasure_eq_map (g.trans gN.symm),
              Measure.map_map gN.symm.continuous.measurable g.continuous.measurable]
            rfl
        · left
          have hcard : (shellU.filter (fun u => 0 < lam.real {(1 : ℝ) • u})).card =
              2 * k0 + 2 * kP + 2 * kN := by
            simp only [one_smul]
            have hu : shellU = shellAxes ∪ (classP ∪ classN) := by
              rw [← shellHalfSigns_eq_classP_union_classN]; rfl
            rw [hu, Finset.filter_union, Finset.filter_union]
            have hd1 : Disjoint (shellAxes.filter (fun u => 0 < lam.real {u}))
                (classP.filter (fun u => 0 < lam.real {u}) ∪ classN.filter (fun u => 0 < lam.real {u})) := by
              rw [← Finset.filter_union, ← shellHalfSigns_eq_classP_union_classN]
              exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) shellAxes_disjoint_shellHalfSigns
            have hd2 : Disjoint (classP.filter (fun u => 0 < lam.real {u}))
                (classN.filter (fun u => 0 < lam.real {u})) :=
              Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) classP_disjoint_classN
            rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
            have hc0 : (shellAxes.filter (fun u => 0 < lam.real {u})).card = 2 * k0 :=
              activeAxes_card_eq_two_mul hopt
            have hcP : (classP.filter (fun u => 0 < lam.real {u})).card = 2 * kP := by
              rw [card_active_class_via_sym hadamard4_mem_classP_iff, activeAxes_card_eq_two_mul hoptP]
            have hcN : (classN.filter (fun u => 0 < lam.real {u})).card = 2 * kN := by
              have hCN : ∀ u : E4, u ∈ classN ↔ gN u ∈ shellAxes := fun u => by
                rw [flip3_mem_classP_iff, hadamard4_mem_classP_iff]; rfl
              rw [card_active_class_via_sym hCN, activeAxes_card_eq_two_mul hoptN]
            rw [hc0, hcP, hcN]; omega
          have hcnt : supportLineCount 1 lam = k0 + kP + kN := by
            rw [supportLineCount, hcard]; omega
          rw [hcnt]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
  constructor
  · ext k
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hopt, rfl⟩
      rcases hmain lam hopt with h912 | ⟨g, hg, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h912
        tauto
      · left; exact supportLineCount_tetrahedralMeasure hg
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨tetrahedralMeasure 1 (LinearIsometryEquiv.refl ℝ E4),
          tetrahedralMeasure_isNormalizedShellOpt isShellSymmetry_refl,
          supportLineCount_tetrahedralMeasure isShellSymmetry_refl⟩
      · exact exists_lineCount_9
      · exact exists_lineCount_10
      · obtain ⟨lam, hopt, _, h11, _⟩ := section5_proposition_proof.2
        exact ⟨lam, hopt, h11⟩
      · exact exists_lineCount_12
  · intro lam hopt
    constructor
    · intro h6
      rcases hmain lam hopt with h912 | htet
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h912
        omega
      · exact htet
    · rintro ⟨g, hg, rfl⟩
      exact supportLineCount_tetrahedralMeasure hg

end CheckerboardWeights
