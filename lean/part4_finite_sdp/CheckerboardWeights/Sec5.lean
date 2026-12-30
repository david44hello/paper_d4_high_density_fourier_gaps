-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Core

/-!
# Section 5: Classification of Minimizing Probabilities Omitting a Direction

Proves `section5_proposition` unconditionally from Lean's three standard axioms, and
exports reusable discrete-shell Fourier & Walsh identities for `IsNormalizedShellOpt`
(also used in Section 4).
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## 1. Shared Discrete-Shell Representation & Master Identity for `IsNormalizedShellOpt` -/

lemma stdBasis_ne_neg_stdBasis (i j : Fin 4) : stdBasis i ≠ -(stdBasis j) := by
  intro h
  have hi := congrFun (congrArg WithLp.ofLp h) i
  change (if i = i then (1 : ℝ) else 0) = -(if i = j then (1 : ℝ) else 0) at hi
  by_cases hij : i = j <;> simp [hij] at hi <;> norm_num at hi

lemma stdBasis_injective : Function.Injective stdBasis := by
  intro i j h
  by_contra hij
  have hi := congrFun (congrArg WithLp.ofLp h) i
  change (if i = i then (1 : ℝ) else 0) = (if i = j then (1 : ℝ) else 0) at hi
  simp [hij] at hi

lemma shellAxes_disjoint_shellHalfSigns : Disjoint shellAxes shellHalfSigns := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_image.mp hu1 with ⟨⟨i, b⟩, _, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨ε, _, h⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) i
  change boolSign (ε i) / 2 = boolSign b * (if i = i then (1 : ℝ) else 0) at h0
  cases hε : ε i <;> cases b <;> simp [hε, boolSign] at h0 <;> norm_num at h0

lemma sum_shellU {M : Type*} [AddCommMonoid M] (f : E4 → M) :
    ∑ u ∈ shellU, f u =
      (∑ i : Fin 4, (f (stdBasis i) + f (-(stdBasis i)))) +
      ∑ ε : Fin 4 → Bool, f (halfSignVec ε) := by
  change ∑ u ∈ shellAxes ∪ shellHalfSigns, f u = _
  rw [Finset.sum_union shellAxes_disjoint_shellHalfSigns]
  congr 1
  · rw [shellAxes, Finset.sum_image (fun a _ b _ h => signedAxisVec_injective h)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [signedAxisVec, boolSign]
  · rw [shellHalfSigns, Finset.sum_image (fun a _ b _ h => halfSignVec_injective h)]

lemma measure_finset_sum_apply {α : Type*} (s : Finset α) (μ : α → Measure E4) (S : Set E4) :
    (∑ a ∈ s, μ a) S = ∑ a ∈ s, μ a S := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons, Measure.add_apply, ih]

lemma integrable_finset_sum_measure_local {α : Type*} (s : Finset α) (μ : α → Measure E4)
    (f : E4 → ℝ) (hf : ∀ a ∈ s, Integrable f (μ a)) :
    Integrable f (∑ a ∈ s, μ a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add_measure
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma integral_finset_sum_measure_local {α : Type*} (s : Finset α) (μ : α → Measure E4)
    (f : E4 → ℝ) (hf : ∀ a ∈ s, Integrable f (μ a)) :
    ∫ x, f x ∂(∑ a ∈ s, μ a) = ∑ a ∈ s, ∫ x, f x ∂(μ a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons]
    rw [integral_add_measure (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum_measure_local s μ f fun b hb => hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_cons_of_mem hb)]

lemma measure_eq_sum_dirac_of_shellU {lam : Measure E4} [IsFiniteMeasure lam]
    (hsupp : lam (shellU : Set E4)ᶜ = 0) :
    lam = ∑ u ∈ shellU, ENNReal.ofReal (lam.real {u}) • Measure.dirac u := by
  ext S hS
  rw [measure_finset_sum_apply]
  have hsplit : lam S = lam (S ∩ (shellU : Set E4)) + lam (S ∩ (shellU : Set E4)ᶜ) := by
    rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)
      (hS.inter shellU.measurableSet.compl), ← Set.inter_union_distrib_left, Set.union_compl_self,
      Set.inter_univ]
  have hzero : lam (S ∩ (shellU : Set E4)ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hsupp
  rw [hsplit, hzero, add_zero]
  have hinter : S ∩ (shellU : Set E4) = ⋃ u ∈ shellU.filter (· ∈ S), ({u} : Set E4) := by
    ext x
    simp [Set.mem_inter_iff, Finset.mem_filter, and_comm]
  rw [hinter, measure_biUnion_finset]
  · trans ∑ u ∈ shellU, if u ∈ S then lam {u} else 0
    · rw [Finset.sum_filter]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_apply]
      by_cases hu : u ∈ S
      · simp [hu, Measure.real, ENNReal.ofReal_toReal (measure_ne_top lam {u})]
      · simp [hu]
  · intro u _ v _ huv
    exact Set.disjoint_singleton.mpr huv
  · intro u _
    exact measurableSet_singleton u

lemma integral_of_shellU {lam : Measure E4} [IsFiniteMeasure lam]
    (hsupp : lam (shellU : Set E4)ᶜ = 0) (f : E4 → ℝ) :
    ∫ x, f x ∂lam = ∑ u ∈ shellU, lam.real {u} * f u := by
  conv_lhs => rw [measure_eq_sum_dirac_of_shellU hsupp]
  have hfin : ∀ u ∈ shellU, Integrable f (ENNReal.ofReal (lam.real {u}) • Measure.dirac u) := by
    intro u _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure_local _ _ _ hfin]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hnn : 0 ≤ lam.real {u} := ENNReal.toReal_nonneg
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hnn]

lemma even_real_singleton_neg {lam : Measure E4} (heven : lam.map (fun x : E4 => -x) = lam) (u : E4) :
    lam.real {-u} = lam.real {u} := by
  rw [Measure.real, Measure.real]
  congr 1
  conv_lhs => rw [← heven]
  rw [Measure.map_apply measurable_neg (measurableSet_singleton (-u))]
  have hpre : (fun x : E4 => -x) ⁻¹' {-u} = {u} := by
    ext x; simp
  rw [hpre]

lemma fourierCos_of_shellU_even {lam : Measure E4} (hep : IsEvenProb lam)
    (hsupp : lam (shellU : Set E4)ᶜ = 0) (ξ : E4) :
    fourierCos lam ξ =
      (∑ i : Fin 4, (2 * lam.real {stdBasis i}) * Real.cos (2 * Real.pi * ξ i)) +
      ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
        Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i) := by
  have := hep.1
  rw [fourierCos, integral_of_shellU hsupp, sum_shellU]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [even_real_singleton_neg hep.2 (stdBasis i)]
    have hin1 : ⟪ξ, stdBasis i⟫_ℝ = ξ i := by
      simp [PiLp.inner_apply, stdBasis]
    have hin2 : ⟪ξ, -(stdBasis i)⟫_ℝ = -(ξ i) := by
      rw [inner_neg_right, hin1]
    rw [hin1, hin2, mul_neg, Real.cos_neg]
    ring
  · refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    have hin : 2 * Real.pi * ⟪ξ, halfSignVec ε⟫_ℝ =
        Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, halfSignVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hin]

lemma fourierCos_ge_neg_one_third_of_admissible {lam : Measure E4}
    (hadm : Admissible (weightOf lam)) (ξ : E4) :
    -(1 / 3 : ℝ) ≤ fourierCos lam ξ := by
  have hnn := hadm.1 ξ
  rw [weightOf] at hnn
  linarith

private def flipCoord (k : Fin 4) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun ε m := if m = k then !(ε m) else ε m
  invFun ε m := if m = k then !(ε m) else ε m
  left_inv ε := by ext m; by_cases h : m = k <;> simp [h]
  right_inv ε := by ext m; by_cases h : m = k <;> simp [h]

private def flipAll : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun ε m := !(ε m)
  invFun ε m := !(ε m)
  left_inv ε := by ext m; simp
  right_inv ε := by ext m; simp

/-- Three-class mass identity: for any `IsNormalizedShellOpt lam`, the axial class, the
positive-parity half-sign class, and the negative-parity half-sign class each have mass `1/3`. -/
lemma normalizedShellOpt_three_classes {lam : Measure E4} (hopt : IsNormalizedShellOpt lam) :
    (∑ i : Fin 4, 2 * lam.real {stdBasis i} = 1 / 3) ∧
    (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} = 2 / 3) ∧
    (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
      (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) = 0) := by
  rcases hopt with ⟨hep, hsupp, hadm⟩
  have := hep.1
  let a : Fin 4 → ℝ := fun i => 2 * lam.real {stdBasis i}
  let w : (Fin 4 → Bool) → ℝ := fun ε => lam.real {halfSignVec ε}
  let sgn : (Fin 4 → Bool) → ℝ := fun ε =>
    boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)
  let M0 : ℝ := ∑ i : Fin 4, a i
  let Mp : ℝ := ∑ ε : Fin 4 → Bool, if sgn ε = 1 then w ε else 0
  let Mm : ℝ := ∑ ε : Fin 4 → Bool, if sgn ε = -1 then w ε else 0
  have hsgn_pm : ∀ ε : Fin 4 → Bool, sgn ε = 1 ∨ sgn ε = -1 := by
    intro ε
    simp only [sgn]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> simp [boolSign]
  have hsum_w : ∑ ε : Fin 4 → Bool, w ε = Mp + Mm := by
    simp only [Mp, Mm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rcases hsgn_pm ε with h | h <;> rw [h] <;> norm_num
  have hdiff_w : ∑ ε : Fin 4 → Bool, w ε * sgn ε = Mp - Mm := by
    simp only [Mp, Mm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rcases hsgn_pm ε with h | h <;> rw [h] <;> norm_num
  have htot : M0 + (Mp + Mm) = 1 := by
    have h1 : (∫ _x, (1 : ℝ) ∂lam) = 1 := by simp
    rw [integral_of_shellU hsupp, sum_shellU] at h1
    have hax : ∑ i : Fin 4, (lam.real {stdBasis i} * 1 + lam.real {-stdBasis i} * 1) = M0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [even_real_singleton_neg hep.2 (stdBasis i)]
      simp only [a]; ring
    have hhs : ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * 1 = Mp + Mm := by
      simp only [mul_one]; exact hsum_w
    linarith
  have hM0_ge : 1 / 3 ≤ M0 := by
    have hge := fourierCos_ge_neg_one_third_of_admissible hadm (stdBasis 0)
    rw [fourierCos_of_shellU_even hep hsupp] at hge
    have hax : (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * stdBasis 0 i)) = M0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i * Real.cos (2 * Real.pi * (if i = 0 then (1 : ℝ) else 0)) = a i
      by_cases hi : i = 0 <;> simp [hi, Real.cos_two_pi]
    have hhs : (∑ ε : Fin 4 → Bool, w ε *
        Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * stdBasis 0 i)) = -(Mp + Mm) := by
      rw [← hsum_w, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hsum_e : (∑ i : Fin 4, boolSign (ε i) * stdBasis 0 i) = boolSign (ε 0) := by
        rw [Fin.sum_univ_four]
        simp [stdBasis]
      rw [hsum_e]
      cases ε 0 <;> simp [boolSign, Real.cos_pi]
    change (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * stdBasis 0 i)) +
        ∑ ε : Fin 4 → Bool, w ε * Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * stdBasis 0 i) ≥ _ at hge
    linarith
  have hMp_ge : 1 / 3 ≤ Mp := by
    have hge := fourierCos_ge_neg_one_third_of_admissible hadm (halfSignVec (fun _ => true))
    rw [fourierCos_of_shellU_even hep hsupp] at hge
    have hax : (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * halfSignVec (fun _ => true) i)) = -M0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : 2 * Real.pi * halfSignVec (fun _ => true) i = Real.pi := by
        change 2 * Real.pi * (1 / 2) = Real.pi; ring
      rw [hc, Real.cos_pi]; ring
    have hhs : (∑ ε : Fin 4 → Bool, w ε *
        Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * halfSignVec (fun _ => true) i)) = Mp - Mm := by
      rw [← hdiff_w]
      refine Finset.sum_congr rfl fun ε _ => ?_
      congr 1
      rw [Fin.sum_univ_four]
      simp only [halfSignVec, WithLp.ofLp_toLp, sgn]
      cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;>
        (simp only [boolSign]; norm_num;
         try rw [Real.cos_neg];
         try rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi];
         try rw [Real.cos_pi];
         try rw [Real.cos_zero])
    change (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * halfSignVec (fun _ => true) i)) +
        ∑ ε : Fin 4 → Bool, w ε *
          Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * halfSignVec (fun _ => true) i) ≥ _ at hge
    linarith
  have hMm_ge : 1 / 3 ≤ Mm := by
    let v : E4 := halfSignVec ![true, true, true, false]
    have hge := fourierCos_ge_neg_one_third_of_admissible hadm v
    rw [fourierCos_of_shellU_even hep hsupp] at hge
    have hax : (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * v i)) = -M0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcos : Real.cos (2 * Real.pi * v i) = -1 := by
        fin_cases i
        · change Real.cos (2 * Real.pi * (1 / 2)) = -1
          rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        · change Real.cos (2 * Real.pi * (1 / 2)) = -1
          rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        · change Real.cos (2 * Real.pi * (1 / 2)) = -1
          rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        · change Real.cos (2 * Real.pi * (-1 / 2)) = -1
          rw [show 2 * Real.pi * (-1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      rw [hcos]; ring
    have hhs : (∑ ε : Fin 4 → Bool, w ε *
        Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * v i)) = Mm - Mp := by
      have : Mm - Mp = -(Mp - Mm) := by ring
      rw [this, ← hdiff_w, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← mul_neg]
      congr 1
      rw [Fin.sum_univ_four]
      simp only [v, halfSignVec, sgn]
      cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;>
        (simp only [boolSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num;
         try rw [Real.cos_neg];
         try rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi];
         try rw [Real.cos_pi];
         try rw [Real.cos_zero])
    change (∑ i : Fin 4, a i * Real.cos (2 * Real.pi * v i)) +
        ∑ ε : Fin 4 → Bool, w ε * Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * v i) ≥ _ at hge
    linarith
  have hM0 : M0 = 1 / 3 := by linarith
  have hMp : Mp = 1 / 3 := by linarith
  have hMm : Mm = 1 / 3 := by linarith
  refine ⟨hM0, by linarith, by linarith⟩

/-- Axial line mass bound `2 * lam.real {stdBasis i} ≤ 1/6` (pure trigonometric identity). -/
lemma normalizedShellOpt_axis_le {lam : Measure E4} (hopt : IsNormalizedShellOpt lam) (i : Fin 4) :
    2 * lam.real {stdBasis i} ≤ 1 / 6 := by
  have ⟨hM0, hsum_w, _⟩ := normalizedShellOpt_three_classes hopt
  rcases hopt with ⟨hep, hsupp, hadm⟩
  let a : Fin 4 → ℝ := fun j => 2 * lam.real {stdBasis j}
  by_contra hgt
  have hgt' : 1 / 6 < a i := lt_of_not_ge hgt
  have hlim : Tendsto (fun t : ℝ => Real.cos (Real.pi * t / 2) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.cos (Real.pi * t / 2) ^ 2) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).pow 2
    have h0 : Tendsto (fun t : ℝ => Real.cos (Real.pi * t / 2) ^ 2) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact h0.mono_left nhdsWithin_le_nhds
  have hlt1 : 1 / (6 * a i) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨t, ht_cos, ht_mem⟩ :=
    ((hlim.eventually (lt_mem_nhds hlt1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hge := fourierCos_ge_neg_one_third_of_admissible hadm ((1 + t) • stdBasis i)
  rw [fourierCos_of_shellU_even hep hsupp] at hge
  have hax : (∑ j : Fin 4, a j * Real.cos (2 * Real.pi * ((1 + t) • stdBasis i) j)) =
      a i * Real.cos (2 * Real.pi * t) + (1 / 3 - a i) := by
    have hterm : ∀ j : Fin 4,
        a j * Real.cos (2 * Real.pi * ((1 + t) • stdBasis i) j) =
        if j = i then a i * Real.cos (2 * Real.pi * t) else a j := by
      intro j
      by_cases hj : j = i
      · subst hj
        have hcoord : ((1 + t) • stdBasis j) j = 1 + t := by simp [stdBasis]
        rw [hcoord, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        congr 1
        rw [mul_add, mul_one, add_comm, Real.cos_add_two_pi]
      · have hcoord : ((1 + t) • stdBasis i) j = 0 := by simp [stdBasis, hj]
        rw [hcoord, ite_eq_right_iff.mpr (fun h => absurd h hj), mul_zero, Real.cos_zero, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_ite]
    have hs1 : (Finset.univ.filter (fun j : Fin 4 => j = i)) = {i} := by ext j; simp
    have hs2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬j = i), a j) =
        (∑ j : Fin 4, a j) - a i := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j = i) a
      rw [hs1, Finset.sum_singleton] at this
      linarith
    rw [hs1, Finset.sum_singleton, hs2]
    linarith [hM0]
  have hhs : (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
      Real.cos (Real.pi * ∑ j : Fin 4, boolSign (ε j) * ((1 + t) • stdBasis i) j)) =
      -(2 / 3) * Real.cos (Real.pi * t) := by
    have hsum_e : ∀ ε : Fin 4 → Bool,
        Real.cos (Real.pi * ∑ j : Fin 4, boolSign (ε j) * ((1 + t) • stdBasis i) j) =
        -Real.cos (Real.pi * t) := by
      intro ε
      have hs : (∑ j : Fin 4, boolSign (ε j) * ((1 + t) • stdBasis i) j) =
          boolSign (ε i) * (1 + t) := by
        rw [Finset.sum_eq_single i]
        · simp [stdBasis]
        · intro j _ hj; simp [stdBasis, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hs]
      cases ε i
      · change Real.cos (Real.pi * (-1 * (1 + t))) = -Real.cos (Real.pi * t)
        rw [show Real.pi * (-1 * (1 + t)) = -(Real.pi * t + Real.pi) by ring,
          Real.cos_neg, Real.cos_add_pi]
      · change Real.cos (Real.pi * (1 * (1 + t))) = -Real.cos (Real.pi * t)
        rw [show Real.pi * (1 * (1 + t)) = Real.pi * t + Real.pi by ring, Real.cos_add_pi]
    simp_rw [hsum_e, ← Finset.sum_mul, hsum_w]
    ring
  have hval : 0 ≤ a i * Real.cos (2 * Real.pi * t) + (1 / 3 - a i) - (2 / 3) * Real.cos (Real.pi * t) + 1 / 3 := by
    change -(1 / 3 : ℝ) ≤ (∑ j : Fin 4, a j * Real.cos (2 * Real.pi * ((1 + t) • stdBasis i) j)) +
      ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
        Real.cos (Real.pi * ∑ j : Fin 4, boolSign (ε j) * ((1 + t) • stdBasis i) j) at hge
    linarith
  set θ : ℝ := Real.pi * t / 2
  have hcos1 : Real.cos (Real.pi * t) = 1 - 2 * Real.sin θ ^ 2 := by
    have : Real.pi * t = 2 * θ := by simp [θ]; ring
    rw [this, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcos2 : Real.cos (2 * Real.pi * t) = 1 - 8 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
    have : 2 * Real.pi * t = 2 * (2 * θ) := by simp [θ]; ring
    rw [this, Real.cos_two_mul', Real.sin_two_mul]
    have hs : Real.sin (2 * θ) ^ 2 = 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
      rw [Real.sin_two_mul]; ring
    linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  have hfact : a i * Real.cos (2 * Real.pi * t) + (1 / 3 - a i) - (2 / 3) * Real.cos (Real.pi * t) + 1 / 3 =
      (4 / 3 : ℝ) * Real.sin θ ^ 2 * (1 - 6 * a i * Real.cos θ ^ 2) := by
    rw [hcos1, hcos2]; ring
  rw [hfact] at hval
  have hsin_pos : 0 < Real.sin θ := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have : 0 < t := ht_mem.1; positivity
    · have : t < 1 := ht_mem.2
      simp only [θ]; nlinarith [Real.pi_pos]
  have hneg : 1 - 6 * a i * Real.cos θ ^ 2 < 0 := by
    have h6 : 0 < 6 * a i := by linarith
    have := (div_lt_iff₀ h6).mp ht_cos
    linarith
  nlinarith [sq_pos_of_pos hsin_pos]

/-- Explicit cosine expansion for `cos(π ∑_i boolSign(ε i) ξ_i)`. -/
lemma cos_halfSign_expand (ε : Fin 4 → Bool) (ξ : E4) :
    let x : Fin 4 → ℝ := fun i => Real.cos (Real.pi * ξ i)
    let y : Fin 4 → ℝ := fun i => Real.sin (Real.pi * ξ i)
    let s : Fin 4 → ℝ := fun i => boolSign (ε i)
    Real.cos (Real.pi * ∑ i : Fin 4, s i * ξ i) =
      x 0 * x 1 * x 2 * x 3
      - (s 0 * s 1 * (y 0 * y 1 * x 2 * x 3) + s 0 * s 2 * (y 0 * x 1 * y 2 * x 3)
       + s 0 * s 3 * (y 0 * x 1 * x 2 * y 3) + s 1 * s 2 * (x 0 * y 1 * y 2 * x 3)
       + s 1 * s 3 * (x 0 * y 1 * x 2 * y 3) + s 2 * s 3 * (x 0 * x 1 * y 2 * y 3))
      + s 0 * s 1 * s 2 * s 3 * (y 0 * y 1 * y 2 * y 3) := by
  dsimp only
  have harg : Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i =
      (boolSign (ε 0) * (Real.pi * ξ 0) + boolSign (ε 1) * (Real.pi * ξ 1)) +
      (boolSign (ε 2) * (Real.pi * ξ 2) + boolSign (ε 3) * (Real.pi * ξ 3)) := by
    rw [Fin.sum_univ_four]; ring
  rw [harg, Real.cos_add, Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add]
  have hcs : ∀ i : Fin 4,
      Real.cos (boolSign (ε i) * (Real.pi * ξ i)) = Real.cos (Real.pi * ξ i) ∧
      Real.sin (boolSign (ε i) * (Real.pi * ξ i)) = boolSign (ε i) * Real.sin (Real.pi * ξ i) := by
    intro i
    cases ε i <;> simp [boolSign, Real.cos_neg, Real.sin_neg]
  rw [(hcs 0).1, (hcs 0).2, (hcs 1).1, (hcs 1).2, (hcs 2).1, (hcs 2).2, (hcs 3).1, (hcs 3).2]
  ring

/-- Master identity `(2)` for any `IsNormalizedShellOpt lam`: expresses `(1 + 3 * fourierCos lam ξ) / 2`
in terms of `α_i = 6 * lam.real {stdBasis i}` and the 6 pair moments `c_{ij}`. -/
lemma normalizedShellOpt_master_eq {lam : Measure E4} (hopt : IsNormalizedShellOpt lam) (ξ : E4) :
    let α : Fin 4 → ℝ := fun i => 6 * lam.real {stdBasis i}
    let c : Fin 4 → Fin 4 → ℝ := fun i j =>
      (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i) * boolSign (ε j)
    let x : Fin 4 → ℝ := fun i => Real.cos (Real.pi * ξ i)
    let y : Fin 4 → ℝ := fun i => Real.sin (Real.pi * ξ i)
    (1 + 3 * fourierCos lam ξ) / 2 =
      (α 0 * x 0 ^ 2 + α 1 * x 1 ^ 2 + α 2 * x 2 ^ 2 + α 3 * x 3 ^ 2) +
      x 0 * x 1 * x 2 * x 3 -
      (c 0 1 * (y 0 * y 1 * x 2 * x 3) + c 0 2 * (y 0 * x 1 * y 2 * x 3) +
       c 0 3 * (y 0 * x 1 * x 2 * y 3) + c 1 2 * (x 0 * y 1 * y 2 * x 3) +
       c 1 3 * (x 0 * y 1 * x 2 * y 3) + c 2 3 * (x 0 * x 1 * y 2 * y 3)) := by
  dsimp only
  have ⟨hM0, hsum_w, hpar⟩ := normalizedShellOpt_three_classes hopt
  rcases hopt with ⟨hep, hsupp, _⟩
  rw [fourierCos_of_shellU_even hep hsupp]
  have hax : 3 * ∑ i : Fin 4, (2 * lam.real {stdBasis i}) * Real.cos (2 * Real.pi * ξ i) =
      2 * (6 * lam.real {stdBasis 0} * Real.cos (Real.pi * ξ 0) ^ 2 +
           6 * lam.real {stdBasis 1} * Real.cos (Real.pi * ξ 1) ^ 2 +
           6 * lam.real {stdBasis 2} * Real.cos (Real.pi * ξ 2) ^ 2 +
           6 * lam.real {stdBasis 3} * Real.cos (Real.pi * ξ 3) ^ 2) - 1 := by
    have hcos2 : ∀ i : Fin 4, Real.cos (2 * Real.pi * ξ i) = 2 * Real.cos (Real.pi * ξ i) ^ 2 - 1 := by
      intro i
      rw [show 2 * Real.pi * ξ i = 2 * (Real.pi * ξ i) by ring, Real.cos_two_mul]
    simp_rw [hcos2]
    rw [Fin.sum_univ_four] at hM0 ⊢
    linarith
  have hhs : (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
      Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i) =
      Real.cos (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
        Real.cos (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3) -
      (((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 1)) *
          (Real.sin (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
            Real.cos (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       ((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 2)) *
          (Real.sin (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
            Real.sin (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       ((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 3)) *
          (Real.sin (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
            Real.cos (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)) +
       ((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 1) * boolSign (ε 2)) *
          (Real.cos (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
            Real.sin (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       ((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 1) * boolSign (ε 3)) *
          (Real.cos (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
            Real.cos (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)) +
       ((3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 2) * boolSign (ε 3)) *
          (Real.cos (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
            Real.sin (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3))) := by
    simp_rw [cos_halfSign_expand]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs : ∀ (a : (Fin 4 → Bool) → ℝ) (k : ℝ),
        ∑ ε : Fin 4 → Bool, a ε * k = (∑ ε : Fin 4 → Bool, a ε) * k := fun a k => (Finset.sum_mul _ _ _).symm
    have hreassoc : ∀ (i j : Fin 4) (K : ℝ),
        (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * (boolSign (ε i) * boolSign (ε j) * K)) =
        (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i) * boolSign (ε j)) * K := by
      intro i j K
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε _ => by ring
    have h4 : (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
        (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3) *
          (Real.sin (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
            Real.sin (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)))) = 0 := by
      have : (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
          (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3) *
            (Real.sin (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
              Real.sin (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)))) =
          (∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} *
            (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3))) *
          (Real.sin (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
            Real.sin (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ε _ => by ring
      rw [this, hpar, zero_mul]
    rw [hs, hsum_w, hreassoc, hreassoc, hreassoc, hreassoc, hreassoc, hreassoc, h4]
    ring
  linarith

/-- Walsh reconstruction for any even function on `Fin 4 → Bool` with `∑ w = 2/3` and
`∑ w * ∏ boolSign = 0`: completely determined by its 6 pair moments `c_{ij}`. -/
lemma walsh_reconstruct_even (w : (Fin 4 → Bool) → ℝ)
    (heven : ∀ ε, w (fun i => !(ε i)) = w ε)
    (hsum : ∑ ε : Fin 4 → Bool, w ε = 2 / 3)
    (hpar : ∑ ε : Fin 4 → Bool, w ε *
      (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) = 0)
    (ε : Fin 4 → Bool) :
    let c : Fin 4 → Fin 4 → ℝ := fun i j =>
      (3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ i) * boolSign (δ j)
    w ε = (1 + c 0 1 * boolSign (ε 0) * boolSign (ε 1) +
               c 0 2 * boolSign (ε 0) * boolSign (ε 2) +
               c 0 3 * boolSign (ε 0) * boolSign (ε 3) +
               c 1 2 * boolSign (ε 1) * boolSign (ε 2) +
               c 1 3 * boolSign (ε 1) * boolSign (ε 3) +
               c 2 3 * boolSign (ε 2) * boolSign (ε 3)) / 24 := by
  dsimp only
  have hprod_eq : ∀ δ : Fin 4 → Bool,
      ∏ i : Fin 4, (1 + boolSign (δ i) * boolSign (ε i)) = if δ = ε then 16 else 0 := by
    intro δ
    by_cases h : δ = ε
    · subst h
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Fin.prod_univ_four]
      have hsq : ∀ i : Fin 4, 1 + boolSign (δ i) * boolSign (δ i) = 2 := by
        intro i; cases δ i <;> simp [boolSign] <;> norm_num
      rw [hsq 0, hsq 1, hsq 2, hsq 3]; norm_num
    · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
      have hex : ∃ i : Fin 4, δ i ≠ ε i := by
        by_contra hall; exact h (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases h1 : δ i <;> cases h2 : ε i <;> simp [h1, h2, boolSign] at hi ⊢
  have hprod_neg : ∀ δ : Fin 4 → Bool,
      ∏ i : Fin 4, (1 - boolSign (δ i) * boolSign (ε i)) =
        if δ = (fun i => !(ε i)) then 16 else 0 := by
    intro δ
    have h1 : ∀ i : Fin 4, 1 - boolSign (δ i) * boolSign (ε i) =
        1 + boolSign (δ i) * boolSign (!(ε i)) := by
      intro i; cases δ i <;> cases ε i <;> simp [boolSign] <;> norm_num
    simp_rw [h1]
    by_cases h : δ = (fun i => !(ε i))
    · subst h
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Fin.prod_univ_four]
      have hsq : ∀ i : Fin 4, 1 + boolSign (!(ε i)) * boolSign (!(ε i)) = 2 := by
        intro i; cases ε i <;> simp [boolSign] <;> norm_num
      rw [hsq 0, hsq 1, hsq 2, hsq 3]; norm_num
    · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
      have hex : ∃ i : Fin 4, δ i ≠ !(ε i) := by
        by_contra hall; exact h (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases h1 : δ i <;> cases h2 : ε i <;> simp [h1, h2, boolSign] at hi ⊢
  have hcomb : ∀ δ : Fin 4 → Bool,
      2 * (1 +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 2) * boolSign (ε 2)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 2) * boolSign (ε 2)) +
        (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) *
        (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3))) =
      (if δ = ε then (16 : ℝ) else 0) + (if δ = (fun i => !(ε i)) then (16 : ℝ) else 0) := by
    intro δ
    rw [← hprod_eq δ, ← hprod_neg δ, Fin.prod_univ_four, Fin.prod_univ_four]
    ring
  have hsum_lhs :
      ∑ δ : Fin 4 → Bool, w δ *
        ((if δ = ε then (16 : ℝ) else 0) + (if δ = (fun i => !(ε i)) then (16 : ℝ) else 0)) =
      32 * w ε := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, heven ε]
    ring
  have hsum_rhs :
      ∑ δ : Fin 4 → Bool, w δ *
        (2 * (1 +
          (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) +
          (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 2) * boolSign (ε 2)) +
          (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 3) * boolSign (ε 3)) +
          (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 2) * boolSign (ε 2)) +
          (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 3) * boolSign (ε 3)) +
          (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3)) +
          (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) *
          (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3)))) =
      (4 / 3 : ℝ) * (1 +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 0) * boolSign (δ 1)) * boolSign (ε 0) * boolSign (ε 1) +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 0) * boolSign (δ 2)) * boolSign (ε 0) * boolSign (ε 2) +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 0) * boolSign (δ 3)) * boolSign (ε 0) * boolSign (ε 3) +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 1) * boolSign (δ 2)) * boolSign (ε 1) * boolSign (ε 2) +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 1) * boolSign (δ 3)) * boolSign (ε 1) * boolSign (ε 3) +
        ((3 / 2 : ℝ) * ∑ δ : Fin 4 → Bool, w δ * boolSign (δ 2) * boolSign (δ 3)) * boolSign (ε 2) * boolSign (ε 3)) := by
    have hrw : ∀ i j : Fin 4,
        (∑ δ : Fin 4 → Bool, w δ * (2 * ((boolSign (δ i) * boolSign (ε i)) * (boolSign (δ j) * boolSign (ε j))))) =
        2 * (∑ δ : Fin 4 → Bool, w δ * boolSign (δ i) * boolSign (δ j)) * boolSign (ε i) * boolSign (ε j) := by
      intro i j
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => by ring
    have h4 :
        (∑ δ : Fin 4 → Bool, w δ * (2 * ((boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) *
          (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3))))) = 0 := by
      have : (∑ δ : Fin 4 → Bool, w δ * (2 * ((boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) *
          (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3))))) =
          2 * (∑ δ : Fin 4 → Bool, w δ * (boolSign (δ 0) * boolSign (δ 1) * boolSign (δ 2) * boolSign (δ 3))) *
            (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => by ring
      rw [this, hpar]; ring
    have h1 : (∑ δ : Fin 4 → Bool, w δ * (2 * (1 : ℝ))) = 4 / 3 := by
      rw [← Finset.sum_mul, hsum]; ring
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1, hrw 0 1, hrw 0 2, hrw 0 3, hrw 1 2, hrw 1 3, hrw 2 3, h4]
    ring
  have heq : ∑ δ : Fin 4 → Bool, w δ *
      (2 * (1 +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 2) * boolSign (ε 2)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 2) * boolSign (ε 2)) +
        (boolSign (δ 1) * boolSign (ε 1)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3)) +
        (boolSign (δ 0) * boolSign (ε 0)) * (boolSign (δ 1) * boolSign (ε 1)) *
        (boolSign (δ 2) * boolSign (ε 2)) * (boolSign (δ 3) * boolSign (ε 3)))) =
      ∑ δ : Fin 4 → Bool, w δ *
        ((if δ = ε then (16 : ℝ) else 0) + (if δ = (fun i => !(ε i)) then (16 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun δ _ => by rw [hcomb δ]
  linarith

/-! ## 2. Helper: Killing a pair moment when `α * x^2 - c * x ≥ 0` on `[-1, 1]` -/

lemma eq_zero_of_quad_nonneg_unit {α c : ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ α * x ^ 2 - c * x) : c = 0 := by
  by_contra hc
  let x : ℝ := if 0 < c then min 1 (c / (2 * (|α| + 1))) else -min 1 ((-c) / (2 * (|α| + 1)))
  have hx1 : |x| ≤ 1 := by
    by_cases hpos : 0 < c
    · simp only [x, ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
      rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _
    · simp only [x, ite_eq_right_iff.mpr (fun hp => absurd hp hpos), abs_neg]
      have hneg : 0 < -c := lt_of_le_of_ne (neg_nonneg.mpr (le_of_not_gt hpos)) (neg_ne_zero.mpr hc).symm
      rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
      exact min_le_left _ _
  have hge := h x hx1
  by_cases hpos : 0 < c
  · simp only [x, ite_eq_left_iff.mpr (fun hn => absurd hpos hn)] at hge
    set t : ℝ := min 1 (c / (2 * (|α| + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le : t ≤ c / (2 * (|α| + 1)) := min_le_right _ _
    have hα : α ≤ |α| + 1 := by linarith [le_abs_self α]
    have hmul : (|α| + 1) * t ≤ c / 2 := by
      have hden : 0 < 2 * (|α| + 1) := by positivity
      have := (le_div_iff₀ hden).mp ht_le
      linarith
    have hαt : α * t ^ 2 ≤ (c / 2) * t := by
      calc α * t ^ 2 ≤ (|α| + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
        _ = ((|α| + 1) * t) * t := by ring
        _ ≤ (c / 2) * t := by nlinarith
    nlinarith
  · simp only [x, ite_eq_right_iff.mpr (fun hp => absurd hp hpos)] at hge
    have hneg : 0 < -c := lt_of_le_of_ne (neg_nonneg.mpr (le_of_not_gt hpos)) (neg_ne_zero.mpr hc).symm
    set t : ℝ := min 1 ((-c) / (2 * (|α| + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le : t ≤ (-c) / (2 * (|α| + 1)) := min_le_right _ _
    have hα : α ≤ |α| + 1 := by linarith [le_abs_self α]
    have hmul : (|α| + 1) * t ≤ (-c) / 2 := by
      have hden : 0 < 2 * (|α| + 1) := by positivity
      have := (le_div_iff₀ hden).mp ht_le
      linarith
    have hαt : α * (-t) ^ 2 ≤ ((-c) / 2) * t := by
      calc α * (-t) ^ 2 = α * t ^ 2 := by ring
        _ ≤ (|α| + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
        _ = ((|α| + 1) * t) * t := by ring
        _ ≤ ((-c) / 2) * t := by nlinarith
    nlinarith

/-! ## 3. Boolean Orthogonality & Sufficiency of `MissingDirParams β b` -/

private lemma boolSign_pair_sum_zero (i j : Fin 4) (hij : i ≠ j) :
    (∑ ε : Fin 4 → Bool, boolSign (ε i) * boolSign (ε j)) = 0 := by
  have hbij : (∑ ε : Fin 4 → Bool, boolSign (ε i) * boolSign (ε j)) =
      ∑ ε : Fin 4 → Bool, -(boolSign (ε i) * boolSign (ε j)) := by
    refine Fintype.sum_equiv (flipCoord j) _ _ (fun ε => ?_)
    dsimp only [flipCoord, Equiv.coe_fn_mk]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hij), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    cases ε j <;> simp [boolSign]
  rw [Finset.sum_neg_distrib] at hbij
  linarith

private lemma boolSign_quad_sum_zero :
    (∑ ε : Fin 4 → Bool,
      boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) = 0 := by
  have hbij : (∑ ε : Fin 4 → Bool,
      boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) =
      ∑ ε : Fin 4 → Bool, -(boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) := by
    refine Fintype.sum_equiv (flipCoord 3) _ _ (fun ε => ?_)
    dsimp only [flipCoord, Equiv.coe_fn_mk]
    simp only [Fin.reduceEq, ↓reduceIte]
    cases ε 3 <;> simp [boolSign]
  rw [Finset.sum_neg_distrib] at hbij
  linarith

private lemma boolSign_pair_pair_sum (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ ε : Fin 4 → Bool,
      boolSign (ε a) * boolSign (ε b) * boolSign (ε c) * boolSign (ε d)) =
    if ({a, b} : Finset (Fin 4)) = {c, d} then 16 else 0 := by
  by_cases hset : ({a, b} : Finset (Fin 4)) = {c, d}
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hset hn)]
    have hval : ∀ ε : Fin 4 → Bool,
        boolSign (ε a) * boolSign (ε b) * boolSign (ε c) * boolSign (ε d) = 1 := by
      intro ε
      have hc : c ∈ ({a, b} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_self c {d}
      have hd : d ∈ ({a, b} : Finset (Fin 4)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc <;> rcases hd with hd | hd
      · exact absurd (hc.trans hd.symm) hcd
      · rw [hc, hd]; cases ε a <;> cases ε b <;> simp [boolSign]
      · rw [hc, hd]; cases ε a <;> cases ε b <;> simp [boolSign]
      · exact absurd (hc.trans hd.symm) hcd
    simp_rw [hval]; simp
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hset)]
    have hex : ∃ k : Fin 4,
        (k ∈ ({a, b} : Finset (Fin 4)) ∧ k ∉ ({c, d} : Finset (Fin 4))) ∨
        (k ∉ ({a, b} : Finset (Fin 4)) ∧ k ∈ ({c, d} : Finset (Fin 4))) := by
      by_contra hall
      apply hset
      ext k
      constructor <;> intro hk <;> by_contra hnk <;> exact hall ⟨k, by tauto⟩
    obtain ⟨k, hk⟩ := hex
    have hbij : (∑ ε : Fin 4 → Bool,
        boolSign (ε a) * boolSign (ε b) * boolSign (ε c) * boolSign (ε d)) =
        ∑ ε : Fin 4 → Bool, -(boolSign (ε a) * boolSign (ε b) * boolSign (ε c) * boolSign (ε d)) := by
      refine Fintype.sum_equiv (flipCoord k) _ _ (fun ε => ?_)
      dsimp only [flipCoord, Equiv.coe_fn_mk]
      have hnot : ∀ t : Bool, boolSign (!t) = -boolSign t := fun t => by cases t <;> simp [boolSign]
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
        rcases h1 with hka | hkb
        · rw [ite_eq_left_iff.mpr (fun h => absurd hka.symm h),
              ite_eq_right_iff.mpr (fun h => absurd (h.trans hka) hab.symm),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h2.1),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h2.2), hnot]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd (h.trans hkb) hab),
              ite_eq_left_iff.mpr (fun h => absurd hkb.symm h),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h2.1),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h2.2), hnot]; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
        rcases h2 with hkc | hkd
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm h1.1),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h1.2),
              ite_eq_left_iff.mpr (fun h => absurd hkc.symm h),
              ite_eq_right_iff.mpr (fun h => absurd (h.trans hkc) hcd.symm), hnot]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm h1.1),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h1.2),
              ite_eq_right_iff.mpr (fun h => absurd (h.trans hkd) hcd),
              ite_eq_left_iff.mpr (fun h => absurd hkd.symm h), hnot]; ring
    rw [Finset.sum_neg_distrib] at hbij
    linarith

private lemma missingDirParams_cauchy_schwarz {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    ∀ u : Fin 3 → ℝ, (∑ i : Fin 3, b i * u i) ^ 2 ≤ ∑ i : Fin 3, β i * (u i) ^ 2 := by
  rcases hp with ⟨hβ0, _, hb0, hcs⟩
  intro u
  have hterm : ∀ i : Fin 3, b i * u i =
      (if β i = 0 then 0 else b i / Real.sqrt (β i)) * (Real.sqrt (β i) * u i) := by
    intro i
    by_cases h : β i = 0
    · simp [h, hb0 i h]
    · have hpos : 0 < β i := lt_of_le_of_ne (hβ0 i) (Ne.symm h)
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
      have hsq : Real.sqrt (β i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => if β i = 0 then 0 else b i / Real.sqrt (β i))
    (fun i : Fin 3 => Real.sqrt (β i) * u i)
  have hsum_eq : (∑ i : Fin 3, (if β i = 0 then 0 else b i / Real.sqrt (β i)) * (Real.sqrt (β i) * u i)) =
      ∑ i : Fin 3, b i * u i := Finset.sum_congr rfl fun i _ => (hterm i).symm
  have ha_eq : (∑ i : Fin 3, (if β i = 0 then 0 else b i / Real.sqrt (β i)) ^ 2) =
      ∑ i : Fin 3, if β i = 0 then 0 else (b i) ^ 2 / β i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : β i = 0
    · simp [h]
    · simp only [ite_eq_right_iff.mpr (fun heq => absurd heq h), div_pow, Real.sq_sqrt (hβ0 i)]
  have hb_eq : (∑ i : Fin 3, (Real.sqrt (β i) * u i) ^ 2) =
      ∑ i : Fin 3, β i * (u i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hβ0 i)]
  rw [hsum_eq, ha_eq, hb_eq] at h1
  have hnn : 0 ≤ ∑ i : Fin 3, β i * (u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hβ0 i) (sq_nonneg _)
  nlinarith

private lemma missingDirParams_sum_abs_le_one {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    ∑ i : Fin 3, |b i| ≤ 1 := by
  have h := missingDirParams_cauchy_schwarz hp (fun i => if 0 ≤ b i then 1 else -1)
  have h1 : (∑ i : Fin 3, b i * (if 0 ≤ b i then (1 : ℝ) else -1)) = ∑ i : Fin 3, |b i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : 0 ≤ b i
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hb hn), abs_of_nonneg hb, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hp' => absurd hp' hb), abs_of_neg (lt_of_not_ge hb)]; ring
  have h2 : (∑ i : Fin 3, β i * (if 0 ≤ b i then (1 : ℝ) else -1) ^ 2) = 1 := by
    have : ∀ i : Fin 3, (if 0 ≤ b i then (1 : ℝ) else -1) ^ 2 = 1 := fun i => by
      split_ifs <;> norm_num
    simp_rw [this, mul_one]
    exact hp.2.1
  rw [h1, h2] at h
  have hnn : 0 ≤ ∑ i : Fin 3, |b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

private lemma missingDirParams_beta_le_one {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) (i : Fin 3) :
    β i ≤ 1 := by
  have hsum := hp.2.1
  rw [Fin.sum_univ_three] at hsum
  fin_cases i
  · change β 0 ≤ 1; linarith [hp.1 1, hp.1 2]
  · change β 1 ≤ 1; linarith [hp.1 0, hp.1 2]
  · change β 2 ≤ 1; linarith [hp.1 0, hp.1 1]

private lemma missingDir_quad_ineq {β : Fin 3 → ℝ} (hβ0 : ∀ i, 0 ≤ β i)
    (hβ1 : ∑ i : Fin 3, β i = 1) (z : Fin 3 → ℝ) :
    let α : Fin 3 → ℝ := fun i => (1 - β i) / 2
    β 0 * z 1 * z 2 + β 1 * z 0 * z 2 + β 2 * z 0 * z 1 ≤
      (α 0 * z 0 + α 1 * z 1 + α 2 * z 2) ^ 2 := by
  dsimp only
  rw [Fin.sum_univ_three] at hβ1
  have h0 := hβ0 0
  have h1 := hβ0 1
  have h2 := hβ0 2
  set α0 : ℝ := (1 - β 0) / 2
  set α1 : ℝ := (1 - β 1) / 2
  set α2 : ℝ := (1 - β 2) / 2
  set w0 : ℝ := z 0 - z 2
  set w1 : ℝ := z 1 - z 2
  have hshift :
      (α0 * z 0 + α1 * z 1 + α2 * z 2) ^ 2 - (β 0 * z 1 * z 2 + β 1 * z 0 * z 2 + β 2 * z 0 * z 1) =
      (α0 * w0 + α1 * w1) ^ 2 - β 2 * w0 * w1 := by
    have hβ2 : β 2 = 1 - β 0 - β 1 := by linarith
    simp only [α0, α1, α2, w0, w1, hβ2]
    ring
  have hnonneg : 0 ≤ (α0 * w0 + α1 * w1) ^ 2 - β 2 * w0 * w1 := by
    by_cases hα0 : α0 = 0
    · have hb0 : β 0 = 1 := by simp only [α0] at hα0; linarith
      have hb1 : β 1 = 0 := by linarith
      have hb2 : β 2 = 0 := by linarith
      rw [hb2, zero_mul, zero_mul, sub_zero]
      exact sq_nonneg _
    · have hα0_pos : 0 < α0 := by
        have hle : β 0 ≤ 1 := by linarith
        have hnn : 0 ≤ α0 := by simp only [α0]; linarith
        exact lt_of_le_of_ne hnn (Ne.symm hα0)
      have hcomp : 4 * α0 ^ 2 * ((α0 * w0 + α1 * w1) ^ 2 - β 2 * w0 * w1) =
          (2 * α0 ^ 2 * w0 + (2 * α0 * α1 - β 2) * w1) ^ 2 +
          β 2 * (β 0 * β 1) * w1 ^ 2 := by
        have hβ2 : β 2 = 1 - β 0 - β 1 := by linarith
        simp only [α0, α1, hβ2]
        ring
      have hrhs : 0 ≤ (2 * α0 ^ 2 * w0 + (2 * α0 * α1 - β 2) * w1) ^ 2 +
          β 2 * (β 0 * β 1) * w1 ^ 2 := by
        have h3 : 0 ≤ β 2 * (β 0 * β 1) * w1 ^ 2 := by positivity
        linarith [sq_nonneg (2 * α0 ^ 2 * w0 + (2 * α0 * α1 - β 2) * w1)]
      nlinarith [sq_pos_of_pos hα0_pos]
  linarith

private lemma missingDirMeasure_real_apply {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    (∀ i : Fin 3, (missingDirMeasure β b).real {stdBasis i.castSucc} = (1 - β i) / 12) ∧
    (∀ i : Fin 3, (missingDirMeasure β b).real {-(stdBasis i.castSucc)} = (1 - β i) / 12) ∧
    (missingDirMeasure β b).real {stdBasis 3} = 0 ∧
    (missingDirMeasure β b).real {-(stdBasis 3)} = 0 ∧
    (∀ ε : Fin 4 → Bool, (missingDirMeasure β b).real {halfSignVec ε} =
      (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) := by
  have hax_nn : ∀ i : Fin 3, 0 ≤ (1 - β i) / 12 := fun i => by linarith [missingDirParams_beta_le_one hp i]
  have hhs_nn : ∀ ε : Fin 4 → Bool,
      0 ≤ (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24 := by
    intro ε
    have habs := missingDirParams_sum_abs_le_one hp
    have hge : -(∑ i : Fin 3, |b i|) ≤ ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      cases ε i.castSucc <;> cases ε 3 <;> simp [boolSign] <;> linarith [neg_abs_le (b i), le_abs_self (b i)]
    linarith
  have hdirac_eval : ∀ x : E4,
      (missingDirMeasure β b) {x} =
        (∑ i : Fin 3, ENNReal.ofReal ((1 - β i) / 12) *
          ((if x = stdBasis i.castSucc then 1 else 0) +
           (if x = -(stdBasis i.castSucc) then 1 else 0))) +
        ∑ ε : Fin 4 → Bool, ENNReal.ofReal
          ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          (if x = halfSignVec ε then 1 else 0) := by
    intro x
    simp only [missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, eq_comm (a := x)]
  have hhs_ne_ax : ∀ (ε : Fin 4 → Bool) (j : Fin 4),
      stdBasis j ≠ halfSignVec ε ∧ -(stdBasis j) ≠ halfSignVec ε := by
    intro ε j
    have hdisj := shellAxes_disjoint_shellHalfSigns
    have hm1 : stdBasis j ∈ shellAxes :=
      Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
    have hm2 : -(stdBasis j) ∈ shellAxes :=
      Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩
    have hm3 : halfSignVec ε ∈ shellHalfSigns :=
      Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
    exact ⟨fun heq => Finset.disjoint_left.mp hdisj hm1 (heq ▸ hm3),
           fun heq => Finset.disjoint_left.mp hdisj hm2 (heq ▸ hm3)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Measure.real, hdirac_eval]
    have h1 : ∀ j : Fin 3, (if stdBasis i.castSucc = stdBasis j.castSucc then (1 : ℝ≥0∞) else 0) =
        if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · have hne : stdBasis i.castSucc ≠ stdBasis j.castSucc := fun heq =>
          h (Fin.castSucc_injective 3 (stdBasis_injective heq)).symm
        simp [h, hne]
    have h2 : ∀ j : Fin 3, (if stdBasis i.castSucc = -(stdBasis j.castSucc) then (1 : ℝ≥0∞) else 0) = 0 :=
      fun j => ite_eq_right_iff.mpr (fun h => absurd h (stdBasis_ne_neg_stdBasis _ _))
    have h3 : ∀ ε : Fin 4 → Bool, (if stdBasis i.castSucc = halfSignVec ε then (1 : ℝ≥0∞) else 0) = 0 :=
      fun ε => ite_eq_right_iff.mpr (fun h => absurd h (hhs_ne_ax ε i.castSucc).1)
    simp only [h1, h2, h3, add_zero, mul_zero, Finset.sum_const_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_ofReal (hax_nn i)]
  · intro i
    rw [Measure.real, hdirac_eval]
    have h1 : ∀ j : Fin 3, (if -(stdBasis i.castSucc) = stdBasis j.castSucc then (1 : ℝ≥0∞) else 0) = 0 :=
      fun j => ite_eq_right_iff.mpr (fun h => absurd h (stdBasis_ne_neg_stdBasis _ _).symm)
    have h2 : ∀ j : Fin 3, (if -(stdBasis i.castSucc) = -(stdBasis j.castSucc) then (1 : ℝ≥0∞) else 0) =
        if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · have hne : -(stdBasis i.castSucc) ≠ -(stdBasis j.castSucc) := fun heq =>
          h (Fin.castSucc_injective 3 (stdBasis_injective (neg_inj.mp heq))).symm
        simp [h, hne]
    have h3 : ∀ ε : Fin 4 → Bool, (if -(stdBasis i.castSucc) = halfSignVec ε then (1 : ℝ≥0∞) else 0) = 0 :=
      fun ε => ite_eq_right_iff.mpr (fun h => absurd h (hhs_ne_ax ε i.castSucc).2)
    simp only [h1, h2, h3, zero_add, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_ofReal (hax_nn i)]
  · rw [Measure.real, hdirac_eval]
    have h1 : ∀ j : Fin 3, stdBasis 3 ≠ stdBasis j.castSucc := fun j heq =>
      (Fin.castSucc_lt_last j).ne' (stdBasis_injective heq)
    have h2 : ∀ j : Fin 3, stdBasis 3 ≠ -(stdBasis j.castSucc) := fun j =>
      stdBasis_ne_neg_stdBasis _ _
    have h3 : ∀ ε : Fin 4 → Bool, stdBasis 3 ≠ halfSignVec ε := fun ε => (hhs_ne_ax ε 3).1
    simp [h1, h2, h3]
  · rw [Measure.real, hdirac_eval]
    have h1 : ∀ j : Fin 3, -(stdBasis 3) ≠ stdBasis j.castSucc := fun j =>
      (stdBasis_ne_neg_stdBasis _ _).symm
    have h2 : ∀ j : Fin 3, -(stdBasis 3) ≠ -(stdBasis j.castSucc) := fun j heq =>
      (Fin.castSucc_lt_last j).ne' (stdBasis_injective (neg_inj.mp heq))
    have h3 : ∀ ε : Fin 4 → Bool, -(stdBasis 3) ≠ halfSignVec ε := fun ε => (hhs_ne_ax ε 3).2
    simp [h1, h2, h3]
  · intro ε
    rw [Measure.real, hdirac_eval]
    have h1 : ∀ j : Fin 3, halfSignVec ε ≠ stdBasis j.castSucc := fun j => (hhs_ne_ax ε j.castSucc).1.symm
    have h2 : ∀ j : Fin 3, halfSignVec ε ≠ -(stdBasis j.castSucc) := fun j => (hhs_ne_ax ε j.castSucc).2.symm
    have h3 : ∀ δ : Fin 4 → Bool, (if halfSignVec ε = halfSignVec δ then (1 : ℝ≥0∞) else 0) =
        if δ = ε then 1 else 0 := by
      intro δ
      by_cases h : δ = ε
      · subst h; simp
      · have hne : halfSignVec ε ≠ halfSignVec δ := fun heq => h (halfSignVec_injective heq).symm
        simp [h, hne]
    simp only [h1, h2, h3, ↓reduceIte, add_zero, mul_zero, Finset.sum_const_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ENNReal.toReal_ofReal (hhs_nn ε)]

private lemma missingDirMeasure_pair_moment (b : Fin 3 → ℝ) (p q : Fin 4) (hpq : p < q) :
    (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool,
      ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
        boolSign (ε p) * boolSign (ε q) =
    if q = 3 then (if p = 0 then b 0 else if p = 1 then b 1 else b 2) else 0 := by
  have hexp : ∀ ε : Fin 4 → Bool,
      ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
        boolSign (ε p) * boolSign (ε q) =
      (1 / 24 : ℝ) * (boolSign (ε p) * boolSign (ε q)) +
      (b 0 / 24) * (boolSign (ε 0) * boolSign (ε 3) * boolSign (ε p) * boolSign (ε q)) +
      (b 1 / 24) * (boolSign (ε 1) * boolSign (ε 3) * boolSign (ε p) * boolSign (ε q)) +
      (b 2 / 24) * (boolSign (ε 2) * boolSign (ε 3) * boolSign (ε p) * boolSign (ε q)) := by
    intro ε; simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [boolSign_pair_sum_zero p q hpq.ne,
      boolSign_pair_pair_sum 0 3 p q (by decide) hpq.ne,
      boolSign_pair_pair_sum 1 3 p q (by decide) hpq.ne,
      boolSign_pair_pair_sum 2 3 p q (by decide) hpq.ne]
  fin_cases p <;> fin_cases q <;> try (exfalso; exact absurd hpq (by decide))
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    repeat (first
      | rw [ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]
      | rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))])
    ring

private lemma missingDirMeasure_isNormalizedShellOpt {β b : Fin 3 → ℝ} (hp : MissingDirParams β b) :
    IsNormalizedShellOpt (missingDirMeasure β b) ∧ (missingDirMeasure β b) {stdBasis 3} = 0 := by
  have hax_nn : ∀ i : Fin 3, 0 ≤ (1 - β i) / 12 := fun i => by linarith [missingDirParams_beta_le_one hp i]
  have hhs_nn : ∀ ε : Fin 4 → Bool,
      0 ≤ (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24 := by
    intro ε
    have habs := missingDirParams_sum_abs_le_one hp
    have hge : -(∑ i : Fin 3, |b i|) ≤ ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      cases ε i.castSucc <;> cases ε 3 <;> simp [boolSign] <;> linarith [neg_abs_le (b i), le_abs_self (b i)]
    linarith
  have htot_w : (∑ ε : Fin 4 → Bool,
      (1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) = 2 / 3 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    have hc : (∑ _ε : Fin 4 → Bool, (1 : ℝ)) / 24 = 2 / 3 := by simp; norm_num
    have hl : (∑ ε : Fin 4 → Bool, ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (∑ ε : Fin 4 → Bool, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) =
          b i * ∑ ε : Fin 4 → Bool, boolSign (ε i.castSucc) * boolSign (ε 3) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, boolSign_pair_sum_zero i.castSucc 3 (Fin.castSucc_lt_last i).ne, mul_zero]
    rw [hc, hl, zero_div, add_zero]
  have hprob : IsProbabilityMeasure (missingDirMeasure β b) := by
    constructor
    simp only [missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply]
    have hsum1 : (∑ i : Fin 3, ENNReal.ofReal ((1 - β i) / 12) * (1 + 1)) =
        ENNReal.ofReal (1 / 3) := by
      have h1 : ∀ i : Fin 3, ENNReal.ofReal ((1 - β i) / 12) * ((1 : ℝ≥0∞) + 1) =
          ENNReal.ofReal ((1 - β i) / 6) := by
        intro i
        rw [show ((1 : ℝ≥0∞) + 1) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (hax_nn i)]
        congr 1; ring
      simp_rw [h1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [missingDirParams_beta_le_one hp i])]
      congr 1
      have hβ1 := hp.2.1
      rw [Fin.sum_univ_three] at hβ1 ⊢
      linarith
    have hsum2 : (∑ ε : Fin 4 → Bool, ENNReal.ofReal
        ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) * 1) =
        ENNReal.ofReal (2 / 3) := by
      simp_rw [mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ => hhs_nn ε), htot_w]
    rw [hsum1, hsum2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have heven : (missingDirMeasure β b).map (fun x : E4 => -x) = missingDirMeasure β b := by
    ext S hS
    rw [Measure.map_apply measurable_neg hS]
    simp only [missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_neg hS),
      Measure.dirac_apply' _ hS, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_neg, add_comm]
    · refine Fintype.sum_equiv flipAll _ _ (fun ε => ?_)
      have hneg : -(halfSignVec ε) = halfSignVec (flipAll ε) := neg_halfSignVec ε
      have heq_sum : (∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) =
          ∑ i : Fin 3, b i * boolSign (flipAll ε i.castSucc) * boolSign (flipAll ε 3) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [flipAll, Equiv.coe_fn_mk]
        cases ε i.castSucc <;> cases ε 3 <;> simp [boolSign]
      rw [hneg, heq_sum]
  have hsupp : (missingDirMeasure β b) (shellU : Set E4)ᶜ = 0 := by
    simp only [missingDirMeasure, Measure.add_apply, measure_finset_sum_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ shellU.measurableSet.compl,
      Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, Pi.one_apply]
    have h1 : ∀ i : Fin 3, stdBasis i.castSucc ∈ shellU ∧ -(stdBasis i.castSucc) ∈ shellU := by
      intro i
      constructor
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i.castSucc, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i.castSucc, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩)
    have h2 : ∀ ε : Fin 4 → Bool, halfSignVec ε ∈ shellU := fun ε =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩)
    simp [h1, h2]
  have hreal := missingDirMeasure_real_apply hp
  have hzero3 : (missingDirMeasure β b) {stdBasis 3} = 0 := by
    have hfin := measure_ne_top (missingDirMeasure β b) {stdBasis 3}
    have hr := hreal.2.2.1
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right hfin
  have hadm : Admissible (weightOf (missingDirMeasure β b)) := by
    refine ⟨fun ξ => ?_, missingDirMeasure β b, ⟨hprob, heven⟩, fun _ => rfl⟩
    rw [weightOf]
    suffices h2 : 0 ≤ (1 + 3 * fourierCos (missingDirMeasure β b) ξ) / 2 by linarith
    rw [fourierCos_of_shellU_even ⟨hprob, heven⟩ hsupp]
    set x : Fin 4 → ℝ := fun i => Real.cos (Real.pi * ξ i)
    set y : Fin 4 → ℝ := fun i => Real.sin (Real.pi * ξ i)
    set α : Fin 3 → ℝ := fun i => (1 - β i) / 2
    have hax : 3 * ∑ i : Fin 4, (2 * (missingDirMeasure β b).real {stdBasis i}) *
        Real.cos (2 * Real.pi * ξ i) =
        2 * (α 0 * x 0 ^ 2 + α 1 * x 1 ^ 2 + α 2 * x 2 ^ 2) - 1 := by
      rw [Fin.sum_univ_four]
      have h0 := hreal.1 0
      have h1 := hreal.1 1
      have h2 := hreal.1 2
      have h3 := hreal.2.2.1
      change 3 * ((2 * (missingDirMeasure β b).real {stdBasis (0 : Fin 3).castSucc}) * Real.cos (2 * Real.pi * ξ 0) +
          (2 * (missingDirMeasure β b).real {stdBasis (1 : Fin 3).castSucc}) * Real.cos (2 * Real.pi * ξ 1) +
          (2 * (missingDirMeasure β b).real {stdBasis (2 : Fin 3).castSucc}) * Real.cos (2 * Real.pi * ξ 2) +
          (2 * (missingDirMeasure β b).real {stdBasis 3}) * Real.cos (2 * Real.pi * ξ 3)) = _
      rw [h0, h1, h2, h3]
      have hc : ∀ i : Fin 4, Real.cos (2 * Real.pi * ξ i) = 2 * x i ^ 2 - 1 := fun i => by
        rw [show 2 * Real.pi * ξ i = 2 * (Real.pi * ξ i) by ring, Real.cos_two_mul]
      rw [hc 0, hc 1, hc 2]
      have hβ1 := hp.2.1
      rw [Fin.sum_univ_three] at hβ1
      simp only [α]
      linarith
    have hhs_sum : (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool,
        (missingDirMeasure β b).real {halfSignVec ε} *
        Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i) =
        x 3 * (x 0 * x 1 * x 2) -
        y 3 * (b 0 * y 0 * x 1 * x 2 + b 1 * y 1 * x 0 * x 2 + b 2 * y 2 * x 0 * x 1) := by
      simp_rw [hreal.2.2.2.2, cos_halfSign_expand]
      have hpar_w : (∑ ε : Fin 4 → Bool,
          ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
            (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3))) = 0 := by
        have hrew : ∀ ε : Fin 4 → Bool,
            ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
              (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) =
            (1 / 24 : ℝ) * (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3)) +
            (b 0 / 24) * (boolSign (ε 1) * boolSign (ε 2)) +
            (b 1 / 24) * (boolSign (ε 0) * boolSign (ε 2)) +
            (b 2 / 24) * (boolSign (ε 0) * boolSign (ε 1)) := by
          intro ε
          simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
          cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> simp [boolSign] <;> ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [boolSign_quad_sum_zero, boolSign_pair_sum_zero 1 2 (by decide),
          boolSign_pair_sum_zero 0 2 (by decide), boolSign_pair_sum_zero 0 1 (by decide)]
        ring
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs0 : (∑ ε : Fin 4 → Bool,
          ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
            (x 0 * x 1 * x 2 * x 3)) = (2 / 3) * (x 0 * x 1 * x 2 * x 3) := by
        rw [← Finset.sum_mul, htot_w]
      have hs4 : (∑ ε : Fin 4 → Bool,
          ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
            (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3) *
              (y 0 * y 1 * y 2 * y 3))) = 0 := by
        have : (∑ ε : Fin 4 → Bool,
            ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
              (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3) *
                (y 0 * y 1 * y 2 * y 3))) =
            (∑ ε : Fin 4 → Bool,
              ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
                (boolSign (ε 0) * boolSign (ε 1) * boolSign (ε 2) * boolSign (ε 3))) *
            (y 0 * y 1 * y 2 * y 3) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hpar_w, zero_mul]
      have hreassoc : ∀ (p q : Fin 4) (K : ℝ),
          (∑ ε : Fin 4 → Bool,
            ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
              (boolSign (ε p) * boolSign (ε q) * K)) =
          (∑ ε : Fin 4 → Bool,
            ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
              boolSign (ε p) * boolSign (ε q)) * K := by
        intro p q K
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hs0, hreassoc, hreassoc, hreassoc, hreassoc, hreassoc, hreassoc, hs4]
      have hm01 := missingDirMeasure_pair_moment b 0 1 (by decide)
      have hm02 := missingDirMeasure_pair_moment b 0 2 (by decide)
      have hm03 := missingDirMeasure_pair_moment b 0 3 (by decide)
      have hm12 := missingDirMeasure_pair_moment b 1 2 (by decide)
      have hm13 := missingDirMeasure_pair_moment b 1 3 (by decide)
      have hm23 := missingDirMeasure_pair_moment b 2 3 (by decide)
      simp only [Fin.reduceEq, ↓reduceIte] at hm01 hm02 hm03 hm12 hm13 hm23
      have hm01' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 0) * boolSign (ε 1)) = 0 := by linarith
      have hm02' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 0) * boolSign (ε 2)) = 0 := by linarith
      have hm03' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 0) * boolSign (ε 3)) = (2 / 3) * b 0 := by linarith
      have hm12' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 1) * boolSign (ε 2)) = 0 := by linarith
      have hm13' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 1) * boolSign (ε 3)) = (2 / 3) * b 1 := by linarith
      have hm23' : (∑ ε : Fin 4 → Bool, ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) *
          boolSign (ε 2) * boolSign (ε 3)) = (2 / 3) * b 2 := by linarith
      rw [hm01', hm02', hm03', hm12', hm13', hm23']
      ring
    have hval : (1 + 3 * ((∑ i : Fin 4, (2 * (missingDirMeasure β b).real {stdBasis i}) *
        Real.cos (2 * Real.pi * ξ i)) +
        ∑ ε : Fin 4 → Bool, (missingDirMeasure β b).real {halfSignVec ε} *
          Real.cos (Real.pi * ∑ i : Fin 4, boolSign (ε i) * ξ i))) / 2 =
        (α 0 * x 0 ^ 2 + α 1 * x 1 ^ 2 + α 2 * x 2 ^ 2) +
        x 3 * (x 0 * x 1 * x 2) -
        y 3 * (b 0 * y 0 * x 1 * x 2 + b 1 * y 1 * x 0 * x 2 + b 2 * y 2 * x 0 * x 1) := by
      linarith
    rw [hval]
    set A : ℝ := α 0 * x 0 ^ 2 + α 1 * x 1 ^ 2 + α 2 * x 2 ^ 2
    set B : ℝ := x 0 * x 1 * x 2
    set C : ℝ := b 0 * y 0 * x 1 * x 2 + b 1 * y 1 * x 0 * x 2 + b 2 * y 2 * x 0 * x 1
    have hA_nn : 0 ≤ A := by
      have hα0 : 0 ≤ α 0 := by simp only [α]; linarith [missingDirParams_beta_le_one hp 0]
      have hα1 : 0 ≤ α 1 := by simp only [α]; linarith [missingDirParams_beta_le_one hp 1]
      have hα2 : 0 ≤ α 2 := by simp only [α]; linarith [missingDirParams_beta_le_one hp 2]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hC_sq : C ^ 2 ≤ β 0 * y 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 +
        β 1 * y 1 ^ 2 * x 0 ^ 2 * x 2 ^ 2 + β 2 * y 2 ^ 2 * x 0 ^ 2 * x 1 ^ 2 := by
      have hcs := missingDirParams_cauchy_schwarz hp ![y 0 * x 1 * x 2, y 1 * x 0 * x 2, y 2 * x 0 * x 1]
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hcs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcs
      have hC_eq : C = b 0 * (y 0 * x 1 * x 2) + b 1 * (y 1 * x 0 * x 2) + b 2 * (y 2 * x 0 * x 1) := by
        simp only [C]; ring
      rw [hC_eq]
      calc _ ≤ _ := hcs
        _ = _ := by ring
    have hBC_le : B ^ 2 + C ^ 2 ≤ A ^ 2 := by
      have hβ1 := hp.2.1
      rw [Fin.sum_univ_three] at hβ1
      have hy0 : y 0 ^ 2 = 1 - x 0 ^ 2 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * ξ 0)]
      have hy1 : y 1 ^ 2 = 1 - x 1 ^ 2 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * ξ 1)]
      have hy2 : y 2 ^ 2 = 1 - x 2 ^ 2 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * ξ 2)]
      have hq := missingDir_quad_ineq hp.1 hp.2.1 (fun i => x i.castSucc ^ 2)
      have hB_eq : B ^ 2 = (β 0 + β 1 + β 2) * (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) := by
        rw [hβ1]; simp only [B]; ring
      have hcomb : B ^ 2 + (β 0 * y 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 +
          β 1 * y 1 ^ 2 * x 0 ^ 2 * x 2 ^ 2 + β 2 * y 2 ^ 2 * x 0 ^ 2 * x 1 ^ 2) =
          β 0 * x 1 ^ 2 * x 2 ^ 2 + β 1 * x 0 ^ 2 * x 2 ^ 2 + β 2 * x 0 ^ 2 * x 1 ^ 2 := by
        rw [hB_eq, hy0, hy1, hy2]; ring
      have hq' : β 0 * x 1 ^ 2 * x 2 ^ 2 + β 1 * x 0 ^ 2 * x 2 ^ 2 + β 2 * x 0 ^ 2 * x 1 ^ 2 ≤ A ^ 2 := by
        simpa [A, α, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, mul_assoc] using hq
      linarith
    have hxy3 : x 3 ^ 2 + y 3 ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * ξ 3)]
    have hcs3 : (x 3 * B - y 3 * C) ^ 2 ≤ (x 3 ^ 2 + y 3 ^ 2) * (B ^ 2 + C ^ 2) := by
      have hdiff : (x 3 ^ 2 + y 3 ^ 2) * (B ^ 2 + C ^ 2) - (x 3 * B - y 3 * C) ^ 2 =
          (x 3 * C + y 3 * B) ^ 2 := by ring
      linarith [sq_nonneg (x 3 * C + y 3 * B)]
    rw [hxy3, one_mul] at hcs3
    have hsq : (x 3 * B - y 3 * C) ^ 2 ≤ A ^ 2 := hcs3.trans hBC_le
    have hle : -(A) ≤ x 3 * B - y 3 * C := (abs_le.mp (abs_le_of_sq_le_sq hsq hA_nn)).1
    linarith
  exact ⟨⟨⟨hprob, heven⟩, hsupp, hadm⟩, hzero3⟩

/-! ## 4. Necessity of `MissingDirParams β b` (split into small fast lemmas) -/

private lemma missingDir_master_nonneg {lam : Measure E4}
    (hopt : IsNormalizedShellOpt lam) (hzero3 : lam {stdBasis 3} = 0) (ξ : E4) :
    let α : Fin 4 → ℝ := fun i => 6 * lam.real {stdBasis i}
    let c : Fin 4 → Fin 4 → ℝ := fun i j =>
      (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i) * boolSign (ε j)
    0 ≤
      (α 0 * Real.cos (Real.pi * ξ 0) ^ 2 + α 1 * Real.cos (Real.pi * ξ 1) ^ 2 +
       α 2 * Real.cos (Real.pi * ξ 2) ^ 2) +
      Real.cos (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
        Real.cos (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3) -
      (c 0 1 * (Real.sin (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
          Real.cos (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       c 0 2 * (Real.sin (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
          Real.sin (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       c 0 3 * (Real.sin (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
          Real.cos (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)) +
       c 1 2 * (Real.cos (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
          Real.sin (Real.pi * ξ 2) * Real.cos (Real.pi * ξ 3)) +
       c 1 3 * (Real.cos (Real.pi * ξ 0) * Real.sin (Real.pi * ξ 1) *
          Real.cos (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3)) +
       c 2 3 * (Real.cos (Real.pi * ξ 0) * Real.cos (Real.pi * ξ 1) *
          Real.sin (Real.pi * ξ 2) * Real.sin (Real.pi * ξ 3))) := by
  dsimp only
  have hreal3 : lam.real {stdBasis 3} = 0 := by simp [Measure.real, hzero3]
  have hnn : 0 ≤ (1 + 3 * fourierCos lam ξ) / 2 := by
    linarith [fourierCos_ge_neg_one_third_of_admissible hopt.2.2 ξ]
  have hm := normalizedShellOpt_master_eq hopt ξ
  dsimp only at hm
  rw [hreal3, mul_zero, zero_mul, add_zero] at hm
  linarith

private lemma missingDir_c012_zero {lam : Measure E4}
    (hopt : IsNormalizedShellOpt lam) (hzero3 : lam {stdBasis 3} = 0) :
    let c : Fin 4 → Fin 4 → ℝ := fun i j =>
      (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i) * boolSign (ε j)
    c 0 1 = 0 ∧ c 0 2 = 0 ∧ c 1 2 = 0 := by
  dsimp only
  have hmaster := missingDir_master_nonneg hopt hzero3
  refine ⟨?_, ?_, ?_⟩
  · refine eq_zero_of_quad_nonneg_unit (α := 6 * lam.real {stdBasis 2}) fun t ht => ?_
    let ξ : E4 := WithLp.toLp 2 ![1 / 2, 1 / 2, Real.arccos t / Real.pi, 0]
    have hm := hmaster ξ
    have hcos0 : Real.cos (Real.pi * ξ 0) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin0 : Real.sin (Real.pi * ξ 0) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos1 : Real.cos (Real.pi * ξ 1) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin1 : Real.sin (Real.pi * ξ 1) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos2 : Real.cos (Real.pi * ξ 2) = t := by
      change Real.cos (Real.pi * (Real.arccos t / Real.pi)) = t
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2]
    have hcos3 : Real.cos (Real.pi * ξ 3) = 1 := by change Real.cos (Real.pi * 0) = 1; simp
    have hsin3 : Real.sin (Real.pi * ξ 3) = 0 := by change Real.sin (Real.pi * 0) = 0; simp
    dsimp only at hm
    rw [hcos0, hsin0, hcos1, hsin1, hcos2, hcos3, hsin3] at hm
    linarith
  · refine eq_zero_of_quad_nonneg_unit (α := 6 * lam.real {stdBasis 1}) fun t ht => ?_
    let ξ : E4 := WithLp.toLp 2 ![1 / 2, Real.arccos t / Real.pi, 1 / 2, 0]
    have hm := hmaster ξ
    have hcos0 : Real.cos (Real.pi * ξ 0) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin0 : Real.sin (Real.pi * ξ 0) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos1 : Real.cos (Real.pi * ξ 1) = t := by
      change Real.cos (Real.pi * (Real.arccos t / Real.pi)) = t
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2]
    have hcos2 : Real.cos (Real.pi * ξ 2) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin2 : Real.sin (Real.pi * ξ 2) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos3 : Real.cos (Real.pi * ξ 3) = 1 := by change Real.cos (Real.pi * 0) = 1; simp
    have hsin3 : Real.sin (Real.pi * ξ 3) = 0 := by change Real.sin (Real.pi * 0) = 0; simp
    dsimp only at hm
    rw [hcos0, hsin0, hcos1, hcos2, hsin2, hcos3, hsin3] at hm
    linarith
  · refine eq_zero_of_quad_nonneg_unit (α := 6 * lam.real {stdBasis 0}) fun t ht => ?_
    let ξ : E4 := WithLp.toLp 2 ![Real.arccos t / Real.pi, 1 / 2, 1 / 2, 0]
    have hm := hmaster ξ
    have hcos0 : Real.cos (Real.pi * ξ 0) = t := by
      change Real.cos (Real.pi * (Real.arccos t / Real.pi)) = t
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2]
    have hcos1 : Real.cos (Real.pi * ξ 1) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin1 : Real.sin (Real.pi * ξ 1) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos2 : Real.cos (Real.pi * ξ 2) = 0 := by
      change Real.cos (Real.pi * (1 / 2)) = 0; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hsin2 : Real.sin (Real.pi * ξ 2) = 1 := by
      change Real.sin (Real.pi * (1 / 2)) = 1; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos3 : Real.cos (Real.pi * ξ 3) = 1 := by change Real.cos (Real.pi * 0) = 1; simp
    have hsin3 : Real.sin (Real.pi * ξ 3) = 0 := by change Real.sin (Real.pi * 0) = 0; simp
    dsimp only at hm
    rw [hcos0, hcos1, hsin1, hcos2, hsin2, hcos3, hsin3] at hm
    linarith

private lemma missingDir_ineq3 {lam : Measure E4}
    (hopt : IsNormalizedShellOpt lam) (hzero3 : lam {stdBasis 3} = 0)
    (y0 y1 y2 : ℝ) (hy0 : |y0| ≤ 1) (hy1 : |y1| ≤ 1) (hy2 : |y2| ≤ 1) :
    let α : Fin 3 → ℝ := fun i => 6 * lam.real {stdBasis i.castSucc}
    let b : Fin 3 → ℝ := fun i =>
      (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i.castSucc) * boolSign (ε 3)
    let x0 : ℝ := Real.sqrt (1 - y0 ^ 2)
    let x1 : ℝ := Real.sqrt (1 - y1 ^ 2)
    let x2 : ℝ := Real.sqrt (1 - y2 ^ 2)
    (x0 * x1 * x2) ^ 2 + (b 0 * y0 * x1 * x2 + b 1 * y1 * x0 * x2 + b 2 * y2 * x0 * x1) ^ 2 ≤
      (α 0 * x0 ^ 2 + α 1 * x1 ^ 2 + α 2 * x2 ^ 2) ^ 2 := by
  dsimp only
  have hmaster := missingDir_master_nonneg hopt hzero3
  have ⟨hc01, hc02, hc12⟩ := missingDir_c012_zero hopt hzero3
  set x0 : ℝ := Real.sqrt (1 - y0 ^ 2)
  set x1 : ℝ := Real.sqrt (1 - y1 ^ 2)
  set x2 : ℝ := Real.sqrt (1 - y2 ^ 2)
  set α0 : ℝ := 6 * lam.real {stdBasis 0}
  set α1 : ℝ := 6 * lam.real {stdBasis 1}
  set α2 : ℝ := 6 * lam.real {stdBasis 2}
  set b0 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 3)
  set b1 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 1) * boolSign (ε 3)
  set b2 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 2) * boolSign (ε 3)
  set A : ℝ := α0 * x0 ^ 2 + α1 * x1 ^ 2 + α2 * x2 ^ 2
  set B : ℝ := x0 * x1 * x2
  set C : ℝ := b0 * y0 * x1 * x2 + b1 * y1 * x0 * x2 + b2 * y2 * x0 * x1
  have hA_nn : 0 ≤ A := by
    have h0 : 0 ≤ α0 := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have h1 : 0 ≤ α1 := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    have h2 : 0 ≤ α2 := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2]
  by_cases hBC : B ^ 2 + C ^ 2 = 0
  · change B ^ 2 + C ^ 2 ≤ A ^ 2; nlinarith [sq_nonneg A]
  · have hR_pos : 0 < Real.sqrt (B ^ 2 + C ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hBC))
    set R : ℝ := Real.sqrt (B ^ 2 + C ^ 2)
    set c3 : ℝ := -B / R
    set s3 : ℝ := C / R
    have hR2 : R ^ 2 = B ^ 2 + C ^ 2 := Real.sq_sqrt (by positivity)
    have hcs3 : c3 ^ 2 + s3 ^ 2 = 1 := by
      simp only [c3, s3]; field_simp [hR_pos.ne']; linarith
    have hc3_le : |c3| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg s3], by nlinarith [sq_nonneg s3]⟩
    let θ3 : ℝ := if 0 ≤ s3 then Real.arccos c3 else -Real.arccos c3
    have hcos3 : Real.cos θ3 = c3 := by
      by_cases hs : 0 ≤ s3
      · simp only [θ3, ite_eq_left_iff.mpr (fun hn => absurd hs hn),
          Real.cos_arccos (abs_le.mp hc3_le).1 (abs_le.mp hc3_le).2]
      · simp only [θ3, ite_eq_right_iff.mpr (fun hp' => absurd hp' hs),
          Real.cos_neg, Real.cos_arccos (abs_le.mp hc3_le).1 (abs_le.mp hc3_le).2]
    have hsin3 : Real.sin θ3 = s3 := by
      have hsin_arc : Real.sin (Real.arccos c3) = Real.sqrt (1 - c3 ^ 2) := Real.sin_arccos c3
      have hsq_eq : Real.sqrt (1 - c3 ^ 2) = |s3| := by
        rw [show 1 - c3 ^ 2 = s3 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      by_cases hs : 0 ≤ s3
      · simp only [θ3, ite_eq_left_iff.mpr (fun hn => absurd hs hn), hsin_arc, hsq_eq, abs_of_nonneg hs]
      · simp only [θ3, ite_eq_right_iff.mpr (fun hp' => absurd hp' hs),
          Real.sin_neg, hsin_arc, hsq_eq, abs_of_neg (lt_of_not_ge hs), neg_neg]
    let ξ : E4 := WithLp.toLp 2
      ![Real.arcsin y0 / Real.pi, Real.arcsin y1 / Real.pi, Real.arcsin y2 / Real.pi, θ3 / Real.pi]
    have hm := hmaster ξ
    have hs0 : Real.sin (Real.pi * ξ 0) = y0 := by
      change Real.sin (Real.pi * (Real.arcsin y0 / Real.pi)) = y0
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (abs_le.mp hy0).1 (abs_le.mp hy0).2]
    have hc0 : Real.cos (Real.pi * ξ 0) = x0 := by
      change Real.cos (Real.pi * (Real.arcsin y0 / Real.pi)) = x0
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin]
    have hs1 : Real.sin (Real.pi * ξ 1) = y1 := by
      change Real.sin (Real.pi * (Real.arcsin y1 / Real.pi)) = y1
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (abs_le.mp hy1).1 (abs_le.mp hy1).2]
    have hc1 : Real.cos (Real.pi * ξ 1) = x1 := by
      change Real.cos (Real.pi * (Real.arcsin y1 / Real.pi)) = x1
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin]
    have hs2 : Real.sin (Real.pi * ξ 2) = y2 := by
      change Real.sin (Real.pi * (Real.arcsin y2 / Real.pi)) = y2
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin (abs_le.mp hy2).1 (abs_le.mp hy2).2]
    have hc2 : Real.cos (Real.pi * ξ 2) = x2 := by
      change Real.cos (Real.pi * (Real.arcsin y2 / Real.pi)) = x2
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin]
    have hc3' : Real.cos (Real.pi * ξ 3) = c3 := by
      change Real.cos (Real.pi * (θ3 / Real.pi)) = c3
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, hcos3]
    have hs3' : Real.sin (Real.pi * ξ 3) = s3 := by
      change Real.sin (Real.pi * (θ3 / Real.pi)) = s3
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, hsin3]
    dsimp only at hm hc01 hc02 hc12
    rw [hc0, hs0, hc1, hs1, hc2, hs2, hc3', hs3', hc01, hc02, hc12] at hm
    have hsimp : c3 * B - s3 * C = -R := by
      simp only [c3, s3]; field_simp [hR_pos.ne']; linarith
    have hlin : 0 ≤ A - R := by
      have heq : (α0 * x0 ^ 2 + α1 * x1 ^ 2 + α2 * x2 ^ 2) + x0 * x1 * x2 * c3 -
          (0 * (y0 * y1 * x2 * c3) + 0 * (y0 * x1 * y2 * c3) +
           b0 * (y0 * x1 * x2 * s3) + 0 * (x0 * y1 * y2 * c3) +
           b1 * (x0 * y1 * x2 * s3) + b2 * (x0 * x1 * y2 * s3)) =
          A + (c3 * B - s3 * C) := by
        simp only [A, B, C]; ring
      change 0 ≤ (α0 * x0 ^ 2 + α1 * x1 ^ 2 + α2 * x2 ^ 2) + x0 * x1 * x2 * c3 -
          (0 * (y0 * y1 * x2 * c3) + 0 * (y0 * x1 * y2 * c3) +
           b0 * (y0 * x1 * x2 * s3) + 0 * (x0 * y1 * y2 * c3) +
           b1 * (x0 * y1 * x2 * s3) + b2 * (x0 * x1 * y2 * s3)) at hm
      linarith
    change B ^ 2 + C ^ 2 ≤ A ^ 2
    nlinarith

private lemma missingDir_quad_bound {lam : Measure E4}
    (hopt : IsNormalizedShellOpt lam) (hzero3 : lam {stdBasis 3} = 0) (u : Fin 3 → ℝ) :
    let β : Fin 3 → ℝ := fun i => 1 - 12 * lam.real {stdBasis i.castSucc}
    let b : Fin 3 → ℝ := fun i =>
      (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i.castSucc) * boolSign (ε 3)
    (∑ i : Fin 3, b i * u i) ^ 2 ≤ ∑ i : Fin 3, β i * (u i) ^ 2 := by
  dsimp only
  have ⟨hM0, _, _⟩ := normalizedShellOpt_three_classes hopt
  have hreal3 : lam.real {stdBasis 3} = 0 := by simp [Measure.real, hzero3]
  set α0 : ℝ := 6 * lam.real {stdBasis 0}
  set α1 : ℝ := 6 * lam.real {stdBasis 1}
  set α2 : ℝ := 6 * lam.real {stdBasis 2}
  set β0 : ℝ := 1 - 2 * α0
  set β1 : ℝ := 1 - 2 * α1
  set β2 : ℝ := 1 - 2 * α2
  set b0 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 3)
  set b1 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 1) * boolSign (ε 3)
  set b2 : ℝ := (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε 2) * boolSign (ε 3)
  have hα_sum : α0 + α1 + α2 = 1 := by
    rw [Fin.sum_univ_four] at hM0
    simp only [α0, α1, α2, hreal3] at *
    linarith
  let f : ℝ → ℝ := fun t =>
    let x0 := Real.sqrt (1 - t ^ 2 * u 0 ^ 2)
    let x1 := Real.sqrt (1 - t ^ 2 * u 1 ^ 2)
    let x2 := Real.sqrt (1 - t ^ 2 * u 2 ^ 2)
    (β0 * u 0 ^ 2 + β1 * u 1 ^ 2 + β2 * u 2 ^ 2) +
    t ^ 2 * ((α0 * u 0 ^ 2 + α1 * u 1 ^ 2 + α2 * u 2 ^ 2) ^ 2 -
      (u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2)) +
    t ^ 4 * (u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2) -
    (b0 * u 0 * x1 * x2 + b1 * u 1 * x0 * x2 + b2 * u 2 * x0 * x1) ^ 2
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f t := by
    let M : ℝ := |u 0| + |u 1| + |u 2| + 1
    have hM_pos : 0 < M := by positivity
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM_pos)] with t ht
    have ht0 : 0 < t := ht.1
    have htu : ∀ i : Fin 3, |t * u i| ≤ 1 := by
      intro i
      rw [abs_mul, abs_of_pos ht0]
      have hui : |u i| ≤ M := by
        fin_cases i
        · change |u 0| ≤ |u 0| + |u 1| + |u 2| + 1; linarith [abs_nonneg (u 1), abs_nonneg (u 2)]
        · change |u 1| ≤ |u 0| + |u 1| + |u 2| + 1; linarith [abs_nonneg (u 0), abs_nonneg (u 2)]
        · change |u 2| ≤ |u 0| + |u 1| + |u 2| + 1; linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
      calc t * |u i| ≤ (1 / M) * M := mul_le_mul ht.2.le hui (abs_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel hM_pos.ne'
    have h3 := missingDir_ineq3 hopt hzero3 (t * u 0) (t * u 1) (t * u 2) (htu 0) (htu 1) (htu 2)
    have hsq_le : ∀ z : ℝ, |z| ≤ 1 → Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := fun z hz =>
      Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg z])
    have hx0_sq : Real.sqrt (1 - (t * u 0) ^ 2) ^ 2 = 1 - t ^ 2 * u 0 ^ 2 := by
      rw [hsq_le _ (htu 0)]; ring
    have hx1_sq : Real.sqrt (1 - (t * u 1) ^ 2) ^ 2 = 1 - t ^ 2 * u 1 ^ 2 := by
      rw [hsq_le _ (htu 1)]; ring
    have hx2_sq : Real.sqrt (1 - (t * u 2) ^ 2) ^ 2 = 1 - t ^ 2 * u 2 ^ 2 := by
      rw [hsq_le _ (htu 2)]; ring
    have hid : t ^ 2 * f t =
        (α0 * Real.sqrt (1 - (t * u 0) ^ 2) ^ 2 + α1 * Real.sqrt (1 - (t * u 1) ^ 2) ^ 2 +
         α2 * Real.sqrt (1 - (t * u 2) ^ 2) ^ 2) ^ 2 -
        ((Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 1) ^ 2) *
          Real.sqrt (1 - (t * u 2) ^ 2)) ^ 2 +
         (b0 * (t * u 0) * Real.sqrt (1 - (t * u 1) ^ 2) * Real.sqrt (1 - (t * u 2) ^ 2) +
          b1 * (t * u 1) * Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 2) ^ 2) +
          b2 * (t * u 2) * Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 1) ^ 2)) ^ 2) := by
      have hsq_prod :
          (Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 1) ^ 2) *
            Real.sqrt (1 - (t * u 2) ^ 2)) ^ 2 =
          Real.sqrt (1 - (t * u 0) ^ 2) ^ 2 * Real.sqrt (1 - (t * u 1) ^ 2) ^ 2 *
            Real.sqrt (1 - (t * u 2) ^ 2) ^ 2 := by ring
      rw [hsq_prod, hx0_sq, hx1_sq, hx2_sq]
      have h_eq0 : 1 - (t * u 0) ^ 2 = 1 - t ^ 2 * u 0 ^ 2 := by ring
      have h_eq1 : 1 - (t * u 1) ^ 2 = 1 - t ^ 2 * u 1 ^ 2 := by ring
      have h_eq2 : 1 - (t * u 2) ^ 2 = 1 - t ^ 2 * u 2 ^ 2 := by ring
      simp only [f, h_eq0, h_eq1, h_eq2, β0, β1, β2]
      have hα2 : α2 = 1 - α0 - α1 := by linarith
      rw [hα2]
      ring
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    change (Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 1) ^ 2) *
        Real.sqrt (1 - (t * u 2) ^ 2)) ^ 2 +
        (b0 * (t * u 0) * Real.sqrt (1 - (t * u 1) ^ 2) * Real.sqrt (1 - (t * u 2) ^ 2) +
         b1 * (t * u 1) * Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 2) ^ 2) +
         b2 * (t * u 2) * Real.sqrt (1 - (t * u 0) ^ 2) * Real.sqrt (1 - (t * u 1) ^ 2)) ^ 2 ≤
        (α0 * Real.sqrt (1 - (t * u 0) ^ 2) ^ 2 + α1 * Real.sqrt (1 - (t * u 1) ^ 2) ^ 2 +
         α2 * Real.sqrt (1 - (t * u 2) ^ 2) ^ 2) ^ 2 at h3
    nlinarith
  have hf0 : 0 ≤ f 0 :=
    ge_of_tendsto (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf_nonneg
  simp only [f, zero_pow two_ne_zero, zero_mul, sub_zero, Real.sqrt_one, mul_one,
    zero_pow (by norm_num : 4 ≠ 0), add_zero] at hf0
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change (b0 * u 0 + b1 * u 1 + b2 * u 2) ^ 2 ≤
      (1 - 12 * lam.real {stdBasis 0}) * u 0 ^ 2 +
      (1 - 12 * lam.real {stdBasis 1}) * u 1 ^ 2 +
      (1 - 12 * lam.real {stdBasis 2}) * u 2 ^ 2
  have hβ0 : 1 - 12 * lam.real {stdBasis 0} = β0 := by simp only [β0, α0]; ring
  have hβ1 : 1 - 12 * lam.real {stdBasis 1} = β1 := by simp only [β1, α1]; ring
  have hβ2 : 1 - 12 * lam.real {stdBasis 2} = β2 := by simp only [β2, α2]; ring
  rw [hβ0, hβ1, hβ2]
  linarith

private lemma missingDir_necessary {lam : Measure E4}
    (hopt : IsNormalizedShellOpt lam) (hzero3 : lam {stdBasis 3} = 0) :
    ∃ β b : Fin 3 → ℝ, MissingDirParams β b ∧ lam = missingDirMeasure β b := by
  have ⟨hM0, hsum_w, hpar⟩ := normalizedShellOpt_three_classes hopt
  have hax_le := normalizedShellOpt_axis_le hopt
  have ⟨hc01, hc02, hc12⟩ := missingDir_c012_zero hopt hzero3
  have hquad := missingDir_quad_bound hopt hzero3
  rcases hopt with ⟨hep, hsupp, hadm⟩
  have := hep.1
  have hreal3 : lam.real {stdBasis 3} = 0 := by simp [Measure.real, hzero3]
  let β : Fin 3 → ℝ := fun i => 1 - 12 * lam.real {stdBasis i.castSucc}
  let b : Fin 3 → ℝ := fun i =>
    (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool, lam.real {halfSignVec ε} * boolSign (ε i.castSucc) * boolSign (ε 3)
  have hparams : MissingDirParams β b := by
    refine ⟨fun i => by simp only [β]; linarith [hax_le i.castSucc], ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      rw [Fin.sum_univ_four] at hM0
      simp only [β, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, hreal3] at *
      linarith
    · intro i hβi
      have hq := hquad (fun j => if j = i then 1 else 0)
      dsimp only at hq
      have hl : (∑ j : Fin 3, b j * (if j = i then (1 : ℝ) else 0)) = b i := by
        simp [mul_ite]
      have hr : (∑ j : Fin 3, β j * (if j = i then (1 : ℝ) else 0) ^ 2) = 0 := by
        have : ∀ j : Fin 3, β j * (if j = i then (1 : ℝ) else 0) ^ 2 = if j = i then β i else 0 := by
          intro j; by_cases h : j = i <;> simp [h]
        simp_rw [this]
        simp [hβi]
      change (∑ j : Fin 3, b j * (if j = i then (1 : ℝ) else 0)) ^ 2 ≤
        ∑ j : Fin 3, β j * (if j = i then (1 : ℝ) else 0) ^ 2 at hq
      rw [hl, hr] at hq
      nlinarith [sq_nonneg (b i)]
    · let u : Fin 3 → ℝ := fun i => if β i = 0 then 0 else b i / β i
      have hq := hquad u
      dsimp only at hq
      set S : ℝ := ∑ i : Fin 3, if β i = 0 then 0 else (b i) ^ 2 / β i
      have h1 : (∑ i : Fin 3, b i * u i) = S := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u]; split_ifs <;> ring
      have h2 : (∑ i : Fin 3, β i * (u i) ^ 2) = S := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u]
        by_cases h : β i = 0
        · simp [h]
        · simp only [ite_eq_right_iff.mpr (fun heq => absurd heq h), div_pow]
          field_simp [h]
      change (∑ i : Fin 3, b i * u i) ^ 2 ≤ ∑ i : Fin 3, β i * (u i) ^ 2 at hq
      rw [h1, h2] at hq
      nlinarith
  refine ⟨β, b, hparams, ?_⟩
  have hreal_m := missingDirMeasure_real_apply hparams
  have hopt_m := (missingDirMeasure_isNormalizedShellOpt hparams).1
  have := hopt_m.1.1
  rw [measure_eq_sum_dirac_of_shellU hsupp, measure_eq_sum_dirac_of_shellU hopt_m.2.1]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 2
  rcases Finset.mem_union.mp hu with hax_u | hhs_u
  · rcases Finset.mem_image.mp hax_u with ⟨⟨i, sg⟩, _, rfl⟩
    dsimp only
    fin_cases i <;> cases sg <;> simp only [signedAxisVec, boolSign, Bool.false_eq_true,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_smul, neg_smul]
    · rw [even_real_singleton_neg hep.2 (stdBasis 0)]
      have := hreal_m.2.1 0; simp only [Fin.castSucc_zero, β] at this ⊢; linarith
    · have := hreal_m.1 0; simp only [Fin.castSucc_zero, β] at this ⊢; linarith
    · rw [even_real_singleton_neg hep.2 (stdBasis 1)]
      have := hreal_m.2.1 1; simp only [Fin.castSucc_one, β] at this ⊢; linarith
    · have := hreal_m.1 1; simp only [Fin.castSucc_one, β] at this ⊢; linarith
    · rw [even_real_singleton_neg hep.2 (stdBasis 2)]
      have := hreal_m.2.1 2; simp only [Fin.reduceCastSucc, β] at this ⊢; linarith
    · have := hreal_m.1 2; simp only [Fin.reduceCastSucc, β] at this ⊢; linarith
    · rw [even_real_singleton_neg hep.2 (stdBasis 3), hreal3, hreal_m.2.2.2.1]
    · rw [hreal3, hreal_m.2.2.1]
  · rcases Finset.mem_image.mp hhs_u with ⟨ε, _, rfl⟩
    have hw_even : ∀ δ : Fin 4 → Bool, lam.real {halfSignVec (fun i => !(δ i))} = lam.real {halfSignVec δ} := by
      intro δ
      rw [← neg_halfSignVec]
      exact even_real_singleton_neg hep.2 (halfSignVec δ)
    have hwalsh := walsh_reconstruct_even (fun δ => lam.real {halfSignVec δ}) hw_even hsum_w hpar ε
    dsimp only at hwalsh hc01 hc02 hc12
    rw [hc01, hc02, hc12] at hwalsh
    rw [hreal_m.2.2.2.2 ε, Fin.sum_univ_three]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, b] at hwalsh ⊢
    linarith

/-! ## 5. Explicit 11-Line Witness Outside Convex Hull of 6-Line Minimizers -/

private lemma missingDir_eleven_line_witness :
    ∃ lam : Measure E4,
      IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0 ∧
      supportLineCount 1 lam = 11 ∧
      shellWeightFn lam ∉
        convexHull ℝ {f : E4 → ℝ | ∃ μ : Measure E4,
          IsNormalizedShellOpt μ ∧ supportLineCount 1 μ = 6 ∧ f = shellWeightFn μ} := by
  let β₀ : Fin 3 → ℝ := fun _ => 1 / 3
  let b₀ : Fin 3 → ℝ := ![1 / 2, 0, 0]
  have hp₀ : MissingDirParams β₀ b₀ := by
    refine ⟨fun _ => by norm_num, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num
    · intro i h; simp [β₀] at h
    · rw [Fin.sum_univ_three]
      simp [β₀, b₀]
      norm_num
  let lam₀ : Measure E4 := missingDirMeasure β₀ b₀
  have ⟨hopt₀, hzero₀⟩ := missingDirMeasure_isNormalizedShellOpt hp₀
  have hreal₀ := missingDirMeasure_real_apply hp₀
  have hcount₀ : supportLineCount 1 lam₀ = 11 := by
    rw [supportLineCount]
    have hfilt : shellU.filter (fun u => 0 < lam₀.real {(1 : ℝ) • u}) =
        (shellU.erase (stdBasis 3)).erase (-(stdBasis 3)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, one_smul]
      constructor
      · rintro ⟨hu, hpos⟩
        refine ⟨?_, ?_, hu⟩
        · rintro rfl; linarith [hreal₀.2.2.2.1]
        · rintro rfl; linarith [hreal₀.2.2.1]
      · rintro ⟨hne1, hne2, hu⟩
        refine ⟨hu, ?_⟩
        rcases Finset.mem_union.mp hu with hax_u | hhs_u
        · rcases Finset.mem_image.mp hax_u with ⟨⟨i, sg⟩, _, rfl⟩
          dsimp only at hne1 hne2 ⊢
          fin_cases i <;> cases sg <;> simp only [signedAxisVec, boolSign, Bool.false_eq_true,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, one_smul, neg_smul] at hne1 hne2 ⊢
          · have := hreal₀.2.1 0; simp only [Fin.castSucc_zero, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {-stdBasis 0}; linarith
          · have := hreal₀.1 0; simp only [Fin.castSucc_zero, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {stdBasis 0}; linarith
          · have := hreal₀.2.1 1; simp only [Fin.castSucc_one, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {-stdBasis 1}; linarith
          · have := hreal₀.1 1; simp only [Fin.castSucc_one, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {stdBasis 1}; linarith
          · have := hreal₀.2.1 2; simp only [Fin.reduceCastSucc, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {-stdBasis 2}; linarith
          · have := hreal₀.1 2; simp only [Fin.reduceCastSucc, β₀] at this; change 0 < (missingDirMeasure β₀ b₀).real {stdBasis 2}; linarith
          · exact absurd rfl hne1
          · exact absurd rfl hne2
        · rcases Finset.mem_image.mp hhs_u with ⟨ε, _, rfl⟩
          rw [hreal₀.2.2.2.2 ε, Fin.sum_univ_three]
          simp only [b₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.castSucc_zero, zero_mul, add_zero]
          cases ε 0 <;> cases ε 3 <;> simp [boolSign] <;> norm_num
    rw [hfilt]
    have hm1 : stdBasis 3 ∈ shellU :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(3, true), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩)
    have hm2 : -(stdBasis 3) ∈ shellU.erase (stdBasis 3) :=
      Finset.mem_erase.mpr ⟨(stdBasis_ne_neg_stdBasis 3 3).symm,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(3, false), Finset.mem_univ _, by simp [signedAxisVec, boolSign]⟩)⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, shellU_card]
  refine ⟨lam₀, hopt₀, hzero₀, hcount₀, ?_⟩
  intro hmem
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩
  have hz_bound : ∀ k ∈ t, w k ≠ 0 →
      (3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, z k (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) +
      12 * z k (stdBasis 0) ≤ 1 := by
    intro k hk hwk
    obtain ⟨μ, hμ_opt, hμ_6, hzk_eq⟩ := hz_mem k hk
    have hz3_zero : z k (stdBasis 3) = 0 := by
      have h0 := congrFun hcomb (stdBasis 3)
      simp only [Finset.centerMass, hw_sum, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul] at h0
      have hlam3 : shellWeightFn lam₀ (stdBasis 3) = 0 := hreal₀.2.2.1
      rw [hlam3] at h0
      have hterm_nn : ∀ j ∈ t, 0 ≤ w j * z j (stdBasis 3) := by
        intro j hj
        obtain ⟨μj, _, _, hzj⟩ := hz_mem j hj
        rw [hzj, shellWeightFn]
        exact mul_nonneg (hw_nn j hj) ENNReal.toReal_nonneg
      have hwkz : w k * z k (stdBasis 3) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0 k hk
      exact (mul_eq_zero.mp hwkz).resolve_left hwk
    have hμ_zero3 : μ {stdBasis 3} = 0 := by
      have := hμ_opt.1.1
      have hfin := measure_ne_top μ {stdBasis 3}
      rw [hzk_eq, shellWeightFn, Measure.real, ENNReal.toReal_eq_zero_iff] at hz3_zero
      exact hz3_zero.resolve_right hfin
    obtain ⟨β, b, hp, hμ_eq⟩ := missingDir_necessary hμ_opt hμ_zero3
    have hreal_μ := missingDirMeasure_real_apply hp
    have hsum_abs_eq1 : ∑ i : Fin 3, |b i| = 1 := by
      by_contra hne
      have hlt : ∑ i : Fin 3, |b i| < 1 :=
        lt_of_le_of_ne (missingDirParams_sum_abs_le_one hp) hne
      have hsub : shellHalfSigns ⊆ shellU.filter (fun u => 0 < μ.real {(1 : ℝ) • u}) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨ε, _, rfl⟩
        rw [Finset.mem_filter, one_smul]
        refine ⟨Finset.mem_union_right _ hu, ?_⟩
        rw [hμ_eq, hreal_μ.2.2.2.2 ε]
        have hge : -(∑ i : Fin 3, |b i|) ≤ ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          cases ε i.castSucc <;> cases ε 3 <;> simp [boolSign] <;> linarith [neg_abs_le (b i), le_abs_self (b i)]
        linarith
      have hcard_hs : shellHalfSigns.card = 16 := by
        rw [shellHalfSigns, Finset.card_image_of_injective _ halfSignVec_injective]
        simp
      have hcard_ge : 16 ≤ (shellU.filter (fun u => 0 < μ.real {(1 : ℝ) • u})).card := by
        rw [← hcard_hs]; exact Finset.card_le_card hsub
      rw [supportLineCount] at hμ_6
      omega
    have hb0_le_β0 : b 0 ≤ β 0 := by
      have hterm_nn : ∀ i : Fin 3,
          0 ≤ (if β i = 0 then 0 else (b i) ^ 2 / β i) - 2 * |b i| + β i := by
        intro i
        by_cases h : β i = 0
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hp.2.2.1 i h]; simp [h]
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
          have hpos : 0 < β i := lt_of_le_of_ne (hp.1 i) (Ne.symm h)
          have hsq : 0 ≤ (|b i| - β i) ^ 2 / β i := by positivity
          have heq : (|b i| - β i) ^ 2 / β i = (b i) ^ 2 / β i - 2 * |b i| + β i := by
            rw [sub_sq, sq_abs]
            field_simp [hpos.ne']
          linarith
      have hsum_le : (∑ i : Fin 3, ((if β i = 0 then 0 else (b i) ^ 2 / β i) - 2 * |b i| + β i)) ≤ 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith [hp.2.1, hp.2.2.2, hsum_abs_eq1]
      have h0_zero : (if β 0 = 0 then 0 else (b 0) ^ 2 / β 0) - 2 * |b 0| + β 0 = 0 := by
        have hsum_ge : 0 ≤ ∑ i : Fin 3, ((if β i = 0 then 0 else (b i) ^ 2 / β i) - 2 * |b i| + β i) :=
          Finset.sum_nonneg fun i _ => hterm_nn i
        have hsum_eq : ∑ i : Fin 3, ((if β i = 0 then 0 else (b i) ^ 2 / β i) - 2 * |b i| + β i) = 0 :=
          le_antisymm hsum_le hsum_ge
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp hsum_eq 0 (Finset.mem_univ 0)
      by_cases h : β 0 = 0
      · rw [hp.2.2.1 0 h, h]
      · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at h0_zero
        have hpos : 0 < β 0 := lt_of_le_of_ne (hp.1 0) (Ne.symm h)
        have hsq : (|b 0| - β 0) ^ 2 = 0 := by
          have : (|b 0| - β 0) ^ 2 / β 0 = 0 := by
            rw [sub_sq, sq_abs]
            field_simp [hpos.ne']
            have := congrArg (· * β 0) h0_zero
            field_simp [hpos.ne'] at this
            linarith
          exact (div_eq_zero_iff.mp this).resolve_right hpos.ne'
        have habs : |b 0| = β 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        linarith [le_abs_self (b 0)]
    simp only [hzk_eq, shellWeightFn, hμ_eq]
    have hax0 : (missingDirMeasure β b).real {stdBasis 0} = (1 - β 0) / 12 := hreal_μ.1 0
    have hmom0 : (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool,
        (missingDirMeasure β b).real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 3) = b 0 := by
      simp_rw [hreal_μ.2.2.2.2]
      have := missingDirMeasure_pair_moment b 0 3 (by decide)
      simpa using this
    rw [hax0, hmom0]
    linarith
  have hlhs_le :
      (3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, shellWeightFn lam₀ (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) +
      12 * shellWeightFn lam₀ (stdBasis 0) ≤ 1 := by
    have hpt : ∀ x : E4, shellWeightFn lam₀ x = ∑ k ∈ t, w k * z k x := by
      intro x
      have := congrFun hcomb x
      simpa [Finset.centerMass, hw_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    simp_rw [hpt]
    have hrew :
        (3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, (∑ k ∈ t, w k * z k (halfSignVec ε)) * boolSign (ε 0) * boolSign (ε 3)) +
        12 * (∑ k ∈ t, w k * z k (stdBasis 0)) =
        ∑ k ∈ t, w k * ((3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, z k (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) +
          12 * z k (stdBasis 0)) := by
      have h1 : (∑ ε : Fin 4 → Bool, (∑ k ∈ t, w k * z k (halfSignVec ε)) * boolSign (ε 0) * boolSign (ε 3)) =
          ∑ k ∈ t, w k * (∑ ε : Fin 4 → Bool, z k (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
      rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    calc ∑ k ∈ t, w k * ((3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, z k (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) +
            12 * z k (stdBasis 0))
        ≤ ∑ k ∈ t, w k * 1 := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hwk : w k = 0
          · simp [hwk]
          · exact mul_le_mul_of_nonneg_left (hz_bound k hk hwk) (hw_nn k hk)
      _ = 1 := by simp [hw_sum]
  have hlhs_val :
      (3 / 2 : ℝ) * (∑ ε : Fin 4 → Bool, shellWeightFn lam₀ (halfSignVec ε) * boolSign (ε 0) * boolSign (ε 3)) +
      12 * shellWeightFn lam₀ (stdBasis 0) = 7 / 6 := by
    simp only [shellWeightFn]
    have hax0 : lam₀.real {stdBasis 0} = 1 / 18 := by
      change (missingDirMeasure β₀ b₀).real {stdBasis (0 : Fin 3).castSucc} = 1 / 18
      rw [hreal₀.1 0]; simp only [β₀]; norm_num
    have hhs0 : (3 / 2 : ℝ) * ∑ ε : Fin 4 → Bool,
        lam₀.real {halfSignVec ε} * boolSign (ε 0) * boolSign (ε 3) = 1 / 2 := by
      have h := missingDirMeasure_pair_moment b₀ 0 3 (by decide)
      simp only [ite_true, b₀, Matrix.cons_val_zero] at h
      simpa only [lam₀, hreal₀.2.2.2.2] using h
    rw [hax0, hhs0]; norm_num
  linarith

/-- **Section 5 Proposition**: Exact characterization of normalized even probabilities on `U`
with `λ̂ ≥ -1/3` omitting `e₄`, plus the explicit 11-line example outside the convex hull of
6-line minimizers. -/
theorem section5_proposition_proof :
    (∀ lam : Measure E4,
      (IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0) ↔
        ∃ β b : Fin 3 → ℝ, MissingDirParams β b ∧ lam = missingDirMeasure β b) ∧
    (∃ lam : Measure E4,
      IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0 ∧
      supportLineCount 1 lam = 11 ∧
      shellWeightFn lam ∉
        convexHull ℝ {f : E4 → ℝ | ∃ μ : Measure E4,
          IsNormalizedShellOpt μ ∧ supportLineCount 1 μ = 6 ∧ f = shellWeightFn μ}) :=
  ⟨fun _lam => ⟨fun ⟨hopt, h0⟩ => missingDir_necessary hopt h0,
               fun ⟨_, _, hp, hEq⟩ => hEq ▸ missingDirMeasure_isNormalizedShellOpt hp⟩,
   missingDir_eleven_line_witness⟩

end CheckerboardWeights
