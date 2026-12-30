-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.SDPDefs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Semidefinite bounds and finite witnesses for countably supported measures

The minimum over a fixed box is attained by compactness. Restriction of an
admissible kernel gives the lower bound, and interpolation of a minimizer
gives the upper bound. To recover the edge equations at zero cost we minimize
on all the atomic differences of a fixed finite set.
-/

@[expose] public section
noncomputable section

namespace Annular.SDP
open MeasureTheory Filter
open scoped Classical Topology

variable {κ : Measure V} {A B : Finset V}

/-- The constant weight comes from the all-ones Gram matrix. -/
theorem admissible_one : Admissible (fun _ => 1) := by
  refine ⟨continuous_const, rfl, fun _ => rfl, fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro ι _ p
  have h : (Matrix.of fun i j => kernel (fun _ => 1) (p i - p j)) =
      Matrix.vecMulVec (fun _ : ι => (1 : ℝ)) (star (fun _ : ι => (1 : ℝ))) := by
    ext i j
    norm_num [kernel, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The restriction of the positive kernel to a finite family. -/
def restriction (h : V → ℝ) (B : Finset V) : Matrix B B ℝ :=
  Matrix.of fun i j => kernel h ((i : V) - (j : V))

theorem feasible_restriction {h : V → ℝ} (hh : Admissible h) (B : Finset V) :
    Feasible (restriction h B) := by
  refine ⟨hh.pd B Subtype.val, ?_, ?_⟩
  · intro i
    norm_num [restriction, kernel, hh.zero]
  · intro i j
    change -(1 / 3 : ℝ) ≤ (4 * h ((i : V) - (j : V)) - 1) / 3
    linarith [(hh.bounds ((i : V) - (j : V))).1]

section Compactness

variable {M : Matrix B B ℝ}

theorem feasible_symm (hM : Feasible M) (i j : B) : M j i = M i j := by
  simpa using hM.psd.isHermitian.apply i j

/-- Test the quadratic form on the difference of two coordinate vectors. -/
theorem feasible_le_one (hM : Feasible M) (i j : B) : M i j ≤ 1 := by
  have h := hM.psd.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    sub_dotProduct, single_dotProduct, one_mul, Pi.sub_apply, Matrix.col_apply, hM.diag] at h
  linarith [feasible_symm hM i j]

theorem feasible_closed (B : Finset V) : IsClosed {M : Matrix B B ℝ | Feasible M} := by
  have h : {M : Matrix B B ℝ | Feasible M} =
      {M : Matrix B B ℝ | M.PosSemidef ∧ (∀ i, M i i = 1) ∧
        ∀ i j, -(1 / 3 : ℝ) ≤ M i j} := by
    exact Set.ext fun _ => ⟨fun m => ⟨m.psd, m.diag, Feasible.lower m⟩, fun m => ⟨m.1, m.2.1, m.2.2⟩⟩
  rw [h]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_setOfPred_posSemidef.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.matrix_elem i j)

theorem feasible_compact (B : Finset V) : IsCompact {M : Matrix B B ℝ | Feasible M} := by
  have h : IsCompact (Set.Icc (fun _ _ : B => -(1 / 3 : ℝ)) (fun _ _ => 1)) :=
    isCompact_Icc
  refine (h.image continuous_id.matrixOf).of_isClosed_subset (feasible_closed B) ?_
  intro M hM
  exact ⟨fun i j => M i j, ⟨Feasible.lower hM, feasible_le_one hM⟩, rfl⟩

theorem objective_continuous (κ : Measure V) (A B : Finset V) :
    Continuous (fun M : Matrix B B ℝ => objective κ A M) := by
  unfold objective contribution
  fun_prop

/-- Attainment holds without restrictions on the two finite sets. -/
theorem exists_minimizer (κ : Measure V) (A B : Finset V) :
    ∃ M : Matrix B B ℝ, Feasible M ∧ objective κ A M = optimum κ A B := by
  obtain ⟨M, hM, hm⟩ := (feasible_compact B).exists_isMinOn
    ⟨_, feasible_restriction admissible_one B⟩ (objective_continuous κ A B).continuousOn
  refine ⟨M, hM, Eq.symm (IsLeast.csInf_eq ⟨⟨M, hM, rfl⟩, ?_⟩)⟩
  rintro _ ⟨N, hN, rfl⟩
  exact hm hN

theorem attainment (κ : Measure V) : Attainment κ :=
  fun A B _ => exists_minimizer κ A B

end Compactness

section Nonnegativity

variable {M : Matrix B B ℝ}

theorem summand_nonneg (hM : Feasible M) (ij : B × B) : 0 ≤ 1 + 3 * M ij.1 ij.2 := by
  linarith [hM.lower ij.1 ij.2]

theorem contribution_nonneg (hM : Feasible M) (x : V) : 0 ≤ contribution M x :=
  div_nonneg (Finset.sum_nonneg fun ij _ => summand_nonneg hM ij) (by positivity)

theorem objective_nonneg (κ : Measure V) (A : Finset V) (hM : Feasible M) :
    0 ≤ objective κ A M :=
  Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (contribution_nonneg hM x)

theorem optimum_le_objective (κ : Measure V) (A : Finset V) (hM : Feasible M) :
    optimum κ A B ≤ objective κ A M := by
  refine csInf_le ⟨0, ?_⟩ ⟨M, hM, rfl⟩
  rintro _ ⟨N, hN, rfl⟩
  exact objective_nonneg κ A hN

theorem optimum_nonneg (κ : Measure V) (A B : Finset V) : 0 ≤ optimum κ A B := by
  obtain ⟨M, hM, hm⟩ := exists_minimizer κ A B
  exact hm ▸ objective_nonneg κ A hM

theorem cost_nonneg (κ : Measure V) : 0 ≤ cost κ := by
  refine le_csInf ⟨_, _, admissible_one, rfl⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  exact integral_nonneg fun x => (Admissible.bounds hh x).1

theorem cost_le_integral (κ : Measure V) {h : V → ℝ} (hh : Admissible h) :
    cost κ ≤ ∫ x, h x ∂κ := by
  refine csInf_le ⟨0, ?_⟩ ⟨h, hh, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  exact integral_nonneg fun x => (Admissible.bounds hg x).1

end Nonnegativity

/-- The first projection distinguishes pairs of a given difference. -/
theorem card_pairs_le (B : Finset V) (x : V) : (pairs B x).card ≤ B.card := by
  refine Finset.card_le_card_of_injOn (fun ij : B × B => (ij.1 : V))
    (fun ij _ => ij.1.property) ?_
  intro ij hij kl hkl he
  have h₁ : ij.1 = kl.1 := Subtype.ext he
  have hi := (Finset.mem_filter.mp hij).2
  have hk := (Finset.mem_filter.mp hkl).2
  rw [h₁] at hi
  exact Prod.ext h₁ (Subtype.ext (sub_right_inj.mp (hi.trans hk.symm)))

theorem overlap_le_one (B : Finset V) (x : V) : overlap B x ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_pairs_le B x

theorem error_nonneg (κ : Measure V) (A B : Finset V) : 0 ≤ error κ A B := by
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    mul_nonneg measureReal_nonneg (sub_nonneg.mpr (overlap_le_one B x)))) measureReal_nonneg

theorem contribution_restriction (h : V → ℝ) (B : Finset V) (x : V) :
    contribution (restriction h B) x = overlap B x * h x := by
  have hs : ∀ ij ∈ pairs B x, 1 + 3 * restriction h B ij.1 ij.2 = 4 * h x := by
    intro ij hij
    rw [restriction, Matrix.of_apply, (Finset.mem_filter.mp hij).2, kernel]
    ring
  unfold contribution overlap
  rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul]
  ring

section Estimates

variable [IsFiniteMeasure κ]

theorem integrable_weight {h : V → ℝ} (hh : Admissible h) : Integrable h κ := by
  refine Integrable.of_bound hh.cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hh.bounds x).1]
  exact (hh.bounds x).2

theorem integral_split (A : Finset V) {h : V → ℝ} (hh : Admissible h) :
    (∫ x, h x ∂κ) = (∑ x ∈ A, κ.real {x} * h x) +
      ∫ x in (↑A : Set V)ᶜ, h x ∂κ := by
  rw [← integral_add_compl A.measurableSet (integrable_weight hh),
    setIntegral_finset A (integrable_weight hh).integrableOn]
  simp only [smul_eq_mul]

theorem integral_compl_le (A : Finset V) {h : V → ℝ} (hh : Admissible h) :
    (∫ x in (↑A : Set V)ᶜ, h x ∂κ) ≤ κ.real (↑A : Set V)ᶜ := by
  calc
    _ ≤ ∫ _ in (↑A : Set V)ᶜ, (1 : ℝ) ∂κ :=
      integral_mono (integrable_weight hh) (integrable_const _) fun x => (hh.bounds x).2
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Restricting an admissible kernel discounts each listed value by its
overlap. No subgroup condition on the finite set is needed here. -/
theorem optimum_le_cost (κ : Measure V) [IsFiniteMeasure κ] (A B : Finset V) :
    optimum κ A B ≤ cost κ := by
  refine le_csInf ⟨_, _, admissible_one, rfl⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  change Admissible h at hh
  change optimum κ A B ≤ ∫ x, h x ∂κ
  rw [integral_split A hh]
  refine (optimum_le_objective κ A (feasible_restriction hh B)).trans ?_
  refine le_add_of_le_of_nonneg ?_ (integral_nonneg fun x => (hh.bounds x).1)
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [contribution_restriction]
  exact mul_le_of_le_one_left (hh.bounds x).1 (overlap_le_one B x)

/-- Interpolating even a nonoptimal feasible matrix gives an upper bound. -/
theorem cost_le_objective_add_error (bi : Interpolation) (κ : Measure V) [IsFiniteMeasure κ]
    (A : Finset V) (hB : B.Nonempty) {M : Matrix B B ℝ} (hM : Feasible M) :
    cost κ ≤ objective κ A M + error κ A B := by
  obtain ⟨h, hh, hv⟩ := bi A B hB M hM
  have eq : (∑ x ∈ A, κ.real {x} * h x) =
      objective κ A M + (1 / 4 : ℝ) * (∑ x ∈ A, κ.real {x} * (1 - overlap B x)) := by
    rw [objective, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hv x hx]
    ring
  refine (cost_le_integral κ hh).trans ?_
  rw [integral_split A hh, eq, error, ← add_assoc]
  exact add_le_add_right (integral_compl_le A hh) _

theorem cost_le_optimum_add_error (bi : Interpolation) (κ : Measure V) [IsFiniteMeasure κ]
    (A : Finset V) (hB : B.Nonempty) : cost κ ≤ optimum κ A B + error κ A B := by
  obtain ⟨M, hM, hm⟩ := exists_minimizer κ A B
  rw [← hm]
  exact cost_le_objective_add_error bi κ A hB hM

theorem bounds (bi : Interpolation) (κ : Measure V) [IsFiniteMeasure κ] : Bounds κ :=
  fun A B h => ⟨optimum_le_cost κ A B, cost_le_optimum_add_error bi κ A h.nonempty⟩

end Estimates

section Approximation

variable [IsFiniteMeasure κ]

/-- Discard the points of zero mass in a countable carrier. -/
theorem CountablyCarried.on_atoms (hk : CountablyCarried κ) :
    (atoms κ).Countable ∧ 0 ∉ atoms κ ∧ κ (atoms κ)ᶜ = 0 := by
  obtain ⟨S, hc, hz, hs⟩ := hk
  have sub : atoms κ ⊆ S := by
    intro x hx
    by_contra hn
    have hm : κ {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hn) hs
    exact (ne_of_gt hx) ((measureReal_eq_zero_iff).mpr hm)
  refine ⟨hc.mono sub, fun h => hz (sub h), ?_⟩
  have hm : κ (S \ atoms κ) = 0 := by
    apply (measure_null_iff_singleton (hc.mono Set.sdiff_subset)).mpr
    intro x hx
    apply (measureReal_eq_zero_iff).mp
    exact le_antisymm (le_of_not_gt hx.2) measureReal_nonneg
  refine measure_mono_null ?_ (measure_union_null hs hm)
  intro x hx
  by_cases h : x ∈ S
  · exact Or.inr ⟨h, hx⟩
  · exact Or.inl h

/-- Exhaust the atoms by their finite subsets, including the empty subset
when the measure is zero. -/
theorem exists_list (hk : CountablyCarried κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset V, (↑A : Set V) ⊆ atoms κ ∧ κ.real (↑A : Set V)ᶜ < ε := by
  obtain ⟨hc, _, hm⟩ := hk.on_atoms
  let : Countable (atoms κ) := hc.to_subtype
  let f (s : Finset (atoms κ)) : Finset V := s.image Subtype.val
  let T (s : Finset (atoms κ)) : Set V := (↑(f s) : Set V)ᶜ
  have ht : Antitone T := by
    intro s t h
    exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.image_mono Subtype.val h))
  have hi : κ (⋂ s, T s) = 0 := by
    refine measure_mono_null ?_ hm
    intro x hx ha
    let y : atoms κ := ⟨x, ha⟩
    exact (Set.mem_iInter.mp hx {y}) (Finset.mem_image.mpr ⟨y, Finset.mem_singleton_self y, rfl⟩)
  have htend := tendsto_measure_iInter_atTop (μ := κ)
    (fun s => (f s).measurableSet.compl.nullMeasurableSet) ht ⟨∅, measure_ne_top κ _⟩
  rw [hi] at htend
  have hreal : Tendsto (fun s => κ.real (T s)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, T, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨s, hs⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
  refine ⟨f s, ?_, hs⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact y.property

/-- A uniform bound on the lost overlap controls the whole boundary sum. -/
theorem boundary_le (κ : Measure V) [IsFiniteMeasure κ] {δ : ℝ} (hδ : 0 ≤ δ)
    (ho : ∀ x ∈ A, 1 - δ ≤ overlap B x) :
    (∑ x ∈ A, κ.real {x} * (1 - overlap B x)) ≤ κ.real Set.univ * δ := by
  calc
    _ ≤ ∑ x ∈ A, κ.real {x} * δ := by
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      linarith [ho x hx]
    _ = κ.real (↑A : Set V) * δ := by rw [← Finset.sum_mul, sum_measureReal_singleton]
    _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) hδ

/-- First truncate the measure and then choose a box for just that list. -/
theorem small_error (bb : Boxes) (hk : CountablyCarried κ) : SmallError κ := by
  intro ε hε
  obtain ⟨A, ha, ht⟩ := exists_list hk (half_pos hε)
  have hm : 0 < κ.real Set.univ + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let δ := ε / (κ.real Set.univ + 1)
  have hd : 0 < δ := div_pos hε hm
  obtain ⟨B, hb, hg, ho⟩ := bb A δ hd
  refine ⟨A, B, ⟨ha, hb, hg⟩, ?_⟩
  have hmul : κ.real Set.univ * δ ≤ ε := by
    calc
      _ ≤ (κ.real Set.univ + 1) * δ := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hm.ne'
  have hs := (boundary_le κ hd.le ho).trans hmul
  unfold error
  linarith

end Approximation

section Edges

variable {M : Matrix B B ℝ}

/-- Edge equality annihilates every summand of the objective. -/
theorem objective_eq_zero_of_edges (κ : Measure V)
    (he : ∀ i j : B, Edge (↑A : Set V) i j → M i j = -(1 / 3 : ℝ)) :
    objective κ A M = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  have hs : (∑ ij ∈ pairs B x, (1 + 3 * M ij.1 ij.2)) = 0 := by
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hd : (ij.1 : V) - (ij.2 : V) ∈ A := by
      rw [(Finset.mem_filter.mp hij).2]
      exact hx
    rw [he ij.1 ij.2 (Or.inl hd)]
    norm_num
  rw [contribution, hs, zero_div, mul_zero]

/-- A zero finite objective forces both orientations of the edge equations.
Only the listed orientation needs positive mass. -/
theorem edges_of_objective_eq_zero (ha : (↑A : Set V) ⊆ atoms κ) (hM : Feasible M)
    (hz : objective κ A M = 0) :
    ∀ i j : B, Edge (↑A : Set V) i j → M i j = -(1 / 3 : ℝ) := by
  have he (i j : B) (hij : (i : V) - (j : V) ∈ A) : M i j = -(1 / 3 : ℝ) := by
    let x : V := (i : V) - (j : V)
    have hx : 0 < κ.real {x} := ha hij
    have ht : κ.real {x} * contribution M x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
        mul_nonneg measureReal_nonneg (contribution_nonneg hM y))).mp hz x hij
    have hc := (mul_eq_zero.mp ht).resolve_left hx.ne'
    have hb : 0 < B.card := Finset.card_pos.mpr ⟨i, i.property⟩
    have hs : (∑ ij ∈ pairs B x, (1 + 3 * M ij.1 ij.2)) = 0 := by
      exact (div_eq_zero_iff.mp hc).resolve_right (by positivity)
    have hpair : (i, j) ∈ pairs B x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hij' : 1 + 3 * M i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ij _ => summand_nonneg hM ij)).mp hs (i, j) hpair
    linarith
  intro i j hij
  rcases hij with hd | hd
  · exact he i j hd
  · rw [feasible_symm hM j i]
    exact he j i hd

/-- Strict positivity of the finite minimum is equivalent to infeasibility
of the edge equations on that finite set. -/
theorem optimum_pos_iff (B : Finset V) (ha : (↑A : Set V) ⊆ atoms κ) :
    0 < optimum κ A B ↔
      ¬ ∃ M : Matrix B B ℝ, Feasible M ∧
        ∀ i j : B, Edge (↑A : Set V) i j → M i j = -(1 / 3 : ℝ) := by
  constructor
  · rintro hp ⟨M, hM, he⟩
    exact hp.not_ge ((optimum_le_objective κ A hM).trans_eq (objective_eq_zero_of_edges κ he))
  · intro hn
    by_contra! h
    obtain ⟨M, hM, hm⟩ := exists_minimizer κ A B
    have hz := hm.trans (le_antisymm h (optimum_nonneg κ A B))
    exact hn ⟨M, hM, edges_of_objective_eq_zero ha hM hz⟩

end Edges

section Conclusion

variable [IsFiniteMeasure κ]

/-- At zero cost, minimize on the atomic differences of the requested
finite set. This does not require a countable carrier or interpolation. -/
theorem finiteGram_of_cost_eq_zero (hz : cost κ = 0) : FiniteGram (atoms κ) := by
  intro B _
  let A := ((B ×ˢ B).image fun ij => ij.1 - ij.2).filter (· ∈ atoms κ)
  have ha : (↑A : Set V) ⊆ atoms κ := fun _ hx => (Finset.mem_filter.mp hx).2
  have hd (i j : B) (hx : (i : V) - (j : V) ∈ atoms κ) : (i : V) - (j : V) ∈ A := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨i.property, j.property⟩, rfl⟩, hx⟩
  obtain ⟨M, hM, hm⟩ := exists_minimizer κ A B
  have hopt := le_antisymm ((optimum_le_cost κ A B).trans_eq hz) (optimum_nonneg κ A B)
  have he := edges_of_objective_eq_zero ha hM (hm.trans hopt)
  refine ⟨M, hM, fun i j hij => he i j ?_⟩
  exact Or.imp (hd i j) (hd j i) hij

/-- The upper bound with error strictly below the cost gives a positive
finite minimum, hence a finite obstruction to the Gram condition. -/
theorem positive_witness (bi : Interpolation) (bb : Boxes) (hk : CountablyCarried κ) :
    PositiveWitness κ := by
  intro hp
  obtain ⟨A, B, ht, he⟩ := small_error bb hk (cost κ) hp
  have hu := (bounds bi κ A B ht).2
  have hpos : 0 < optimum κ A B := by linarith
  exact ⟨A, B, ht, hpos, (optimum_pos_iff B ht.listed).mp hpos⟩

/-- A Gram solution for all atoms restricts to every finite test. Thus the
finite upper bounds alone suffice for this direction. -/
theorem cost_eq_zero_of_finiteGram (bi : Interpolation) (bb : Boxes)
    (hk : CountablyCarried κ) (hg : FiniteGram (atoms κ)) : cost κ = 0 := by
  by_contra hn
  have hp : 0 < cost κ := lt_of_le_of_ne (cost_nonneg κ) (Ne.symm hn)
  obtain ⟨A, B, ht, _, he⟩ := positive_witness bi bb hk hp
  obtain ⟨M, hM, hm⟩ := hg B (ht.generated.trans (AddSubgroup.closure_mono ht.listed))
  refine he ⟨M, hM, fun i j hij => hm i j ?_⟩
  rcases hij with hd | hd
  · exact Or.inl (ht.listed hd)
  · exact Or.inr (ht.listed hd)

theorem zero_iff (bi : Interpolation) (bb : Boxes) (hk : CountablyCarried κ) : ZeroIff κ :=
  ⟨finiteGram_of_cost_eq_zero, cost_eq_zero_of_finiteGram bi bb hk⟩

/-- The finite semidefinite approximation theorem for a finite measure
carried by countably many nonzero frequencies. -/
theorem finite_approximation (bi : Interpolation) (bb : Boxes) (hk : CountablyCarried κ) :
    FiniteApproximation κ :=
  ⟨attainment κ, bounds bi κ, small_error bb hk, zero_iff bi bb hk, positive_witness bi bb hk⟩

end Conclusion

end Annular.SDP
