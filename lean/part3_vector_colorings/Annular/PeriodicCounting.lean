-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.Counting
public import Annular.Foundation.LatticePoisson

/-!
# Counting periodic configurations in balls

Each motif label gives a separate tiling by half-open period cells.
The boundary estimate is uniform in the locations of the motif entries.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory Filter
open scoped Classical Topology ENNReal SchwartzMap

namespace Periodic

/-- A bound for the distance from a cell to its base point. -/
def cellRadius (b : Fin 4 → V) : ℝ := ∑ i, ‖b i‖

theorem norm_le_cellRadius {b : Fin 4 → V} {y : V} (hy : y ∈ latticeFundDomain b) :
    ‖y‖ ≤ cellRadius b := by
  obtain ⟨t, ht, rfl⟩ := hy
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (ht i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2.le

/-- The half-open cell with base point `p`. -/
def cell (b : Fin 4 → V) (p : V) : Set V :=
  (fun y => p + y) '' latticeFundDomain b

theorem volume_cell (b : Fin 4 → V) (p : V) :
    volume (cell b p) = volume (latticeFundDomain b) := by
  simp [cell, Set.image_add_left]

/-- Taking floors in lattice coordinates locates the unique cell containing `x`. -/
theorem mem_cell_iff (b : Fin 4 → V) (hb : LinearIndependent ℝ b)
    (p x : V) (n : Fin 4 → ℤ) :
    x ∈ cell b (p + latticeShift b n) ↔
      ∀ i, ⌊(latticeLinearEquiv b hb).symm (x - p) i⌋ = n i := by
  let L := latticeLinearEquiv b hb
  constructor
  · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩ i
    have h : p + latticeShift b n + (∑ j, t j • b j) - p =
        L (intVec n + WithLp.toLp 2 t) := by
      rw [map_add, latticeLinearEquiv_intVec, latticeLinearEquiv_apply]
      abel
    rw [h, L.symm_apply_apply, Int.floor_eq_iff]
    change (n i : ℝ) ≤ (n i : ℝ) + t i ∧ (n i : ℝ) + t i < (n i : ℝ) + 1
    exact ⟨le_add_of_nonneg_right (ht i).1, add_lt_add_right (ht i).2 _⟩
  · intro h
    let y := L.symm (x - p) - intVec n
    refine ⟨L y, ⟨fun i => y i, ?_, latticeLinearEquiv_apply b hb y⟩, ?_⟩
    · intro i
      have hi := Int.floor_eq_iff.mp (h i)
      change 0 ≤ L.symm (x - p) i - (n i : ℝ) ∧ L.symm (x - p) i - (n i : ℝ) < 1
      exact ⟨sub_nonneg.mpr hi.1, sub_lt_iff_lt_add'.mpr hi.2⟩
    · dsimp only [y]
      rw [map_sub, L.apply_symm_apply, latticeLinearEquiv_intVec]
      abel

theorem measurableSet_cell (b : Fin 4 → V) (hb : LinearIndependent ℝ b) (p : V) :
    MeasurableSet (cell b p) := by
  have h : cell b p = ⋂ i : Fin 4, {x : V |
      0 ≤ (latticeLinearEquiv b hb).symm (x - p) i ∧
      (latticeLinearEquiv b hb).symm (x - p) i < 1} := by
    ext x
    simpa [Set.mem_iInter, Int.floor_eq_iff, latticeShift] using
      mem_cell_iff b hb p x 0
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous fun x : V => (latticeLinearEquiv b hb).symm (x - p) i := by
    fun_prop
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_lt hc.measurable measurable_const)

variable {X : Config} (P : Presentation X)

/-- Window occurrences of a single motif label, even when motif positions coincide. -/
def motifWindow (k : Fin P.size) (r : ℝ) : Finset X.Site :=
  (X.window r).filter fun i => (P.label.symm i).1 = k

theorem mem_motifWindow {k : Fin P.size} {r : ℝ} {i : X.Site} :
    i ∈ motifWindow P k r ↔ ‖X.pos i‖ < r ∧ (P.label.symm i).1 = k := by
  simp [motifWindow]

theorem exists_label_of_mem {k : Fin P.size} {r : ℝ} {i : X.Site}
    (hi : i ∈ motifWindow P k r) : ∃ n, i = P.label (k, n) := by
  refine ⟨(P.label.symm i).2, ?_⟩
  rw [← ((mem_motifWindow P).mp hi).2, Prod.mk.eta, P.label.apply_symm_apply]

theorem sum_motifWindow (r : ℝ) (f : X.Site → ℝ) :
    ∑ k, ∑ i ∈ motifWindow P k r, f i = ∑ i ∈ X.window r, f i :=
  Finset.sum_fiberwise (X.window r) (fun i => (P.label.symm i).1) f

theorem sum_card_motifWindow (r : ℝ) :
    ∑ k, ((motifWindow P k r).card : ℝ) = (X.window r).card := by
  simpa using sum_motifWindow P r (fun _ => 1)

private theorem volume_motif_cells (k : Fin P.size) (r : ℝ) :
    volume (⋃ i ∈ motifWindow P k r, cell P.basis (X.pos i)) =
      (motifWindow P k r).card * volume (latticeFundDomain P.basis) := by
  have hd : Set.PairwiseDisjoint (↑(motifWindow P k r) : Set X.Site)
      (fun i => cell P.basis (X.pos i)) := by
    intro i hi j hj hij
    obtain ⟨n, rfl⟩ := exists_label_of_mem P hi
    obtain ⟨m, rfl⟩ := exists_label_of_mem P hj
    simp only [Function.onFun, Set.disjoint_left]
    intro x hx hy
    rw [P.sites, mem_cell_iff _ P.independent] at hx hy
    have he : n = m := funext fun l => (hx l).symm.trans (hy l)
    exact hij (by rw [he])
  rw [measure_biUnion_finset hd (fun i _ => measurableSet_cell _ P.independent _)]
  simp [volume_cell]

/-- Inner and outer volume bounds for each copy of the period lattice. -/
theorem motif_count_bounds (k : Fin P.size) (r : ℝ) :
    volume.real (Metric.ball (0 : V) (r - cellRadius P.basis)) ≤
        (motifWindow P k r).card * volume.real (latticeFundDomain P.basis) ∧
    (motifWindow P k r).card * volume.real (latticeFundDomain P.basis) ≤
        volume.real (Metric.ball (0 : V) (r + cellRadius P.basis)) := by
  let S := ⋃ i ∈ motifWindow P k r, cell P.basis (X.pos i)
  have hlo : Metric.ball (0 : V) (r - cellRadius P.basis) ⊆ S := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    let n : Fin 4 → ℤ := fun l =>
      ⌊(latticeLinearEquiv _ P.independent).symm (x - P.motif k) l⌋
    have hc : x ∈ cell P.basis (X.pos (P.label (k, n))) := by
      rw [P.sites, mem_cell_iff _ P.independent]
      exact fun _ => rfl
    refine Set.mem_iUnion₂.mpr ⟨P.label (k, n), ?_, hc⟩
    refine (mem_motifWindow P).mpr ⟨?_, by simp⟩
    obtain ⟨y, hy, he⟩ := hc
    have he' : X.pos (P.label (k, n)) = x - y := eq_sub_iff_add_eq.mpr he
    rw [he']
    exact (norm_sub_le x y).trans_lt (by linarith [norm_le_cellRadius hy])
  have hhi : S ⊆ Metric.ball (0 : V) (r + cellRadius P.basis) := by
    intro x hx
    obtain ⟨i, hi, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
      ((mem_motifWindow P).mp hi).1 (norm_le_cellRadius hy))
  have he : volume.real S =
      (motifWindow P k r).card * volume.real (latticeFundDomain P.basis) := by
    simp only [S, measureReal_def, volume_motif_cells, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [← he]
  have hfin : volume S ≠ ∞ := (measure_mono hhi |>.trans_lt measure_ball_lt_top).ne
  exact ⟨measureReal_mono hlo hfin, measureReal_mono hhi measure_ball_lt_top.ne⟩

/-- Each label has reciprocal covolume as its density. A fixed offset in the
window radius is allowed while normalizing by the original ball volume. -/
theorem motif_density (k : Fin P.size) (R : ℝ) :
    Tendsto (fun r : ℝ => ((motifWindow P k (r - R)).card : ℝ) /
      volume.real (Metric.ball (0 : V) r)) atTop
      (𝓝 (1 / volume.real (latticeFundDomain P.basis))) := by
  have hv := volume_real_latticeFundDomain_pos _ P.independent
  have hl := (ball_volume_ratio (-R - cellRadius P.basis)).div_const
    (volume.real (latticeFundDomain P.basis))
  have hu := (ball_volume_ratio (-R + cellRadius P.basis)).div_const
    (volume.real (latticeFundDomain P.basis))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards with r
    rw [show r + (-R - cellRadius P.basis) = r - R - cellRadius P.basis by ring]
    have h := div_le_div_of_nonneg_right (motif_count_bounds P k (r - R)).1
      (measureReal_nonneg (μ := volume) (s := Metric.ball (0 : V) r))
    rw [div_le_iff₀ hv, div_mul_eq_mul_div]
    exact h
  · filter_upwards with r
    rw [show r + (-R + cellRadius P.basis) = r - R + cellRadius P.basis by ring]
    have h := div_le_div_of_nonneg_right (motif_count_bounds P k (r - R)).2
      (measureReal_nonneg (μ := volume) (s := Metric.ball (0 : V) r))
    rw [le_div_iff₀ hv, div_mul_eq_mul_div]
    exact h

/-- At a fixed radius the bound depends only on the basis and the number of labels. -/
theorem count_upper (r : ℝ) :
    ((X.window r).card : ℝ) ≤ (P.size : ℝ) *
      (volume.real (Metric.ball (0 : V) (r + cellRadius P.basis)) /
        volume.real (latticeFundDomain P.basis)) := by
  rw [← sum_card_motifWindow P]
  have hv := volume_real_latticeFundDomain_pos _ P.independent
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
      (le_div_iff₀ hv).mpr (motif_count_bounds P k r).2)

/-- Translation preserves the period basis and the occurrence labels. -/
def translate (t : V) : Presentation (X.translate t) where
  basis := P.basis
  size := P.size
  motif k := P.motif k + t
  label := P.label
  independent := P.independent
  sites k n := by
    change X.pos (P.label (k, n)) + t = _
    rw [P.sites, add_right_comm]

include P in
theorem translationBounded : X.TranslationBounded := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((P.size : ℝ) *
    (volume.real (Metric.ball (0 : V) (1 + cellRadius P.basis)) /
      volume.real (latticeFundDomain P.basis)))
  refine ⟨N, fun t => ?_⟩
  have h := (count_upper (translate P t) 1).trans hN.le
  exact_mod_cast h

end Periodic

open Periodic

variable {X : Config}

/-- All periodic configurations have uniformly bounded counts in unit balls. -/
theorem periodic_translationBounded (hX : X.Periodic) : X.TranslationBounded := by
  obtain ⟨P⟩ := (periodic_iff X).mp hX
  exact Periodic.translationBounded P

/-- Centered density counts the labels in one cell, with multiplicities. -/
theorem periodic_density (P : Presentation X) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) /
      volume.real (Metric.ball (0 : V) r)) atTop
      (𝓝 ((P.size : ℝ) / volume.real (latticeFundDomain P.basis))) := by
  have h := tendsto_finsetSum Finset.univ (fun k _ => motif_density P k 0)
  simpa only [sub_zero, ← Finset.sum_div, sum_card_motifWindow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

/-- Centered half-density is equivalent to the density condition on the period cell. -/
theorem periodic_halfDensity_iff (P : Presentation X) :
    X.HalfDensity ↔ (P.size : ℝ) / volume.real (latticeFundDomain P.basis) = 1 / 2 := by
  refine ⟨fun h => tendsto_nhds_unique (periodic_density P) h, fun h => ?_⟩
  unfold Config.HalfDensity
  rw [← h]
  exact periodic_density P

theorem periodic_density_eq_half (P : Presentation X) (h : X.HalfDensity) :
    (P.size : ℝ) / volume.real (latticeFundDomain P.basis) = 1 / 2 :=
  (periodic_halfDensity_iff P).mp h

theorem periodic_halfDensity (P : Presentation X)
    (h : (P.size : ℝ) / volume.real (latticeFundDomain P.basis) = 1 / 2) :
    X.HalfDensity :=
  (periodic_halfDensity_iff P).mpr h

theorem periodic_size_pos (P : Presentation X) (h : X.HalfDensity) : 0 < P.size := by
  by_contra! he
  have hd := periodic_density_eq_half P h
  norm_num [Nat.eq_zero_of_le_zero he] at hd

/-- Each label has the same limiting share, even after discarding a fixed boundary strip. -/
theorem Periodic.motif_frequency (P : Presentation X) (k : Fin P.size) (R : ℝ) :
    Tendsto (fun r : ℝ => ((motifWindow P k (r - R)).card : ℝ) / (X.window r).card)
      atTop (𝓝 (P.size : ℝ)⁻¹) := by
  have hv := volume_real_latticeFundDomain_pos _ P.independent
  have hn : 0 < (P.size : ℝ) := by exact_mod_cast k.pos
  have ht := (motif_density P k R).div (periodic_density P) (div_pos hn hv).ne'
  rw [div_div_div_cancel_right₀ hv.ne', one_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hball : 0 < volume.real (Metric.ball (0 : V) r) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
      measure_ball_lt_top.ne
  exact div_div_div_cancel_right₀ hball.ne' _ _

end Annular
