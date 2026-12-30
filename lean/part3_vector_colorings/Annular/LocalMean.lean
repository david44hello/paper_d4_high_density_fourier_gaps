-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Recenter
public import Annular.RowFacts

/-!
# Averaging local pair costs over a period cell

For each motif label, the translated cells at its occurrences tile space.
Keeping only the first endpoint in the window therefore charges the whole
off-diagonal row of that label for exactly the volume of the window.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory
open scoped Classical ENNReal

variable {X : Config} (P : Presentation X)

namespace Periodic

private theorem measurable_period : MeasurableSet (latticeFundDomain P.basis) := by
  simpa [cell] using measurableSet_cell _ P.independent 0

private theorem finite_period : volume (latticeFundDomain P.basis) ≠ ∞ := by
  intro h
  have hv := volume_real_latticeFundDomain_pos _ P.independent
  simp [measureReal_def, h] at hv

/-- Translations that bring a given endpoint into the open ball. -/
private def shiftsIntoBall (p : V) (R : ℝ) : Set V :=
  (fun t => p + t) ⁻¹' Metric.ball (0 : V) R

private theorem measurable_shiftsIntoBall (p : V) (R : ℝ) :
    MeasurableSet (shiftsIntoBall p R) :=
  Metric.isOpen_ball.measurableSet.preimage (measurable_const.add measurable_id)

private theorem mem_enlarged_window {t : V} (ht : t ∈ latticeFundDomain P.basis)
    {i : X.Site} {R : ℝ} (hi : X.pos i + t ∈ Metric.ball (0 : V) R) :
    i ∈ X.window (R + cellRadius P.basis) := by
  rw [Metric.mem_ball, dist_zero_right] at hi
  rw [Config.mem_window]
  calc
    ‖X.pos i‖ = ‖X.pos i + t - t‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
    _ < _ := add_lt_add_of_lt_of_le hi (norm_le_cellRadius ht)

/-- All the moving windows on one period can be taken from a fixed finite list. -/
private theorem sum_window_eq (R : ℝ) (F : X.Site → V → ℝ) {t : V}
    (ht : t ∈ latticeFundDomain P.basis) :
    (∑ i ∈ (X.translate t).window R, F i t) =
      ∑ i ∈ X.window (R + cellRadius P.basis), (shiftsIntoBall (X.pos i) R).indicator (F i) t := by
  let W : Finset X.Site := (X.translate t).window R
  have he : W =
      (X.window (R + cellRadius P.basis)).filter (fun i => t ∈ shiftsIntoBall (X.pos i) R) := by
    ext i
    rw [Finset.mem_filter]
    have h : i ∈ W ↔ t ∈ shiftsIntoBall (X.pos i) R := by
      change i ∈ (X.translate t).window R ↔ X.pos i + t ∈ Metric.ball (0 : V) R
      rw [Metric.mem_ball, dist_zero_right]
      exact Config.mem_window (X := X.translate t) (r := R) (i := i)
    rw [h]
    exact (and_iff_right_of_imp (fun hi => mem_enlarged_window P ht hi)).symm
  change (∑ i ∈ W, F i t) = _
  rw [he, Finset.sum_filter]
  rfl

theorem integrableOn_window_sum (R : ℝ) (F : X.Site → V → ℝ)
    (hF : ∀ i, IntegrableOn (F i) (latticeFundDomain P.basis) volume) :
    IntegrableOn (fun t => ∑ i ∈ (X.translate t).window R, F i t)
      (latticeFundDomain P.basis) volume := by
  have h : IntegrableOn (fun t => ∑ i ∈ X.window (R + cellRadius P.basis),
      (shiftsIntoBall (X.pos i) R).indicator (F i) t) (latticeFundDomain P.basis) volume :=
    integrable_finsetSum _ fun i _ => (hF i).indicator (measurable_shiftsIntoBall _ _)
  exact h.congr_fun (fun _ ht => (sum_window_eq P R F ht).symm) (measurable_period P)

/-- For one motif label the pieces cut out of its cells partition the ball. -/
private theorem sum_volume_pieces (R : ℝ) (k : Fin P.size) :
    (∑ i ∈ motifWindow P k (R + cellRadius P.basis),
      volume.real (cell P.basis (X.pos i) ∩ Metric.ball (0 : V) R)) =
        volume.real (Metric.ball (0 : V) R) := by
  let A := motifWindow P k (R + cellRadius P.basis)
  let S (i : X.Site) := cell P.basis (X.pos i) ∩ Metric.ball (0 : V) R
  have hd : Set.PairwiseDisjoint (↑A : Set X.Site) S := by
    intro i hi j hj hij
    obtain ⟨n, rfl⟩ := exists_label_of_mem P hi
    obtain ⟨m, rfl⟩ := exists_label_of_mem P hj
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, _⟩ ⟨hy, _⟩
    rw [P.sites, mem_cell_iff _ P.independent] at hx hy
    exact hij (congrArg (fun l => P.label (k, l)) (funext fun a => (hx a).symm.trans (hy a)))
  have hu : (⋃ i ∈ A, S i) = Metric.ball (0 : V) R := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) ?_
    intro x hx
    let n : Fin 4 → ℤ := fun a =>
      ⌊(latticeLinearEquiv _ P.independent).symm (x - P.motif k) a⌋
    have hc : x ∈ cell P.basis (X.pos (P.label (k, n))) := by
      rw [P.sites, mem_cell_iff _ P.independent]
      exact fun _ => rfl
    refine Set.mem_iUnion₂.mpr ⟨P.label (k, n), ?_, hc, hx⟩
    obtain ⟨t, ht, he⟩ := hc
    rw [← he] at hx
    exact Finset.mem_filter.mpr ⟨mem_enlarged_window P ht hx, by simp⟩
  rw [← measureReal_biUnion_finset hd
    (fun i _ => (measurableSet_cell _ P.independent _).inter Metric.isOpen_ball.measurableSet)
    (fun _ _ => (measure_mono Set.inter_subset_right |>.trans_lt measure_ball_lt_top).ne), hu]

private theorem integral_shiftsIntoBall (p : V) (R c : ℝ) :
    (∫ t in latticeFundDomain P.basis, (shiftsIntoBall p R).indicator (fun _ => c) t) =
      volume.real (cell P.basis p ∩ Metric.ball (0 : V) R) * c := by
  have he : latticeFundDomain P.basis ∩ shiftsIntoBall p R =
      (fun t => p + t) ⁻¹' (cell P.basis p ∩ Metric.ball (0 : V) R) := by
    rw [Set.preimage_inter, cell, Set.preimage_image_eq _ (fun _ _ => add_left_cancel)]
    rfl
  rw [setIntegral_indicator (measurable_shiftsIntoBall _ _), setIntegral_const,
    smul_eq_mul, he, measureReal_def, measure_preimage_add]
  rfl

/-- A weight constant along each labelled orbit integrates to the ball
volume times the sum of the weights in a single motif. -/
theorem integral_motif_window_sum (R : ℝ) (w : Fin P.size → ℝ) :
    (∫ t in latticeFundDomain P.basis,
      ∑ i ∈ (X.translate t).window R, w (P.label.symm i).1) =
        volume.real (Metric.ball (0 : V) R) * ∑ k, w k := by
  let F (i : X.Site) := (shiftsIntoBall (X.pos i) R).indicator
    (fun _ => w (P.label.symm i).1)
  have hF (i : X.Site) : IntegrableOn (F i) (latticeFundDomain P.basis) volume :=
    (integrableOn_const (finite_period P)).indicator (measurable_shiftsIntoBall _ _)
  have he : Set.EqOn (fun t => ∑ i ∈ (X.translate t).window R, w (P.label.symm i).1)
      (fun t => ∑ i ∈ X.window (R + cellRadius P.basis), F i t)
      (latticeFundDomain P.basis) :=
    fun _ ht => sum_window_eq P R (fun i _ => w (P.label.symm i).1) ht
  rw [setIntegral_congr_fun (measurable_period P) he,
    integral_finsetSum _ (fun i _ => hF i), ← sum_motifWindow P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_volume_pieces P R k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold F
  rw [integral_shiftsIntoBall, ((mem_motifWindow P).mp hi).2]

end Periodic

open Periodic

/-- The two moving window restrictions are integrable, independently of
the sign or regularity of the profile, since each pair has a fixed cost. -/
theorem integrableOn_localCost (g : Profiles) (R : ℝ) :
    IntegrableOn (fun t => localCost g (X.translate t) R)
      (latticeFundDomain P.basis) volume := by
  let f (i j : X.Site) := if j ≠ i then g.dual (‖X.pos i - X.pos j‖ ^ 2) else 0
  have he (t : V) : localCost g (X.translate t) R =
      ∑ i ∈ (X.translate t).window R, ∑ j ∈ (X.translate t).window R, f i j := by
    let W : Finset X.Site := (X.translate t).window R
    change (∑ i ∈ W, ∑ j ∈ W.erase i,
      g.dual (‖X.pos i + t - (X.pos j + t)‖ ^ 2)) = ∑ i ∈ W, ∑ j ∈ W, f i j
    simp only [f, add_sub_add_right_eq_sub, ← Finset.sum_filter, Finset.filter_ne']
  simp_rw [he]
  refine integrableOn_window_sum P R
    (fun i t => ∑ j ∈ (X.translate t).window R, f i j) fun i => ?_
  exact integrableOn_window_sum P R (fun j _ => f i j)
    (fun _ => integrableOn_const (finite_period P))

namespace Periodic

variable {g : Profiles}

private theorem summable_dual_row (hg : Magic g) (k : Fin P.size) :
    Summable (fun j : X.Site => g.dual (‖X.pos j - P.motif k‖ ^ 2)) := by
  have hi := (magic_rapid hg).integrable (rows_bounded P)
  have hn : (P.size : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.pos.ne'
  rw [rows, integrable_inv_smul_measure hn (ENNReal.natCast_ne_top _),
    integrable_finsetSum_measure] at hi
  simpa only [integral_dirac] using
    (hasSum_integral_measure (hi k (Finset.mem_univ k))).summable

/-- Subtract the contribution of the representative itself. Other labels
with the same position still contribute at squared distance zero. -/
private def rowCost (g : Profiles) (k : Fin P.size) : ℝ :=
  (∑' j : X.Site, g.dual (‖X.pos j - P.motif k‖ ^ 2)) - 1

private theorem localCost_le_window_sum (hg : Magic g) (R : ℝ) (t : V) :
    localCost g (X.translate t) R ≤
      ∑ i ∈ (X.translate t).window R, rowCost P g (P.label.symm i).1 := by
  let W : Finset X.Site := (X.translate t).window R
  change (∑ i ∈ W, ∑ j ∈ W.erase i,
    g.dual (‖X.pos i + t - (X.pos j + t)‖ ^ 2)) ≤ ∑ i ∈ W, rowCost P g (P.label.symm i).1
  simp only [add_sub_add_right_eq_sub]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective i
  rw [P.label.symm_apply_apply, rowCost, le_sub_iff_add_le]
  have hs := hasSum_row P (f := fun x => g.dual (‖x‖ ^ 2)) (summable_dual_row P hg k) n
  refine le_trans ?_ ((hs.summable.sum_le_tsum W
    (fun _ _ => hg.dual_sign _ (sq_nonneg _))).trans_eq hs.tsum_eq)
  rw [← Finset.sum_erase_add _ _ hi]
  simp [hg.norm.2, norm_sub_rev]

private theorem sum_rowCost (hg : Magic g) (hd : X.HalfDensity) :
    ∑ k, rowCost P g k = (P.size : ℝ) * penalty g (rows P) := by
  have hn : (P.size : ℝ) ≠ 0 := by exact_mod_cast (periodic_size_pos P hd).ne'
  unfold rowCost penalty
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_rows P (f := fun x => g.dual (‖x‖ ^ 2)) (summable_dual_row P hg), Presentation.rows,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end Periodic

/-- Counting the first endpoint only gives the density times the window
volume times the mean off-diagonal row cost. -/
theorem localCost_mean_le {g : Profiles} (hg : Magic g) (R : ℝ) (hd : X.HalfDensity) :
    P.mean (fun Y => localCost g Y R) ≤
      1 / 2 * volume.real (Metric.ball (0 : V) R) * penalty g (rows P) := by
  have hi := integrableOn_window_sum P R (fun i _ => rowCost P g (P.label.symm i).1)
    (fun _ => integrableOn_const (finite_period P))
  have h := integral_mono (integrableOn_localCost P g R) hi (localCost_le_window_sum P hg R)
  rw [integral_motif_window_sum P R (rowCost P g), sum_rowCost P hg hd] at h
  unfold Presentation.mean
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr measureReal_nonneg)).trans_eq ?_
  rw [← periodic_density_eq_half P hd]
  ring

/-- The constant is uniform over all half-density presentations. Taking
the maximum with one also gives a positive constant for an empty window. -/
theorem localCost_mean (g : Profiles) (hg : Magic g) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      IntegrableOn (fun t => localCost g (X.translate t) R) (latticeFundDomain P.basis) volume ∧
      P.mean (fun Y => localCost g Y R) ≤ M * penalty g (rows P) := by
  refine ⟨max 1 (1 / 2 * volume.real (Metric.ball (0 : V) R)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun X P hd => ⟨integrableOn_localCost P g R, ?_⟩⟩
  exact (localCost_mean_le P hg R hd).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (periodic_penalty hg X P hd))

end Annular
