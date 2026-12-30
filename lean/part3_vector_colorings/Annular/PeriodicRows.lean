-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.PeriodicCounting

/-!
# Averages of periodic rows

For a nonnegative kernel with summable rows, the average in centered windows
converges to the integral against the full row measure. Both averages here
include the diagonal. The lattice acts on occurrence labels, so repeated
positions are counted separately.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory Filter
open scoped Classical Topology ENNReal SchwartzMap

namespace Periodic

variable {X : Config} (P : Presentation X)

include P in
/-- Absolute convergence on a translated periodic configuration. -/
theorem summable_schwartz_norm (f : 𝓢(V, ℂ)) (p : V) :
    Summable fun i : X.Site => ‖f (X.pos i - p)‖ := by
  rw [← P.label.summable_iff]
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨?_, (hasSum_fintype _).summable⟩
  intro k
  refine (summable_lattice_norm_schwartz _ P.independent f (P.motif k - p)).congr fun n => ?_
  simp only [P.sites, sub_add_eq_add_sub]

include P in
theorem summable_gaussian {a : ℝ} (ha : 0 < a) (p : V) :
    Summable fun i : X.Site => Real.exp (-a * ‖X.pos i - p‖ ^ 2) := by
  simpa only [gaussianSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    using summable_schwartz_norm P (gaussianSchwartz a ha) p

theorem integrable_row {f : V → ℝ} (p : V)
    (hf : Summable fun j : X.Site => f (X.pos j - p)) :
    Integrable f (Measure.sum fun j : X.Site => Measure.dirac (X.pos j - p)) := by
  have := X.countable
  refine integrable_sum_measure (fun _ => integrable_dirac (by finiteness)) ?_
  simpa only [integral_dirac] using hf.norm

/-- The measure integral agrees with the average of the series over labelled rows. -/
theorem integral_rows {f : V → ℝ}
    (hf : ∀ k, Summable fun j : X.Site => f (X.pos j - P.motif k)) :
    (∫ x, f x ∂rows P) = P.rows f := by
  rw [rows, integral_smul_measure, integral_finsetSum_measure
    (fun k _ => integrable_row _ (hf k)), ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, Presentation.rows]
  refine congrArg ((P.size : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [integral_sum_measure (integrable_row _ (hf k))]
  simp only [integral_dirac]

theorem integrable_rows {f : V → ℝ}
    (hf : ∀ k, Summable fun j : X.Site => f (X.pos j - P.motif k)) :
    Integrable f (rows P) := by
  by_cases h : P.size = 0
  · have : IsEmpty (Fin P.size) := by rw [h]; infer_instance
    simp [rows]
  · apply Integrable.smul_measure _ (by simp [h])
    exact integrable_finsetSum_measure.mpr fun k _ => integrable_row _ (hf k)

/-- Add an integer period to the lattice coordinates of every occurrence. -/
def shift (n : Fin 4 → ℤ) : Equiv.Perm X.Site :=
  P.label.symm.trans (((Equiv.refl _).prodCongr (Equiv.addRight n)).trans P.label)

theorem pos_shift (n : Fin 4 → ℤ) (j : X.Site) :
    X.pos (shift P n j) = X.pos j + latticeShift P.basis n := by
  obtain ⟨⟨k, m⟩, rfl⟩ := P.label.surjective j
  simp [shift, P.sites, latticeShift, add_smul, Finset.sum_add_distrib, add_assoc]

theorem displacement_shift (k : Fin P.size) (n : Fin 4 → ℤ) (j : X.Site) :
    X.pos (shift P n j) - X.pos (P.label (k, n)) = X.pos j - P.motif k := by
  rw [pos_shift, P.sites, add_sub_add_right_eq_sub]

/-- Full rows at all representatives of the same label are rearrangements. -/
theorem hasSum_row {f : V → ℝ} {k : Fin P.size}
    (hf : Summable fun j : X.Site => f (X.pos j - P.motif k)) (n : Fin 4 → ℤ) :
    HasSum (fun j : X.Site => f (X.pos j - X.pos (P.label (k, n))))
      (∑' j : X.Site, f (X.pos j - P.motif k)) := by
  rw [← (shift P n).hasSum_iff]
  simpa only [Function.comp_def, displacement_shift] using hf.hasSum

/-- Contribution of the chosen label to the window average, with self included. -/
def motifAverage (f : V → ℝ) (k : Fin P.size) (r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ * ∑ i ∈ motifWindow P k r,
    ∑ j ∈ X.window r, f (X.pos j - X.pos i)

theorem motifAverage_upper {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (k : Fin P.size)
    (hs : Summable fun j : X.Site => f (X.pos j - P.motif k)) (r : ℝ) :
    motifAverage P f k r ≤ ((motifWindow P k r).card : ℝ) / (X.window r).card *
      ∑' j : X.Site, f (X.pos j - P.motif k) := by
  have h : (∑ i ∈ motifWindow P k r, ∑ j ∈ X.window r, f (X.pos j - X.pos i)) ≤
      ∑ _i ∈ motifWindow P k r, ∑' j : X.Site, f (X.pos j - P.motif k) := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨n, rfl⟩ := exists_label_of_mem P hi
    have hsum := hasSum_row P hs n
    exact (hsum.summable.sum_le_tsum _ (fun _ _ => hf _)).trans_eq hsum.tsum_eq
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [motifAverage, div_eq_mul_inv, mul_comm _ ((X.window r).card : ℝ)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- All displacements in a finite list occur in every row sufficiently far
inside the window. The list consists of labels relative to the given representative. -/
theorem motifAverage_lower {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (k : Fin P.size)
    (r R : ℝ) (hR : 0 ≤ R) (s : Finset X.Site) (hs : ∀ j ∈ s, ‖X.pos j - P.motif k‖ ≤ R) :
    ((motifWindow P k (r - R)).card : ℝ) / (X.window r).card *
      (∑ j ∈ s, f (X.pos j - P.motif k)) ≤ motifAverage P f k r := by
  have hsub : motifWindow P k (r - R) ⊆ motifWindow P k r := by
    intro i hi
    obtain ⟨hi', he⟩ := (mem_motifWindow P).mp hi
    exact (mem_motifWindow P).mpr ⟨hi'.trans_le (sub_le_self _ hR), he⟩
  have h : (∑ _i ∈ motifWindow P k (r - R), ∑ j ∈ s, f (X.pos j - P.motif k)) ≤
      ∑ i ∈ motifWindow P k r, ∑ j ∈ X.window r, f (X.pos j - X.pos i) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => hf _))
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨n, rfl⟩ := exists_label_of_mem P hi
    have hi' := ((mem_motifWindow P).mp hi).1
    have hmap : s.map (shift P n).toEmbedding ⊆ X.window r := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
      apply Config.mem_window.mpr
      change ‖X.pos (shift P n j)‖ < r
      have hpos := sub_eq_iff_eq_add.mp (displacement_shift P k n j)
      rw [hpos]
      exact (norm_add_le _ _).trans_lt (by linarith only [hs j hj, hi'])
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => hf _))
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, displacement_shift, le_refl]
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [motifAverage, div_eq_mul_inv, mul_comm _ ((X.window r).card : ℝ)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Truncate the row first, then let the ball grow with the truncation fixed. -/
theorem motifAverage_tendsto {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (k : Fin P.size)
    (hs : Summable fun j : X.Site => f (X.pos j - P.motif k)) :
    Tendsto (motifAverage P f k) atTop
      (𝓝 ((P.size : ℝ)⁻¹ * ∑' j : X.Site, f (X.pos j - P.motif k))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have ht : Tendsto (fun s : Finset X.Site => ∑ j ∈ s, f (X.pos j - P.motif k))
        atTop (𝓝 (∑' j : X.Site, f (X.pos j - P.motif k))) := hs.hasSum
    have hpart := ht.const_mul (P.size : ℝ)⁻¹
    obtain ⟨s, hs'⟩ := ((tendsto_order.mp hpart).1 b hb).exists
    let R := ∑ j ∈ s, ‖X.pos j - P.motif k‖
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hbound : ∀ j ∈ s, ‖X.pos j - P.motif k‖ ≤ R := fun j hj =>
      Finset.single_le_sum (f := fun i => ‖X.pos i - P.motif k‖)
        (fun _ _ => norm_nonneg _) hj
    have hl := (motif_frequency P k R).mul_const (∑ j ∈ s, f (X.pos j - P.motif k))
    filter_upwards [(tendsto_order.mp hl).1 b hs'] with r hr
    exact hr.trans_le (motifAverage_lower P hf k r R hR s hbound)
  · intro b hb
    have hu := (motif_frequency P k 0).mul_const (∑' j : X.Site, f (X.pos j - P.motif k))
    simp only [sub_zero] at hu
    filter_upwards [(tendsto_order.mp hu).2 b hb] with r hr
    exact (motifAverage_upper P hf k hs r).trans_lt hr

/-- The full pair average in a ball, including self, converges to the periodic row integral. -/
theorem pair_average_tendsto {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : ∀ k, Summable fun j : X.Site => f (X.pos j - P.motif k)) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ)⁻¹ *
      ∑ i ∈ X.window r, ∑ j ∈ X.window r, f (X.pos j - X.pos i)) atTop
      (𝓝 (∫ x, f x ∂rows P)) := by
  rw [integral_rows P hs, Presentation.rows]
  have h := tendsto_finsetSum Finset.univ (fun k _ => motifAverage_tendsto P hf k (hs k))
  simpa only [motifAverage, ← Finset.mul_sum, sum_motifWindow] using h

end Periodic
end Annular
