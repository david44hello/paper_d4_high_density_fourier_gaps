-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Grid
public import Annular.Statement
public import Annular.Foundation.Reference
import Mathlib.Data.Pi.Interval

/-!
# Volume of the shifted cubes meeting a ball

The image of the ball under the grid label map records exactly the cubes to retain.
Each fiber is a half-open cube, so the fibers are disjoint even on their faces.
-/

@[expose] public section
noncomputable section

namespace Annular.Grid

open MeasureTheory
open scoped Classical ENNReal

variable {L s : ℕ} {x y : V}

private lemma label_apply_eq_iff (hL : 0 < L) (s : ℕ) (x : V) (i : Fin 4) (k : ℤ) :
    label L s x i = k ↔
      x i + s ∈ Set.Ico ((L : ℝ) * k) ((L : ℝ) * k + L) := by
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [label, Int.floor_eq_iff, le_div_iff₀' h, div_lt_iff₀' h, mul_add, mul_one, Set.mem_Ico]

/-- The local coordinates include the lower face and exclude the upper face. -/
lemma piece_bounds (hL : 0 < L) (s : ℕ) (x : V) (i : Fin 4) :
    0 ≤ piece L s x i ∧ piece L s x i < L := by
  have hi := (label_apply_eq_iff hL s x i (label L s x i)).mp rfl
  exact ⟨sub_nonneg.mpr hi.1, sub_lt_iff_lt_add'.mpr hi.2⟩

/-- Moving a single cube to the origin preserves all its difference vectors. -/
lemma piece_sub (h : label L s x = label L s y) :
    piece L s x - piece L s y = x - y := by
  ext i
  simp [piece, h]

/-- The diagonal of a four-dimensional cube of side length `L` has length `2 * L`. -/
lemma norm_sub_le_of_label_eq (hL : 0 < L) (h : label L s x = label L s y) :
    ‖x - y‖ ≤ 2 * (L : ℝ) := by
  rw [← piece_sub h, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 4, (L : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply]
      have hx := piece_bounds hL s x i
      have hy := piece_bounds hL s y i
      apply sq_le_sq' <;> linarith
    _ = (2 * (L : ℝ)) ^ 2 := by
      simp
      ring

/-- Coordinate bounds on the ball give a finite integer interval for each label entry. -/
lemma finite_labels_ball (r : ℝ) (L s : ℕ) :
    (label L s '' Metric.ball (0 : V) r).Finite := by
  let lo : Label := fun _ => ⌊(-r + s) / L⌋
  let hi : Label := fun _ => ⌊(r + s) / L⌋
  refine (Set.finite_Icc lo hi).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have bound (i : Fin 4) : -r ≤ x i ∧ x i ≤ r := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx.le
  exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right
      (add_le_add_left (bound i).1 _) (Nat.cast_nonneg L)),
    fun i => Int.floor_mono (div_le_div_of_nonneg_right
      (add_le_add_left (bound i).2 _) (Nat.cast_nonneg L))⟩

private lemma label_fiber (hL : 0 < L) (s : ℕ) (k : Label) :
    MeasurableSet (label L s ⁻¹' {k}) ∧ volume (label L s ⁻¹' {k}) = (L : ℝ≥0∞) ^ 4 := by
  let a : Fin 4 → ℝ := fun i => (L : ℝ) * k i - s
  let Q := Set.univ.pi fun i => Set.Ico (a i) (a i + L)
  have he : label L s ⁻¹' {k} = (WithLp.ofLp : V → (Fin 4 → ℝ)) ⁻¹' Q := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Q, Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    unfold a
    rw [label_apply_eq_iff hL, ← add_sub_right_comm, Set.mem_Ico, Set.mem_Ico,
      sub_le_iff_le_add, lt_sub_iff_add_lt]
  have hm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hp := PiLp.volume_preserving_ofLp (Fin 4)
  rw [he, hp.measure_preimage hm.nullMeasurableSet]
  refine ⟨hm.preimage hp.measurable, ?_⟩
  simp [Q, Real.volume_pi_Ico]

/-- The retained cubes cover the open ball and lie in the ball enlarged by a cube diagonal. -/
theorem box_count : BoxCount := by
  intro r L s _ hL
  let S := (finite_labels_ball r L s).toFinset
  have hS (k : Label) : k ∈ S ↔ k ∈ label L s '' Metric.ball (0 : V) r :=
    Set.Finite.mem_toFinset _
  let U := ⋃ k ∈ S, label L s ⁻¹' {k}
  have cover (x : V) (hx : ‖x‖ < r) : label L s x ∈ S :=
    (hS _).mpr ⟨x, by rwa [Metric.mem_ball, dist_zero_right], rfl⟩
  have inner : Metric.ball (0 : V) r ⊆ U := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact Set.mem_iUnion₂.mpr ⟨label L s x, cover x hx, rfl⟩
  have outer : U ⊆ Metric.ball (0 : V) (r + 2 * L) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨y, hy, rfl⟩ := (hS k).mp hk
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    have hd := norm_sub_le_of_label_eq hL (show label L s x = label L s y from hxk)
    exact (norm_le_norm_add_norm_sub' x y).trans_lt (add_lt_add_of_lt_of_le hy hd)
  have vol : volume.real U = S.card * (L : ℝ) ^ 4 := by
    rw [measureReal_def, measure_biUnion_finset (Set.pairwiseDisjoint_fiber (label L s) ↑S)
      (fun k _ => (label_fiber hL s k).1)]
    simp [(label_fiber hL s _).2]
  refine ⟨S, cover, ?_⟩
  rw [← vol]
  have hfin : volume U ≠ ∞ := ((measure_mono outer).trans_lt measure_ball_lt_top).ne
  exact ⟨measureReal_mono inner hfin, measureReal_mono outer measure_ball_lt_top.ne⟩

end Annular.Grid
