-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Cells
public import Annular.Periodic
public import Annular.Restore
public import Annular.Gap
public import Annular.Even
public import Annular.Foundation.Statistics
public import Annular.Foundation.Neighbors

/-!
# Facts about the physical and reciprocal rows
Version 1.00. The diagonal term is retained separately for every occurrence.
-/

@[expose] public section
noncomputable section
namespace Annular
open MeasureTheory Real Filter FourierTransform FourierGaps D4GaussianOptimality
open scoped ENNReal Classical Topology

variable {X : Config} (P : Presentation X)

theorem rows_bounded : PhysicalBound (rows P) := by
  obtain ⟨C, hc⟩ := Restoration.finite_row_ball_le (Periodic.translationBounded P)
  refine ⟨C, fun y => ?_⟩
  have hb (i : Fin P.size) : Measure.sum (fun j : X.Site =>
      Measure.dirac (X.pos j - P.motif i)) (Metric.ball y 1) ≤ ENNReal.ofReal C := by
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    simpa only [sum_apply] using hc (P.motif i) s y
  rw [rows, smul_apply, smul_eq_mul, sum_apply]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum (fun i _ => hb i)) _) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

theorem rows_diagonal (hd : X.HalfDensity) : Measure.dirac 0 ≤ rows P := by
  have hp : (P.size : ℝ≥0∞) ≠ 0 := by exact_mod_cast (periodic_size_pos P hd).ne'
  have ha (i : Fin P.size) : Measure.dirac 0 ≤
      Measure.sum (fun j : X.Site => Measure.dirac (X.pos j - P.motif i)) := by
    have he : X.pos (P.label (i, 0)) - P.motif i = 0 := by simp [P.sites, latticeShift]
    simpa only [he] using Measure.le_sum
      (fun j : X.Site => Measure.dirac (X.pos j - P.motif i)) (P.label (i, 0))
  refine Measure.le_iff'.mpr fun s => ?_
  rw [rows, smul_apply, smul_eq_mul, sum_apply]
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => (ha i) s
  apply le_trans _ (mul_le_mul_right hle _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _), one_mul]

theorem periodic_pair (hd : X.HalfDensity) : Pair (rows P) (diffraction P) :=
  ⟨rows_bounded P, rows_diagonal P hd, fourierPair_of_ratio P (periodic_density_eq_half P hd),
   diffraction_zero P (periodic_size_pos P hd).ne'⟩

theorem magic_rapid {g : Profiles} (hg : Magic g) :
    Rapid (fun x : V => g.dual (‖x‖^2)) := by
  obtain ⟨f, _, hf⟩ := hg.schwartz
  let e : W := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hm : (fun x : V => g.dual (‖x‖ ^ 2)) = fun x : V => ((𝓕 f) (‖x‖ • e)).re := by
    ext x
    simp [hf, norm_smul, he]
  have hc := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (8, 0)) le_rfl le_rfl (𝓕 f)
  rw [hm]
  refine ⟨Complex.continuous_re.comp ((𝓕 f).continuous.comp (continuous_norm.smul continuous_const)),
    ?_⟩
  simp only [norm_iteratedFDeriv_zero] at hc
  have hx (x : V) := hc (‖x‖ • e)
  simp only [norm_smul, he, mul_one, norm_norm] at hx
  exact ⟨_, fun x => le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
    (by positivity)) (hx x)⟩

theorem periodic_penalty {g : Profiles} (hg : Magic g) : RowPositive g := by
  intro Y Q hd
  exact penalty_nonneg hg (rows_diagonal Q hd) ((magic_rapid hg).integrable (rows_bounded Q))

theorem even_reduction (hG : HermiteFour) : EvenRigidity :=
  fun _ _ hu he => EvenDistances.rigid_of_unitGap he hG hu

end Annular
