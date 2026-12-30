-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.PeriodicRows

/-!
# Periodic Gaussian energy

The finite energy deletes one diagonal entry for each occurrence. For a nonempty
motif and a positive Gaussian parameter the centered limit equals the full
periodic Gaussian row integral minus one.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps MeasureTheory Filter
open scoped Classical Topology ENNReal

variable {X : Config} (P : Presentation X) {a : ℝ}

/-- The periodic Gaussian row integral is finite. -/
theorem periodic_gaussian_integrable (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) (rows P) :=
  Periodic.integrable_rows P fun k => Periodic.summable_gaussian P ha (P.motif k)

theorem periodic_gaussian_integral (ha : 0 < a) :
    (∫ x, Real.exp (-a * ‖x‖ ^ 2) ∂rows P) =
      P.rows (fun x => Real.exp (-a * ‖x‖ ^ 2)) :=
  Periodic.integral_rows P fun k => Periodic.summable_gaussian P ha (P.motif k)

/-- Only the entry indexed by the row label itself is removed. -/
theorem finiteEnergy_eq_full_sub_one (X : Config) (a r : ℝ)
    (hw : 0 < (X.window r).card) :
    X.finiteEnergy a r = ((X.window r).card : ℝ)⁻¹ *
      (∑ i ∈ X.window r, ∑ j ∈ X.window r, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) - 1 := by
  have hsum :
      (∑ i ∈ X.window r, ∑ j ∈ X.window r, Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) =
      ∑ i ∈ X.window r, (1 + ∑ j ∈ (X.window r).erase i,
        Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.add_sum_erase (X.window r)
      (fun j => Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)) hi]
    rw [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero]
  have hn : ((X.window r).card : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_add, inv_mul_cancel₀ hn, add_sub_cancel_left]
  rfl

/-- The centered limit holds for every presentation with at least one label. -/
theorem periodic_finiteEnergy_tendsto_of_size_pos (hm : 0 < P.size) (ha : 0 < a) :
    Tendsto (fun r : ℝ => X.finiteEnergy a r) atTop
      (𝓝 ((∫ x, Real.exp (-a * ‖x‖ ^ 2) ∂rows P) - 1)) := by
  have h := Periodic.pair_average_tendsto P
    (f := fun x => Real.exp (-a * ‖x‖ ^ 2)) (fun _ => Real.exp_nonneg _)
    (fun k => Periodic.summable_gaussian P ha (P.motif k))
  refine (h.sub_const 1).congr' ?_
  let i := P.label (⟨0, hm⟩, 0)
  filter_upwards [eventually_gt_atTop ‖X.pos i‖] with r hr
  exact (finiteEnergy_eq_full_sub_one X a r
    (Finset.card_pos.mpr ⟨i, Config.mem_window.mpr hr⟩)).symm

/-- Centered window energies converge to the full row integral with self removed. -/
theorem periodic_finiteEnergy_tendsto (h : X.HalfDensity) (ha : 0 < a) :
    Tendsto (fun r : ℝ => X.finiteEnergy a r) atTop
      (𝓝 ((∫ x, Real.exp (-a * ‖x‖ ^ 2) ∂rows P) - 1)) :=
  periodic_finiteEnergy_tendsto_of_size_pos P (periodic_size_pos P h) ha

theorem periodic_energy_eq (h : X.HalfDensity) (ha : 0 < a) :
    X.energy a = ENNReal.ofReal ((∫ x, Real.exp (-a * ‖x‖ ^ 2) ∂rows P) - 1) := by
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    (periodic_finiteEnergy_tendsto P h ha)
  exact ht.liminf_eq

include P in
theorem periodic_energy_ne_top (h : X.HalfDensity) (ha : 0 < a) : X.energy a ≠ ∞ := by
  rw [periodic_energy_eq P h ha]
  exact ENNReal.ofReal_ne_top

/-- The real energy is recovered without losing mass to truncation at zero. -/
theorem periodic_energy_toReal (h : X.HalfDensity) (ha : 0 < a) :
    (X.energy a).toReal = (∫ x, Real.exp (-a * ‖x‖ ^ 2) ∂rows P) - 1 := by
  rw [periodic_energy_eq P h ha]
  apply ENNReal.toReal_ofReal
  refine ge_of_tendsto (periodic_finiteEnergy_tendsto P h ha) ?_
  filter_upwards with r
  unfold Config.finiteEnergy
  positivity

end Annular
