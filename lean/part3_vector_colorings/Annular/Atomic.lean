-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Cost
public import Annular.Approximation
public import Annular.Cells
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Finite semidefinite tests for windowed diffraction

Only the restriction of the diffraction to the open annulus needs a countable
carrier. For positive inner radius the window vanishes on both boundary
spheres and at the origin. For a periodic presentation the reciprocal modes
supply a carrier independently of density.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory
open scoped Classical ENNReal

variable {β : ℝ} {w : V → ℝ} {η : Measure V} {S : Set V}

/-- Diffraction weighted by the annular window. -/
def windowed (η : Measure V) (w : V → ℝ) : Measure V :=
  η.withDensity fun x => ENNReal.ofReal (w x)

theorem windowed_finite (hw : Window β w) (η : Measure V) [IsLocallyFiniteMeasure η] :
    IsFiniteMeasure (windowed η w) :=
  isFiniteMeasure_withDensity_ofReal
    (hw.cont.integrable_of_hasCompactSupport hw.compact).hasFiniteIntegral

theorem integral_windowed (hw : Window β w) (η : Measure V) (h : V → ℝ) :
    (∫ x, h x ∂windowed η w) = cost w h η := by
  rw [windowed, integral_withDensity_eq_integral_toReal_smul
    hw.cont.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hw.nonneg _), smul_eq_mul, cost]

/-- Both infima range over exactly the same set of real costs. -/
theorem windowed_cost (hw : Window β w) (η : Measure V) :
    SDP.cost (windowed η w) = leastCost w η := by
  unfold SDP.cost leastCost
  apply congrArg sInf
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, integral_windowed hw]
  exact exists_congr fun h => and_congr_right fun _ => eq_comm

theorem windowed_real_singleton (hw : Window β w) (η : Measure V) (x : V) :
    (windowed η w).real {x} = w x * η.real {x} := by
  rw [measureReal_def, windowed, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw.nonneg x)]
  rfl

theorem Window.pos_iff_mem (hw : Window β w) (x : V) : 0 < w x ↔ x ∈ annulus β := by
  refine ⟨fun h => ?_, hw.pos x⟩
  by_contra hx
  exact h.ne' (hw.off x hx)

/-- The atom list retains precisely the positive real singleton masses in the annulus. -/
theorem windowed_atoms (hw : Window β w) (η : Measure V) :
    SDP.atoms (windowed η w) = SDP.atoms η ∩ annulus β := by
  ext x
  simp only [SDP.atoms, Set.mem_ofPred_eq, Set.mem_inter_iff, windowed_real_singleton hw,
    mul_pos_iff, not_lt_of_ge (hw.nonneg x), hw.pos_iff_mem, false_and, or_false, and_comm]

/-- The window has the same null sets as the restriction to the annulus. -/
theorem windowed_null_iff (hw : Window β w) (η : Measure V) (U : Set V) :
    windowed η w U = 0 ↔ η (annulus β ∩ U) = 0 := by
  have hs : {x | ENNReal.ofReal (w x) ≠ 0} = annulus β := by
    ext x
    rw [Set.mem_ofPred_eq, ← pos_iff_ne_zero, ENNReal.ofReal_pos, hw.pos_iff_mem]
  rw [windowed, withDensity_apply_eq_zero hw.cont.measurable.ennreal_ofReal, hs]

theorem windowed_countablyCarried (hβ : 0 < β) (hw : Window β w)
    (hS : S.Countable) (hs : η (annulus β \ S) = 0) :
    SDP.CountablyCarried (windowed η w) := by
  refine ⟨S ∩ annulus β, hS.mono Set.inter_subset_left, ?_, ?_⟩
  · simp [annulus, not_lt_of_ge hβ.le]
  · rw [windowed_null_iff hw]
    refine measure_mono_null ?_ hs
    exact fun x hx => ⟨hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩

/-- This applies even if the diffraction has a continuous part off the annulus. -/
theorem windowed_finite_approximation [IsLocallyFiniteMeasure η] (hβ : 0 < β)
    (hw : Window β w) (hS : S.Countable) (hs : η (annulus β \ S) = 0) :
    SDP.FiniteApproximation (windowed η w) := by
  let := windowed_finite hw η
  exact finite_approximation (windowed_countablyCarried hβ hw hS hs)

variable {X : Config} {a : ℝ} {σ : Measure V}

/-- For a realized pair limit, its local Fourier bound suffices for finiteness. -/
theorem PairLimit.windowed_finite_approximation (hl : PairLimit X a σ η)
    (hβ : 0 < β) (hw : Window β w) (hS : S.Countable) (hs : η (annulus β \ S) = 0) :
    SDP.FiniteApproximation (windowed η w) := by
  let := hl.localFreq
  exact Annular.windowed_finite_approximation hβ hw hS hs

section Periodic

variable (P : Presentation X)

theorem diffraction_off_modes : diffraction P (modes P)ᶜ = 0 := by
  let := countable_modes P
  rw [diffraction, Measure.sum_apply_of_countable]
  refine tsum_eq_zero_iff.mpr fun ξ => ?_
  simp [Measure.dirac_apply, ξ.property]

theorem windowed_diffraction_finite (hw : Window β w) :
    IsFiniteMeasure (windowed (diffraction P) w) := by
  let := diffraction_locally_finite P
  exact windowed_finite hw (diffraction P)

theorem windowed_diffraction_countablyCarried (hβ : 0 < β) (hw : Window β w) :
    SDP.CountablyCarried (windowed (diffraction P) w) :=
  windowed_countablyCarried hβ hw (countable_modes P).to_set
    (measure_mono_null (fun _ hx => hx.2) (diffraction_off_modes P))

theorem windowed_diffraction_finite_approximation (hβ : 0 < β) (hw : Window β w) :
    SDP.FiniteApproximation (windowed (diffraction P) w) := by
  let := windowed_diffraction_finite P hw
  exact finite_approximation (windowed_diffraction_countablyCarried P hβ hw)

/-- The masses entering the finite objective for a periodic presentation. -/
theorem windowed_diffraction_real_singleton (hw : Window β w) {ξ : V} (hξ : ξ ∈ modes P) :
    (windowed (diffraction P) w).real {ξ} = w ξ * ‖amplitude P ξ‖ ^ 2 := by
  rw [windowed_real_singleton hw, measureReal_def, diffraction_singleton P hξ,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Modes where the mean phase vanishes are absent from the list of atoms. -/
theorem windowed_diffraction_atoms (hw : Window β w) :
    SDP.atoms (windowed (diffraction P) w) = spectrum X ∩ annulus β := by
  rw [windowed_atoms hw]
  apply congrArg (· ∩ annulus β)
  ext ξ
  change 0 < (diffraction P).real {ξ} ↔ ξ ∈ spectrum X
  constructor
  · intro hξ
    by_contra hn
    have hz : diffraction P {ξ} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hn) (diffraction_on_spectrum P)
    exact hξ.ne' (by simp [measureReal_def, hz])
  · rw [spectrum_eq_nonzero_modes P]
    intro hξ
    rw [measureReal_def, diffraction_singleton P hξ.1, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact sq_pos_of_pos (norm_pos_iff.mpr hξ.2)

theorem diffraction_leastCost_zero_iff (hβ : 0 < β) (hw : Window β w) :
    leastCost w (diffraction P) = 0 ↔ FiniteGram (spectrum X ∩ annulus β) := by
  rw [← windowed_cost hw, ← windowed_diffraction_atoms P hw]
  exact (windowed_diffraction_finite_approximation P hβ hw).2.2.2.1

end Periodic

/-- Each finite test bounds the infimum used in the energy comparison. -/
theorem SDP.FiniteApproximation.leastCost_bounds (h : SDP.FiniteApproximation (windowed η w))
    (hw : Window β w) {A B : Finset V} (ht : SDP.Test (windowed η w) A B) :
    SDP.optimum (windowed η w) A B ≤ leastCost w η ∧
      leastCost w η ≤ SDP.optimum (windowed η w) A B + SDP.error (windowed η w) A B := by
  rw [← windowed_cost hw]
  exact h.2.1 A B ht

/-- One may simultaneously attain the finite minimum and make the whole
interval containing the infimum arbitrarily short. -/
theorem SDP.FiniteApproximation.approximate_leastCost
    (h : SDP.FiniteApproximation (windowed η w)) (hw : Window β w) {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Finset V, SDP.Test (windowed η w) A B ∧ SDP.error (windowed η w) A B < ε ∧
      SDP.optimum (windowed η w) A B ≤ leastCost w η ∧
      leastCost w η ≤ SDP.optimum (windowed η w) A B + SDP.error (windowed η w) A B ∧
      ∃ M : Matrix B B ℝ, Feasible M ∧
        SDP.objective (windowed η w) A M = SDP.optimum (windowed η w) A B := by
  obtain ⟨A, B, ht, he⟩ := h.2.2.1 ε hε
  obtain ⟨hl, hu⟩ := h.leastCost_bounds hw ht
  exact ⟨A, B, ht, he, hl, hu, h.1 A B ht⟩

variable {g : Profiles} {θ : ℝ} {K : Constants β}

/-- The periodic estimate with the infimum over all admissible weights.
This step does not require a minimizing weight. -/
theorem PeriodicEstimate.leastCost_bound (he : PeriodicEstimate g θ β K)
    (ha : 0 < a) (ht : K.T₀ ≤ scale a) (P : Presentation X) (hd : X.HalfDensity) :
    K.c * (P.badMass θ + P.strain θ + penalty g (rows P))
      - K.C * leastCost K.w (diffraction P) ≤ delta X a :=
  lower_by_leastCost K.hw _ K.hC (fun h hh => (he a ha ht X P hd).2.1 h (hh.limitWeight _))

/-- The upper cost bound gives a lower energy bound because the cost is subtracted. -/
theorem PeriodicEstimate.sdp_bound (he : PeriodicEstimate g θ β K) (hβ : 0 < β)
    (ha : 0 < a) (ht : K.T₀ ≤ scale a) (P : Presentation X) (hd : X.HalfDensity)
    {A B : Finset V} (htest : SDP.Test (windowed (diffraction P) K.w) A B) :
    K.c * (P.badMass θ + P.strain θ + penalty g (rows P)) - K.C *
      (SDP.optimum (windowed (diffraction P) K.w) A B +
        SDP.error (windowed (diffraction P) K.w) A B) ≤ delta X a := by
  have hf := windowed_diffraction_finite_approximation P hβ K.hw
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (hf.leastCost_bounds K.hw htest).2 K.hC.le) _).trans (he.leastCost_bound ha ht P hd)

/-- At a minimizing pair limit the same test works with any countable
carrier of its annular diffraction, regardless of its mass at the origin. -/
theorem LimitEstimate.sdp_bound (he : LimitEstimate g β K) (hβ : 0 < β)
    (ha : 0 < a) (ht : K.T₀ ≤ scale a) (hd : X.HalfDensity) (hf : X.energy a ≠ ∞)
    (hl : PairLimit X a σ η) (hS : S.Countable) (hs : η (annulus β \ S) = 0)
    {A B : Finset V} (htest : SDP.Test (windowed η K.w) A B) :
    K.c * penalty g σ - K.C *
      (SDP.optimum (windowed η K.w) A B + SDP.error (windowed η K.w) A B) ≤ delta X a := by
  have hp := hl.windowed_finite_approximation hβ K.hw hS hs
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (hp.leastCost_bounds K.hw htest).2 K.hC.le) _).trans ((he a ha ht X hd hf).2 σ η hl)

end Annular
