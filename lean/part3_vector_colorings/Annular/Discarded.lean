-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Mathlib.Analysis.PSeries

/-!
# Integrating the discarded pairs

On a unit shell with outer radius R, the mass bound costs at most eight
powers of R. Twelve powers of decay leave a summable fourth power.
-/

@[expose] public section
noncomputable section

namespace Annular
open MeasureTheory
open scoped ENNReal

private def discardedShell (n : ℕ) : Set V :=
  {x | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}

private theorem discardedShell_bound {μ : Measure V} {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.ball (0 : V) R) ≤ ENNReal.ofReal (D * (1 + R) ^ 8))
    {f : V → ℝ} (hf : ∀ x, (1 + ‖x‖) ^ 12 * ‖f x‖ ≤ M) (n : ℕ) :
    (∫⁻ x in discardedShell n, ENNReal.ofReal ‖f x‖ ∂μ) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 4 * 2 ^ 8 * D * M) := by
  let R := (n : ℝ) + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hsub : discardedShell n ⊆ Metric.ball (0 : V) R := by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.2
  have hmass : μ (discardedShell n) ≤ ENNReal.ofReal (D * (2 * R) ^ 8) := by
    refine (measure_mono hsub).trans ((hμ R hR).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hD
  have hnorm (x : V) (hx : x ∈ discardedShell n) : ‖f x‖ ≤ M / R ^ 12 := by
    have hxR : R ≤ 1 + ‖x‖ := by
      rw [add_comm 1]
      exact add_le_add_left hx.1 1
    apply (le_div_iff₀' (by positivity : 0 < R ^ 12)).mpr
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hxR _) (norm_nonneg _)).trans
      (hf x)
  calc
    _ ≤ ∫⁻ _ in discardedShell n, ENNReal.ofReal (M / R ^ 12) ∂μ :=
      setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (hnorm x hx)
    _ ≤ ENNReal.ofReal (M / R ^ 12) * ENNReal.ofReal (D * (2 * R) ^ 8) := by
      rw [setLIntegral_const]
      exact mul_le_mul_right hmass _
    _ = ENNReal.ofReal (1 / R ^ 4 * 2 ^ 8 * D * M) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-- A uniform integral bound for a discarded-pair measure with polynomial growth.
Only the masses of centered open balls of radius at least one are needed. -/
theorem discarded_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure V) (D M : ℝ), 0 ≤ D → 0 ≤ M →
      (∀ R : ℝ, 1 ≤ R → μ (Metric.ball (0 : V) R) ≤ ENNReal.ofReal (D * (1 + R) ^ 8)) →
      ∀ f : V → ℝ, Continuous f → (∀ x, (1 + ‖x‖) ^ 12 * ‖f x‖ ≤ M) →
        Integrable f μ ∧ |∫ x, f x ∂μ| ≤ C * D * M := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 4
  have ha : Summable a := by
    have hs := (Real.summable_one_div_nat_pow (p := 4)).mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, a] using (summable_nat_add_iff 1).mpr hs
  have hapos (n : ℕ) : 0 < a n := by
    unfold a
    positivity
  have hsum := ha.tsum_pos (fun n => (hapos n).le) 0 (hapos 0)
  let C := (∑' n, a n) * 2 ^ 8
  have hC : 0 < C := mul_pos hsum (by positivity)
  refine ⟨C, hC, ?_⟩
  intro μ D M hD hM hμ f hc hf
  have hcover : (⋃ n, discardedShell n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨⌊‖x‖⌋₊, ?_⟩
    exact ⟨Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩
  have hb : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal (C * D * M) := by
    calc
      _ ≤ ∑' n, ∫⁻ x in discardedShell n, ENNReal.ofReal ‖f x‖ ∂μ := by
        simpa only [hcover, Measure.restrict_univ] using
          lintegral_iUnion_le (μ := μ) discardedShell (fun x => ENNReal.ofReal ‖f x‖)
      _ ≤ ∑' n, ENNReal.ofReal (a n * 2 ^ 8 * D * M) :=
        tsum_le_tsum (discardedShell_bound hD hM hμ hf)
      _ = ENNReal.ofReal (C * D * M) := by
        have hnonneg (n : ℕ) : 0 ≤ a n * 2 ^ 8 * D * M := by
          have := hapos n
          positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg
          (((ha.mul_right _).mul_right _).mul_right _)]
        simp only [tsum_mul_right, C]
  refine ⟨⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm f).trans ?_
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Annular
