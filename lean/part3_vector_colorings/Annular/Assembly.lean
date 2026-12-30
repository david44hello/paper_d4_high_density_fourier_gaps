-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs
public import Annular.Reduction
public import Annular.TestDualSigned
public import Annular.Summation
public import Annular.Moments
public import Annular.Tail
public import Annular.Split

/-!
# Assembly of the high-density comparison
Version 1.00. One positive matching tolerance is shared between the signed
estimate and the chart construction. The constants for estimates (3) and (7)
are fixed before choosing the configuration or the test weight.
-/

@[expose] public section
noncomputable section
namespace Annular

theorem chart_bounds {θ : ℝ} (h : GeometricCharts θ) : ChartBounds θ := by
  obtain ⟨A, k, hA, ha⟩ := atlas_of_geometry h
  obtain ⟨B, _, hb⟩ := chart_tail A hA.le
  let N := max (2 * k + 2) 12
  let L := max (9 * A) B
  have hN : 2 * k + 2 ≤ N := le_max_left _ _
  have hL : 9 * A ≤ L := le_max_left _ _
  refine ⟨L, N, lt_of_lt_of_le (by positivity) hL, fun X P hd => ?_⟩
  obtain ⟨μ, z₀, _, _, hμ, hm⟩ := ha X P hd
  exact ⟨scalarLaw μ, z₀, hμ.scalarLaw_mass, hμ.scalarLaw_metric,
    hμ.scalarLaw_square hA hN hL, hμ.scalarLaw_first hA hN hL,
    hb hm (le_max_right _ _) (le_max_right _ _)⟩

theorem correction_estimate {g : Profiles} (hg : Magic g) {θ : ℝ}
    (h : GeometricCharts θ) : TestEstimate g θ :=
  test_estimate (smoothChoice hg (shell_zeros hg) (slope hg))
    (zero_pressure_bound (chart_bounds h))

theorem high_density (hV : Viazovska) (hG : HermiteFour) (hs : SignedAndGeometric) :
    Quantitative ∧ HighDensity ∧ PairCriterion := by
  obtain ⟨g, hg⟩ := hV
  obtain ⟨θ, ht, h, hc⟩ := hs
  exact comparison_given_test hg hG ht (signed_bound h) (correction_estimate hg hc)

end Annular
