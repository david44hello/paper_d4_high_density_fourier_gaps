-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
import AnnularFourierD4.Proofs.Projections
import AnnularFourierD4.Proofs.RelaxedAnnulus
import AnnularFourierD4.Proofs.PeriodicDefect

/-!
# Main Statements (version 1.20)
Version 1.00. All three main theorems of the paper proved from Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with explicit typed companion inputs
`Input309K_LinesProjection` and `Input309G`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- **Theorem 1 (Section 1 / Sections 2–5).**
Suppose `X` is a translation-bounded counting measure in `ℝ⁴` with open unit Fourier gap
`X̂ = (1/2) δ₀` on `B_1(0)`, and every two distinct points of `supp X̂ ∩ {1 ≤ |ξ| < 4/3}` are at
distance at least `σ = √3 / 2`. Given the exact-gap 3D line-projection rigidity theorem of
companion 309-K (Part I, §§1–3), `X` is a rigid image of `D₄`. -/
theorem theorem1_exact_gap_rigidity
    (hK : Input309K_LinesProjection)
    (X : Config)
    (hTB : X.TranslationBounded)
    (hGap : X.UnitGap)
    (hSpace : AnnularSpaced X) :
    X.Rigid :=
  Projections.theorem1_exact_gap_rigidity hK hTB hGap hSpace

/-- **Theorem 2 (Section 1 / Section 6).**
Fix `0 < β < 1` and `σ = √3 / 2`. Given companion inputs 309-K (Part I, §§1–3) and 309-G
(§§2–3, §§5.1–5.2 at tolerance `θ > 0`), there exist `ε > 0` and `a_* > 0` such that:
for every translation-bounded counting measure `Y` of centered-ball density `1/2` whose Fourier
support in `{β < |ξ| < 4/3}` satisfies the `(ε, σ)` distance alternative, and every configuration
`X` obtained by moving each occurrence of `Y` by at most `ε`, we have for all `0 < a ≤ a_*`:
`E_a(X) ≥ E_a(D₄)`, with periodic equality forcing `X` congruent to `D₄`. -/
theorem theorem2_relaxed_annulus_optimality
    (hK : Input309K_LinesProjection)
    {θ : ℝ} (hG : Input309G θ)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ε aStar : ℝ, 0 < ε ∧ 0 < aStar ∧
      ∀ (Y X : Config),
        Y.TranslationBounded → Y.HalfDensity → RelaxedAnnular Y β ε → Y.Displaced X ε →
        ∀ a : ℝ, 0 < a → a ≤ aStar → Comparison X a :=
  RelaxedAnnulus.theorem2_relaxed_annulus_optimality hK hG β hβ0 hβ1

/-- **Theorem 3 (Section 1 / Section 7).**
Fix `0 < β < 1`. Given companion inputs 309-K (Part I, §§1–3) and 309-G (§§2–3, §§5.1–5.2 at
tolerance `θ > 0`), there exist `c > 0`, `C > 0`, `ε > 0`, and `T₀_thr ≥ T₀` depending only on
`β` (and `hG`) such that for every periodic density-`1/2` counting measure `X` with presentation
`P` and every `a > 0` with `T = π² / a ≥ T₀_thr`:
1. `(a / π)² (e^T / T) (E_a(X) - E_a(D₄)) ≥ c (b + S) - C W_ε(X)`, where `E_a(X) = (X.energy a).toReal = P.rows (gaussian a) - 1`;
2. If `X.energy a ≤ reference a` and `¬ X.Rigid`, then `0 < b + S` and `(c / C) (b + S) ≤ W_ε(X)`. -/
theorem theorem3_quantitative_periodic_defect
    (hK : Input309K_LinesProjection)
    {θ : ℝ} (hG : Input309G θ)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c C ε T_thr : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ T₀ ≤ T_thr ∧
      ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      ∀ a : ℝ, 0 < a → T_thr ≤ scale a →
        (a / Real.pi) ^ 2 * (Real.exp (scale a) / scale a) *
            ((X.energy a).toReal - energyD4 a) ≥
          c * (P.badMass θ + P.strain θ) - C * P.annularResidue β ε ∧
        (X.energy a ≤ reference a → ¬ X.Rigid →
          0 < P.badMass θ + P.strain θ ∧
          (c / C) * (P.badMass θ + P.strain θ) ≤ P.annularResidue β ε) :=
  PeriodicDefect.theorem3_quantitative_periodic_defect hK hG β hβ0 hβ1

end AnnularFourierD4
