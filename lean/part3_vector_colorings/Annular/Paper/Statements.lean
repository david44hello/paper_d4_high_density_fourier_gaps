-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs
public import Annular.Proofs

/-!
# Statements
Version 1.00. The named inputs are the packing function, the lattice bound,
the one-ball theorem and the signed kernel with its common chart estimates.
-/

@[expose] public section
noncomputable section
namespace Annular.Paper
open FourierGaps MeasureTheory Filter
open scoped Classical Topology

/-- Theorem 1, first assertion. Assume Viazovska, the lattice bound
HermiteFour and the rigidity theorem OneBall. For a translation-bounded
configuration assume its Fourier transform in cycle frequencies equals half
the unit point mass at zero on the open unit ball. Either vector condition
on the short spectrum, including the unit sphere, then forces congruence
to the checkerboard. -/
theorem unit_gap (hV : Viazovska) (hG : HermiteFour) (hH : OneBall) : Rigidity :=
  rigidity hV hG hH

/-- Theorem 1, second assertion. Assume Viazovska, HermiteFour and
SignedAndGeometric. For each 0 < β < 1, one threshold works for all
sufficiently small positive Gaussian parameters and all translation-bounded
configurations of centered density one half satisfying either vector condition
on the open spectral annulus from β to √2. Periodic equality forces congruence. -/
theorem comparison (hV : Viazovska) (hG : HermiteFour) (hs : SignedAndGeometric) :
    HighDensity :=
  (high_density hV hG hs).2.1

/-- Equations (3) and (7). Assume Viazovska, HermiteFour and
SignedAndGeometric. For one packing profile and tolerance, each 0 < β < 1
gives common constants for centered density one half and sufficiently small
positive Gaussian parameters. The periodic estimate includes
representatives valued everywhere in [0,1] of diffraction-almost-everywhere
limits of weights from even probabilities. The other
estimate holds for every minimizing pair limit at finite lower energy,
without a uniform count bound. -/
theorem estimates (hV : Viazovska) (hG : HermiteFour) (hs : SignedAndGeometric) :
    Quantitative :=
  (high_density hV hG hs).1

/-- Section 5. Assume Viazovska, HermiteFour and SignedAndGeometric.
For 0 < β < 1, sufficiently small positive Gaussian parameter, centered
density one half and finite lower energy, it suffices that one minimizing
pair limit has diffraction on the open annulus from β to √2 carried by a
Borel set satisfying either vector condition. -/
theorem limiting_criterion (hV : Viazovska) (hG : HermiteFour) (hs : SignedAndGeometric) :
    PairCriterion :=
  (high_density hV hG hs).2.2

/-- Section 6. For a finite measure carried by countably many nonzero frequencies,
take a finite set of atoms and a nonempty finite subset of their generated
subgroup. The finite minimum exists, bounds the cost infimum from below
and gives an upper bound after adding the overlap and discarded-mass errors. The error can be
made arbitrarily small. Zero cost is equivalent to the finite Gram condition
on the atoms, and positive cost has a finite witness. -/
theorem finite_cost (κ : Measure V) [IsFiniteMeasure κ] (hc : SDP.CountablyCarried κ) :
    SDP.FiniteApproximation κ :=
  finite_approximation hc

/-- Section 7. An open symmetric shift set in the strict annulus admits
the vector assignment and a vanishing probability weight. The thirteen
points force fractional covering mass at least 13/3. -/
theorem separation :
    ∃ (h : V → ℝ) (A : Set V) (p : Fin 13 → V),
      ByProbability h ∧ Cyclic.Separation h A p ∧ Vectors A :=
  vector_separation

/-- A proper four-coloring suffices if the coloring is Lebesgue
measurable or the set of allowed shifts is countable. -/
theorem four_colors (A : Set V) (c : V → Fin 4) (hc : AEMeasurable c volume ∨ A.Countable)
    (hp : ∀ x y, Edge A x y → c x ≠ c y) : Colorable A :=
  four_colorable c hc hp

/-- A fractional cover of mass at most four on each finite subset
of the generated subgroup yields the finite Gram condition. -/
theorem fractional_colors (A : Set V)
    (hc : ∀ B : Finset V, (↑B : Set V) ⊆ AddSubgroup.closure A → FractionalCover A B) :
    FiniteGram A :=
  finiteGram_of_fractional hc

/-- The continuous positive definite formulation of admissibility is
equivalent to having values in [0,1] and a kernel represented by an even
probability in cycle frequencies. -/
theorem probability (h : V → ℝ) : Admissible h ↔ ByProbability h :=
  admissible_iff_probability h

/-- Either vector condition yields admissible weights tending pointwise
to zero at every allowed shift. -/
theorem weights (A : Set V) (hc : Colorable A) : Vanishing A :=
  colorable_vanishing hc

/-- Equation (1) for any pair of profiles satisfying Magic.
The lattice sum uses squared lengths as its argument. -/
theorem normalization_at_one (g : Profiles) (hg : Magic g) :
    J g 1 = 0 ∧ HasDerivAt (J g) (-1 / 15) 1 :=
  normalization hg

/-- Equation (2) for profiles satisfying Magic and measures satisfying
Pair. The physical measure has bounded unit-ball masses and contains
the unit point mass at zero. Its Fourier transform is half the frequency
measure, whose atom at zero has mass one.
The weight comes from
any even probability and may take negative values. -/
theorem lift_bound (g : Profiles) (hg : Magic g) (σ η : Measure V) (hp : Pair σ η)
    (h : V → ℝ) (hh : GeneralWeight h) :
    penalty g σ ≤ ∫ x, mix g h x ∂away η :=
  lift_general hg (shell_zeros hg) hp (slice_identities hg σ η hp) hh

/-- Equation (2) for profiles satisfying Magic and measures satisfying
Pair. The physical measure has bounded unit-ball masses and contains
the unit point mass at zero. Its Fourier transform is half the frequency
measure, whose atom at zero has mass one. The weight is a limit of
weights from even probabilities almost everywhere for the frequency
measure, with no range assumption on the representative. -/
theorem lift_limit_bound (g : Profiles) (hg : Magic g) (σ η : Measure V) (hp : Pair σ η)
    (h : V → ℝ) (u : ℕ → V → ℝ) (hu : ∀ n, GeneralWeight (u n))
    (ht : ∀ᵐ x ∂η, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    penalty g σ ≤ ∫ x, mix g h x ∂away η :=
  lift_of_ae_limit hg (shell_zeros hg) hp (slice_identities hg σ η hp) hu ht

/-- For a periodic presentation, β > 0 and a continuous radial window
positive on the open annulus from β to √2 and zero elsewhere, the restricted
diffraction has cost infimum zero exactly when the short shifts pass all
finite Gram tests. -/
theorem periodic_cost (X : Config) (P : Presentation X) (β : ℝ) (hβ : 0 < β)
    (w : V → ℝ) (hw : Window β w) :
    leastCost w (diffraction P) = 0 ↔ FiniteGram (spectrum X ∩ annulus β) :=
  diffraction_leastCost_zero_iff P hβ hw

/-- The checkerboard is periodic and translation bounded, with unit gap
and half density. It satisfies Colorable on the unit-gap shift set and on
every spectral annulus with β > 0, and realizes equality for every a > 0. -/
theorem reference_example :
    checkerboard.Periodic ∧ checkerboard.TranslationBounded ∧ checkerboard.UnitGap ∧
    checkerboard.HalfDensity ∧ Colorable (unitShifts checkerboard) ∧
    (∀ β : ℝ, 0 < β → Colorable (spectrum checkerboard ∩ annulus β)) ∧
    (∀ a : ℝ, 0 < a → Comparison checkerboard a) :=
  checkerboard_witness

end Annular.Paper
