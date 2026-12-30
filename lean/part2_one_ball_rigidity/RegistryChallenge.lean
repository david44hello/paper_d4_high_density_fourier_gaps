-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

/-!
# The normalized unit gap and a sufficiently large regular ball

The one-ball result concerns translation-bounded counting measures in
four dimensions. Neighbor distances at sites in the ball are measured
in the entire configuration. Separation tests use pairs inside the ball.

Version 1.00. Independent comparison statements. The two open bodies are
intentional. RegistrySolution imports the proofs from the library.
-/

@[expose] public section
noncomputable section
namespace D4GaussianOptimality
open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology Classical

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The four-dimensional checkerboard lattice `L = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The ordered Gaussian energy per site of `D₄`, `E_L(a) = ∑_{v ∈ D₄ \ {0}} e^{-a |v|²}`
(convergent for every `a > 0`). -/
def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)

/-- Integer linear combination of four vectors. Periodic and Presentation
require the four vectors to be linearly independent. -/
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i

/-- Roots of the checkerboard lattice. -/
def D4Roots : Set E4 := {v | v ∈ D4 ∧ ‖v‖ ^ 2 = 2}

/-- **Cited Input 1 (de Laat, Leijenhorst & de Muinck Keizer, Theorem 5.3, arXiv:2404.18794):**
Uniqueness of the 24-point kissing configuration in `ℝ⁴` up to `O(4)`. Every set of 24 unit
vectors in `ℝ⁴` with mutual distance at least `1` is orthogonally equivalent to the normalized
`D₄` root system `(1 / √2) R`. -/
def DLMK_Kissing24 : Prop :=
  ∀ S : Finset E4, S.card = 24 →
    (∀ u ∈ S, ‖u‖ = 1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
    ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (S : Set E4) = (fun r => O ((1 / Real.sqrt 2 : ℝ) • r)) '' D4Roots

end D4GaussianOptimality

namespace FourierGaps

open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-- An index is an occurrence. Different indices may have the same position. -/
structure Config where
  Site : Type
  pos : Site → E4
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

/-- The reference configuration, with each even-sum integer vector listed once. -/
def checkerboard : Config where
  Site := D4
  pos v := v
  finite r := by
    obtain ⟨N,hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine ((B.finite_toSet.image intVec).preimage (f := (Subtype.val : D4 → E4))
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    obtain ⟨z,hz,_⟩ := v.property
    refine ⟨z,?_,by ext i; exact (hz i).symm⟩
    change z ∈ B
    refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ?_)
    have hi : |(z i : ℝ)| ≤ (N:ℝ) := by
      rw [← hz i,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v:E4) i).trans (lt_trans hv hN).le
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_neg,Int.cast_natCast]
      exact (abs_le.mp hi).1
    · apply (Int.cast_le (R := ℝ)).mp
      rw [Int.cast_natCast]
      exact (abs_le.mp hi).2

namespace Config

def window (X : Config) (r : ℝ) : Finset X.Site := (X.finite r).toFinset

def translate (X : Config) (t : E4) : Config where
  Site := X.Site
  pos i := X.pos i + t
  finite r := by
    refine (X.finite (r + ‖t‖)).subset fun i hi => ?_
    change ‖X.pos i + t‖ < r at hi
    change ‖X.pos i‖ < r + ‖t‖
    calc
      ‖X.pos i‖ = ‖X.pos i + t - t‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
      _ < _ := by linarith

def HalfDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

/-- Only the diagonal of the index set is omitted. -/
def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)

/-- Infinite energy remains possible for a locally finite competitor. -/
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

def Rigid (X : Config) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (e : X.Site ≃ D4), ∀ i, X.pos i = g (e i : E4)

def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E4) (m : ℕ) (p : Fin m → E4) (e : Fin m × (Fin 4 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

def TranslationBounded (X : Config) : Prop :=
  ∃ N : ℕ, ∀ t : E4, ((X.translate t).window 1).card ≤ N

/-- For all smooth complex tests compactly supported in the open unit ball,
the Fourier sum in cycles converges to half the test value at zero. -/
def UnitGap (X : Config) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)

end Config

/-- The reference value is a convergent series for positive parameters. -/
def reference (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)

def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = reference a ∧ reference a ≤ X.energy a ∧
    (X.Periodic → X.energy a = reference a → X.Rigid)

/-- One period and a finite labelled motif, allowing repetitions. -/
structure Presentation (X : Config) where
  basis : Fin 4 → E4
  size : ℕ
  motif : Fin size → E4
  label : Fin size × (Fin 4 → ℤ) ≃ X.Site
  independent : LinearIndependent ℝ basis
  sites : ∀ i n, X.pos (label (i, n)) = motif i + latticeShift basis n

end FourierGaps

namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- For smooth complex tests compactly supported in the open ball of radius
1−δ, the Fourier sum in cycles converges to half the test value at zero.
Modes on the boundary are allowed. -/
def Gap (X : Config) (δ : ℝ) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) (1 - δ) →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)

/-- Bounding the first distance from below and the 24th from above bounds
both squared distances on both sides. A missing 24th neighbor fails the test. -/
def RegularAt (X : Config) (e : ℝ) (i : X.Site) : Prop :=
  (∀ j : X.Site, j ≠ i → 2 - e ≤ dist (X.pos i) (X.pos j) ^ 2) ∧
  ∃ F : Finset X.Site, F.card = 24 ∧ i ∉ F ∧
    ∀ j ∈ F, dist (X.pos i) (X.pos j) ^ 2 ≤ 2 + e

def Regular (X : Config) (e : ℝ) : Prop := ∀ i : X.Site, RegularAt X e i

def Window (X : Config) (e r : ℝ) (x : E4) : Prop :=
  ∀ i : X.Site, dist (X.pos i) x < r → RegularAt X e i

def Separated (X : Config) (b : ℝ) : Prop :=
  ∀ i j : X.Site, i ≠ j → √2 - b ≤ dist (X.pos i) (X.pos j)

def SepWindow (X : Config) (b r : ℝ) (x : E4) : Prop :=
  ∀ i j : X.Site, i ≠ j → dist (X.pos i) x < r → dist (X.pos j) x < r →
    √2 - b ≤ dist (X.pos i) (X.pos j)

/-- For r > 0 this is containment of the open radius-r ball in the open radius-S ball. -/
def Recurs (S r : ℝ) (P : E4 → Prop) : Prop :=
  ∀ z : E4, ∃ x : E4, dist x z + r ≤ S ∧ P x

/-- A lattice has one occurrence per primitive cell. -/
def Bravais (X : Config) : Prop := ∃ P : Presentation X, P.size = 1

/-- Uniformity over configurations and the shrinking gap. -/
def Near (P : Config → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ < 1 →
    ∀ X : Config, P X → Gap X δ → Regular X ((12 + ε) * δ)

/-- Any coefficient strictly smaller than 12 fails at arbitrarily small
positive deficits, even for lattices satisfying the specified condition. -/
def Sharp (P : Config → Prop) : Prop :=
  ∀ c : ℝ, c < 12 → ∀ d : ℝ, 0 < d → ∃ (δ : ℝ) (X : Config),
    0 < δ ∧ δ < d ∧ δ < 1 ∧ Bravais X ∧ P X ∧ Gap X δ ∧ ¬ Regular X (c * δ)

/-- Theorem 1, with its constant exposed for subsequent results. -/
def LocalLaw (e : ℝ) : Prop :=
  (∀ X : Config, Regular X e → Gap X 0 → X.Rigid) ∧
  Near (fun X => Regular X e) ∧ Sharp (fun X => Regular X e)

/-- Theorem 2. The radius is independent of the center and configuration. -/
def OneBall (e r : ℝ) : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → (∃ x, Window X e r x) → X.Rigid

def EnergyLaw (P : Config → Prop) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ X : Config, X.HalfDensity → P X →
    ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

def RecurringLaw (e r : ℝ) : Prop :=
  ∀ S : ℝ, r + 1 ≤ S → EnergyLaw (fun X => Recurs S (r + 1) (Window X (e/2) (r+1)))

def OneSep (b R : ℝ) : Prop :=
  ∀ X : Config, X.TranslationBounded → X.UnitGap → (∃ x, SepWindow X b R x) → X.Rigid

def SeparationLaw (b R : ℝ) : Prop :=
  OneSep b R ∧ Near (fun X => Separated X b) ∧ Sharp (fun X => Separated X b) ∧
  ∀ S : ℝ, R + 1 ≤ S → EnergyLaw (fun X => Recurs S (R + 1) (SepWindow X (b/2) (R+1)))

def radius (r R : ℝ) := max r R + 6

def Tested (X : Config) (e r b R : ℝ) (x : E4) : Prop :=
  Window X (e/4) (radius r R) x ∨ SepWindow X (b/4) (radius r R) x

def SmallCell (X : Config) (S : ℝ) : Prop :=
  ∃ P : Presentation X, (P.size : ℝ) ≤ S

def Admissible (X : Config) (e r b R S : ℝ) : Prop :=
  Recurs S (radius r R) (Tested X e r b R) ∨
    (SmallCell X S ∧ ∃ x, Tested X e r b R x)

def ExponentialLaw (e r b R : ℝ) : Prop :=
  ∃ κ T₁ : ℝ, 0 < κ ∧ 0 < T₁ ∧ ∀ a : ℝ, 0 < a → T₁ ≤ π^2/a →
    ∀ X : Config, X.HalfDensity → Admissible X e r b R (exp (κ * (π^2/a))) → Comparison X a

def SingleTest (e r b R : ℝ) (X : Config) : Prop :=
  X.TranslationBounded ∧ ∃ x, Tested X e r b R x

def NearLaw (e r b R : ℝ) : Prop :=
  Near (SingleTest e r b R) ∧ Sharp (SingleTest e r b R)

/-- Exact centered density in the normalization of the steep potential. -/
def EighthDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 8))

/-- Reference sum over the nonzero vectors of √2 D₄. -/
def steepReference (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑' v : D4Nonzero, Real.exp (-a * ‖√2 • (v : E4)‖ ^ 2))

/-- Goel, Theorem 1.3(1), specialized to large positive Gaussian parameters
and simple configurations of exact density 1/8. -/
def GoelComparison : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ X : Config,
    EighthDensity X → Function.Injective X.pos → steepReference a ≤ X.energy a

/-- Theorems 1–3, Corollary 4, Theorem 5 and the near-unit gap result.
The input of de Laat, Leijenhorst and de Muinck Keizer concerns exactly
24 unit vectors. Only the last three conclusions need Goel's comparison.

The parameters satisfy 0 < e ≤ 1, 0 < b < 1 and r,R > 0. For the normalized
unit gap and translation boundedness, regularity at tolerance e in a radius-r
ball or separation by √2−b in a radius-R ball forces congruence to D₄.
With global regularity or global separation the uniform near-gap coefficient
is 12. For each ε > 0 the error is at most (12+ε)δ when 0 < δ < min(1,d)
for some d > 0. The coefficient is sharp even for lattices.

Energy comparisons require centered-ball density 1/2 and count occurrences.
Equality forces congruence for periodic configurations. For each fixed
S ≥ r+1, every radius-S ball must contain a radius-(r+1) ball regular at
e/2. The separation variant uses S ≥ R+1, radius R+1 and separation
√2−b/2. In each case 0 < a ≤ a₀(S) for some positive threshold.

The last two conclusions use a tested ball of radius max(r,R)+6 with
neighbor tolerance e/4 or separation √2−b/4. For a > 0 and T = π²/a
sufficiently large, let S = exp(κT) with absolute κ > 0. The energy
comparison holds if every radius-S ball contains a tested ball, or if
some full-rank period cell contains at most S occurrences and one tested
ball exists. For translation-bounded configurations with the shrinking
gap, one tested ball alone gives the same sharp uniform error estimate. -/
theorem all_results (hk : DLMK_Kissing24) :
    ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧ LocalLaw e ∧ OneBall e r ∧ RecurringLaw e r ∧
      (GoelComparison → ∃ b R : ℝ, 0 < b ∧ b < 1 ∧ 0 < R ∧ SeparationLaw b R ∧
        ExponentialLaw e r b R ∧ NearLaw e r b R) := by sorry

/-- Theorem 1, sharpness construction. For every 0 < s ≤ 1/20 a one-site
lattice has the prescribed Fourier identity on the open ball of radius
1−s and exact squared-distance error 2(1+s)^6−2.
Neither cited theorem is needed. -/
theorem lattice_witness {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/20) :
    ∃ X : Config, Bravais X ∧ Gap X s ∧ Regular X (2*(1+s)^6-2) ∧
      ∀ e : ℝ, e < 2*(1+s)^6-2 → ¬ Regular X e := by sorry

end BallRigidity
