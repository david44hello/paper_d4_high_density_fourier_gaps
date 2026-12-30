-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions and Typed Companion Inputs

*Finite tests and sharp costs for the four-dimensional checkerboard Fourier criterion*
(version 1.10, December 28, 2026).

All Fourier transforms use cycle frequencies with negative exponent `exp (-2π i ⟨x, ξ⟩)`.
All definitions used by the compared statements live in this single file.
Companion results from the four cited papers of Section 1 —
`AG` (*Fourier gaps, vector colorings and high-density Gaussian optimality in dimension four*, §§2–4,
including Viazovska Theorem 3),
`G` (*Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model*, §§2–3),
`H` (*One regular ball forces global rigidity at a Fourier gap in four dimensions*, Theorem 2), and
`M` (*An annular Fourier condition for high-density optimality of the four-dimensional checkerboard*,
§6 through Schwartz convergence only, with `G` §§5.1–5.2) —
are formulated as explicit typed hypothesis structures (`AGInput`, `GInput`, `HInput`, `MInput`),
never as custom axioms. Sections 2–6 require none of these companion inputs.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-! ## 1. Four-dimensional Euclidean space, D₄, dual lattice P = D₄*, and shortest shell U -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Standard basis vector `e_i` in `ℝ⁴`. -/
def stdBasis (i : Fin 4) : E4 :=
  WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : ℝ) else 0)

/-- The four-dimensional checkerboard lattice `D = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The reciprocal lattice `P = D₄* = ℤ⁴ ∪ (ℤ + 1/2)⁴`. -/
def dualD4 : Set E4 :=
  {x | (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ)) ∨
    (∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) + 1 / 2)}

/-- The complement `P \ D` of `D₄` inside its dual lattice `D₄*`. -/
def dualMinusD4 : Set E4 := dualD4 \ D4

/-- Sign value `±1` encoded by a `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Half-sign vector `(±1/2, ±1/2, ±1/2, ±1/2)` in `P = D₄*`. -/
def halfSignVec (ε : Fin 4 → Bool) : E4 :=
  WithLp.toLp 2 (fun i => boolSign (ε i) / 2)

/-- Signed coordinate vector `±e_i` in `P = D₄*`. -/
def signedAxisVec (i : Fin 4) (s : Bool) : E4 :=
  boolSign s • stdBasis i

/-- The finite set `U` of 24 shortest nonzero vectors (length 1) of `P = D₄*`:
8 signed axes `±e_i` and 16 half-sign vectors `(±1/2, ±1/2, ±1/2, ±1/2)`. -/
def shellU : Finset E4 :=
  ((Finset.univ : Finset (Fin 4 × Bool)).image (fun p => signedAxisVec p.1 p.2)) ∪
    ((Finset.univ : Finset (Fin 4 → Bool)).image halfSignVec)

/-- The set of unit vectors in `P = D₄*` (proved equal to `shellU`). -/
def shortestShell : Set E4 := {v ∈ dualD4 | ‖v‖ = 1}

/-- The uniform probability measure `μ` on the 24 shortest vectors `U`. -/
def uniformShell : Measure E4 :=
  (24 : ℝ≥0∞)⁻¹ • ∑ u ∈ shellU, Measure.dirac u

/-- The uniform probability measure on a dilated shell `s • U`. -/
def uniformDilatedShell (s : ℝ) : Measure E4 :=
  (24 : ℝ≥0∞)⁻¹ • ∑ u ∈ shellU, Measure.dirac (s • u)

/-! ## 2. Even probabilities, Fourier transforms in cycles, and admissible weights -/

/-- An even Borel probability measure on `ℝ⁴`. -/
def IsEvenProb (μ : Measure E4) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map (fun x => -x) = μ

/-- Cycle-frequency cosine Fourier transform `m(ξ) = ∫ cos(2π ⟨ξ, x⟩) dμ(x)` of a measure `μ`.
For an even finite measure `μ`, this equals the real-valued cycle Fourier transform `μ̂(ξ)`. -/
def fourierCos (μ : Measure E4) (ξ : E4) : ℝ :=
  ∫ x, Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) ∂μ

/-- The weight `h = (1 + 3 μ̂) / 4` associated to an even probability measure `μ`. -/
def weightOf (μ : Measure E4) (ξ : E4) : ℝ :=
  (1 + 3 * fourierCos μ ξ) / 4

/-- An admissible weight: `h = (1 + 3 λ̂) / 4 ≥ 0` everywhere for an even probability `λ` on `ℝ⁴`. -/
def Admissible (h : E4 → ℝ) : Prop :=
  (∀ ξ, 0 ≤ h ξ) ∧ ∃ lam : Measure E4, IsEvenProb lam ∧ ∀ ξ, h ξ = weightOf lam ξ

/-- `M(x) = μ̂(x)`, the Fourier transform of the uniform probability `μ` on `U`. -/
def shellM (x : E4) : ℝ :=
  (1 / 24 : ℝ) * ∑ u ∈ shellU, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ)

/-- The symmetric test weight `H(ξ) = (1 + 3 M(ξ)) / 4`. -/
def shellH (ξ : E4) : ℝ :=
  (1 + 3 * shellM ξ) / 4

/-- Optimal admissible Fourier multiplier cost `I(κ) = inf_{h admissible} ∫ h dκ`. -/
def costI (κ : Measure E4) : ℝ :=
  sInf {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = ∫ ξ, h ξ ∂κ}

/-- Closed `r`-neighborhood of the shortest shell `U`: `{ξ : dist(ξ, U) ≤ r}`. -/
def shellNeighborhood (r : ℝ) : Set E4 :=
  {ξ : E4 | ∃ u ∈ shellU, dist ξ u ≤ r}

/-- Worst-case admissible multiplier cost on `{dist(ξ, U) ≤ r}`:
`W(r) = inf_{h admissible} sup_{dist(ξ, U) ≤ r} h(ξ)`. -/
def worstCost (r : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ h : E4 → ℝ, Admissible h ∧ v = sSup (h '' shellNeighborhood r)}

/-! ## 3. Configurations, Gaussian energy, Fourier gap, and periodic defect statistics (§1) -/

/-- Ordered Gaussian energy per site of `D₄`: `E_{D₄}(a) = ∑_{v ∈ D₄ \ {0}} exp(-a |v|²)`. -/
def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)

/-- Lattice shift `∑ i, n_i b_i` generated by a basis `b : Fin 4 → E4`. -/
def latticeShift (b : Fin 4 → E4) (n : Fin 4 → ℤ) : E4 :=
  ∑ i : Fin 4, (n i : ℝ) • b i

/-- Half-open fundamental parallelepiped `{∑ t_i b_i : 0 ≤ t_i < 1}` of a basis `b`. -/
def latticeFundDomain (b : Fin 4 → E4) : Set E4 :=
  {x | ∃ t : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ t i ∧ t i < 1) ∧ x = ∑ i : Fin 4, t i • b i}

/-- A locally finite point configuration in `ℝ⁴`, counting occurrences with multiplicity. -/
structure Config where
  Site : Type
  pos : Site → E4
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

/-- The reference checkerboard configuration `D₄`. -/
def checkerboard : Config where
  Site := D4
  pos v := v
  finite r := by
    let box := Fintype.piFinset fun _ : Fin 4 => Finset.Icc ⌈-r⌉ ⌊r⌋
    let embed (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))
    have hfin := box.finite_toSet.image embed
    refine (hfin.preimage (f := (Subtype.val : D4 → E4)) Subtype.val_injective.injOn).subset ?_
    intro v hv
    change ‖(v : E4)‖ < r at hv
    obtain ⟨z, hz, _⟩ := v.property
    refine ⟨z, Fintype.mem_piFinset.mpr ?_, PiLp.ext fun i => (hz i).symm⟩
    intro i
    have hi : -r ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ r := by
      rw [← hz i, ← abs_le, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v : E4) i).trans hv.le
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hi.1, Int.le_floor.mpr hi.2⟩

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

/-- Centered ball density `1/2`. -/
def HalfDensity (X : Config) : Prop :=
  Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

/-- Ordered distinct-occurrence Gaussian energy in the ball of radius `r`. -/
def finiteEnergy (X : Config) (a r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ i ∈ X.window r, ∑ j ∈ (X.window r).erase i,
      Real.exp (-a * ‖X.pos j - X.pos i‖ ^ 2)

/-- Lower-limit Gaussian energy `E_a(X)`. -/
def energy (X : Config) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r)) atTop

/-- Congruence to the checkerboard lattice `D₄`. -/
def Rigid (X : Config) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (e : X.Site ≃ D4), ∀ i, X.pos i = g (e i : E4)

/-- Periodic configuration: finite list of translates of a full-rank lattice. -/
def Periodic (X : Config) : Prop :=
  ∃ (b : Fin 4 → E4) (m : ℕ) (p : Fin m → E4) (e : Fin m × (Fin 4 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ ∀ j n, X.pos (e (j, n)) = p j + latticeShift b n

/-- Uniformly bounded counts in all unit balls. -/
def TranslationBounded (X : Config) : Prop :=
  ∃ N : ℕ, ∀ t : E4, ((X.translate t).window 1).card ≤ N

/-- Exact unit Fourier gap: `X̂ = (1/2) δ_0` on the open unit ball in cycle frequencies. -/
def UnitGap (X : Config) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) ((1 / 2 : ℂ) * f 0)

/-- `X` is obtained from `Y` by moving every occurrence by at most `δ`. -/
def Displaced (Y X : Config) (δ : ℝ) : Prop :=
  ∃ e : Y.Site ≃ X.Site, ∀ i : Y.Site, dist (X.pos (e i)) (Y.pos i) ≤ δ

end Config

/-- Reference Gaussian energy `E_{D₄}(a)` as an extended nonnegative real. -/
def referenceEnergy (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (energyD4 a)

/-- High-density Gaussian energy comparison at parameter `a`, with periodic congruence on equality. -/
def Comparison (X : Config) (a : ℝ) : Prop :=
  checkerboard.energy a = referenceEnergy a ∧ referenceEnergy a ≤ X.energy a ∧
    (X.Periodic → X.energy a = referenceEnergy a → X.Rigid)

/-- A periodic presentation of `X`. -/
structure Presentation (X : Config) where
  basis : Fin 4 → E4
  size : ℕ
  motif : Fin size → E4
  label : Fin size × (Fin 4 → ℤ) ≃ X.Site
  independent : LinearIndependent ℝ basis
  sites : ∀ i n, X.pos (label (i, n)) = motif i + latticeShift basis n

def originCube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

def Config.Good (X : Config) (θ : ℝ) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (A : Set X.Site) (B : Set D4) (e : A ≃ B),
    (∀ i, Metric.infDist (X.pos i) originCube ≤ 20 → i ∈ A) ∧
    (∀ v : D4, Metric.infDist (g (v : E4)) originCube ≤ 20 → v ∈ B) ∧
    ∀ i : A, dist (X.pos i.val) (g (e i).val.val) < θ

def Config.population (X : Config) : ℕ := {i | X.pos i ∈ originCube}.ncard

def Config.defect (X : Config) (θ : ℝ) : ℝ :=
  if X.Good θ then 0 else 1 + (X.population : ℝ) ^ 2

def Config.nearest (X : Config) (i : X.Site) (F : Finset X.Site) : Prop :=
  F.card = 24 ∧ i ∉ F ∧ ∀ j ∈ F, ∀ k ∉ F, k ≠ i →
    dist (X.pos i) (X.pos j) ≤ dist (X.pos i) (X.pos k)

def Config.strainAt (X : Config) (i : X.Site) : ℝ :=
  sSup {s : ℝ | ∃ F : Finset X.Site, X.nearest i F ∧
    s = ∑ j ∈ F, (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2}

def Config.strain (X : Config) (θ : ℝ) : ℝ :=
  if X.Good θ then 2 * ∑' i : X.Site,
    (if X.pos i ∈ originCube then X.strainAt i else 0) else 0

def Presentation.mean {X : Config} (P : Presentation X) (stat : Config → ℝ) : ℝ :=
  (volume.real (latticeFundDomain P.basis))⁻¹ *
    ∫ t in latticeFundDomain P.basis, stat (X.translate t)

def Presentation.badMass {X : Config} (P : Presentation X) (θ : ℝ) : ℝ :=
  P.mean (fun Y => Y.defect θ)

def Presentation.strain {X : Config} (P : Presentation X) (θ : ℝ) : ℝ :=
  P.mean (fun Y => Y.strain θ)

/-- Distributional Fourier support of a configuration `X`. -/
def spectrum (X : Config) : Set E4 :=
  {x | ¬ ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
    ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ U →
      HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) 0}

def annulus (β : ℝ) : Set E4 := {x | β < ‖x‖ ∧ ‖x‖ < √2}

def unitAnnulus : Set E4 := {x | 1 ≤ ‖x‖ ∧ ‖x‖ < √2}

def modes {X : Config} (P : Presentation X) : Set E4 :=
  {ξ | ∀ i, ∃ m : ℤ, ⟪ξ, P.basis i⟫_ℝ = m}

def amplitude {X : Config} (P : Presentation X) (ξ : E4) : ℂ :=
  (P.size : ℂ)⁻¹ * ∑ j, Complex.exp (-2 * Real.pi * Complex.I * (⟪P.motif j, ξ⟫_ℝ : ℂ))

/-- Normalized periodic diffraction measure `η` (with `η {0} = 1` for nonempty motifs). -/
def diffraction {X : Config} (P : Presentation X) : Measure E4 :=
  Measure.sum fun ξ : modes P => ENNReal.ofReal (‖amplitude P ξ‖ ^ 2) • Measure.dirac ξ.val

def framePairs (X : Config) (r : ℝ) : Measure E4 :=
  ((X.window r).card : ℝ≥0∞)⁻¹ •
    ∑ i ∈ X.window r, ∑ j ∈ X.window r, Measure.dirac (X.pos j - X.pos i)

def FourierPair (σ η : Measure E4) : Prop :=
  ∀ f : 𝓢(E4, ℂ), Integrable (fun x => (𝓕 f) x) σ ∧ Integrable (⇑f) η ∧
    (∫ x, (𝓕 f) x ∂σ) = (1 / 2 : ℂ) * ∫ ξ, f ξ ∂η

def VagueLimit (μ : ℕ → Measure E4) (σ : Measure E4) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂σ))

def scale (a : ℝ) : ℝ := Real.pi ^ 2 / a

def factor (a : ℝ) : ℝ := (a / Real.pi) ^ 2 * (Real.exp (scale a) / scale a)

def delta (X : Config) (a : ℝ) : ℝ :=
  factor a * ((X.energy a).toReal - (checkerboard.energy a).toReal)

/-- Positive even squared lengths `2n` (`n ≥ 1`). -/
def Shell (t : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ t = 2 * n

abbrev E8 := EuclideanSpace ℝ (Fin 8)

structure Profiles where
  direct : ℝ → ℝ
  dual : ℝ → ℝ

/-- Viazovska Theorem 3 (`arXiv:1603.04246#page=4`), used through `AG` §2. -/
structure Magic (g : Profiles) : Prop where
  schwartz : ∃ f : 𝓢(E8, ℂ), (∀ x, f x = (g.direct (‖x‖ ^ 2) : ℂ)) ∧
    (∀ x, (𝓕 f) x = (g.dual (‖x‖ ^ 2) : ℂ))
  norm : g.direct 0 = 1 ∧ g.dual 0 = 1
  direct_sign : ∀ t, 2 ≤ t → g.direct t ≤ 0
  dual_sign : ∀ t, 0 ≤ t → 0 ≤ g.dual t
  off : ∀ t, 0 ≤ t → ¬Shell t → g.direct t ≠ 0 ∧ g.dual t ≠ 0

def agF (g : Profiles) (t : ℝ) : ℝ :=
  ∑' v : D4, g.direct (t + ‖(v : E4)‖ ^ 2)

def agJ (g : Profiles) (t : ℝ) : ℝ :=
  (∑' v : dualMinusD4, g.direct (t + ‖(v : E4)‖ ^ 2)) / 3

def agMix (g : Profiles) (h : E4 → ℝ) (x : E4) : ℝ :=
  h x * agF g (‖x‖ ^ 2) + (1 - h x) * agJ g (‖x‖ ^ 2)

def penalty (g : Profiles) (σ : Measure E4) : ℝ :=
  (∫ x, g.dual (‖x‖ ^ 2) ∂σ) - 1

def away (η : Measure E4) : Measure E4 := η.restrict ({0} : Set E4)ᶜ

def PhysicalBound (σ : Measure E4) : Prop :=
  ∃ C : ℝ, ∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal C

structure Pair (σ η : Measure E4) : Prop where
  bd : PhysicalBound σ
  diagonal : Measure.dirac 0 ≤ σ
  transform : FourierPair σ η
  atom : η {0} = 1

/-- Regularity of a site `i` in `X` at tolerance `ε` (`H` Theorem 2). -/
def RegularAt (X : Config) (i : X.Site) (ε : ℝ) : Prop :=
  (∀ j : X.Site, j ≠ i → 2 - ε ≤ dist (X.pos i) (X.pos j) ^ 2) ∧
  ∃ f : Fin 24 ↪ X.Site, ∀ k, f k ≠ i ∧ dist (X.pos i) (X.pos (f k)) ^ 2 ≤ 2 + ε

/-! ## 4. Finite PSD grid criterion (§1) -/

/-- The finite grid `V_N = N⁻¹ ℤ⁴ ∩ [-N, N]⁴`. -/
def gridVN (N : ℕ) : Finset E4 :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2)).image
    (fun z => WithLp.toLp 2 (fun i => (z i : ℝ) / (N : ℝ)))

/-- Difference set `V_N - V_N`. -/
def diffVN (N : ℕ) : Finset E4 :=
  (gridVN N ×ˢ gridVN N).image (fun pq => pq.1 - pq.2)

/-- A symmetric shift set `C ⊆ (V_N - V_N) \ {0}` is accepted at grid level `N ≥ 10`
if there is a real PSD matrix `M` on `V_N` with unit diagonal, all entries `≥ -1/3`,
and `M_{pq} ≤ -1/3 + 1/N` whenever `p - q ∈ C`. -/
def Accepted (N : ℕ) (C : Finset E4) : Prop :=
  10 ≤ N ∧ C ⊆ diffVN N ∧ (0 : E4) ∉ C ∧ (∀ x ∈ C, -x ∈ C) ∧
  ∃ M : Matrix (gridVN N) (gridVN N) ℝ,
    M.PosSemidef ∧ (∀ p : gridVN N, M p p = 1) ∧
    (∀ p q : gridVN N, -(1 / 3 : ℝ) ≤ M p q) ∧
    (∀ p q : gridVN N, (p : E4) - (q : E4) ∈ C → M p q ≤ -(1 / 3 : ℝ) + 1 / (N : ℝ))

/-- The closed tested set `E_C = {x : dist(x, (V_N - V_N) \ C) ≥ 3/N}`. -/
def E_C (N : ℕ) (C : Finset E4) : Set E4 :=
  {x : E4 | ∀ y ∈ diffVN N, y ∉ C → 3 / (N : ℝ) ≤ dist x y}

/-! ## 5. Typed Named Companion Inputs for Theorem 1 ONLY (ZERO custom axioms) -/

/-- `H` Theorem 2: one regular ball forces global rigidity at an exact unit Fourier gap. -/
structure HInput : Prop where
  one_ball :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ c : E4, ∀ i : X.Site, X.pos i ∈ Metric.ball c r₀ → RegularAt X i ε₀) →
        X.Rigid

/-- `G` §§2–3: signed comparison with exponentially large low-frequency residual
(rate `c₁, c₂` and threshold `T_G` may depend on the sub-ball radius `r < 1`)
and zero-defect rigidity. -/
structure GInput (θ : ℝ) : Prop where
  hθ : 0 < θ
  signed_residual :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∃ c₁ c₂ T_G : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < T_G ∧
        ∀ a : ℝ, 0 < a → T_G ≤ scale a →
          ∀ (X : Config) (P : Presentation X), X.HalfDensity →
            c₀ * P.strain θ - C₀ * P.badMass θ +
              c₁ * Real.exp (c₂ * scale a) *
                (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) ≤
              delta X a
  zero_defect_rigid :
    ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      P.badMass θ = 0 → P.strain θ = 0 → X.Rigid

/-- `M` §6 (through Schwartz convergence ONLY, with `G` §§5.1–5.2):
contradicting high-density comparison along vanishing displacements produces
translates of the original configurations converging on Schwartz tests to a
noncheckerboard translation-bounded unit-gap limit. -/
structure MInput : Prop where
  schwartz_limit :
    ∀ (Y X : ℕ → Config) (δ a : ℕ → ℝ),
      (∀ j, (Y j).TranslationBounded) →
      (∀ j, (Y j).HalfDensity) →
      (∀ j, Config.Displaced (Y j) (X j) (δ j)) →
      Tendsto δ atTop (𝓝 0) →
      (∀ j, 0 < a j) →
      Tendsto a atTop (𝓝 0) →
      (∀ j, ¬ Comparison (X j) (a j)) →
      ∃ (φ : ℕ → ℕ) (t : ℕ → E4) (Z : Config),
        StrictMono φ ∧
        Z.TranslationBounded ∧ Z.UnitGap ∧ ¬ Z.Rigid ∧
        ∀ f : 𝓢(E4, ℂ), HasCompactSupport f →
          (∀ j, Summable (fun i : (Y (φ j)).Site => (𝓕 f) (((Y (φ j)).translate (t j)).pos i))) ∧
          Summable (fun i : Z.Site => (𝓕 f) (Z.pos i)) ∧
          Tendsto (fun j => ∑' i : (Y (φ j)).Site, (𝓕 f) (((Y (φ j)).translate (t j)).pos i))
            atTop (𝓝 (∑' i : Z.Site, (𝓕 f) (Z.pos i)))

/-- A genuine subsequential pair limit `(σ, η)` of `framePairs X (R m)` along `R m → ∞`
for an exact unit-gap configuration `X`, linking `(σ, η)` to `X` and ensuring local finiteness. -/
structure ExactGapPairLimit (X : Config) (σ η : Measure E4) : Prop where
  realization : ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
    VagueLimit (fun m => framePairs X (R m)) σ
  localMass : IsLocallyFiniteMeasure σ
  localFreq : IsLocallyFiniteMeasure η
  pair : Pair σ η
  gap : η (Metric.ball (0 : E4) 1 \ {0}) = 0
  supp : η (spectrum X)ᶜ = 0

/-- Pair cost of `X` on the radius-`R` ball centered at `c` (`AG` §3). -/
def windowPairCost (g : Profiles) (X : Config) (c : E4) (R : ℝ) : ℝ :=
  ∑ i ∈ (X.translate (-c)).window R, ∑ j ∈ ((X.translate (-c)).window R).erase i,
    g.dual (dist (X.pos i) (X.pos j) ^ 2)

/-- Weighted squared convolution discrepancy `Z_f(X)` (`AG` §4). -/
def discrepancy (f : 𝓢(E4, ℂ)) (X : Config) : ℝ :=
  ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 *
    ‖(∑' i : X.Site, f (x - X.pos i)) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ^ 2

/-- Companion analytic package for `AG` §§2–4 (including Viazovska Theorem 3) at a fixed
packing profile `g`, together with three packaged Section 1 / `AG`-extension steps:
(1) uniform-across-configurations local bounds `M₀, M_loc` in `unit_gap_pair_limit`,
(2) sequential compactness and regularity transfer in `unit_gap_compactness`, and
(3) bad-cube sequential compactness with discrepancy-to-Fourier transfer in the final clause
of `discrepancy_tools`. Modulo these packaged interfaces and the companion inputs, all remaining
Section 1 deductions of the present paper (diagonalizing `k → ∞` for the uniform penalty
lower bound, uniform frequency mass bound on `B_{√2}` given `M_loc`, finite-family bad-cube
exhaustion on open `W`, box interpolation `h ≤ 2/N`, and combining the signed residual) are
proved in Lean in `CheckerboardWeights/Sec1.lean`. -/
structure AGInputFor (g : Profiles) (θ : ℝ) : Prop where
  magic : Magic g
  F_cont : Continuous (agF g)
  J_cont : Continuous (agJ g)
  F_nonpos_ge_two : ∀ t : ℝ, 2 ≤ t → agF g t ≤ 0
  J_nonpos_ge_one : ∀ t : ℝ, 1 ≤ t → agJ g t ≤ 0
  /-- AG (2) lift inequality. -/
  lift :
    ∀ (σ η : Measure E4), Pair σ η → ∀ h : E4 → ℝ, Admissible h →
      penalty g σ ≤ ∫ x, agMix g h x ∂away η
  /-- AG §3: uniform low-pass unit-ball count bound, half-density of unit-gap configs,
  and existence of a genuine pair limit `ExactGapPairLimit X σ η` with uniform local mass bound `M_loc`. -/
  unit_gap_pair_limit :
    ∃ (M₀ : ℕ) (M_loc : ℝ), 0 < M_loc ∧
      ∀ X : Config, X.TranslationBounded → X.UnitGap →
        X.HalfDensity ∧
        (∀ t : E4, ((X.translate t).window 1).card ≤ M₀) ∧
        ∃ σ η : Measure E4, ExactGapPairLimit X σ η ∧
          ∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal M_loc
  /-- AG §3: even-distance characterization — any translation-bounded unit-gap configuration
  with all distinct squared distances in `2ℤ_{>0}` is a checkerboard. -/
  even_distance_rigidity :
    ∀ X : Config, X.TranslationBounded → X.UnitGap →
      (∀ i j : X.Site, i ≠ j → Shell (dist (X.pos i) (X.pos j) ^ 2)) →
      X.Rigid
  /-- AG §3: compactness of uniformly count-bounded unit-gap configurations — a subsequence
  converges locally to a translation-bounded unit-gap limit `Z`, preserving vanishing window
  pair costs and transferring regularity of a rigid limit `Z` to large balls of `Y (φ m)`. -/
  unit_gap_compactness :
    ∀ (M₀ : ℕ) (Y : ℕ → Config),
      (∀ m t, (((Y m).translate t).window 1).card ≤ M₀) →
      (∀ m, (Y m).UnitGap) →
      ∃ (φ : ℕ → ℕ) (Z : Config), StrictMono φ ∧ Z.TranslationBounded ∧ Z.UnitGap ∧
        ((∀ R : ℝ, 0 < R →
            Tendsto (fun m => windowPairCost g (Y (φ m)) 0 R) atTop (𝓝 0)) →
          ∀ i j : Z.Site, i ≠ j → Shell (dist (Z.pos i) (Z.pos j) ^ 2)) ∧
        (Z.Rigid → ∀ r₀ ε₀ : ℝ, 0 < r₀ → 0 < ε₀ →
          ∃ m : ℕ, ∀ i : (Y (φ m)).Site,
            (Y (φ m)).pos i ∈ Metric.ball 0 r₀ → RegularAt (Y (φ m)) i ε₀)
  /-- AG §4: fixed positive low-pass Schwartz test `ψ₀` controlling origin-cube populations
  `1 + n_Q² ≤ C₂ (1 + Z_{ψ₀}(X))`, Parseval bound on periodic presentations, and vague/Schwartz
  compactness of bad-cube sequences with bounded `Z_{ψ₀}` (independent of any open set `W`). -/
  discrepancy_tools :
    ∃ (ψ₀ : 𝓢(E4, ℂ)) (C₂ : ℝ),
      0 < C₂ ∧ HasCompactSupport (⇑(𝓕 ψ₀ : 𝓢(E4, ℂ))) ∧
      tsupport (⇑(𝓕 ψ₀ : 𝓢(E4, ℂ))) ⊆ Metric.ball (0 : E4) 1 ∧
      (∀ X : Config, X.TranslationBounded →
        1 + (X.population : ℝ) ^ 2 ≤ C₂ * (1 + discrepancy ψ₀ X)) ∧
      (∀ (f : 𝓢(E4, ℂ)), HasCompactSupport (⇑(𝓕 f : 𝓢(E4, ℂ))) →
        ∃ C_f : ℝ, 0 < C_f ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
          P.mean (fun Y => discrepancy f Y) ≤
            C_f * (diffraction P).real (tsupport (⇑(𝓕 f : 𝓢(E4, ℂ))) \ {0})) ∧
      (∀ (X : ℕ → Config) (M : ℕ),
        (∀ j, (X j).TranslationBounded) →
        (∀ j, ¬ (X j).Good θ) →
        (∀ j, (X j).population ≤ M) →
        Tendsto (fun j => discrepancy ψ₀ (X j)) atTop (𝓝 0) →
        ∃ (φ : ℕ → ℕ) (Z : Config), StrictMono φ ∧ Z.TranslationBounded ∧ ¬ Z.Rigid ∧
          ∀ (f : 𝓢(E4, ℂ)), HasCompactSupport (⇑(𝓕 f : 𝓢(E4, ℂ))) →
            Tendsto (fun m => discrepancy f (X (φ m))) atTop (𝓝 0) →
            HasSum (fun i : Z.Site => f (-Z.pos i)) ((1 / 2 : ℂ) * ∫ y : E4, f y))

/-- `AG` §§2–4 (including Viazovska Theorem 3) and its sequential compactness interface
packaged as a `Prop`. -/
def AGInput (θ : ℝ) : Prop := ∃ g : Profiles, AGInputFor g θ

/-! ## 6. Section 2: Finite sine-weighted PSD matrix minima and quantitative bound -/

/-- Index type `{-N², ..., N²}⁴` represented by `Fin 4 → Fin (2*N² + 1)`. -/
abbrev GridIdx (N : ℕ) := Fin 4 → Fin (2 * N ^ 2 + 1)

/-- Integer grid coordinate `j_i = idx_i - N² ∈ {-N², ..., N²}`. -/
def idxToInt (N : ℕ) (k : Fin (2 * N ^ 2 + 1)) : ℤ :=
  (k.val : ℤ) - (N : ℤ) ^ 2

/-- Grid vector `j ∈ ℤ⁴` embedded in `ℝ⁴`. -/
def idxToVec (N : ℕ) (j : GridIdx N) : E4 :=
  WithLp.toLp 2 (fun i => (idxToInt N (j i) : ℝ))

/-- Sine weights `a_j = ∏_{i=1}^4 √(2/(n+1)) sin(π (j_i + N² + 1)/(n+1))` where `n = 2N² + 1`. -/
def sineWeight (N : ℕ) (j : GridIdx N) : ℝ :=
  ∏ i : Fin 4,
    Real.sqrt (2 / ((2 * N ^ 2 + 2 : ℕ) : ℝ)) *
      Real.sin (Real.pi * (((j i).val + 1 : ℕ) : ℝ) / ((2 * N ^ 2 + 2 : ℕ) : ℝ))

/-- Multilinear hat kernel `φ(x) = ∏_{i=1}^4 (1 - |x_i|)_+`. -/
def hatKernel (x : E4) : ℝ :=
  ∏ i : Fin 4, max 0 (1 - |x i|)

/-- Feasible real PSD matrices on `GridIdx N` with unit diagonal and entries `≥ -1/3`. -/
def FeasibleMat (N : ℕ) (M : Matrix (GridIdx N) (GridIdx N) ℝ) : Prop :=
  M.PosSemidef ∧ (∀ j, M j j = 1) ∧ (∀ j k, -(1 / 3 : ℝ) ≤ M j k)

/-- The finite-matrix weight `1/4 + (3/4) ∑_{j,k} a_j a_k M_{jk} φ(N ξ - j + k)`. -/
def matrixWeight (N : ℕ) (M : Matrix (GridIdx N) (GridIdx N) ℝ) (ξ : E4) : ℝ :=
  1 / 4 + (3 / 4 : ℝ) *
    ∑ j : GridIdx N, ∑ k : GridIdx N,
      sineWeight N j * sineWeight N k * M j k *
        hatKernel ((N : ℝ) • ξ - idxToVec N j + idxToVec N k)

/-- Finite matrix objective `∫ matrixWeight N M dκ`. -/
def matrixObjective (N : ℕ) (κ : Measure E4) (M : Matrix (GridIdx N) (GridIdx N) ℝ) : ℝ :=
  ∫ ξ, matrixWeight N M ξ ∂κ

/-- Finite matrix minimum `I_N(κ) = inf_{M feasible} matrixObjective N κ M`. -/
def costIN (N : ℕ) (κ : Measure E4) : ℝ :=
  sInf (matrixObjective N κ '' {M | FeasibleMat N M})

/-- Negative part `κ̂_-(x) = max(0, -∫ cos(2π ⟨ξ, x⟩) dκ(ξ))` of the symmetrized transform. -/
def kappaHatNeg (κ : Measure E4) (x : E4) : ℝ :=
  max 0 (-(fourierCos κ x))

/-- Tail quantity `E_R(κ) = sup_x min(1, π |x|² / R²) κ̂_-(x)`. -/
def tailError (κ : Measure E4) (R : ℝ) : ℝ :=
  ⨆ x : E4, min 1 (Real.pi * ‖x‖ ^ 2 / R ^ 2) * kappaHatNeg κ x

/-! ## 7. Section 3: Thickened checkerboard shell (4-ball and 3-sphere averages) -/

/-- Uniform probability measure on the unit 4-ball in `ℝ⁴`. -/
def unitBallProb : Measure E4 :=
  (volume (Metric.closedBall (0 : E4) 1))⁻¹ • volume.restrict (Metric.closedBall (0 : E4) 1)

/-- Uniform probability measure on the unit 3-sphere `S³ ⊂ ℝ⁴`, obtained by radial
projection of the uniform 4-ball probability (excluding the null origin). -/
def unitSphereProb : Measure E4 :=
  unitBallProb.map (fun x : E4 => ‖x‖⁻¹ • x)

/-- Thickened shell measure `κ_r = μ * law(r Z)` for a probability law `lawZ` on `ℝ⁴`. -/
def thickenedShell (lawZ : Measure E4) (r : ℝ) : Measure E4 :=
  Measure.conv uniformShell (lawZ.map (fun z : E4 => r • z))

/-- Radial Fourier factor `B(t) = E[cos(2π t Z_1)]` of a rotationally invariant law `lawZ`. -/
def radialB (lawZ : Measure E4) (t : ℝ) : ℝ :=
  ∫ z : E4, Real.cos (2 * Real.pi * t * z 0) ∂lawZ

/-- Second coordinate moment `γ = E[Z_1²]` (`1/6` for the 4-ball, `1/4` for the 3-sphere). -/
def coordSecondMoment (lawZ : Measure E4) : ℝ :=
  ∫ z : E4, (z 0) ^ 2 ∂lawZ

/-- An even probability `λ` optimizing `I(κ)`. -/
def IsOptimizer (κ lam : Measure E4) : Prop :=
  IsEvenProb lam ∧ Admissible (weightOf lam) ∧ (∫ ξ, weightOf lam ξ ∂κ) = costI κ

/-! ## 8. Sections 4 & 5: Line counts, tetrahedral 6-line minimizers, and missing-direction family -/

/-- Number of lines through the origin in the support of an even measure on `s • U`
(half the number of positively weighted points in `s • U`). -/
def supportLineCount (s : ℝ) (lam : Measure E4) : ℕ :=
  (shellU.filter (fun u => 0 < lam.real {s • u})).card / 2

/-- Reference regular tetrahedron vertices `{0, e_1, h, h - e_2}` with `h = (1/2,1/2,1/2,1/2)`. -/
def refTetVertices : Finset E4 :=
  let h : E4 := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  {0, stdBasis 0, h, h - stdBasis 1}

/-- The 12 directed edges (nonzero pairwise differences) of the reference regular tetrahedron. -/
def refTetEdges : Finset E4 :=
  ((refTetVertices ×ˢ refTetVertices).filter (fun pq => pq.1 ≠ pq.2)).image
    (fun pq => pq.1 - pq.2)

/-- Uniform probability on the 12 directed edges of a regular tetrahedron of side `s`,
rotated by an orthogonal symmetry `g` of `U`. -/
def tetrahedralMeasure (s : ℝ) (g : E4 ≃ₗᵢ[ℝ] E4) : Measure E4 :=
  (12 : ℝ≥0∞)⁻¹ • ∑ u ∈ refTetEdges, Measure.dirac (s • g u)

/-- Orthogonal symmetries of `ℝ⁴` preserving the shortest shell `U`. -/
def IsShellSymmetry (g : E4 ≃ₗᵢ[ℝ] E4) : Prop :=
  g '' (shellU : Set E4) = (shellU : Set E4)

/-- Normalized optimizing even probability on `U` (`s = 1`, `λ̂ ≥ -1/3`). -/
def IsNormalizedShellOpt (lam : Measure E4) : Prop :=
  IsEvenProb lam ∧ lam (shellU : Set E4)ᶜ = 0 ∧ Admissible (weightOf lam)

/-- Parameter condition `(1)` of Section 5: `β_i ≥ 0`, `∑ β_i = 1`, `β_i = 0 → b_i = 0`,
and `∑_{β_i > 0} b_i² / β_i ≤ 1`. -/
def MissingDirParams (β b : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ β i) ∧ (∑ i : Fin 3, β i = 1) ∧
  (∀ i, β i = 0 → b i = 0) ∧
  (∑ i : Fin 3, if β i = 0 then 0 else (b i) ^ 2 / β i) ≤ 1

/-- The explicit normalized even probability on `U` omitting `e_4` parameterized by `(β, b)`:
axial line `±e_i` (`i ≤ 3`) has total mass `(1 - β_i)/6` split equally, `±e_4` has mass `0`,
and each half-sign `ε/2` has mass `(1 + ∑_{i=1}^3 b_i ε_i ε_4)/24`. -/
def missingDirMeasure (β b : Fin 3 → ℝ) : Measure E4 :=
  (∑ i : Fin 3,
    ENNReal.ofReal ((1 - β i) / 12) •
      (Measure.dirac (stdBasis i.castSucc) + Measure.dirac (-(stdBasis i.castSucc)))) +
  ∑ ε : Fin 4 → Bool,
    ENNReal.ofReal
      ((1 + ∑ i : Fin 3, b i * boolSign (ε i.castSucc) * boolSign (ε 3)) / 24) •
      Measure.dirac (halfSignVec ε)

/-- Representation of a normalized even probability on `U` as a weight function `U → ℝ`
(used to state convex hull membership in `E4 → ℝ`). -/
def shellWeightFn (lam : Measure E4) (u : E4) : ℝ :=
  lam.real {u}

/-! ## 9. Section 6: Arithmetic oscillation of worst-case cost -/

/-- Worst cost `L(r) = H((1+r) e_1) = (3 + cos²(π r) - 4 cos(π r)) / 8` of the symmetric test `H`. -/
def symWorstL (r : ℝ) : ℝ :=
  (3 + Real.cos (Real.pi * r) ^ 2 - 4 * Real.cos (Real.pi * r)) / 8

/-- Distance from `t` to the even integers `2ℤ`. -/
def distEven (t : ℝ) : ℝ :=
  ⨅ n : ℤ, |t - 2 * (n : ℝ)|

/-- Distance from `t` to the odd integers `2ℤ + 1`. -/
def distOdd (t : ℝ) : ℝ :=
  ⨅ n : ℤ, |t - (2 * (n : ℝ) + 1)|

end CheckerboardWeights

namespace CheckerboardWeights.Paper

open Real MeasureTheory Filter Asymptotics
open scoped Classical Topology ENNReal

/-! ## Section 1: Theorem 1 (Finite PSD matrix criterion) -/

/-- **Theorem 1** (Section 1): There is an absolute `N₀` such that for each fixed `N ≥ N₀`:
1. Any translation-bounded unit-gap configuration whose Fourier support on `1 ≤ ‖ξ‖ < √2`
   lies in `E_C` for some accepted `C` is congruent to the checkerboard `D₄`.
2. For each `0 < β < 1`, there exist `a₀, δ₀ > 0` depending only on `N, β` such that any
   translation-bounded configuration `Y` of centered density `1/2` with Fourier support on
   `β < ‖ξ‖ < √2` inside `E_C` for an accepted `C` obeys high-density Gaussian comparison
   for all `0 < a ≤ a₀` after any sitewise displacement `X` of size at most `δ₀`, with
   periodic equality after displacement forcing congruence.
3. For each `0 < β < 1`, there exist `c, K, T₀ > 0` and a compact subannulus `KAnn`
   containing the unit sphere in its interior (all depending only on `N, β`) such that for
   every periodic density-`1/2` presentation `P` and every `a > 0` with `π² / a ≥ T₀`,
   `Δ_T ≥ c (b + S) - K min_{C accepted} η({β < ‖ξ‖ < √2} \ E_C)` (and similarly on `KAnn \ E_C`).

Conditional on the four typed companion inputs `AGInput θ`, `GInput θ`, `HInput`, `MInput`,
where `AGInputFor` also packages three Section 1 / `AG`-extension steps: uniform local bounds
`M₀, M_loc` in `unit_gap_pair_limit`, sequential compactness and regularity transfer in
`unit_gap_compactness`, and bad-cube sequential compactness with discrepancy-to-Fourier transfer
at the end of `discrepancy_tools`. -/
theorem theorem1 {θ : ℝ}
    (hAG : AGInput θ) (hG : GInput θ) (hH : HInput) (hM : MInput) :
    ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
          ∀ Y X : Config, Y.TranslationBounded → Y.HalfDensity →
            (∃ C : Finset E4, Accepted N C ∧ spectrum Y ∩ annulus β ⊆ E_C N C) →
            Config.Displaced Y X δ₀ →
            ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ (c K T₀ β' r' : ℝ),
          0 < c ∧ 0 < K ∧ 0 < T₀ ∧ β < β' ∧ β' < 1 ∧ 1 < r' ∧ r' < √2 ∧
          ∀ a : ℝ, 0 < a → T₀ ≤ scale a →
            ∀ (X : Config) (P : Presentation X), X.HalfDensity →
              (∃ C : Finset E4, Accepted N C) ∧
              ∀ C : Finset E4, Accepted N C →
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real (annulus β \ E_C N C) ≤ delta X a ∧
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real ({ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} \ E_C N C) ≤
                    delta X a) := by
  sorry

/-! ## Section 2: Finite sine-weighted PSD matrix limit and quantitative bound -/

/-- **Section 2 Proposition**:
For any finite positive measure `κ` carried by `{β ≤ ‖ξ‖ ≤ √2}` (`β > 0`):
1. For every `N ≥ 2`, the finite matrix minimum `I_N(κ)` is attained by a feasible PSD matrix
   and satisfies `I(κ) ≤ I_N(κ)`.
2. `I_N(κ) → I(κ)` as `N → ∞`.
3. For every admissible `h = weightOf λ` whose `λ` has finite second moment `V = ∫ ‖x‖² dλ`,
   `I_N(κ) ≤ ∫ h dκ + (3π² / (4 N²)) (1 + 2 V) ‖κ‖` for every `N ≥ 2` (equation `(1)`).
4. If `κ̂_-(x) → 0` as `‖x‖ → ∞`, then `I(κ)` is attained by some admissible `h`, and
   `I(κ) = 0` iff some admissible `h` vanishes everywhere on the topological support of `κ`. -/
theorem section2_proposition (β : ℝ) (hβ : 0 < β) (κ : Measure E4) [IsFiniteMeasure κ]
    (hsupp : κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0) :
    (∀ N : ℕ, 2 ≤ N →
      (∃ M : Matrix (GridIdx N) (GridIdx N) ℝ, FeasibleMat N M ∧ matrixObjective N κ M = costIN N κ) ∧
      costI κ ≤ costIN N κ) ∧
    Tendsto (fun N : ℕ => costIN N κ) atTop (𝓝 (costI κ)) ∧
    (∀ (N : ℕ) (lam : Measure E4), 2 ≤ N → IsEvenProb lam → Admissible (weightOf lam) →
      Integrable (fun x : E4 => ‖x‖ ^ 2) lam →
      costIN N κ ≤ (∫ ξ, weightOf lam ξ ∂κ) +
        (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
          (1 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂lam) * κ.real Set.univ) ∧
    (Tendsto (kappaHatNeg κ) (cocompact E4) (𝓝 0) →
      (∃ lam : Measure E4, IsOptimizer κ lam) ∧
      (costI κ = 0 ↔
        ∃ h : E4 → ℝ, Admissible h ∧
          ∀ ξ : E4, (∀ U : Set E4, IsOpen U → ξ ∈ U → κ U ≠ 0) → h ξ = 0)) := by
  sorry

/-- **Section 2 Quantitative Variant (2)**:
For any `β > 0`, there exists a fixed even probability `ν` with finite second moment `V_ν`,
nonnegative Fourier transform `ν̂ ≥ 0`, and `ν̂` supported in the open ball of radius `β`
(depending ONLY on `β`, not on `κ`, `N`, or `R`) such that for every finite positive measure `κ`
carried by `{β ≤ ‖ξ‖ ≤ √2}`, every `N ≥ 2`, and every `R > 0`,
`0 ≤ I_N(κ) - I(κ) ≤ (3/4) E_R(κ) + (3π² / (4 N²)) (1 + 2 R² + 2 V_ν) ‖κ‖`. -/
theorem section2_quantitative_variant (β : ℝ) (hβ : 0 < β) :
    ∃ ν : Measure E4, IsEvenProb ν ∧ Integrable (fun x : E4 => ‖x‖ ^ 2) ν ∧
      (∀ ξ : E4, 0 ≤ fourierCos ν ξ) ∧
      (∀ ξ : E4, β ≤ ‖ξ‖ → fourierCos ν ξ = 0) ∧
      ∀ (κ : Measure E4) [IsFiniteMeasure κ],
        κ {ξ : E4 | β ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ √2}ᶜ = 0 →
        ∀ (N : ℕ) (R : ℝ), 2 ≤ N → 0 < R →
          0 ≤ costIN N κ - costI κ ∧
          costIN N κ - costI κ ≤
            (3 / 4 : ℝ) * tailError κ R +
              (3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2)) *
                (1 + 2 * R ^ 2 + 2 * ∫ x : E4, ‖x‖ ^ 2 ∂ν) * κ.real Set.univ := by
  sorry

/-! ## Section 3: Theorem 2 (Exact small-radius cost on thickened checkerboard shell) -/

/-- **Theorem 2** (Section 3): For `lawZ ∈ {unitBallProb, unitSphereProb}` (with second
coordinate moment `γ = 1/6` for the ball and `γ = 1/4` for the sphere):
1. For all sufficiently small `r > 0`, there is a unique critical point `s(r)` near `1` of
   `s ↦ M(s e₁) B(r s)` satisfying
   `I(κ_r) = 1/4 + (3/4) M(s(r) e₁) B(r s(r)) = (π² γ / 2) r² + O(r⁴)` and
   `s(r) = 1 - 4 γ r² + O(r⁴)` (equation `(3)`).
2. The uniform probability on `s(r) • U` attains `I(κ_r)`, and every optimizing even
   probability is supported on `s(r) • U`.
3. In particular `γ = 1/6` for the 4-ball (leading coefficient `π² / 12`) and `γ = 1/4` for
   the 3-sphere.
4. For worst-case cost on `{dist(ξ, U) ≤ r}`, `W(r) = (π² / 8) r² + O(r⁴)` (equation `(4)`). -/
theorem theorem2 :
    coordSecondMoment unitBallProb = 1 / 6 ∧
    coordSecondMoment unitSphereProb = 1 / 4 ∧
    (∀ lawZ : Measure E4, lawZ = unitBallProb ∨ lawZ = unitSphereProb →
      ∃ (s : ℝ → ℝ) (r₀ δ : ℝ), 0 < r₀ ∧ 0 < δ ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ →
          |s r - 1| < δ ∧
          deriv (fun t : ℝ => shellM (t • stdBasis 0) * radialB lawZ (r * t)) (s r) = 0 ∧
          (∀ t : ℝ, |t - 1| < δ →
            deriv (fun u : ℝ => shellM (u • stdBasis 0) * radialB lawZ (r * u)) t = 0 →
            t = s r) ∧
          costI (thickenedShell lawZ r) =
            1 / 4 + (3 / 4 : ℝ) * shellM (s r • stdBasis 0) * radialB lawZ (r * s r) ∧
          IsOptimizer (thickenedShell lawZ r) (uniformDilatedShell (s r)) ∧
          (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
            lam ((fun u : E4 => s r • u) '' (shellU : Set E4))ᶜ = 0)) ∧
        (fun r : ℝ =>
          costI (thickenedShell lawZ r) -
            (Real.pi ^ 2 * coordSecondMoment lawZ / 2) * r ^ 2) =O[𝓝[>] (0 : ℝ)]
          (fun r : ℝ => r ^ 4) ∧
        (fun r : ℝ =>
          s r - (1 - 4 * coordSecondMoment lawZ * r ^ 2)) =O[𝓝[>] (0 : ℝ)]
          (fun r : ℝ => r ^ 4)) ∧
    ((fun r : ℝ => worstCost r - (Real.pi ^ 2 / 8) * r ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun r : ℝ => r ^ 4)) := by
  sorry

/-! ## Section 4: Proposition (Fewest directions and tetrahedral 6-line minimizers) -/

/-- **Section 4 Proposition**: For `lawZ ∈ {unitBallProb, unitSphereProb}` and all sufficiently
small `r > 0` (with optimal shell scale `s(r)` from Theorem 2):
1. The possible numbers of lines through the origin in the support of an optimizing even
   probability for `κ_r` are exactly `{6, 9, 10, 11, 12}`.
2. An optimizing even probability has `6` support lines if and only if it is the uniform
   probability on the `12` directed edges of a regular tetrahedron of side `s(r)` up to
   orthogonal symmetries preserving `U`. -/
theorem section4_proposition (lawZ : Measure E4)
    (hlaw : lawZ = unitBallProb ∨ lawZ = unitSphereProb) :
    ∃ (s : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        0 < s r ∧
        (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
          lam ((fun u : E4 => s r • u) '' (shellU : Set E4))ᶜ = 0) ∧
        ({k : ℕ | ∃ lam : Measure E4,
            IsOptimizer (thickenedShell lawZ r) lam ∧ supportLineCount (s r) lam = k} =
          ({6, 9, 10, 11, 12} : Set ℕ)) ∧
        (∀ lam : Measure E4, IsOptimizer (thickenedShell lawZ r) lam →
          (supportLineCount (s r) lam = 6 ↔
            ∃ g : E4 ≃ₗᵢ[ℝ] E4, IsShellSymmetry g ∧ lam = tetrahedralMeasure (s r) g)) := by
  sorry

/-! ## Section 5: Proposition (Classification of minimizers omitting a direction) -/

/-- **Section 5 Proposition**:
1. The normalized even probabilities `λ` on `U` with `λ̂ ≥ -1/3` that omit `e₄` (`λ {e₄} = 0`)
   are precisely the measures `missingDirMeasure β b` with `MissingDirParams β b`.
2. In particular, there exists such an optimizing measure (having `11` support lines) whose
   weight vector is not in the convex hull of the six-line normalized optimizers. -/
theorem section5_proposition :
    (∀ lam : Measure E4,
      (IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0) ↔
        ∃ β b : Fin 3 → ℝ, MissingDirParams β b ∧ lam = missingDirMeasure β b) ∧
    (∃ lam : Measure E4,
      IsNormalizedShellOpt lam ∧ lam {stdBasis 3} = 0 ∧
      supportLineCount 1 lam = 11 ∧
      shellWeightFn lam ∉
        convexHull ℝ {f : E4 → ℝ | ∃ μ : Measure E4,
          IsNormalizedShellOpt μ ∧ supportLineCount 1 μ = 6 ∧ f = shellWeightFn μ}) := by
  sorry

/-! ## Section 6: Theorem 3 (Sharp arithmetic oscillation of worst-case cost) -/

/-- **Theorem 3** (Section 6):
1. For all sufficiently small `r > 0`, the symmetric test `H` has worst cost `L(r)` on
   `{dist(ξ, U) ≤ r}` (`L(r) = H((1+r) e₁) = (3 + cos²(π r) - 4 cos(π r)) / 8`).
2. There exist absolute constants `c, C, r₀ > 0` such that for all `0 < r ≤ r₀`,
   `c r⁶ (1 - dist(1/r, 2ℤ)²) ≤ L(r) - W(r) ≤ C r⁶ dist(1/r, 2ℤ + 1)`.
3. For all sufficiently large odd integers `k`, `W(1/k) = L(1/k)`, and among `0 < r ≤ r₀`,
   `W(r) = L(r)` iff `1/r` is an odd integer.
4. `W(r) = π² r² / 8 + π⁴ r⁴ / 48 + O(r⁶)`, and there is no constant `c₆` such that
   `W(r) = π² r² / 8 + π⁴ r⁴ / 48 + c₆ r⁶ + o(r⁶)` as `r → 0+`. -/
theorem theorem3 :
    (∀ r : ℝ, symWorstL r = shellH ((1 + r) • stdBasis 0)) ∧
    (∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        sSup (shellH '' shellNeighborhood r) = symWorstL r ∧
        c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ symWorstL r - worstCost r ∧
        symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) ∧
        (worstCost r = symWorstL r ↔ ∃ k : ℤ, Odd k ∧ 1 / r = (k : ℝ))) ∧
      (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Odd k →
        worstCost (1 / (k : ℝ)) = symWorstL (1 / (k : ℝ)))) ∧
    ((fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48))
        =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) ∧
    (¬ ∃ c₆ : ℝ,
      (fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 + c₆ * r ^ 6))
        =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) := by
  sorry

/-! ## Section 1 supporting theorems (unconditional): example and clique obstruction -/

/-- **Section 1 Example**: For any orthogonal image `g '' U` of the shortest reciprocal shell,
including in `C` all grid differences within `4/N` of `g '' U` yields an accepted set `C`
for all sufficiently large `N`, and the entire `1/N` neighborhood of `g '' U` lies in `E_C`. -/
theorem section1_accepted_example (g : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ N₁ : ℕ, 10 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      let C : Finset E4 := (diffVN N).filter (fun d => ∃ u ∈ shellU, dist d (g u) ≤ 4 / (N : ℝ))
      Accepted N C ∧
      ∀ u ∈ shellU, ∀ x : E4, dist x (g u) ≤ 1 / (N : ℝ) → x ∈ E_C N C := by
  sorry

/-- **Section 1 Clique Obstruction**: For any `ε > 0`, the open `ε`-neighborhood `A` of the
shortest reciprocal shell `U` fails the finite Gram condition with exact `-1/3` edge entries
(there is a finite subset `B ⊆ ℝ⁴` with no feasible PSD matrix having exact `-1/3` on all
pairs with difference in `A`). -/
theorem section1_clique_obstruction (ε : ℝ) (hε : 0 < ε) :
    let A : Set E4 := {x : E4 | ∃ u ∈ shellU, dist x u < ε}
    ∃ B : Finset E4, ¬ ∃ M : Matrix B B ℝ,
      M.PosSemidef ∧ (∀ p : B, M p p = 1) ∧
      (∀ p q : B, -(1 / 3 : ℝ) ≤ M p q) ∧
      (∀ p q : B, (p : E4) - (q : E4) ∈ A → M p q = -(1 / 3 : ℝ)) := by
  sorry

/-! ## Non-vacuity sanity witnesses -/

/-- Non-vacuity witness: `0 ∈ D₄`, `e₁ ∈ dualD4 \ D4`, `e₁ ∈ shellU`, and `stdBasis 0 ≠ 0`. -/
theorem witness_basic_objects :
    (0 : E4) ∈ D4 ∧ stdBasis 0 ∈ dualMinusD4 ∧ stdBasis 0 ∈ shellU ∧ stdBasis 0 ≠ 0 := by
  sorry

end CheckerboardWeights.Paper
