-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Statements

/-!
# Auxiliary kernels and Gaussian-energy classes
Version 1.10. The public statement definitions are collected in Statements.
-/

@[expose] public section
noncomputable section
namespace D4GaussianOptimality
open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology Classical

/-- Half-open fundamental parallelepiped `{∑ t_i b_i : 0 ≤ t_i < 1}` of a basis `b`. -/
def latticeFundDomain (b : Fin 4 → E4) : Set E4 :=
  {x | ∃ t : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ t i ∧ t i < 1) ∧ x = ∑ i : Fin 4, t i • b i}

/-- Fixed cutoff parameter `δ = 1 / 6400` for the inner bump `ψ`. -/
def deltaBump : ℝ := 1 / 6400

/-- Smooth bump `χ` on `ℝ` valued in `[0, 1]`, equal to `1` on `[1 - 1/64, 1 + 1/64]` and
supported in `|s - 1| < 1/32`. -/
def chiBump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 64
  rOut := 1 / 32
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth cutoff `χ(s) ∈ [0, 1]`. -/
def chiCut (s : ℝ) : ℝ := chiBump s

/-- Smooth bump on `ℝ` equal to `1` on `[-3/2, 3/2]` and `0` on `|s| ≥ 7/4`. -/
def bumpInf : ContDiffBump (0 : ℝ) where
  rIn := 3 / 2
  rOut := 7 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth outer cutoff `χ_∞(s) = 1 - bumpInf s`, zero on `[-3/2, 3/2]` and `1` for `|s| ≥ 7/4`. -/
def chiInf (s : ℝ) : ℝ := 1 - bumpInf s

/-- Smooth inner bump `ψ` on `ℝ` valued in `[0, 1]`, equal to `1` on `[0, 1 - δ]` and
`0` for `s ≥ 1 - δ/2`. -/
def psiBump : ContDiffBump (0 : ℝ) where
  rIn := 1 - deltaBump
  rOut := 1 - deltaBump / 2
  rIn_pos := by norm_num [deltaBump]
  rIn_lt_rOut := by norm_num [deltaBump]

/-- Smooth inner bump `ψ(s) ∈ [0, 1]`. -/
def psiCut (s : ℝ) : ℝ := psiBump s

/-- Uniform upper bound constant for the outer `hInf` shifted second moment sum. -/
def B_inf_const : ℝ :=
  12 * ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)

/-- Fixed amplitude `M > 0` for the inner bump `M * ψ` (large enough for both Q.2 and Q.3). -/
def M_aux : ℝ := max 20 ((30000 + B_inf_const + 1) * (10 : ℝ) ^ 9)

/-- Fixed threshold `T₀ ≥ 200` for the asymptotic small-`a` regime (`T = π² / a ≥ T₀`). -/
def T₀ : ℝ :=
  max (max 200 (8 * (10 + M_aux) / deltaBump ^ 2)) (100000 * (B_inf_const + 1))

/-- Local quadratic-contact part `h_T^0(s) = χ(s) (T⁻¹ - (s - 1) + 8 (s - 1)²)`. -/
def h0 (T s : ℝ) : ℝ :=
  chiCut s * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2)

/-- Outer Gaussian-tail part `χ_∞(s) * exp (T * (1 - s)) / T`. -/
def hInf (T s : ℝ) : ℝ :=
  chiInf s * (Real.exp (T * (1 - s)) / T)

/-- Auxiliary Fourier profile `h_T(s) = h_T^0(s) + χ_∞(s) g_T(s) + M ψ(s)`. -/
def hAux (T s : ℝ) : ℝ :=
  h0 T s + hInf T s + M_aux * psiCut s

/-- Auxiliary kernel `f_*(x) = ∫ ξ, h_T(‖ξ‖²) cos(2π ⟨x, ξ⟩) dξ` (even, real-valued). -/
def fStar (T : ℝ) (x : E4) : ℝ :=
  ∫ ξ : E4, hAux T (‖ξ‖ ^ 2) * Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ)

end D4GaussianOptimality

namespace FourierGaps

open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

namespace Config

def Displaced (X Y : Config) (ε : ℝ) : Prop :=
  ∃ e : X.Site ≃ Y.Site, ∀ i, dist (X.pos i) (Y.pos (e i)) ≤ ε

/-- Vague convergence of the counting measures, tested on real continuous functions. -/
def Vague (X : ℕ → Config) (Y : Config) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, f (Y.pos i)))

end Config

def GapLimits (C : ℕ → Set Config) : Prop :=
  ∀ (n : ℕ → ℕ) (X : ℕ → Config) (t : ℕ → E4) (Y : Config),
    Tendsto n atTop atTop → (∀ j, X j ∈ C (n j)) →
    Config.Vague (fun j => (X j).translate (t j)) Y →
    Y.TranslationBounded → Y.UnitGap → Y.Rigid

/-- Theorem 2. The unit gap is imposed only on the limiting counting measure. -/
def GapReduction : Prop :=
  ∀ C : ℕ → Set Config, (∀ n, ∀ X ∈ C n, X.HalfDensity) → GapLimits C →
    ∃ (n₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ n ≥ n₀, ∀ X ∈ C n,
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a

abbrev Frame := Fin 3 → E4

def shift (b : Frame) (n : Fin 3 → ℤ) : E4 := ∑ i, (n i : ℝ) • b i

def covol (b : Frame) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 3 => ⟪b i, b j⟫_ℝ))

/-- Parallel layers with an independent origin and basis for each label. -/
def Layers (X : Config) (u : ℝ) : Prop :=
  ∃ (I : Type) (p : I → E4) (b : I → Frame) (e : I × (Fin 3 → ℤ) ≃ X.Site),
    (∀ i, LinearIndependent ℝ (b i) ∧ covol (b i) = 2 * u) ∧
    (∀ i j, Submodule.span ℝ (Set.range (b i)) = Submodule.span ℝ (Set.range (b j))) ∧
    ∀ i n, X.pos (e (i, n)) = p i + shift (b i) n

/-- A disjoint union of labelled orbits of a single rank-three period lattice.
The orbit index type need not be finite. -/
def ThreePeriods (X : Config) (u : ℝ) : Prop :=
  ∃ (I : Type) (p : I → E4) (b : Frame) (e : I × (Fin 3 → ℤ) ≃ X.Site),
    LinearIndependent ℝ b ∧ covol b = 2 * u ∧
    ∀ i n, X.pos (e (i, n)) = p i + shift b n

def Proposition3 : Prop :=
  ∀ (Y : Config) (u : ℝ), 0 < u → u < 2 → Layers Y u →
    Y.TranslationBounded → Y.UnitGap → Y.Rigid

def Proposition4 : Prop :=
  ∀ (Y : Config) (u : ℝ), 2 ≤ u → u ≤ Real.sqrt 6 → ThreePeriods Y u →
    Y.TranslationBounded → Y.UnitGap → Y.Rigid

def layerClass (U : ℝ) : Set Config :=
  {X | X.HalfDensity ∧ ∃ u : ℝ, 0 < u ∧ u ≤ U ∧ Layers X u}

def periods (σ : ℝ) : Set Config :=
  {X | X.HalfDensity ∧ ∃ u : ℝ, 0 < u ∧ 2 * u ≤ 2 * Real.sqrt 6 + σ ∧ ThreePeriods X u}

def Stable (A : Set Config) : Prop :=
  ∃ a₀ ε : ℝ, 0 < a₀ ∧ 0 < ε ∧ ∀ X ∈ A, ∀ Y : Config, X.Displaced Y ε →
    ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a

/-- Theorem 1. The first two constants may depend on U. The second margin is absolute. -/
def HighDensity : Prop :=
  (∀ U : ℝ, 0 < U → U < 2 → Stable (layerClass U)) ∧
  ∃ σ : ℝ, 0 < σ ∧ Stable (periods σ)

/-- Periodic row average including self interaction. -/
def Presentation.rows {X : Config} (P : Presentation X) (f : E4 → ℝ) : ℝ :=
  (P.size : ℝ)⁻¹ * ∑ i, ∑' j : X.Site, f (X.pos j - P.motif i)

def originCube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The two ends of a pair may lie on opposite sides of the matching boundary. -/
def Config.Good (X : Config) (θ : ℝ) : Prop :=
  ∃ (g : E4 ≃ᵢ E4) (A : Set X.Site) (B : Set D4) (e : A ≃ B),
    (∀ i, Metric.infDist (X.pos i) originCube ≤ 20 → i ∈ A) ∧
    (∀ v : D4, Metric.infDist (g (v : E4)) originCube ≤ 20 → v ∈ B) ∧
    ∀ i : A, dist (X.pos i.val) (g (e i).val.val) < θ

def Config.population (X : Config) : ℕ := {i | X.pos i ∈ originCube}.ncard

def Config.defect (X : Config) (θ : ℝ) : ℝ :=
  if X.Good θ then 0 else 1 + (X.population : ℝ) ^ 2

/-- At a good site the first 24 other occurrences constitute the star.
The supremum handles distance ties independently of the labelling. -/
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

def Presentation.signedExcess {X : Config} (P : Presentation X) (T : ℝ) : ℝ :=
  P.rows (fStar T) - ∑' v : D4, fStar T (v : E4)

/-- The signed energy lemma (4) including its separate equality assertion. -/
def SignedEstimate : Prop :=
  ∃ θ c C T₁ : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧ T₀ ≤ T₁ ∧
    ∀ T ≥ T₁, ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      c * P.strain θ - C * P.badMass θ ≤ P.signedExcess T ∧
      (P.badMass θ = 0 → P.strain θ = 0 → X.Rigid)

end FourierGaps
