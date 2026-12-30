-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Projected.PlaneLimit

/-!
# Tests of the planar fibers
Version 1.00. Two orthonormal horizontal axes may be chosen anew for each test.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierTransform
open scoped InnerProductSpace SchwartzMap

/-- Two orthonormal horizontal axes perpendicular to the transverse plane. -/
def Axes (a u : Pair) : Prop :=
  Orthonormal ℝ u ∧ ∀ i, horizontal a (u i)

/-- Transverse labels relative to a common origin. -/
def Coordinates (X : Config) (a : Pair) (p : E4) (f : X.Site → Label) : Prop :=
  ∀ i, ⟪a 0, X.pos i - p⟫_ℝ = ((f i).1 : ℝ) ∧ ⟪a 1, X.pos i - p⟫_ℝ = ((f i).2 : ℝ)

def InDisk (g h : Test) (M : ℝ) : Prop :=
  ∀ s ∈ tsupport g, ∀ t ∈ tsupport h, s^2 + t^2 < M

def planarValue (u : Pair) (g h : Test) (x : E4) : ℂ :=
  (𝓕 g) ⟪u 0,x⟫_ℝ * (𝓕 h) ⟪u 1,x⟫_ℝ

/-- The squared radius is M. A horizontal translation is permitted independently
in each test, so that a chosen site can be made the origin. -/
def DiskGap (X : Config) (S : Set X.Site) (a : Pair) (q M : ℝ) : Prop :=
  ∀ u : Pair, Axes a u → ∀ p : E4, ∀ g h : Test,
    HasCompactSupport g → HasCompactSupport h → InDisk g h M →
    HasSum (fun i : S => planarValue u g h (X.pos i.val - p)) ((q:ℂ) * g 0 * h 0)

/-- Every occupied plane spans its horizontal plane affinely. -/
def FullFiber (X : Config) (S : Set X.Site) (a : Pair) : Prop :=
  ∀ v : E4, horizontal a v → v ≠ 0 → ∃ i j : S, ⟪v, X.pos i.val - X.pos j.val⟫_ℝ ≠ 0

def planeRadiusSq (a : Pair) := 1 - 1 / (2 * (1 + Real.sqrt (1 - area a ^ 2)))

end Projected
