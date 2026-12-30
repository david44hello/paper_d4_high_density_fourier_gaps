-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PairBasis
public import Projected.Planar

/-!
# Horizontal reciprocal lattices
Version 1.00. Both generators and frequencies live in the ambient Euclidean space.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

/-- The reciprocal lattice of a horizontal two-frame in its horizontal plane. -/
def planeDual (a b : Pair) : Set E4 :=
  {y | horizontal a y ∧ ∀ k, ∃ m : ℤ, ⟪y,b k⟫_ℝ = (m:ℝ)}

/-- The frame is independent in the specified plane. -/
def InPlane (a b : Pair) : Prop :=
  LinearIndependent ℝ b ∧ ∀ k, horizontal a (b k)

def hcoords (u : Pair) (x : E4) : Fin 2 → ℝ := fun k => ⟪u k,x⟫_ℝ

def planeMatrix (u b : Pair) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => ⟪u i,b j⟫_ℝ)

/-- Coordinates in the reciprocal basis enumerate the occurrences in the direct coset. -/
def Enumerates (X : Config) (S : Set X.Site) (p : E4) (d : Pair) : Prop :=
  ∃ e : Label ≃ S, ∀ z,
    ⟪d 0, X.pos (e z).val - p⟫_ℝ = (z.1:ℝ) ∧
    ⟪d 1, X.pos (e z).val - p⟫_ℝ = (z.2:ℝ)

end Projected
