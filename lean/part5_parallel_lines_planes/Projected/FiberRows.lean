-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Coordinates
public import Projected.GridBounds
public import Projected.Axes
public import Projected.CosetLimit

/-!
# A shifted row grid in one horizontal fiber
Version 1.00. Each fiber may have its own axes, step and offsets. Labels are (column, row).
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace

structure FiberRows (X : Config) (S : Set X.Site) (a : Pair) (q M : ℝ) where
  u : Pair
  α : ℝ
  k : ℝ
  t : ℤ → ℝ
  τ : ℝ
  e : Label ≃ S
  axes : Axes a u
  pos : 0 < α
  kpos : 0 < k
  density : α * k = q
  low : M ≤ k^2
  high : k^2 ≤ 4*M
  first : ∀ i j : ℤ, ⟪u 0, X.pos (e (i,j)).val⟫_ℝ = t j + (i:ℝ)/α
  second : ∀ i j : ℤ, ⟪u 1, X.pos (e (i,j)).val⟫_ℝ = τ + (j:ℝ)/k

def Flat (X : Config) (S : Set X.Site) (a : Pair) : Prop :=
  ∀ i j : S, horizontal a (X.pos i.val - X.pos j.val)

structure DiskData (q M : ℝ) : Prop where
  pos : 0 < q
  low : 1/2 ≤ M
  high : M ≤ 2/3
  density : q^2 ≤ M/2

namespace FiberRows
variable {X : Config} {S : Set X.Site} {a : Pair} {q M : ℝ} (G : FiberRows X S a q M)
def phase (j : ℤ) := verticalPhase G.α (G.t j)
def normal := G.k • G.u 1
def along := G.α • G.u 0
end FiberRows

end Projected
