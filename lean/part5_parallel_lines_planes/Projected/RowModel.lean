-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.PairBasis

/-!
# A common row model for the two comparisons
Version 1.00. Labels are (column, row). Each row carries its own reciprocal horizontal step.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace

structure Rows (X : Config) where
  a : Pair
  p : E4
  f : X.Site → Label
  t : ℤ → ℝ
  q : ℤ → ℝ
  b : ℝ
  ortho : Orthonormal ℝ a
  bpos : 0 < b
  ble : b ≤ 1
  low : ∀ j, 24/25 ≤ q j
  high : ∀ j, q j ≤ b
  first : ∀ i, ⟪a 0,X.pos i - p⟫_ℝ = ((f i).1:ℝ)/q (f i).2 + t (f i).2
  second : ∀ i, ⟪a 1,X.pos i - p⟫_ℝ = b * ((f i).2:ℝ)

namespace Rows
variable {X : Config} (G : Rows X)
def fiber (m j : ℤ) : Set X.Site := {i | G.f i = (m,j)}
def row (j : ℤ) : Set X.Site := {i | (G.f i).2 = j}
def radiusSq (j : ℤ) := 1 - (G.q j)^2/4 - 1/(4*G.b^2)
def density (j : ℤ) := G.b/(2*G.q j)

theorem qpos (j : ℤ) : 0 < G.q j := lt_of_lt_of_le (by norm_num) (G.low j)
theorem density_pos (j : ℤ) : 0 < G.density j := div_pos G.bpos (mul_pos two_pos (G.qpos j))

def Region (j : ℤ) (l r g h : Test) : Prop :=
  ∀ s ∈ tsupport l, ∀ t ∈ tsupport r, ∀ x ∈ tsupport g, ∀ y ∈ tsupport h,
    (G.q j*s)^2 + (t/G.b)^2 + x^2 + y^2 < 1

def TestIdentity : Prop :=
  ∀ (j : ℤ) (u : Pair), Axes G.a u → ∀ (p : E4) (l r g h : Test),
    HasCompactSupport l → HasCompactSupport r → HasCompactSupport g → HasCompactSupport h →
    G.Region j l r g h → r 0 = 1 → (∀ n : ℤ, atInt r n = if n=j then 1 else 0) →
    HasSum (fun i : G.row j => atInt l (G.f i.val).1 * planarValue u g h (X.pos i.val - p))
      ((G.density j : ℂ) * l 0 * g 0 * h 0)

end Rows
end Projected
