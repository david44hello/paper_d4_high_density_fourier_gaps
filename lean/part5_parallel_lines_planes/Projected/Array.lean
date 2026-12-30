-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.PlaneCompact

/-!
# Arrays of planar fibers on parallel rows
Version 1.00. The first index bounds the absolute height. Each live label counts a separate occurrence of a row.
-/
@[expose] public section
noncomputable section
namespace Projected.RowArray
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

abbrev Index := ℕ × ℕ
abbrev Entry := Bool × ℝ × ℝ × (ℤ → E4 × Pair)
abbrev Family := Index → Entry
def live (F : Family) (i : Index) : Prop := (F i).1 = true
abbrev Live (F : Family) := {i : Index // live F i}
def height (F : Family) (i : Index) := (F i).2.1
def offset (F : Family) (i : Index) := (F i).2.2.1
def point (F : Family) (i : Index) (m : ℤ) := ((F i).2.2.2 m).1
def basis (F : Family) (i : Index) (m : ℤ) := ((F i).2.2.2 m).2
def site (F : Family) (i : Index) (m : ℤ) (z : Label) :=
  point F i m + shift₂ (basis F i m) z

def Represents (F : Family) (X : Config) : Prop :=
  ∃ e : Live F × ℤ × Label ≃ X.Site, ∀ i m z,
    X.pos (e (i,m,z)) = site F i.val m z

structure Valid (N : ℕ → ℕ) (C δ d : ℝ) (a : Pair) (F : Family) : Prop where
  ortho : Orthonormal ℝ a
  δpos : 0 < δ
  dpos : 0 < d
  rank : ∀ i, live F i → i.2 < N i.1
  high : ∀ i, live F i → |height F i| ≤ (i.1 : ℝ)
  low : ∀ i, live F i → (i.1 : ℝ) ≤ |height F i| + 1
  shift : ∀ i, live F i → |offset F i| ≤ d
  across : ∀ i, live F i → ∀ m : ℤ,
    ⟪a 0, point F i m⟫_ℝ = d*(m:ℝ) + offset F i
  along : ∀ i, live F i → ∀ m : ℤ, ⟪a 1, point F i m⟫_ℝ = height F i
  hor : ∀ i, live F i → ∀ m k, horizontal a (basis F i m k)
  covol : ∀ i, live F i → ∀ m, area (basis F i m) = 2*δ
  near : ∀ i, live F i → ∀ m : ℤ,
    ‖point F i m‖ ≤ |height F i| + d * |(m:ℝ)| + d + |C|

def Bounded (C D : ℝ) (K : Index → ℤ → ℝ) (F : Family) : Prop :=
  ∀ i, |height F i| ≤ (i.1 : ℝ) ∧ |offset F i| ≤ D ∧
    ∀ m : ℤ, ‖point F i m‖ ≤ (i.1:ℝ) + D * |(m:ℝ)| + D + |C| ∧
      ‖basis F i m‖ ≤ K i m

theorem Valid.indep {N C δ d a F} (h : Valid N C δ d a F) {i : Index} (hi : live F i)
    (m : ℤ) : LinearIndependent ℝ (basis F i m) :=
  area_pos_iff.mp (by rw [h.covol i hi m]; exact mul_pos two_pos h.δpos)

end Projected.RowArray
