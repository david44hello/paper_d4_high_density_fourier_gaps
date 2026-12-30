-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Defs

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
/-! # The checkerboard, Gaussian energy and lattice cells -/
@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Classical

/-- Embed an integer 4-tuple into `ℝ⁴`. -/
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The 24 roots `R = {v ∈ D₄ : |v|² = 2}`. -/
def D4Roots : Set E4 := {v | v ∈ D4 ∧ ‖v‖ ^ 2 = 2}

/-- Even-sum integer vectors in the box `[-B, B]⁴`. -/
def d4IntBox (B : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun z => (∑ i : Fin 4, z i) % 2 = 0

/-- The finite shell `{v ∈ D₄ : |v|² = 2m}` as a `Finset E4`. -/
def d4Shell (m : ℕ) : Finset E4 :=
  ((d4IntBox m).filter fun z => ∑ i : Fin 4, z i ^ 2 = (2 * m : ℤ)).image intVec

/-! ## Periodic configurations -/

/-- `P` is a periodic set with full-rank lattice basis `b` and finite motif `F` of distinct
representatives modulo the lattice. -/
def IsPeriodicWith (P : Set E4) (b : Fin 4 → E4) (F : Finset E4) : Prop :=
  LinearIndependent ℝ b ∧
    F.Nonempty ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ n : Fin 4 → ℤ, x + latticeShift b n = y → x = y ∧ n = 0) ∧
    P = {x | ∃ f ∈ F, ∃ n : Fin 4 → ℤ, x = f + latticeShift b n}

/-- Standard basis of `D₄`: `(1,1,0,0), (1,-1,0,0), (0,1,1,0), (0,0,1,1)` (covolume 2). -/
def d4BasisVec (i : Fin 4) : E4 :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, -1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1, 1, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 0, 1, 1]

/-- The reference fundamental parallelepiped of `D₄` (volume `2`). -/
def d4FundDomain : Set E4 := latticeFundDomain d4BasisVec

end D4GaussianOptimality
