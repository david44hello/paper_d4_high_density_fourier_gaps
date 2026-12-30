-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Definitions
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Matrix Classical SchwartzMap InnerProductSpace ENNReal

/-- A stretch along a root and the reciprocal compression in the three
orthogonal directions. Q0Mat rotates that root onto the first coordinate. -/
def stretch (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then t^3 else t⁻¹) * Q0Mat

def dualStretch (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (t^3)⁻¹ else t)

def longRoot : E4 := intVec ![1, 1, 0, 0]

def DualGap (F : Matrix (Fin 4) (Fin 4) ℝ) (δ : ℝ) : Prop :=
  ∀ v : D4, (v : E4) ≠ 0 →
    1 - δ ≤ ‖(1 / Real.sqrt 2 : ℝ) • (F⁻¹)ᵀ.toEuclideanLin (Q0Mat.toEuclideanLin (v : E4))‖

end BallRigidity
