-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Label2
public import Projected.LabelArc
public import Projected.ProjectGap
public import Projected.Induction

/-!
# Product tests and Gram–Schmidt coordinates in any rank
Version 1.00. Part V, Section 1. The physical lattice is indexed by integer
coordinates in the dual basis. Frequency coordinates use the given basis.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line
open scoped InnerProductSpace

set_option autoImplicit false

namespace Rank
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def cons {V : Type*} (x : V) (v : Fin n → V) : Fin (n+1) → V := Fin.cons x v

@[simp] theorem cons_zero {V : Type*} (x : V) (v : Fin n → V) : cons x v 0 = x := rfl
@[simp] theorem cons_succ {V : Type*} (x : V) (v : Fin n → V) (i : Fin n) :
    cons x v i.succ = v i := rfl

def split (n : ℕ) : (ℤ × (Fin n → ℤ)) ≃ (Fin (n+1) → ℤ) where
  toFun z := cons z.1 z.2
  invFun k := (k 0,fun i => k i.succ)
  left_inv _ := rfl
  right_inv k := by funext i; cases i using Fin.cases <;> rfl

def coeff (v x : E) : ℝ := ⟪v,x⟫_ℝ / ‖v‖^2
def proj (v x : E) := x - coeff v x • v
def drop (b : Fin (n+1) → E) (i : Fin n) := proj (b 0) (b i.succ)

/-- Squared Gram–Schmidt lengths in the given order, all positive. -/
def Steps : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → Prop
  | 0, _, _ => True
  | n+1, b, d => b 0 ≠ 0 ∧ d 0 = ‖b 0‖^2 ∧ Steps n (drop b) (fun i => d i.succ)

def vector (b : Fin n → E) (x : Fin n → ℝ) (k : Fin n → ℤ) : E :=
  ∑ i, (x i - (k i : ℝ)) • b i

def Near (b : Fin n → E) (R : ℝ) (x : Fin n → ℝ) : Prop := ∃ k, ‖vector b x k‖^2 < R

def Gap (b : Fin n → E) (R : ℝ) (A : (Fin n → ℤ) → ℂ) : Prop :=
  ∀ f : Fin n → Test, (∀ i, HasCompactSupport (f i)) →
    (∀ x, (∀ i, x i ∈ tsupport (f i)) → Near b R x) →
      HasSum (fun k : Fin n → ℤ => A k * ∏ i, atInt (f i) (k i)) 0

def Mode (s : Fin n → ℝ) (k : Fin n → ℤ) := ∏ i, freq (s i) (k i : ℂ)

def Canonical (s : Fin n → ℝ) : Prop := ∀ i, s i ∈ Set.Ico (0:ℝ) 1

def Character (A : (Fin n → ℤ) → ℂ) : Prop :=
  ∃ s, Canonical s ∧ ∀ k, A k = A 0 * Mode s k

end Rank

end Projected
