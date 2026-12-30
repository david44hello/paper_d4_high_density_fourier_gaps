-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Weights

/-!
# A rational Gram certificate for the cyclic weight

For an active interval of width `w = 99/100`, the constant to remove
from each entry is `1/(4w) = 25/99`. The remaining matrix is a positive
combination of cyclic autocorrelations and the all-ones matrix.

The integer profile has sum zero. Its autocorrelation and the five other
dilates give six even functions with sum zero. The coefficients below
solve the linear equations for the six nonconstant terms, with a common
denominator shared by the constant term.
-/

@[expose] public section
noncomputable section

namespace Annular.Tent

open Matrix
open scoped ComplexOrder

/-- Twenty times the cyclic weight, in order of increasing residue. -/
def heights (d : ZMod 13) : ℤ :=
  ![20, 0, 0, 12, 0, 3, 8, 8, 3, 0, 12, 0, 0] d

/-- The height at an integral displacement. -/
def height (z : ℤ) : ℝ := (heights z : ℝ) / 20

theorem height_zero : height 0 = 1 := by
  have h : heights 0 = 20 := by decide
  norm_num [height, h]

theorem height_neg (z : ℤ) : height (-z) = height z := by
  have h : ∀ d, heights (-d) = heights d := by decide
  simp [height, h]

theorem height_bounds (z : ℤ) : height z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ d, 0 ≤ heights d ∧ heights d ≤ 20 := by decide
  have h' : 0 ≤ (heights z : ℝ) ∧ (heights z : ℝ) ≤ 20 := by
    exact_mod_cast h z
  unfold height
  constructor <;> linarith

theorem height_vanishes (z : ℤ)
    (hz : z % 13 ∈ ([1, 2, 4, 9, 11, 12] : List ℤ)) : height z = 0 := by
  have h : ∀ d : ZMod 13, (d.val : ℤ) ∈ ([1, 2, 4, 9, 11, 12] : List ℤ) →
      heights d = 0 := by decide
  have hd : heights z = 0 := h _ (by rw [ZMod.val_intCast]; exact hz)
  simp [height, hd]

/-- All six nonconstant Gram summands use dilates of the same vector. -/
def profile (d : ZMod 13) : ℤ :=
  ![2, 2, 1, 0, -1, -1, -2, -2, -1, -1, 0, 1, 2] d

def correlation (d : ZMod 13) : ℤ := ∑ k : ZMod 13, profile (d + k) * profile k

def correlationValues (x : ZMod 13) : ℤ :=
  ![26, 22, 14, 3, -9, -19, -24, -24, -19, -9, 3, 14, 22] x

theorem correlation_table : ∀ x, correlation x = correlationValues x := by decide

def coefficient (i : Fin 6) : ℕ :=
  ![7715092, 34345553, 5945467, 135662197, 100336478, 3509033] i

def dilate (i : Fin 6) (x : ZMod 13) : ZMod 13 := (i.val + 1 : ZMod 13) * x

/-- The certificate is checked in integers after clearing denominators. -/
theorem certificate (d : ZMod 13) :
    10018522800 * (99 * heights d - 500) =
      1980 * (13233480 + ∑ i : Fin 6, (coefficient i : ℤ) * correlation (dilate i d)) := by
  simp_rw [correlation_table]
  revert d
  decide

variable {ι : Type}

theorem outer_psd (u : ι → ℝ) :
    (Matrix.of fun i j => u i * u j).PosSemidef := by
  simpa only [star_trivial, vecMulVec] using posSemidef_vecMulVec_self_star u

/-- Translating the summation variable turns each correlation into a Gram entry. -/
theorem correlation_psd (u : ι → ZMod 13) :
    (Matrix.of fun i j => (correlation (u i - u j) : ℝ)).PosSemidef := by
  let G := fun k : ZMod 13 => Matrix.of fun i j =>
    (profile (u i + k) : ℝ) * (profile (u j + k) : ℝ)
  have h : (Matrix.of fun i j => (correlation (u i - u j) : ℝ)) = ∑ k, G k := by
    ext i j
    rw [Matrix.of_apply, correlation, ← Equiv.sum_comp (Equiv.addLeft (u j))]
    simp [G, Matrix.sum_apply, ← add_assoc]
  rw [h]
  exact Matrix.posSemidef_sum _ fun k _ => outer_psd (fun i => profile (u i + k))

theorem height_decomposition (z : ℤ) :
    height z - 25 / 99 =
      (1 / 10018522800 : ℝ) * (13233480 +
        ∑ i : Fin 6, (coefficient i : ℝ) * (correlation (dilate i z) : ℝ)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (certificate z)
  push_cast at h
  unfold height
  linarith only [h]

/-- Removing the required constant still leaves a positive semidefinite kernel. -/
theorem height_psd (u : ι → ℤ) :
    (Matrix.of fun i j => height (u i - u j) - 25 / 99).PosSemidef := by
  let G (k : Fin 6) := Matrix.of fun i j =>
    (correlation (dilate k (u i) - dilate k (u j)) : ℝ)
  let J := Matrix.of fun _ _ : ι => (1 : ℝ)
  have hJ : J.PosSemidef := by
    simpa only [one_mul] using outer_psd (fun _ : ι => (1 : ℝ))
  have hG : ∀ k, (G k).PosSemidef :=
    fun k => correlation_psd (fun i => dilate k (u i))
  have h : (Matrix.of fun i j => height (u i - u j) - 25 / 99) =
      (1 / 10018522800 : ℝ) • ((13233480 : ℝ) • J +
        ∑ k, (coefficient k : ℝ) • G k) := by
    ext i j
    simp [height_decomposition, J, G, dilate, mul_sub, Matrix.sum_apply]
  rw [h]
  refine (Matrix.PosSemidef.add (hJ.smul (by norm_num : (0 : ℝ) ≤ 13233480))
    (Matrix.posSemidef_sum _ fun k _ => (hG k).smul ?_)).smul ?_
  all_goals positivity

end Annular.Tent
