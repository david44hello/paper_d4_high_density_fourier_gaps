-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData
public import FourierGaps.Grid
public import FourierGaps.RootOrbit

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Real linear combinations of inward phase differences and the
direction of their first order term, with its sign reversed. -/
inductive ConeForm (n : E4) : E4 → (E4 → ℂ) → Prop
  | zero : ConeForm n 0 (fun _ => 0)
  | atom (v : E4) (hf : frequency v) (hi : ⟪v,n⟫_ℝ < 0) :
      ConeForm n (-v) (fun u => 1 - phase v u)
  | add {w z : E4} {B C : E4 → ℂ} : ConeForm n w B → ConeForm n z C →
      ConeForm n (w+z) (fun u => B u + C u)
  | smul (r : ℝ) {w : E4} {B : E4 → ℂ} : ConeForm n w B →
      ConeForm n (r • w) (fun u => (r : ℂ) * B u)

def phaseCost (v u : E4) := 1 - (phase v u).re
theorem cost_nonneg (v u : E4) : 0 ≤ phaseCost v u :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (phase_norm v u))

theorem grid_axes (i : Fin 4) : frequency (gridBasis i) ∧ frequency (-gridBasis i) ∧
    ∀ x : E4, ⟪gridBasis i,x⟫_ℝ = x i := by
  have hinner (x : E4) : ⟪gridBasis i, x⟫_ℝ = x i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [gridBasis, Matrix.one_apply]
    · intro j _ hji
      simp [gridBasis, Matrix.one_apply, hji]
    · simp
  have hright (x : E4) : ⟪x, gridBasis i⟫_ℝ = x i := by
    rw [real_inner_comm, hinner]
  have hf : frequency (gridBasis i) := by
    constructor
    · have hn : ‖gridBasis i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner]
        simp [gridBasis, Matrix.one_apply]
      rw [← Real.sqrt_sq (norm_nonneg (gridBasis i)), hn, Real.sqrt_one]
    · intro x
      obtain ⟨z, hz, _⟩ := x.property
      exact ⟨z i, (hinner x.val).trans (hz i)⟩
  have hneg : frequency (-gridBasis i) := by
    refine ⟨(norm_neg (gridBasis i)).trans hf.1, ?_⟩
    intro x
    obtain ⟨n, hn⟩ := hf.2 x
    refine ⟨-n, ?_⟩
    rw [inner_neg_left, hn, Int.cast_neg]
  exact ⟨hf,hneg,hinner⟩

def halfVec (s : Fin 4 → ℝ) : E4 :=
  WithLp.toLp 2 (fun i => s i / 2)

theorem halfVec_inner (x : E4) (s : Fin 4 → ℝ) :
    ⟪x, halfVec s⟫_ℝ = (1/2 : ℝ) * ∑ i, s i * x i := by
  have hv (i : Fin 4) : halfVec s i = s i / 2 := rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv i]
  ring

-- Changing coordinate signs preserves the even sum defining D₄.
theorem halfVec_frequency (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : frequency (halfVec s) := by
  have hv (i : Fin 4) : halfVec s i = s i / 2 := rfl
  constructor
  · have hsq (i : Fin 4) : ‖halfVec s i‖ ^ 2 = 1 / 4 := by
      rw [Real.norm_eq_abs, sq_abs, hv i]
      rcases hs i with hi | hi <;> rw [hi] <;> ring
    have hn : ‖halfVec s‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [hsq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (halfVec s)), hn, Real.sqrt_one]
  · intro x
    obtain ⟨z, hz, ⟨n, hn⟩⟩ :=
      signedPerm_mem_D4 (Equiv.refl (Fin 4)) s hs x.val x.property
    have hcoord (i : Fin 4) : s i * x.val i = (z i : ℝ) := hz i
    have hsum : (∑ i, s i * x.val i) = ∑ i, (z i : ℝ) :=
      Finset.sum_congr rfl fun i _ => hcoord i
    refine ⟨n, ?_⟩
    rw [real_inner_comm, halfVec_inner, hsum, ← Int.cast_sum, hn, Int.cast_add]
    ring



def flipZeros (n v : E4) : E4 :=
  WithLp.toLp 2 (fun i => if n i = 0 then -v i else v i)

def baseSign (n : E4) (i : Fin 4) : ℝ := if 0 < n i then -1 else 1
def turnSign (n : E4) (j : Fin 4) (i : Fin 4) : ℝ :=
  if i = j ∧ n i = 0 then -1 else baseSign n i

def axisDir (n : E4) (i : Fin 4) : E4 :=
  if n i = 0 then halfVec (baseSign n) else baseSign n i • gridBasis i

def phaseFamily (n : E4) : Finset E4 :=
  insert (halfVec (baseSign n))
    ((Finset.univ.image (axisDir n)) ∪
     (Finset.univ.image (fun j => halfVec (turnSign n j))))

def positiveLift (n w : E4) : Prop :=
  ∃ B : E4 → ℂ, ConeForm n w B ∧ ∀ u, 0 ≤ (B u).re

end BallRigidity
