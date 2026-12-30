-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Coordinates
public import Projected.Horizontal
public import Projected.PlanePoisson

/-!
# Poisson summation on a horizontal coset
Version 1.00. Translate the integer labels so any chosen occurrence supplies the phase.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a b u : Pair}

/-- The two horizontal coordinates of an ambient point, as a Euclidean vector. -/
def asPlane (u : Pair) (x : E4) : E₂ := WithLp.toLp 2 (hcoords u x)

theorem asPlane_add_shift₂ (u b : Pair) (x : E4) (n : Label) :
    asPlane u (x + shift₂ b n) =
      asPlane u x + (planeMatrix u b).toEuclideanLin (planeInt n) := by
  have hadd : hcoords u (x + shift₂ b n) = hcoords u x + hcoords u (shift₂ b n) :=
    funext fun k => inner_add_right (u k) x (shift₂ b n)
  rw [asPlane, hadd, hcoords_shift₂]
  rfl

/-- Recenter the original enumeration at a site without changing the lattice basis. -/
theorem Coset.equiv_at (hS : Coset X S a b) (i : S) :
    ∃ e : Label ≃ S, ∀ n, X.pos (e n).val = X.pos i.val + shift₂ b n := by
  obtain ⟨p, e, he⟩ := hS.2.2
  obtain ⟨w, rfl⟩ := e.surjective i
  refine ⟨(Equiv.addLeft w).trans e, fun n => ?_⟩
  change X.pos (e (w + n)).val = X.pos (e w).val + shift₂ b n
  rw [he, he]
  simp only [shift₂, Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
  abel

/-- Poisson summation with the phase at any chosen site. The identity holds for
all Schwartz tests, including the compactly supported tests used to isolate an atom. -/
theorem hasSum_cosetPoisson (hS : Coset X S a b) (hu : Axes a u)
    (ha : LinearIndependent ℝ a) (i : S) (g h : Test) :
    HasSum (fun j : S => planarValue u g h (X.pos j.val))
      ((↑((area b)⁻¹) : ℂ) * ∑' m : Label,
        g (planeDualPoint (planeMatrix u b) m 0) * h (planeDualPoint (planeMatrix u b) m 1) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪asPlane u (X.pos i.val), planeDualPoint (planeMatrix u b) m⟫_ℝ : ℂ))) := by
  obtain ⟨e, he⟩ := hS.equiv_at i
  have hM := hu.det_planeMatrix_ne_zero ha (b := b) ⟨hS.1, hS.2.1⟩
  have hs := hasSum_planePoisson (planeMatrix u b) hM (asPlane u (X.pos i.val)) g h
  rw [hu.abs_det_planeMatrix ha hS.2.1] at hs
  apply e.hasSum_iff.mp
  refine hs.congr_fun fun n => ?_
  rw [Function.comp_apply, he, ← asPlane_add_shift₂]
  rfl

end Projected
