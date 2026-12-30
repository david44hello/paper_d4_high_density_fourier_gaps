-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Non-Vacuous Witnesses and Definition-Agreement Theorems
Version 1.00. Verifies that all core predicates in `Defs.lean` are satisfied by concrete
non-degenerate examples (the checkerboard lattice `D₄`) and that `ConfigD.fourierSupport`
agrees with Mathlib's `Distribution.dsupport` for tempered distributions.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- `0 ∈ D₄`. -/
theorem zero_mem_D4 : (0 : E4) ∈ D4 :=
  ⟨0, fun _ => by simp, by simp⟩

/-- `D₄` is rigid (via identity isometry and identity equivalence). -/
theorem checkerboard_rigid : checkerboard.Rigid :=
  ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩

/-- `D₄` is non-empty and its standard basis `e₀, e₁, e₂` gives a rank-3 lattice of covolume `1`
whose dual contains the orthogonal projection of `D₄`. -/
theorem checkerboard_projectedToDualLattice :
    ProjectedToDualLattice checkerboard
      ![EuclideanSpace.single 0 (1 : ℝ),
        EuclideanSpace.single 1 (1 : ℝ),
        EuclideanSpace.single 2 (1 : ℝ)] := by
  let v : Fin 3 → E4 :=
    ![EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 (1 : ℝ),
      EuclideanSpace.single 2 (1 : ℝ)]
  have horth : ∀ i j : Fin 3, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, EuclideanSpace.inner_single_left]
  refine ⟨?_, ?_, 0, ?_⟩
  · refine Orthonormal.linearIndependent ?_
    rw [orthonormal_iff_ite]
    exact horth
  · have hM : (Matrix.of fun i j : Fin 3 => ⟪v i, v j⟫_ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [horth i j, Matrix.one_apply]
    rw [hM, Matrix.det_one, Real.sqrt_one]
  · intro x k
    obtain ⟨z, hz, _⟩ := x.property
    fin_cases k
    · refine ⟨z 0, ?_⟩
      change ⟪(x.val : E4) - 0, v 0⟫_ℝ = (z 0 : ℝ)
      rw [sub_zero]
      simpa [v, EuclideanSpace.inner_single_right] using hz 0
    · refine ⟨z 1, ?_⟩
      change ⟪(x.val : E4) - 0, v 1⟫_ℝ = (z 1 : ℝ)
      rw [sub_zero]
      simpa [v, EuclideanSpace.inner_single_right] using hz 1
    · refine ⟨z 2, ?_⟩
      change ⟪(x.val : E4) - 0, v 2⟫_ℝ = (z 2 : ℝ)
      rw [sub_zero]
      simpa [v, EuclideanSpace.inner_single_right] using hz 2

/-- The empty center set is always an allowed `SpacedCenterSet β ∅`, showing the infimum defining
`annularResidue` is taken over a nonempty set. -/
theorem spacedCenterSet_empty (β : ℝ) : SpacedCenterSet β ∅ :=
  ⟨by simp, by simp⟩

/-- When `S = ∅`, every annular mode contributes to `annularMassOutside β ε ∅` (infinite distance). -/
theorem annularMassOutside_empty_eq {X : Config} (P : Presentation X) (β ε : ℝ) :
    P.annularMassOutside β ε ∅ =
      ∑' ξ : {ξ : P.modes // ξ.val ∈ openAnnulus β}, ‖P.amplitude ξ.val.val‖ ^ 2 := by
  unfold Presentation.annularMassOutside
  let e : {ξ : P.modes // ξ.val ∈ openAnnulus β ∧ ∀ p ∈ (∅ : Finset E4), ε < dist ξ.val p} ≃
      {ξ : P.modes // ξ.val ∈ openAnnulus β} :=
    { toFun := fun x => ⟨x.1, x.2.1⟩
      invFun := fun x => ⟨x.1, x.2, by simp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.tsum_eq e (fun x => ‖P.amplitude x.val.val‖ ^ 2)

/-- Agreement of `ConfigD.fourierSupport` with Mathlib's `Distribution.dsupport`:
whenever a tempered distribution `T : 𝓢'(E n, ℂ)` represents `X` via
`T f = ∑' i, f (X.pos i)`, its distributional Fourier support `Distribution.dsupport (𝓕 T)`
coincides set-theoretically with `X.fourierSupport`. -/
theorem fourierSupport_eq_dsupport {n : ℕ} (X : ConfigD n) (T : 𝓢'(E n, ℂ))
    (hT : ∀ f : 𝓢(E n, ℂ), T f = ∑' i : X.Site, f (X.pos i)) :
    X.fourierSupport = Distribution.dsupport ((𝓕 T : 𝓢'(E n, ℂ)) : 𝓢(E n, ℂ) → ℂ) := by
  ext ξ
  rw [Distribution.mem_dsupport_iff_forall_exists_ne]
  constructor
  · intro hξ U hξU hU
    obtain ⟨f, _, hsupp, hne⟩ := hξ U hU hξU
    refine ⟨f, hsupp, ?_⟩
    simpa [TemperedDistribution.fourier_apply, hT (𝓕 f)] using hne
  · intro hξ U hU hξU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ξ hξU
    let V := Metric.ball ξ (r / 2)
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hξV : ξ ∈ V := Metric.mem_ball_self (half_pos hr)
    obtain ⟨f, hsuppV, hne⟩ := hξ V hξV hV_open
    have hclosed : closure V ⊆ U := by
      refine (Metric.closure_ball_subset_closedBall).trans ?_
      exact (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hcompact : HasCompactSupport (f : E n → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall ξ (r / 2))
        (isClosed_tsupport _) (hsuppV.trans Metric.ball_subset_closedBall)
    refine ⟨f, hcompact, hsuppV.trans (subset_closure.trans hclosed), ?_⟩
    simpa [TemperedDistribution.fourier_apply, hT (𝓕 f)] using hne

end AnnularFourierD4
