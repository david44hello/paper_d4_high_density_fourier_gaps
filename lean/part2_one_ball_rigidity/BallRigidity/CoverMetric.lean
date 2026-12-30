-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Proofs.MatchedCharts
public import FourierGaps.Reference
public import BallRigidity.Glue

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem delaunay_anchor_bound {z v : E4} {t : Fin 3}
    (hz : z ∈ delaunayCell v t) : ‖v‖ ≤ ‖z‖ + 2 := by
  have hzc : dist z (v + orbitCenter t) ≤ 1 :=
    Metric.mem_closedBall.mp (delaunayCell_subset_closedBall v t hz)
  have hcv : dist (v + orbitCenter t) v = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact cellCenter0_norm_eq_one (orbitCellIdx t)
  have hv := dist_triangle (0 : E4) z v
  simp only [dist_zero_left] at hv
  linarith only [hv, dist_triangle z (v + orbitCenter t) v, hzc, hcv]

/-- A uniform Lipschitz bound on the preimages of the Delaunay cells
extends to the whole space. -/
theorem global_lip (p f : E4 → E4) (hp : Continuous p) (hf : Continuous f)
    {C : ℝ} (h : ∀ v ∈ D4, ∀ t : Fin 3, ∀ x y : E4, p x ∈ delaunayCell v t →
      p y ∈ delaunayCell v t → ‖f x - f y‖ ≤ C * ‖x-y‖) :
    ∀ x y : E4, ‖f x - f y‖ ≤ C * ‖x-y‖ := by
  intro x y
  let γ : ℝ → E4 := fun u => x + u • (y - x)
  have hγ : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by
    dsimp only [γ]
    rw [one_smul]
    abel
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := p ∘ γ) (hp.comp hγ).continuousOn
  let V : Finset D4 := checkerboard.window (R + 3)
  let A : Finset (D4 × Fin 3) := V ×ˢ (Finset.univ : Finset (Fin 3))
  let s : D4 × Fin 3 → Set ℝ := fun i =>
    (p ∘ γ) ⁻¹' delaunayCell i.1.val i.2
  have hc : ∀ i ∈ A, IsClosed (s i) := by
    intro i _
    have hclosed : IsClosed (delaunayCell i.1.val i.2) :=
      isClosed_le (by fun_prop) continuous_const
    exact hclosed.preimage (hp.comp hγ)
  have hu : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ i ∈ A, u ∈ s i := by
    intro u hu
    obtain ⟨v, hv, t, ht⟩ := delaunayCell_cover (p (γ u))
    have hbound : ‖p (γ u)‖ ≤ R := hR u hu
    let w : D4 := ⟨v, hv⟩
    have hw : w ∈ V := by
      apply (Config.mem_window (X := checkerboard) (i := w) (r := R + 3)).mpr
      change ‖v‖ < R + 3
      linarith only [hbound, delaunay_anchor_bound ht]
    exact ⟨(w, t), Finset.mem_product.mpr ⟨hw, Finset.mem_univ t⟩, ht⟩
  have hglue : dist (f (γ 0)) (f (γ 1)) ≤ C * ‖x - y‖ := by
    refine glue_lipschitz A s hc hu (f ∘ γ) (hf.comp hγ) (C * ‖x - y‖) ?_
    intro i _ a ha b hb hab
    have hstep := h i.1.val i.1.property i.2 (γ a) (γ b) ha hb
    have hlen : ‖γ a - γ b‖ = (b - a) * ‖x - y‖ := by
      rw [norm_sub_rev (γ a) (γ b)]
      dsimp only [γ]
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hab), norm_sub_rev y x]
    rw [hlen, mul_comm (b - a) ‖x - y‖, ← mul_assoc] at hstep
    rw [dist_eq_norm]
    exact hstep
  simpa only [hγ0, hγ1, dist_eq_norm] using hglue

end BallRigidity
