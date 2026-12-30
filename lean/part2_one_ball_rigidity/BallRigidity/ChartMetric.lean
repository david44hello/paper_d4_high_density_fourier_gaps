-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.ZeroChart
public import BallRigidity.CellMean
public import BallRigidity.CellShape
public import BallRigidity.CoverMetric
public import BallRigidity.CellDist

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Each coned cross-polytope has almost isometric interpolation, with
linear dependence on the squared distance tolerance. -/
theorem cell_metric {e η : ℝ} {P : Set E4} (ch : ConcreteChart e η P)
    {f : E4 → E4} (hmap : ch.map = interpD4 f) (he : 0 ≤ e) (he' : e ≤ 1/50000)
    {v : E4} (hv : v ∈ D4) (t : Fin 3) {x y : E4}
    (hx : x ∈ delaunayCell v t) (hy : y ∈ delaunayCell v t) :
    |‖ch.map x - ch.map y‖ - ‖x-y‖| ≤ 336 * e * ‖x-y‖ := by
  obtain ⟨O, p, hfit⟩ := cell_shape ch he he' hv t
  rw [chart_interp ch f hmap hv t hx, chart_interp ch f hmap hv t hy]
  exact cell_dist _ v t he O (cell_mean_fit _ v t he O p hfit) x y

/-- Apply the same finite-cover estimate to the straight segment in
the domain and to the preimage of the straight segment in the range. -/
theorem chart_metric {e η : ℝ} {P : Set E4} (ch : ConcreteChart e η P)
    {f : E4 → E4} (hmap : ch.map = interpD4 f) (hs : Function.Surjective ch.map)
    (he : 0 ≤ e) (he' : e ≤ 1/50000) (x y : E4) :
    |‖ch.map x - ch.map y‖ - ‖x-y‖| ≤ 336 * e * ‖x-y‖ := by
  have hinj : Function.Injective ch.map := by
    intro a b hab
    have h := ch.inv_lip a b
    rw [hab, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  let E := Equiv.ofBijective ch.map ⟨hinj, hs⟩
  have hE (z : E4) : ch.map (E.symm z) = z := E.apply_symm_apply z
  have hE' (z : E4) : E.symm (ch.map z) = z := E.symm_apply_apply z
  have hinv : Continuous E.symm := by
    apply LipschitzWith.continuous (K := 2)
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have h := ch.inv_lip (E.symm a) (E.symm b)
    rw [hE, hE] at h
    rw [dist_eq_norm, dist_eq_norm]
    norm_num
    linarith [norm_nonneg (a-b)]
  have hpos : 0 < 1-336*e := by linarith
  have hu := global_lip id ch.map continuous_id ch.lip.continuous (C := 1+336*e)
    (fun _ hv t _ _ hx hy => by
      simp only [id_eq] at hx hy
      linarith [(abs_le.mp (cell_metric ch hmap he he' hv t hx hy)).2]) x y
  have hl := global_lip E.symm E.symm hinv hinv (C := (1-336*e)⁻¹)
    (fun v hv t u w hx hy => by
      have h := (abs_le.mp (cell_metric ch hmap he he' hv t hx hy)).1
      rw [hE, hE] at h
      rw [le_inv_mul_iff₀ hpos]
      linarith) (ch.map x) (ch.map y)
  rw [hE', hE', le_inv_mul_iff₀ hpos] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BallRigidity
