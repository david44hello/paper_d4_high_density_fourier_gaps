-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.MatchGeometry

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Reflection through a lattice vertex preserves the lattice. -/
def reflectLabel (v w : D4) : D4 :=
  ⟨v.val + v.val - w.val, d4_sub_mem (d4_add_mem v.property v.property) w.property⟩

theorem reflect_image (g : E4 ≃ᵢ E4) (v w : D4) :
    g (reflectLabel v w).val = g v.val + g v.val - g w.val := by
  have h := map_sub g.toRealLinearIsometryEquiv (v.val + v.val) w.val
  rw [map_add] at h
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply] at h
  change g (v.val+v.val-w.val) = _
  rw [← sub_add_cancel (g (v.val+v.val-w.val)) (g 0), h]
  abel

/-- Extrapolate an approximate matching to a larger ball. Round the
midpoint of the desired vertex and the center, then use two reflections. -/
theorem Tracks.extend {g h : E4 ≃ᵢ E4} {x : E4} {R η : ℝ}
    (ht : Tracks g h x R η) (hR : 4 ≤ R) :
    Tracks g h x (3*R/2) (3*η) := by
  intro u hu
  let m := (1/2 : ℝ) • (g u.val+x)
  obtain ⟨v, hv⟩ := lattice_round g m
  have hm : dist m x = (1/2 : ℝ)*dist (g u.val) x := by
    rw [dist_eq_norm, dist_eq_norm, show m-x = (1/2:ℝ) • (g u.val-x) by unfold m; module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hvR : dist (g v.val) x < R := by linarith [dist_triangle (g v.val) m x]
  let w := reflectLabel v u
  have hw : dist (g w.val) x ≤ 2 := by
    have he : g w.val - x = (2:ℝ) • (g v.val - m) := by
      rw [show g w.val = _ from reflect_image g v u]
      unfold m
      module
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [dist_eq_norm] at hv
    linarith
  obtain ⟨v', hv'⟩ := ht v hvR
  obtain ⟨w', hw'⟩ := ht w (by linarith)
  refine ⟨reflectLabel v' w', ?_⟩
  have he : g u.val - h (reflectLabel v' w').val =
      (2:ℝ) • (g v.val - h v'.val) - (g w.val - h w'.val) := by
    rw [reflect_image h, show g w.val = _ from reflect_image g v u]
    module
  rw [dist_eq_norm, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [dist_eq_norm] at hv' hw'
  linarith

theorem Tracks.twice {g h : E4 ≃ᵢ E4} {x : E4} {R η : ℝ}
    (ht : Tracks g h x R η) (hR : 4 ≤ R) :
    Tracks g h x (2*R) (9*η) := by
  intro u hu
  obtain ⟨v, hv⟩ := ((ht.extend hR).extend (by linarith)) u (by linarith)
  exact ⟨v, by linarith⟩

end BallRigidity
