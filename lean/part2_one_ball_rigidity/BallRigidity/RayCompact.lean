-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Ray
public import BallRigidity.RigidCompact
public import BallRigidity.TrackLimit

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Choose representatives of the rigid copies with bounded translation.
The choice does not change their sets of points. -/
theorem bounded_representative {X : Config} {x : E4} {R a : ℝ} {g : E4 ≃ᵢ E4}
    (hf : Fits X g x R a) : ∃ h : E4 ≃ᵢ E4, ‖h (0:E4)‖ ≤ 1 ∧ Fits X h x R a := by
  obtain ⟨h, hb, hg, hh⟩ := normalize_motion g
  refine ⟨h, hb, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu⟩ := hf.1 i hi
    obtain ⟨v, hv⟩ := hg u
    exact ⟨v, hv ▸ hu⟩
  · intro v hv
    obtain ⟨u, hu⟩ := hh v
    rw [hu] at hv ⊢
    exact hf.2 u hv

theorem choose_rays {X : Config} {n : E4} (hv : ‖n‖ = 1)
    {A : ℝ} (h : ∀ᶠ k : ℕ in atTop,
      MatchesFrom X n (A*spatial k) (spatial k) (tolerance k)) :
    ∃ g : ℕ → E4 → E4 ≃ᵢ E4, (∀ k x, ‖g k x 0‖ ≤ 1) ∧ ∀ᶠ k in atTop,
      ∀ x, Fits X (g k x) (depthCenter n A k x) (spatial k) (tolerance k) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  have hfit (k : ℕ) (x : E4) : ∃ g : E4 ≃ᵢ E4, ‖g 0‖ ≤ 1 ∧
      (K ≤ k → Fits X g (depthCenter n A k x) (spatial k) (tolerance k)) := by
    by_cases hk : K ≤ k
    · obtain ⟨g, hg⟩ := hK k hk _ (center_depth hv A k x)
      obtain ⟨q, hq, hf⟩ := bounded_representative hg
      exact ⟨q, hq, fun _ => hf⟩
    · exact ⟨IsometryEquiv.refl E4, by change ‖(0:E4)‖ ≤ 1; simp, fun hh => (hk hh).elim⟩
  choose g hb hg using hfit
  exact ⟨g, hb, eventually_atTop.mpr ⟨K, fun k hk x => hg k x hk⟩⟩

theorem Paired.join {g h u : E4 ≃ᵢ E4} {x : E4} {R r s a b : ℝ}
    (hg : Paired g h x R a) (hu : Paired h u x s b)
    (hr : r ≤ R) (hs : r ≤ s) (ha : r + a ≤ s) (hb : r + b ≤ R) :
    Paired g u x r (a+b) := by
  constructor
  · intro v hv
    obtain ⟨w, hw⟩ := hg.1 v (hv.trans_le hr)
    obtain ⟨z, hz⟩ := hu.1 w (by
      linarith [dist_triangle (h w.val) (g v.val) x, dist_comm (h w.val) (g v.val)])
    exact ⟨z, (dist_triangle _ _ _).trans (add_le_add hw hz)⟩
  · intro v hv
    obtain ⟨w, hw⟩ := hu.2 v (hv.trans_le hs)
    obtain ⟨z, hz⟩ := hg.2 w (by
      linarith [dist_triangle (h w.val) (u v.val) x, dist_comm (h w.val) (u v.val)])
    exact ⟨z, (dist_triangle _ _ _).trans ((add_le_add hw hz).trans_eq (add_comm b a))⟩

end BallRigidity
