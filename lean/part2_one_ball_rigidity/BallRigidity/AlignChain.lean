-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.LatticeChain
public import BallRigidity.BootstrapData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

/-- Double the allowed separation at each step while keeping the tracking
radius fixed. Only the comparison centered at the midpoint needs enlargement. -/
private theorem chain_tracks_dyadic (L : ℝ) (hL : 1 ≤ L) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Config} {n x y : E4} {d R a : ℝ} {g h : E4 ≃ᵢ E4},
      64 ≤ R → 0 < a → C*a ≤ 1 → MatchesFrom X n d R a →
      d ≤ ⟪x,n⟫_ℝ → d ≤ ⟪y,n⟫_ℝ → dist x y ≤ L*R →
      dist x y ≤ (2:ℝ)^k * (R/2) →
      Fits X g x R a → Fits X h y R a → Tracks g h x (L*R) (C*a) := by
  induction k with
  | zero =>
    obtain ⟨C, hC, hfit⟩ := fit_far (2*L) (by linarith)
    refine ⟨C, hC, ?_⟩
    intro X n x y d R a g h hR ha hCa _hm _hx _hy _hxy hk hg hh
    simp only [pow_zero, one_mul] at hk
    have ha1 : a ≤ 1 := (le_mul_of_one_le_left ha.le hC).trans hCa
    have hg' := fit_restrict hg (y := x) (r := R/2)
      (by rw [dist_self]; linarith) le_rfl
    have hh' := fit_restrict hh (y := x) (r := R/2)
      (by linarith) le_rfl
    have ht := hfit (by linarith : 16 ≤ R/2) ha ha1 hg' hh'
    rw [show 2*L*(R/2) = L*R by ring] at ht
    exact ht
  | succ k ih =>
    obtain ⟨C, hC, hstep⟩ := ih
    refine ⟨10*C, by linarith, ?_⟩
    intro X n x y d R a g h hR ha hsmall hm hx hy hxy hk hg hh
    rw [mul_assoc (10:ℝ) C a] at hsmall ⊢
    have hCa : C*a ≤ 1 := by linarith only [hsmall]
    have hr : 4 ≤ L*R :=
      (show 4 ≤ R by linarith only [hR]).trans
        (le_mul_of_one_le_left (by linarith only [hR]) hL)
    rw [pow_succ', mul_assoc] at hk
    let z := (1/2:ℝ) • (x+y)
    have hz : d ≤ ⟪z,n⟫_ℝ := by
      unfold z
      rw [real_inner_smul_left, inner_add_left]
      linarith only [hx, hy]
    have hxz : dist x z = (1/2:ℝ) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show x-z = (1/2:ℝ) • (x-y) by unfold z; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hzy : dist z y = (1/2:ℝ) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show z-y = (1/2:ℝ) • (x-y) by unfold z; module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    obtain ⟨f, hf⟩ := hm z hz
    have hgf : Tracks g f x (L*R) (C*a) :=
      hstep hR ha hCa hm hx hz
        (by linarith only [hxz, hxy, hr])
        (by linarith only [hxz, hk]) hg hf
    have hfh : Tracks f h z (L*R) (C*a) :=
      hstep hR ha hCa hm hz hy
        (by linarith only [hzy, hxy, hr])
        (by linarith only [hzy, hk]) hf hh
    intro u hu
    obtain ⟨v, hv⟩ := hgf u hu
    have hvz : dist (f v.val) z < 2*(L*R) := by
      linarith only [hr, hCa, hxy, hxz, hu, hv,
        dist_comm (g u.val) (f v.val),
        dist_triangle (f v.val) (g u.val) z,
        dist_triangle (g u.val) x z]
    obtain ⟨w, hw⟩ := hfh.twice hr v hvz
    exact ⟨w, by
      linarith only [hv, hw, dist_triangle (g u.val) (f v.val) (h w.val)]⟩

/-- Fitted lattices with centers in the matching half-space track one
another uniformly over any fixed multiple of the fitting radius. -/
theorem chain_tracks (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Config} {n x y : E4} {d R a : ℝ} {g h : E4 ≃ᵢ E4},
      64 ≤ R → 0 < a → C*a ≤ 1 → MatchesFrom X n d R a →
      d ≤ ⟪x,n⟫_ℝ → d ≤ ⟪y,n⟫_ℝ → dist x y ≤ L*R →
      Fits X g x R a → Fits X h y R a → Tracks g h x (L*R) (C*a) := by
  have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge : ∀ᶠ k : ℕ in atTop, 2*L ≤ (2:ℝ)^k :=
    hpow.eventually (eventually_ge_atTop (2*L))
  obtain ⟨k, hk⟩ := hlarge.exists
  obtain ⟨C, hC, hchain⟩ := chain_tracks_dyadic L hL k
  refine ⟨C, hC, ?_⟩
  intro X n x y d R a g h hR ha hCa hm hx hy hxy hg hh
  have hbound : L*R ≤ (2:ℝ)^k * (R/2) := by
    calc
      L*R = (2*L)*(R/2) := by ring
      _ ≤ (2:ℝ)^k * (R/2) :=
        mul_le_mul_of_nonneg_right hk (by linarith only [hR])
  exact hchain hR ha hCa hm hx hy hxy (hxy.trans hbound) hg hh

end BallRigidity
