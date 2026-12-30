-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Foundation
public import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Sites and reciprocal vectors under vague convergence
Version 1.00. Approximate arbitrary pairs of limit sites and pass integral pairings to the limit.
-/

@[expose] public section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

private theorem finite_sites_near (X : Config) (z : E4) (r : ℝ) :
    {i : X.Site | dist (X.pos i) z < r}.Finite := by
  simp only [dist_eq_norm, sub_eq_add_neg]
  exact (X.translate (-z)).finite r

/-- Every ball about a limit site eventually contains a site of each approximant. -/
theorem eventually_site_near {X : ℕ → Config} {Z : Config}
    (hv : Config.Vague X Z) (i : Z.Site) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ k : (X n).Site, dist ((X n).pos k) (Z.pos i) < r := by
  let b : ContDiffBump (Z.pos i) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : Summable (fun k : Z.Site => b (Z.pos k)) := by
    apply summable_of_hasFiniteSupport
    refine (finite_sites_near Z (Z.pos i) r).subset fun k hk => ?_
    exact lt_of_not_ge fun h => hk (b.zero_of_le_dist h)
  have hp : 0 < ∑' k : Z.Site, b (Z.pos k) :=
    hs.tsum_pos (fun _ => b.nonneg) i (b.pos_of_mem_ball (Metric.mem_ball_self hr))
  filter_upwards [(hv b b.continuous b.hasCompactSupport).eventually (lt_mem_nhds hp)]
    with n hn
  by_contra! h
  have hz (k : (X n).Site) : b ((X n).pos k) = 0 := b.zero_of_le_dist (h k)
  exact hn.ne' (by simp only [hz, tsum_zero])

/-- The approximating positions are required to be sites only eventually, since
some initial configurations may be empty. Choose a closest site in the unit ball. -/
theorem exists_site_tendsto {X : ℕ → Config} {Z : Config}
    (hv : Config.Vague X Z) (i : Z.Site) :
    ∃ x : ℕ → E4, Tendsto x atTop (𝓝 (Z.pos i)) ∧
      ∀ᶠ n in atTop, x n ∈ Set.range (X n).pos := by
  let S (n : ℕ) := {k : (X n).Site | dist ((X n).pos k) (Z.pos i) < 1}
  have nearest (n : ℕ) (hne : (S n).Nonempty) :
      ∃ x : E4, x ∈ Set.range (X n).pos ∧
        ∀ k ∈ S n, dist x (Z.pos i) ≤ dist ((X n).pos k) (Z.pos i) := by
    obtain ⟨k, _, hk⟩ := Set.exists_min_image (S n) (fun k => dist ((X n).pos k) (Z.pos i))
      (finite_sites_near (X n) (Z.pos i) 1) hne
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  choose! x hx hmin using nearest
  refine ⟨x, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [eventually_site_near hv i (lt_min hε zero_lt_one)] with n hn
    obtain ⟨k, hk⟩ := hn
    have hmem : k ∈ S n := (lt_min_iff.mp hk).2
    exact (hmin n ⟨k, hmem⟩ k hmem).trans_lt (lt_min_iff.mp hk).1
  · filter_upwards [eventually_site_near hv i zero_lt_one] with n hn
    exact hx n hn

/-- Both positions converge along the original sequence, with witnesses in
the same approximant. No separation or injectivity assumption is needed. -/
theorem exists_site_pair_tendsto {X : ℕ → Config} {Z : Config}
    (hv : Config.Vague X Z) (i j : Z.Site) :
    ∃ x y : ℕ → E4, Tendsto x atTop (𝓝 (Z.pos i)) ∧ Tendsto y atTop (𝓝 (Z.pos j)) ∧
      ∀ᶠ n in atTop, ∃ a b : (X n).Site, (X n).pos a = x n ∧ (X n).pos b = y n := by
  obtain ⟨x, hx, hxi⟩ := exists_site_tendsto hv i
  obtain ⟨y, hy, hyj⟩ := exists_site_tendsto hv j
  refine ⟨x, y, hx, hy, ?_⟩
  filter_upwards [hxi, hyj] with n hn hm
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hm
  exact ⟨a, b, ha, hb⟩

/-- Integral pairings with all site differences persist in the vague limit. -/
theorem reciprocal_closed {X : ℕ → FourierGaps.Config} {Z : FourierGaps.Config}
    (hv : FourierGaps.Config.Vague X Z) {v : ℕ → D4GaussianOptimality.E4}
    {w : D4GaussianOptimality.E4} (hw : Filter.Tendsto v Filter.atTop (𝓝 w))
    (ha : ∀ᶠ n in Filter.atTop, ∀ i j,
      ∃ m : ℤ, ⟪v n, (X n).pos i - (X n).pos j⟫_ℝ = (m : ℝ))
    (i j : Z.Site) : ∃ m : ℤ, ⟪w, Z.pos i - Z.pos j⟫_ℝ = (m : ℝ) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_site_pair_tendsto hv i j
  have hmem : ⟪w, Z.pos i - Z.pos j⟫_ℝ ∈ Set.range ((↑) : ℤ → ℝ) := by
    refine Real.isClosed_range_intCast.mem_of_tendsto (hw.inner (𝕜 := ℝ) (hx.sub hy)) ?_
    filter_upwards [ha, hxy] with n hn hsites
    obtain ⟨a, b, hax, hby⟩ := hsites
    obtain ⟨m, hm⟩ := hn a b
    rw [hax, hby] at hm
    exact ⟨m, hm.symm⟩
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, hm.symm⟩

end Projected
