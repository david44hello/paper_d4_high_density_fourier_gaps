-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Planar
public import Projected.Site
public import FourierGaps.PeriodLimit

/-!
# Limits of short periods and grid normals on one fiber
Version 1.00. Local counts separate periods from zero. Full affine span
prevents the spacing of a grid from tending to infinity.
-/

@[expose] public section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

variable {X : ℕ → Config} {Z : Config} {a : ℕ → Pair} {A : Pair}
  {v : ℕ → E4} {w : E4} {r : ℕ → ℝ} {D B : ℝ}

private theorem bounded_vector_subseq (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ n, ‖v n‖ ≤ B + r n) :
    ∃ (s : ℕ → ℕ) (w : E4), StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 w) ∧ ‖w‖ ≤ B := by
  have hm : ∀ᶠ n in atTop, v n ∈ Metric.closedBall (0 : E4) (B + 1) := by
    filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hb n).trans (add_le_add_right hn.le _)
  obtain ⟨w, _, s, hs, hw⟩ :=
    (isCompact_closedBall (0 : E4) (B + 1)).tendsto_subseq' hm.frequently
  refine ⟨s, w, hs, hw, ?_⟩
  have hB := (hr.comp hs.tendsto_atTop).const_add B
  rw [add_zero] at hB
  exact le_of_tendsto_of_tendsto hw.norm hB (Eventually.of_forall fun n => hb (s n))

/-- Horizontality persists as both the transverse pair and the vector vary. -/
theorem horizontal_limit (ha : Tendsto a atTop (𝓝 A)) (hw : Tendsto v atTop (𝓝 w))
    (hh : ∀ n, horizontal (a n) (v n)) : horizontal A w := by
  intro k
  exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_pi_nhds.mp ha k).inner (𝕜 := ℝ) hw)
    tendsto_const_nhds (Eventually.of_forall fun n => hh n k)

/-- A short period survives vague convergence to a nonempty fiber, with the
permutation acting on occurrences even when positions coincide. -/
theorem short_period_limit (hv : Config.Vague X Z) (hz : Nonempty Z.Site)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, v n ≠ 0) (hb : ∀ n, ‖v n‖ ≤ D + r n)
    (hp : ∀ n, IsPeriod (X n) (v n)) :
    ∃ (s : ℕ → ℕ) (w : E4), StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 w) ∧
      w ≠ 0 ∧ ‖w‖ ≤ D ∧ IsPeriod Z w := by
  obtain ⟨s, w, hs, hw, hD⟩ := bounded_vector_subseq hr hb
  have hvs := hv.comp hs.tendsto_atTop
  obtain ⟨_, _, hwin⟩ := hvs.eventually_site hz
  obtain ⟨δ, hδ, hsep⟩ := uniform_period_separation hvs hwin
  have hl : δ ≤ ‖w‖ :=
    ge_of_tendsto hw.norm (hsep.mono fun n h => h _ (hp (s n)) (hn (s n)))
  exact ⟨s, w, hs, hw, norm_pos_iff.mp (hδ.trans_le hl), hD,
    period_of_limits _ _ _ hvs (hvs.limit_shift hw fun n => hp (s n))⟩

/-- The short period can be taken horizontal in the limiting plane. -/
theorem horizontal_period_limit (hv : Config.Vague X Z) (hz : Nonempty Z.Site)
    (ha : Tendsto a atTop (𝓝 A)) (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n, v n ≠ 0) (hb : ∀ n, ‖v n‖ ≤ D + r n)
    (hh : ∀ n, horizontal (a n) (v n)) (hp : ∀ n, IsPeriod (X n) (v n)) :
    ∃ (s : ℕ → ℕ) (w : E4), StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 w) ∧
      horizontal A w ∧ w ≠ 0 ∧ ‖w‖ ≤ D ∧ IsPeriod Z w := by
  obtain ⟨s, w, hs, hw, hn', hD, hp'⟩ := short_period_limit hv hz hr hn hb hp
  exact ⟨s, w, hs, hw, horizontal_limit (ha.comp hs.tendsto_atTop) hw (fun n => hh (s n)),
    hn', hD, hp'⟩

/-- If the normals shrink to zero, the integral pairing with any converging
site difference is eventually zero. The same then holds after normalization,
contradicting full affine span in the limiting horizontal direction. -/
theorem grid_normal_limit_ne_zero (hv : Config.Vague X Z) (hf : FullFiber Z Set.univ A)
    (ha : Tendsto a atTop (𝓝 A)) (hw : Tendsto v atTop (𝓝 w))
    (hn : ∀ n, v n ≠ 0) (hh : ∀ n, horizontal (a n) (v n))
    (hi : ∀ n, IntegralOn (X n) (v n)) : w ≠ 0 := by
  intro he
  subst w
  let u (n : ℕ) := ‖v n‖⁻¹ • v n
  have hu (n : ℕ) : u n ∈ Metric.sphere (0 : E4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hn n)
  obtain ⟨d, hd, s, hs, hlim⟩ := (isCompact_sphere (0 : E4) 1).tendsto_subseq hu
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  have hhor : horizontal A d := by
    refine horizontal_limit (ha.comp hs.tendsto_atTop) hlim ?_
    intro n k
    change ⟪a (s n) k, ‖v (s n)‖⁻¹ • v (s n)⟫_ℝ = 0
    rw [real_inner_smul_right, hh _ k, mul_zero]
  obtain ⟨i, j, hij⟩ := hf d hhor hd0
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_site_pair_tendsto (hv.comp hs.tendsto_atTop) i.val j.val
  have ht := (hw.comp hs.tendsto_atTop).inner (𝕜 := ℝ) (hx.sub hy)
  rw [inner_zero_left] at ht
  apply hij
  refine tendsto_nhds_unique_of_eventuallyEq (hlim.inner (𝕜 := ℝ) (hx.sub hy))
    tendsto_const_nhds ?_
  filter_upwards [hxy, ht.eventually (Ioo_mem_nhds neg_one_lt_zero zero_lt_one)]
    with n hsites hsmall
  obtain ⟨p, q, hp, hq⟩ := hsites
  obtain ⟨m, hm⟩ := hi (s n) p q
  simp only [Function.comp_apply] at hp hq
  rw [hp, hq] at hm
  change (-1 : ℝ) < ⟪v (s n), x n - y n⟫_ℝ ∧ ⟪v (s n), x n - y n⟫_ℝ < 1 at hsmall
  rw [hm] at hsmall
  have hm' : -1 < m ∧ m < 1 := by exact_mod_cast hsmall
  change ⟪‖v (s n)‖⁻¹ • v (s n), x n - y n⟫_ℝ = 0
  rw [real_inner_smul_left, hm, show m = 0 by omega, Int.cast_zero, mul_zero]

/-- A bounded horizontal grid normal has a nonzero subsequential limit which
still pairs integrally with every difference of sites in the limiting fiber. -/
theorem grid_normal_limit (hv : Config.Vague X Z) (hf : FullFiber Z Set.univ A)
    (ha : Tendsto a atTop (𝓝 A)) (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n, v n ≠ 0) (hb : ∀ n, ‖v n‖ ≤ B + r n)
    (hh : ∀ n, horizontal (a n) (v n)) (hi : ∀ n, IntegralOn (X n) (v n)) :
    ∃ (s : ℕ → ℕ) (w : E4), StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 w) ∧
      horizontal A w ∧ w ≠ 0 ∧ ‖w‖ ≤ B ∧ IntegralOn Z w := by
  obtain ⟨s, w, hs, hw, hB⟩ := bounded_vector_subseq hr hb
  have hvs := hv.comp hs.tendsto_atTop
  have has := ha.comp hs.tendsto_atTop
  exact ⟨s, w, hs, hw, horizontal_limit has hw (fun n => hh (s n)),
    grid_normal_limit_ne_zero hvs hf has hw (fun n => hn (s n))
      (fun n => hh (s n)) (fun n => hi (s n)), hB,
    reciprocal_closed hvs hw (Eventually.of_forall fun n => hi (s n))⟩

end Projected
