-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.CosetLimit

/-!
# Vague convergence of individual fibers
Version 1.00. A fixed cutoff in the limiting transverse coordinates selects
the moving fiber exactly on the support of each test for all large indices.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- Restrict the occurrence set, retaining all multiplicities in the chosen subset. -/
def restrictConfig (X : Config) (S : Set X.Site) : Config where
  Site := S
  pos i := X.pos i.val
  finite r := (X.finite r).preimage (f := fun i : S => i.val) Subtype.val_injective.injOn

private def coordBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def fiberCutoff (A : Pair) (P x : E4) : ℝ :=
  ∏ k, coordBump ⟪A k, x - P⟫_ℝ

private theorem continuous_fiberCutoff (A : Pair) (P : E4) :
    Continuous (fiberCutoff A P) := by
  unfold fiberCutoff
  refine continuous_finsetProd _ fun k _ => ?_
  exact coordBump.continuous.comp (continuous_const.inner (continuous_id.sub continuous_const))

/-- Joint continuity in the vector, base point and test position gives one
error bound over the whole compact test support. -/
private theorem eventually_coord_close {v p : ℕ → E4} {w P : E4}
    (hv : Tendsto v atTop (𝓝 w)) (hp : Tendsto p atTop (𝓝 P))
    {K : Set E4} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, dist ⟪w, x - P⟫_ℝ ⟪v n, x - p n⟫_ℝ < 1 / 4 := by
  refine (hv.prodMk_nhds hp).eventually (hK.eventually_forall_of_forall_eventually
    (x₀ := (w, P)) (P := fun s x => dist ⟪w, x - P⟫_ℝ ⟪s.1, x - s.2⟫_ℝ < 1 / 4) ?_)
  intro y _
  have hc : Continuous (fun z : (E4 × E4) × E4 =>
      dist ⟪w, z.2 - P⟫_ℝ ⟪z.1.1, z.2 - z.1.2⟫_ℝ) :=
    (continuous_const.inner (continuous_snd.sub continuous_const)).dist
      (continuous_fst.fst.inner (continuous_snd.sub continuous_fst.snd))
  exact (hc.tendsto ((w, P), y)).eventually (gt_mem_nhds (by norm_num))

private theorem fiber_test_sum {X : Config} {a A : Pair} {p P : E4}
    (hint : ∀ k, IntegralOn X (a k)) (hs : p ∈ Set.range X.pos) (f : E4 → ℝ)
    (hclose : ∀ k, ∀ x ∈ tsupport f, dist ⟪A k, x - P⟫_ℝ ⟪a k, x - p⟫_ℝ < 1 / 4) :
    (∑' i : fiberAt X a p, f (X.pos i.val)) =
      ∑' i : X.Site, (f * fiberCutoff A P) (X.pos i) := by
  obtain ⟨j, rfl⟩ := hs
  refine (tsum_subtype (fiberAt X a (X.pos j)) (fun i => f (X.pos i))).trans ?_
  refine tsum_congr fun i => ?_
  rw [Pi.mul_apply]
  by_cases hz : f (X.pos i) = 0
  · simp [Set.indicator, hz]
  have hc (k : Fin 2) := hclose k (X.pos i) (subset_tsupport f hz)
  by_cases hi : i ∈ fiberAt X a (X.pos j)
  · rw [Set.indicator_of_mem hi]
    have hone : fiberCutoff A P (X.pos i) = 1 := by
      refine Finset.prod_eq_one fun k _ => coordBump.one_of_mem_closedBall ?_
      have h := hc k
      rw [hi k] at h
      exact Metric.mem_closedBall.mpr h.le
    rw [hone, mul_one]
  · rw [Set.indicator_of_notMem hi]
    change ¬ ∀ k, ⟪a k, X.pos i - X.pos j⟫_ℝ = 0 at hi
    obtain ⟨k, hk⟩ := not_forall.mp hi
    have hzero : fiberCutoff A P (X.pos i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) (coordBump.zero_of_le_dist ?_)
      change 1 / 2 ≤ dist ⟪A k, X.pos i - P⟫_ℝ 0
      by_contra! h
      have hsmall : dist ⟪a k, X.pos i - X.pos j⟫_ℝ 0 < 1 :=
        (dist_triangle_left _ _ ⟪A k, X.pos i - P⟫_ℝ).trans_lt (by linarith only [hc k, h])
      obtain ⟨m, hm⟩ := hint k i j
      rw [hm, Real.dist_eq, sub_zero, abs_lt] at hsmall
      have hm' : -1 < m ∧ m < 1 := by exact_mod_cast hsmall
      exact hk (by rw [hm, show m = 0 by omega, Int.cast_zero])
    rw [hzero, mul_zero]

/-- The fiber through a convergent sequence of sites converges vaguely to
the fiber through the limiting site. The initial configurations may be empty. -/
theorem vague_fiberAt {X : ℕ → Config} {Z : Config} {a : ℕ → Pair} {A : Pair}
    {p : ℕ → E4} {P : E4} (hv : Config.Vague X Z) (ha : Tendsto a atTop (𝓝 A))
    (hint : ∀ n k, IntegralOn (X n) (a n k)) (hp : Tendsto p atTop (𝓝 P))
    (hs : ∀ᶠ n in atTop, p n ∈ Set.range (X n).pos) (hP : P ∈ Set.range Z.pos) :
    Config.Vague (fun n => restrictConfig (X n) (fiberAt (X n) (a n) (p n)))
      (restrictConfig Z (fiberAt Z A P)) := by
  intro f hf hfc
  have hlim (k : Fin 2) : IntegralOn Z (A k) :=
    reciprocal_closed hv (tendsto_pi_nhds.mp ha k) (Eventually.of_forall fun n => hint n k)
  have hclose : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ tsupport f,
      dist ⟪A k, x - P⟫_ℝ ⟪a n k, x - p n⟫_ℝ < 1 / 4 :=
    Filter.eventually_all.mpr fun k => eventually_coord_close (tendsto_pi_nhds.mp ha k) hp hfc
  change Tendsto (fun n => ∑' i : fiberAt (X n) (a n) (p n), f ((X n).pos i.val)) atTop
    (𝓝 (∑' i : fiberAt Z A P, f (Z.pos i.val)))
  rw [fiber_test_sum (A := A) (P := P) hlim hP f (by intros; norm_num)]
  refine (hv _ (hf.mul (continuous_fiberCutoff A P)) hfc.mul_right).congr' ?_
  filter_upwards [hs, hclose] with n hn hnear
  exact (fiber_test_sum (hint n) hn f hnear).symm

end Projected
