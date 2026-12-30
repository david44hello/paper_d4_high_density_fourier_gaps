-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArrayCompact
public import Projected.PairSeries
public import FourierGaps.LayerData
public import FourierGaps.Uniqueness

/-!
# Identifying the vague limit of row arrays
Version 1.00. A uniform lower bound on the spacing gives a common finite set of
row and column labels for each compact test, including repeated rows.
-/

@[expose] public section
noncomputable section
namespace Projected.RowArray
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Topology Classical

set_option autoImplicit false

/-- The row index costs at most one extra height unit, and the offset costs
at most one extra column, even if the spacing varies. -/
private def cells (N : ℕ → ℕ) (dmin R : ℝ) : Finset (Index × ℤ) :=
  Layers.front N ⌈R + 1⌉₊ ×ˢ Finset.Icc (-⌈R / dmin + 1⌉) ⌈R / dmin + 1⌉

variable {N : ℕ → ℕ} {C δ₀ d₀ dmin : ℝ} {A : Pair} {G : Family}

private theorem Valid.in_cells (h : Valid N C δ₀ d₀ A G)
    (hmin : 0 < dmin) (h₀ : dmin ≤ d₀) {i : Index} (hi : live G i)
    {m : ℤ} {z : Label} {R : ℝ} (hx : ‖site G i m z‖ < R) :
    (i,m) ∈ cells N dmin R := by
  have coord (k : Fin 2) : |⟪A k, point G i m⟫_ℝ| < R := by
    have hb := abs_real_inner_le_norm (A k) (site G i m z)
    rw [h.ortho.norm_eq_one, one_mul] at hb
    simpa [site, shift₂, inner_add_right, real_inner_smul_right,
      h.hor i hi m 0 k, h.hor i hi m 1 k] using hb.trans_lt hx
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ?_⟩
  · have hy := coord 1
    rw [h.along i hi] at hy
    have hr : (i.1 : ℝ) < ↑⌈R + 1⌉₊ :=
      ((h.low i hi).trans_lt (add_lt_add_left hy 1)).trans_le (Nat.le_ceil _)
    exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast hr),
      Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩
  · have hy := coord 0
    rw [h.across i hi] at hy
    have hb := abs_sub_le (d₀ * (m : ℝ) + offset G i) 0 (offset G i)
    rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos h.dpos] at hb
    have hm : |(m : ℝ)| - 1 < R / d₀ := by
      rw [lt_div_iff₀ h.dpos]
      linarith only [hb, hy, h.shift i hi]
    have hd := div_le_div_of_nonneg_left ((norm_nonneg _).trans hx.le) hmin h₀
    have hm' : |(m : ℝ)| ≤ ↑⌈R / dmin + 1⌉ :=
      (show |(m : ℝ)| ≤ R / dmin + 1 by linarith only [hm, hd]).trans (Int.le_ceil _)
    exact_mod_cast abs_le.mp hm'

private abbrev Cell (F : Family) := {p : Index × ℤ // live F p.1}

/-- Group by row occurrence and column, keeping each planar label separate. -/
private def groupCells (F : Family) : Live F × ℤ × Label ≃ Cell F × Label where
  toFun p := (⟨(p.1.val, p.2.1), p.1.property⟩, p.2.2)
  invFun p := (⟨p.1.val.1, p.1.property⟩, p.1.val.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem represented (h : Valid N C δ₀ d₀ A G) (hmin : 0 < dmin) (h₀ : dmin ≤ d₀) :
    ∃ X, Represents G X := by
  have fin (R : ℝ) :
      {p : Cell G × Label | ‖site G p.1.val.1 p.1.val.2 p.2‖ < R}.Finite := by
    let S := (Subtype.val : Cell G → Index × ℤ) ⁻¹' ↑(cells N dmin R)
    have hs : S.Finite := (cells N dmin R).finite_toSet.preimage Subtype.val_injective.injOn
    have hz (c : Cell G) : {z : Label | ‖site G c.val.1 c.val.2 z‖ < R}.Finite :=
      pair_finite _ (h.indep c.property _) R
    apply (hs.biUnion fun c _ => (hz c).image (Prod.mk c)).subset
    rintro ⟨c,z⟩ hx
    change ‖site G c.val.1 c.val.2 z‖ < R at hx
    exact Set.mem_iUnion₂.mpr ⟨c, h.in_cells hmin h₀ c.property hx, z, hx, rfl⟩
  let X : Config := ⟨Cell G × Label, fun p => site G p.1.val.1 p.1.val.2 p.2, fin⟩
  exact ⟨X, groupCells G, fun _ _ _ => rfl⟩

private def cellSum (G : Family) (f : E4 → ℝ) (p : Index × ℤ) : ℝ :=
  if live G p.1 then ∑' z : Label, f (site G p.1 p.2 z) else 0

private theorem window_sum {X : Config} (h : Valid N C δ₀ d₀ A G)
    (hmin : 0 < dmin) (h₀ : dmin ≤ d₀) (hr : Represents G X)
    {f : E4 → ℝ} {R : ℝ} (hf : ∀ x, f x ≠ 0 → ‖x‖ < R) :
    (∑' i, f (X.pos i)) = ∑ p ∈ cells N dmin R, cellSum G f p := by
  obtain ⟨e, he⟩ := hr
  let g := (groupCells G).symm.trans e
  have hg (c : Cell G) (z : Label) : X.pos (g (c,z)) = site G c.val.1 c.val.2 z :=
    he ⟨c.val.1, c.property⟩ c.val.2 z
  have hs : Summable (fun i : X.Site => f (X.pos i)) := by
    apply summable_of_ne_finset_zero (s := X.window R)
    intro i hi
    by_contra hn
    exact hi (Config.mem_window.mpr (hf _ hn))
  have ht : Summable (fun p : Cell G × Label => f (X.pos (g p))) :=
    hs.comp_injective g.injective
  rw [← g.tsum_eq (fun i => f (X.pos i)), ht.tsum_prod]
  simp_rw [hg]
  have heq : (∑' c : Cell G, ∑' z : Label, f (site G c.val.1 c.val.2 z)) =
      ∑' p, cellSum G f p := by
    refine (tsum_subtype {p : Index × ℤ | live G p.1}
      (fun p => ∑' z : Label, f (site G p.1 p.2 z))).trans ?_
    refine tsum_congr fun p => ?_
    simp only [Set.indicator, cellSum, Set.mem_ofPred_eq]
  rw [heq]
  refine tsum_eq_sum fun p hp => ?_
  unfold cellSum
  split
  · rename_i hi
    have hz (z : Label) : f (site G p.1 p.2 z) = 0 := by
      by_contra hn
      exact hp (h.in_cells hmin h₀ hi (hf _ hn))
    simp [hz]
  · rfl

private theorem cellSum_limit {F : ℕ → Family} (ht : Tendsto F atTop (𝓝 G))
    (h : Valid N C δ₀ d₀ A G) (f : E4 → ℝ) (hc : Continuous f)
    (hk : HasCompactSupport f) (p : Index × ℤ) :
    Tendsto (fun n => cellSum (F n) f p) atTop (𝓝 (cellSum G f p)) := by
  have hl := live_eventually ht p.1
  by_cases hi : live G p.1
  · have ht' := (ht.apply_nhds p.1).snd_nhds.snd_nhds.snd_nhds.apply_nhds p.2
    rw [cellSum, ite_eq_left hi]
    refine (pair_series_limit ht'.snd_nhds ht'.fst_nhds (h.indep hi p.2) f hc hk).congr' ?_
    filter_upwards [hl] with n hn
    rw [cellSum, ite_eq_left (show live (F n) p.1 from hn.trans hi)]
    rfl
  · rw [cellSum, ite_eq_right hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    rw [cellSum, ite_eq_right (show ¬live (F n) p.1 from fun hn' => hi (hn.symm.trans hn'))]

/-- A coordinatewise limit of valid row arrays represents the vague limit of their
configurations whenever all spacings have a common positive lower bound. -/
theorem identify {N : ℕ → ℕ} {C : ℝ} {δ d : ℕ → ℝ} {a : ℕ → Pair}
    {F : ℕ → Family} {G : Family} {δ₀ d₀ dmin : ℝ} {A : Pair}
    {Y : ℕ → Config} {Z : Config} (hv : Config.Vague Y Z) (ht : Tendsto F atTop (𝓝 G))
    (h : Valid N C δ₀ d₀ A G) (hmin : 0 < dmin) (h₀ : dmin ≤ d₀)
    (hl : ∀ n, dmin ≤ d n) (v : ∀ n, Valid N C (δ n) (d n) (a n) (F n))
    (repr : ∀ n, Represents (F n) (Y n)) : Represents G Z := by
  obtain ⟨X, hx⟩ := represented h hmin h₀
  have hv' : Config.Vague Y X := by
    intro f hc hk
    obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
    have hf (x : E4) (hx : f x ≠ 0) : ‖x‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hR (subset_tsupport _ hx)
    rw [window_sum h hmin h₀ hx hf]
    have hlim := tendsto_finsetSum (cells N dmin R) (fun p _ => cellSum_limit ht h f hc hk p)
    exact hlim.congr fun n => (window_sum (v n) hmin (hl n) (repr n) hf).symm
  obtain ⟨e, he⟩ := sameTestSums (X := X) (Y := Z) fun f hc hk =>
    tendsto_nhds_unique (hv' f hc hk) (hv f hc hk)
  obtain ⟨g, hg⟩ := hx
  exact ⟨g.trans e, fun i m z => (he _).trans (hg i m z)⟩

end Projected.RowArray
