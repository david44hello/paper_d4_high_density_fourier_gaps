-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement

/-!
# Matching finite windows under vague convergence

When the limit positions are distinct, each site in an open limit window attracts
an occurrence. An integer count from a continuous cutoff rules out extra occurrences
in a slightly smaller window. Both windows can be taken large enough to cover
the region in the definition of a good cube.
-/

@[expose] public section
noncomputable section

namespace Annular

open D4GaussianOptimality FourierGaps Filter
open scoped Topology Classical

private theorem matching_norm_le (x y : V) :
    ‖x‖ ≤ dist x y + ‖y‖ := by
  simpa only [dist_zero_right] using dist_triangle x y (0 : V)

/-- A test function vanishing outside an open window has a finite counting sum. -/
private theorem matching_sum (W : Config) (f : V → ℝ) (R : ℝ)
    (hf : ∀ x : V, R ≤ ‖x‖ → f x = 0) :
    (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ W.window R, f (W.pos i) := by
  refine tsum_eq_sum ?_
  intro i hi
  exact hf (W.pos i) (le_of_not_gt (fun h => hi (Config.mem_window.mpr h)))

/-- A positive bump at a limit occurrence eventually detects an occurrence. -/
private theorem matching_eventually_near {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (j : Y.Site) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∃ i : (X k).Site,
      dist ((X k).pos i) (Y.pos j) < r := by
  let f : V → ℝ := fun x => max 0 (r - dist x (Y.pos j))
  have hf : Continuous f := by
    have hd : Continuous (fun x : V => dist x (Y.pos j)) :=
      continuous_id.dist continuous_const
    unfold f
    exact continuous_const.max (continuous_const.sub hd)
  have hf0 (x : V) (hx : r ≤ dist x (Y.pos j)) : f x = 0 := by
    unfold f
    exact max_eq_left (sub_nonpos.mpr hx)
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (Y.pos j) r) ?_
    intro x hx
    rw [Metric.mem_closedBall] at hx
    exact hf0 x (lt_of_not_ge hx).le
  have hout (x : V) (hx : r + ‖Y.pos j‖ ≤ ‖x‖) : f x = 0 := by
    apply hf0
    linarith only [hx, matching_norm_le x (Y.pos j)]
  have hpos : 0 < ∑' i : Y.Site, f (Y.pos i) := by
    rw [matching_sum Y f (r + ‖Y.pos j‖) hout]
    refine Finset.sum_pos' ?_ ?_
    · intro i _
      exact le_max_left 0 (r - dist (Y.pos i) (Y.pos j))
    · refine ⟨j, Config.mem_window.mpr ?_, ?_⟩
      · linarith only [hr]
      · unfold f
        rw [dist_self, sub_zero]
        exact hr.trans_le (le_max_right 0 r)
  have hev : ∀ᶠ k in atTop, 0 < ∑' i : (X k).Site, f ((X k).pos i) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).eventually_lt
        (hv f hf hfc) hpos
  filter_upwards [hev] with k hk
  by_contra hn
  have hz (i : (X k).Site) : f ((X k).pos i) = 0 := by
    apply hf0
    exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)
  have hsum : (∑' i : (X k).Site, f ((X k).pos i)) = 0 := by
    simp only [hz, tsum_zero]
  exact hk.ne' hsum

/-- A radial cutoff bounds the number of occurrences in the smaller window
by the number of limit occurrences in the open window of radius `L`. -/
private theorem matching_eventually_card_le {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ((X k).window (L - r)).card ≤ (Y.window L).card := by
  let f : V → ℝ := fun x => max 0 (min 1 ((L - ‖x‖) / r))
  have hf : Continuous f := by
    unfold f
    exact continuous_const.max
      (continuous_const.min ((continuous_const.sub continuous_norm).div_const r))
  have hf0 (x : V) (hx : L ≤ ‖x‖) : f x = 0 := by
    have h : (L - ‖x‖) / r ≤ 0 := by
      apply (div_le_iff₀ hr).mpr
      rw [zero_mul]
      exact sub_nonpos.mpr hx
    unfold f
    exact max_eq_left ((min_le_right (1 : ℝ) ((L - ‖x‖) / r)).trans h)
  have hf1 (x : V) (hx : ‖x‖ < L - r) : f x = 1 := by
    have h : (1 : ℝ) ≤ (L - ‖x‖) / r := by
      apply (le_div_iff₀ hr).mpr
      linarith only [hx]
    unfold f
    rw [min_eq_left h, max_eq_right zero_le_one]
  have hfn (x : V) : 0 ≤ f x :=
    le_max_left 0 (min 1 ((L - ‖x‖) / r))
  have hfu (x : V) : f x ≤ 1 :=
    max_le zero_le_one (min_le_left (1 : ℝ) ((L - ‖x‖) / r))
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V) L) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hf0 x (lt_of_not_ge hx).le
  have hlower (W : Config) :
      ((W.window (L - r)).card : ℝ) ≤ ∑' i : W.Site, f (W.pos i) := by
    have hsub : W.window (L - r) ⊆ W.window L := by
      intro i hi
      exact Config.mem_window.mpr
        ((Config.mem_window.mp hi).trans (sub_lt_self (L : ℝ) hr))
    rw [matching_sum W f L hf0]
    calc
      ((W.window (L - r)).card : ℝ) =
          ∑ _i ∈ W.window (L - r), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ W.window (L - r), f (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hf1 (W.pos i) (Config.mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window L, f (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hfn (W.pos i)
  have hupper : (∑' i : Y.Site, f (Y.pos i)) ≤ ((Y.window L).card : ℝ) := by
    rw [matching_sum Y f L hf0]
    calc
      (∑ i ∈ Y.window L, f (Y.pos i)) ≤ ∑ _i ∈ Y.window L, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact hfu (Y.pos i)
      _ = ((Y.window L).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hev : ∀ᶠ k in atTop,
      (∑' i : (X k).Site, f ((X k).pos i)) < ((Y.window L).card : ℝ) + 1 :=
    (hv f hf hfc).eventually_lt tendsto_const_nhds
      (lt_add_of_le_of_pos hupper zero_lt_one)
  filter_upwards [hev] with k hk
  have hreal : (((X k).window (L - r)).card : ℝ) <
      ((Y.window L).card : ℝ) + 1 :=
    (hlower (X k)).trans_lt hk
  have hnat : ((X k).window (L - r)).card < (Y.window L).card + 1 := by
    exact_mod_cast hreal
  exact Nat.le_of_lt_succ hnat

/-- Choose disjoint small balls about the finitely many limit sites.
All these balls lie in the smaller window used by the counting cutoff. -/
private theorem matching_radius {Y : Config} (hinj : Function.Injective Y.pos) (L : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < θ ∧
      (∀ i : ↥(Y.window L), ‖Y.pos i.val‖ + r ≤ L - r) ∧
      ∀ i j : ↥(Y.window L),
        dist (Y.pos i.val) (Y.pos j.val) < r + r → i = j := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r :=
    self_mem_nhdsWithin
  have hsmall (a : ℝ) (ha : 0 < a) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  have hmargin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ i : ↥(Y.window L), ‖Y.pos i.val‖ + r ≤ L - r := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hi : ‖Y.pos i.val‖ < L := Config.mem_window.mp i.property
    filter_upwards [hsmall ((L - ‖Y.pos i.val‖) / 2)
      (half_pos (sub_pos.mpr hi))] with r hr
    linarith only [hr]
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ i j : ↥(Y.window L),
        dist (Y.pos i.val) (Y.pos j.val) < r + r → i = j := by
    refine Filter.eventually_all.mpr fun i => ?_
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ _ => hij)
    have hd : 0 < dist (Y.pos i.val) (Y.pos j.val) :=
      dist_pos.mpr (fun heq => hij (Subtype.ext (hinj heq)))
    filter_upwards [hsmall (dist (Y.pos i.val) (Y.pos j.val) / 2)
      (half_pos hd)] with r hr
    intro h
    exfalso
    linarith only [hr, h]
  exact (hpos.and ((hsmall 1 zero_lt_one).and
    ((hsmall θ hθ).and (hmargin.and hsep)))).exists

/-- For any open limit window of radius `L`, eventually there is a bijection
with small displacement on a fixed window of radius `R` between `L - 1` and `L`.
The smaller radius allows for sites on the sphere of radius `L`. -/
theorem eventually_window_match {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (hinj : Function.Injective Y.pos) (L : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ R : ℝ, L - 1 ≤ R ∧ R < L ∧ ∀ᶠ k in atTop,
      ∃ a : ↥((X k).window R) ≃ ↥(Y.window L),
        ∀ i : ↥((X k).window R),
          dist ((X k).pos i.val) (Y.pos (a i).val) < θ := by
  obtain ⟨r, hr, hr1, hrθ, hmargin, hsep⟩ :=
    matching_radius hinj L hθ
  refine ⟨L - r, by linarith only [hr1], sub_lt_self L hr, ?_⟩
  have hnear : ∀ᶠ k in atTop, ∀ i : ↥(Y.window L),
      ∃ j : (X k).Site, dist ((X k).pos j) (Y.pos i.val) < r := by
    refine Filter.eventually_all.mpr fun i => ?_
    exact matching_eventually_near hv i.val hr
  filter_upwards [hnear, matching_eventually_card_le hv L hr] with k hk hc
  have hex : ∀ i : ↥(Y.window L),
      ∃ j : ↥((X k).window (L - r)),
        dist ((X k).pos j.val) (Y.pos i.val) < r := by
    intro i
    obtain ⟨j, hj⟩ := hk i
    have hn : ‖(X k).pos j‖ < L - r := by
      linarith only [matching_norm_le ((X k).pos j) (Y.pos i.val), hj, hmargin i]
    exact ⟨⟨j, Config.mem_window.mpr hn⟩, hj⟩
  choose p hp using hex
  have hpinj : Function.Injective p := by
    intro i j hij
    apply hsep i j
    have hi := hp i
    rw [hij, dist_comm] at hi
    exact (dist_triangle (Y.pos i.val) ((X k).pos (p j).val)
      (Y.pos j.val)).trans_lt (add_lt_add hi (hp j))
  have hcard : Fintype.card ↥((X k).window (L - r)) ≤
      Fintype.card ↥(Y.window L) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hc
  have hpbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨hpinj, le_antisymm (Fintype.card_le_of_injective p hpinj) hcard⟩
  let a : ↥(Y.window L) ≃ ↥((X k).window (L - r)) :=
    Equiv.ofBijective p hpbij
  have hclose (i : ↥(Y.window L)) :
      dist ((X k).pos (a i).val) (Y.pos i.val) < θ :=
    (hp i).trans hrθ
  refine ⟨a.symm, ?_⟩
  intro j
  have hj := hclose (a.symm j)
  rw [a.apply_symm_apply] at hj
  exact hj

theorem injective_of_rigid {Y : Config} (hr : Y.Rigid) : Function.Injective Y.pos := by
  obtain ⟨g, e, he⟩ := hr
  intro i j hij
  rw [he i, he j] at hij
  exact e.injective (Subtype.ext (g.injective hij))

/-- The entire region required by `Good` lies in the open ball of radius 23. -/
private theorem matching_cube_bound {x : V}
    (hx : Metric.infDist x originCube ≤ 20) : ‖x‖ < 23 := by
  have hne : originCube.Nonempty := by
    refine ⟨(0 : V), ?_⟩
    intro i
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1
    exact ⟨le_rfl, zero_lt_one⟩
  have hlt : Metric.infDist x originCube < 21 :=
    hx.trans_lt (by norm_num)
  obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hlt
  have hsq : ‖y‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      (∑ i : Fin 4, ‖y i‖ ^ 2) ≤ ∑ _i : Fin 4, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hi : 0 ≤ y i ∧ y i < 1 := hy i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1, pow_two]
        simpa only [one_mul] using
          (mul_le_mul hi.2.le hi.2.le hi.1 (zero_le_one : (0 : ℝ) ≤ 1))
      _ = 4 := by norm_num [Fin.sum_univ_four]
  have hy' : ‖y‖ ≤ 2 := by
    nlinarith only [hsq, sq_nonneg (‖y‖ - 2)]
  linarith only [matching_norm_le x y, hxy, hy']

/-- Vague convergence to a rigid configuration gives an eventual local
matching with the same isometry as the limit. -/
theorem good_of_rigid_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (hY : Y.Rigid) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in atTop, (X k).Good θ := by
  obtain ⟨R, hR, _, hmatch⟩ := eventually_window_match hv (injective_of_rigid hY) 24 hθ
  norm_num at hR
  obtain ⟨g, e, he⟩ := hY
  let b : ↥(Y.window 24) ≃ {v : D4 // ‖g (v : V)‖ < 24} :=
    Equiv.subtypeEquiv
      (p := fun i : Y.Site => i ∈ Y.window 24)
      (q := fun v : D4 => ‖g (v : V)‖ < 24) e (by
        intro i
        rw [Config.mem_window, he i])
  filter_upwards [hmatch] with k hk
  obtain ⟨a, ha⟩ := hk
  refine ⟨g, {i : (X k).Site | i ∈ (X k).window R},
    {v : D4 | ‖g (v : V)‖ < 24}, a.trans b, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ (X k).window R
    exact Config.mem_window.mpr ((matching_cube_bound hi).trans_le hR)
  · intro v hv'
    change ‖g (v : V)‖ < 24
    exact (matching_cube_bound hv').trans (by norm_num)
  · intro i
    change dist ((X k).pos i.val) (g (e (a i).val : V)) < θ
    rw [← he (a i).val]
    exact ha i

end Annular
