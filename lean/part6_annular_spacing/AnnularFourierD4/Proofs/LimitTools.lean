-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shared Vague-Limit, Probe-Count, Matching, and Selection Tools (Sections 6 & 7)
Version 1.00. Provides the common analytic infrastructure for Theorems 2 and 3:
* Half-density invariance under bounded displacements (`displaced_halfDensity`).
* Vague convergence tools (`vague_window_bound`, `vague_displaced`, `vague_translate`,
  `window_bound_limit`, `undo_dilation`, `vague_compact_counting`, `schwartz_vague_limit`).
* Eventual `Good θ` under vague convergence to a rigid `D₄` (`good_of_rigid_limit`).
* Positive band-limited probe `φ₀`, general translation-bounded population/window bounds
  (`probe_count_general`, `window_poly_bound_of_probe`, `bounded_limit_of_probe`), and Fourier
  pairing control from `discrepancyError` (`pairing_le_discrepancy`).
* Bad-cube selection (`select_bad`, `select_translation`, `positive_bad_mass`).
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.LimitTools

open Real MeasureTheory Filter FourierTransform Sampling
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Displacement preserves half-density -/

theorem ball_volume_ratio (a : ℝ) :
    Tendsto (fun r : ℝ =>
      volume.real (Metric.ball (0 : E4) (r + a)) / volume.real (Metric.ball (0 : E4) r))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (1 + a / r) ^ 4) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ => a / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum : Tendsto (fun r : ℝ => (1 : ℝ) + a / r) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    simpa using hsum.pow 4
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hra : 0 < r + a := by have := lt_of_le_of_lt (le_max_right 0 (-a)) hr; linarith
  have hvol : ∀ t : ℝ, 0 < t →
      volume.real (Metric.ball (0 : E4) t) = t ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
    intro t ht
    rw [Measure.real, Measure.real, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
      Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le]
  have hball1 : 0 < volume.real (Metric.ball (0 : E4) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩
  rw [hvol (r + a) hra, hvol r hr0, mul_div_mul_right _ _ hball1.ne', ← div_pow]
  congr 1; field_simp [hr0.ne']

theorem displaced_halfDensity {X Y : Config} {ε : ℝ}
    (h : X.Displaced Y ε) (hx : X.HalfDensity) : Y.HalfDensity := by
  obtain ⟨e, he⟩ := h
  have hshift : ∀ a : ℝ, Tendsto (fun r : ℝ => ((X.window (r + a)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2 : ℝ)) := by
    intro a
    have ha : Tendsto (fun r : ℝ => r + a) atTop atTop :=
      tendsto_atTop.mpr fun b => by
        filter_upwards [eventually_ge_atTop (b - a)] with r hr; linarith
    have hmul := (hx.comp ha).mul (ball_volume_ratio a)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
    have hv : 0 < volume.real (Metric.ball (0 : E4) (r + a)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.measure_ball_pos volume 0 hr, measure_ball_lt_top⟩
    exact div_mul_div_cancel₀ hv.ne'
  have hcard_le : ∀ (A B : Config) (f : A.Site ≃ B.Site),
      (∀ i, dist (A.pos i) (B.pos (f i)) ≤ ε) → ∀ r : ℝ, (A.window r).card ≤ (B.window (r + ε)).card := by
    intro A B f hf r
    have hsub : (A.window r).map f.toEmbedding ⊆ B.window (r + ε) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [ConfigD.mem_window] at hi ⊢
      simp only [Equiv.coe_toEmbedding]
      have hnorm : ‖B.pos (f i)‖ - ‖A.pos i‖ ≤ ‖B.pos (f i) - A.pos i‖ := norm_sub_norm_le _ _
      rw [← dist_eq_norm, dist_comm] at hnorm
      linarith [hf i]
    simpa only [Finset.card_map] using Finset.card_le_card hsub
  have he' : ∀ j : Y.Site, dist (Y.pos j) (X.pos (e.symm j)) ≤ ε := fun j => by
    rw [dist_comm]; simpa only [e.apply_symm_apply] using he (e.symm j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hshift (-ε)) (hshift ε) (fun r => ?_) (fun r => ?_)
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) ENNReal.toReal_nonneg
    simpa using hcard_le X Y e he (r + -ε)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard_le Y X e.symm he' r)) ENNReal.toReal_nonneg

/-! ### 2. Vague convergence helpers -/

theorem vague_comp {X : ℕ → Config} {Z : Config} (hv : ConfigD.Vague X Z)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : ConfigD.Vague (X ∘ s) Z :=
  fun f hf hk => (hv f hf hk).comp hs

theorem vague_translate {X : ℕ → Config} {Z : Config} (hv : ConfigD.Vague X Z)
    (t : E4) : ConfigD.Vague (fun i => (X i).translate t) (Z.translate t) := by
  intro f hf hk
  have ht : HasCompactSupport (fun x => f (x + t)) := by
    refine HasCompactSupport.intro (hk.isCompact.image (continuous_id.sub (continuous_const (y := t)))) ?_
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro h; exact hx ⟨x + t, h, add_sub_cancel_right _ _⟩
  exact hv (fun x => f (x + t)) (hf.comp (continuous_id.add continuous_const)) ht

theorem vague_window_bound {Y : ℕ → Config} {Z : Config}
    (h : ConfigD.Vague Y Z) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (((Y n).window r).card : ℝ) < C := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 : ∀ x : E4, r + 1 ≤ ‖x‖ → g x = 0 := fun x hx =>
    max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 : ∀ x : E4, ‖x‖ < r → g x = 1 := fun x hx => by
    dsimp only [g]; rw [min_eq_left (by linarith : (1 : ℝ) ≤ r + 1 - ‖x‖), max_eq_right zero_le_one]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; exact hg0 x (lt_of_not_ge hx).le
  have hcard : ∀ W : Config, ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := fun W => by
    have hsub : W.window r ⊆ W.window (r + 1) := fun i hi =>
      ConfigD.mem_window.mpr (lt_add_of_lt_of_nonneg (ConfigD.mem_window.mp hi) zero_le_one)
    calc
      ((W.window r).card : ℝ) = ∑ i ∈ W.window r, g (W.pos i) := by
        rw [Finset.sum_congr rfl fun i hi => (hg1 (W.pos i) (ConfigD.mem_window.mp hi)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
      _ = ∑' i : W.Site, g (W.pos i) :=
        (tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun hi' => hi (ConfigD.mem_window.mpr hi'))).symm
  let L : ℝ := ∑' i : Z.Site, g (Z.pos i)
  have hbound : ∀ᶠ n in atTop, (∑' i : (Y n).Site, g ((Y n).pos i)) < |L| + 1 :=
    (h g hg hgc).eventually_lt tendsto_const_nhds (lt_add_of_le_of_pos (le_abs_self L) zero_lt_one)
  refine ⟨|L| + 1, add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one, ?_⟩
  filter_upwards [hbound] with n hn; exact (hcard (Y n)).trans_lt hn

theorem window_bound_limit {Y : ℕ → Config} {Z : Config}
    (h : ConfigD.Vague Y Z) (r : ℝ) {B : ℝ}
    (hB : ∀ᶠ n in atTop, (((Y n).window (r + 1)).card : ℝ) ≤ B) :
    ((Z.window r).card : ℝ) ≤ B := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 : ∀ x : E4, r + 1 ≤ ‖x‖ → g x = 0 := fun x hx =>
    max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 : ∀ x : E4, ‖x‖ < r → g x = 1 := fun x hx => by
    dsimp only [g]; rw [min_eq_left (by linarith : (1 : ℝ) ≤ r + 1 - ‖x‖), max_eq_right zero_le_one]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; exact hg0 x (lt_of_not_ge hx).le
  have hcard : ((Z.window r).card : ℝ) ≤ ∑' i : Z.Site, g (Z.pos i) := by
    have hsub : Z.window r ⊆ Z.window (r + 1) := fun i hi =>
      ConfigD.mem_window.mpr (lt_add_of_lt_of_nonneg (ConfigD.mem_window.mp hi) zero_le_one)
    calc
      ((Z.window r).card : ℝ) = ∑ i ∈ Z.window r, g (Z.pos i) := by
        rw [Finset.sum_congr rfl fun i hi => (hg1 (Z.pos i) (ConfigD.mem_window.mp hi)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Z.window (r + 1), g (Z.pos i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
      _ = ∑' i : Z.Site, g (Z.pos i) :=
        (tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun hi' => hi (ConfigD.mem_window.mpr hi'))).symm
  refine hcard.trans (le_of_tendsto (h g hg hgc) ?_)
  filter_upwards [hB] with n hn
  refine le_trans ?_ hn
  rw [tsum_eq_sum (s := (Y n).window (r + 1)) fun i hi =>
    hg0 _ (le_of_not_gt fun h' => hi (ConfigD.mem_window.mpr h'))]
  calc
    ∑ i ∈ (Y n).window (r + 1), g ((Y n).pos i) ≤ ∑ _i ∈ (Y n).window (r + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => max_le zero_le_one (min_le_left _ _)
    _ = (((Y n).window (r + 1)).card : ℝ) := by simp

theorem vague_displaced {X Y : ℕ → Config} {Z : Config} {ε : ℕ → ℝ}
    (h : ConfigD.Vague Y Z) (hε : Tendsto ε atTop (𝓝 0))
    (hxy : ∀ n, (X n).Displaced (Y n) (ε n)) : ConfigD.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz : ∀ x : E4, r ≤ ‖x‖ → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hxs => by
      have hlt := Metric.mem_ball.mp (hr hxs); rw [dist_zero_right] at hlt; linarith
  obtain ⟨C, hC, hcount⟩ := vague_window_bound h (r + 1)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos (half_pos hη) hC
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hsmall : ∀ᶠ n in atTop, ε n < min 1 δ :=
    hε.eventually_lt tendsto_const_nhds (lt_min zero_lt_one hδ)
  have htest := Metric.tendsto_nhds.mp (h f hf hfc) (η / 2) (half_pos hη)
  filter_upwards [hcount, hsmall, htest] with n hn hεn hfn
  have h1 : ε n < 1 := lt_of_lt_of_le hεn (min_le_left 1 δ)
  have hδn : ε n < δ := lt_of_lt_of_le hεn (min_le_right 1 δ)
  obtain ⟨e, he⟩ := hxy n
  let p : (Y n).Site → E4 := fun j => (X n).pos (e.symm j)
  have hd : ∀ j : (Y n).Site, dist (p j) ((Y n).pos j) ≤ ε n := fun j => by
    have hj := he (e.symm j); rwa [Equiv.apply_symm_apply] at hj
  have hout : ∀ j : (Y n).Site, j ∉ (Y n).window (r + 1) → f (p j) = 0 ∧ f ((Y n).pos j) = 0 := by
    intro j hj
    have hw : r + 1 ≤ ‖(Y n).pos j‖ := le_of_not_gt fun hj' => hj (ConfigD.mem_window.mpr hj')
    have ht := dist_triangle ((Y n).pos j) (p j) (0 : E4)
    rw [dist_comm ((Y n).pos j) (p j), dist_zero_right, dist_zero_right] at ht
    exact ⟨hz (p j) (by linarith [hd j]), hz ((Y n).pos j) (by linarith)⟩
  have hV : ∑' i : (X n).Site, f ((X n).pos i) = ∑ j ∈ (Y n).window (r + 1), f (p j) := by
    rw [← e.symm.tsum_eq (fun i => f ((X n).pos i))]
    exact tsum_eq_sum fun j hj => (hout j hj).1
  have hW : ∑' j : (Y n).Site, f ((Y n).pos j) = ∑ j ∈ (Y n).window (r + 1), f ((Y n).pos j) :=
    tsum_eq_sum fun j hj => (hout j hj).2
  have herr : dist (∑' i : (X n).Site, f ((X n).pos i)) (∑' j : (Y n).Site, f ((Y n).pos j)) ≤
      (((Y n).window (r + 1)).card : ℝ) * a := by
    rw [hV, hW]
    calc
      dist (∑ j ∈ (Y n).window (r + 1), f (p j)) (∑ j ∈ (Y n).window (r + 1), f ((Y n).pos j))
          ≤ ∑ _j ∈ (Y n).window (r + 1), a :=
        dist_sum_sum_le_of_le _ fun j _ => (hu ((hd j).trans_lt hδn)).le
      _ = (((Y n).window (r + 1)).card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : (((Y n).window (r + 1)).card : ℝ) * a < η / 2 := by
    calc _ < C * a := mul_lt_mul_of_pos_right hn ha
      _ = η / 2 := by rw [mul_comm]; exact div_mul_cancel₀ (η / 2) hC.ne'
  exact (dist_triangle _ (∑' j : (Y n).Site, f ((Y n).pos j)) _).trans_lt
    (by linarith [herr.trans_lt hprod, hfn])

theorem undo_dilation {X Y : ℕ → Config} {Z : Config} {d R : ℕ → ℝ}
    (hv : ConfigD.Vague Y Z) (hd : Tendsto d atTop (𝓝 1)) (hR : Tendsto R atTop atTop)
    (ha : ∀ k, LocalCopy (X k) (Y k) (d k) (R k)) : ConfigD.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz : ∀ x : E4, r ≤ ‖x‖ → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hxs => by
      have hlt := Metric.mem_ball.mp (hr hxs); rw [dist_zero_right] at hlt; linarith
  let s : ℝ := max r (2 * r)
  have hfs : ∀ x : E4, s ≤ ‖x‖ → f x = 0 := fun x hx => hz x ((le_max_left r (2 * r)).trans hx)
  obtain ⟨C, hC, hcount⟩ := vague_window_bound hv s
  have hinv : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hd.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlower : ∀ᶠ k in atTop, (1 / 2 : ℝ) < (d k)⁻¹ :=
    tendsto_const_nhds.eventually_lt hinv (by norm_num)
  have hwindow : ∀ᶠ k in atTop, s ≤ R k := hR.eventually (eventually_ge_atTop s)
  have hscale : Tendsto (fun k => ‖(d k)⁻¹ - 1‖ * s) atTop (𝓝 0) := by
    have hsub := (hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.mul (tendsto_const_nhds (x := s))
    simpa only [sub_self, norm_zero, zero_mul] using hsub
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let a : ℝ := (η / 2) / C
  have ha0 : 0 < a := div_pos (half_pos hη) hC
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha0
  have hsmall : ∀ᶠ k in atTop, ‖(d k)⁻¹ - 1‖ * s < δ := hscale.eventually_lt tendsto_const_nhds hδ
  have htest := Metric.tendsto_nhds.mp (hv f hf hfc) (η / 2) (half_pos hη)
  filter_upwards [hcount, hlower, hwindow, hsmall, htest] with k hk hdk hRk hδk hfk
  have hpos : 0 < (d k)⁻¹ := lt_trans (by norm_num) hdk
  have hne : d k ≠ 0 := (inv_pos.mp hpos).ne'
  let g : E4 → ℝ := fun x => f ((d k)⁻¹ • x)
  have hg : Continuous g := hf.comp (by fun_prop : Continuous fun x : E4 => (d k)⁻¹ • x)
  have hgs : ∀ x : E4, s ≤ ‖x‖ → g x = 0 := fun x hx => by
    apply hz ((d k)⁻¹ • x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have h2 : 2 * r ≤ ‖x‖ := (le_max_right r (2 * r)).trans hx
    nlinarith [norm_nonneg x]
  have heq : ∑' i : (X k).Site, f ((X k).pos i) = ∑' i : (Y k).Site, g ((Y k).pos i) := by
    rw [ha k g hg (fun x hx => hgs x (hRk.trans hx))]
    exact tsum_congr fun i => by dsimp only [g]; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hsum_g : ∑' i : (Y k).Site, g ((Y k).pos i) = ∑ i ∈ (Y k).window s, g ((Y k).pos i) :=
    tsum_eq_sum fun i hi => hgs _ (le_of_not_gt fun hlt => hi (ConfigD.mem_window.mpr hlt))
  have hsum_f : ∑' i : (Y k).Site, f ((Y k).pos i) = ∑ i ∈ (Y k).window s, f ((Y k).pos i) :=
    tsum_eq_sum fun i hi => hfs _ (le_of_not_gt fun hlt => hi (ConfigD.mem_window.mpr hlt))
  have herr : dist (∑' i : (X k).Site, f ((X k).pos i)) (∑' i : (Y k).Site, f ((Y k).pos i)) ≤
      (((Y k).window s).card : ℝ) * a := by
    rw [heq, hsum_g, hsum_f]
    calc
      dist (∑ i ∈ (Y k).window s, g ((Y k).pos i)) (∑ i ∈ (Y k).window s, f ((Y k).pos i))
          ≤ ∑ _i ∈ (Y k).window s, a := by
        refine dist_sum_sum_le_of_le _ fun i hi => (hu ?_).le
        have hlt : ‖(Y k).pos i‖ < s := ConfigD.mem_window.mp hi
        calc
          dist ((d k)⁻¹ • (Y k).pos i) ((Y k).pos i) = ‖((d k)⁻¹ - 1) • (Y k).pos i‖ := by
            rw [dist_eq_norm, sub_smul, one_smul]
          _ = ‖(d k)⁻¹ - 1‖ * ‖(Y k).pos i‖ := norm_smul _ _
          _ ≤ ‖(d k)⁻¹ - 1‖ * s := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
          _ < δ := hδk
      _ = (((Y k).window s).card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : (((Y k).window s).card : ℝ) * a < η / 2 := by
    calc _ < C * a := mul_lt_mul_of_pos_right hk ha0
      _ = η / 2 := by rw [mul_comm]; exact div_mul_cancel₀ (η / 2) hC.ne'
  exact (dist_triangle _ (∑' i : (Y k).Site, f ((Y k).pos i)) _).trans_lt
    (by linarith [herr.trans_lt hprod, hfk])

/-! ### 3. Vague sequential compactness of counting measures -/

namespace PointLimit

abbrev Index := ℕ × ℕ
abbrev Entry := Bool × E4
abbrev Family := Index → Entry
abbrev Live (F : Family) := {i : Index // (F i).1 = true}

def Represents (F : Family) (X : Config) : Prop :=
  ∃ e : Live F ≃ X.Site, ∀ i : Live F, X.pos (e i) = (F i.val).2

def InBounds (F : Family) : Prop := ∀ i : Index, ‖(F i).2‖ ≤ (i.1 : ℝ)

structure Valid (N : ℕ → ℕ) (F : Family) : Prop where
  upper : InBounds F
  rank : ∀ i : Index, (F i).1 = true → i.2 < N i.1
  far : ∀ i : Index, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2‖ + 1

def front (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun k => (j, k)

theorem Valid.in_front {N : ℕ → ℕ} {F : Family} (h : Valid N F) {i : Index}
    (hi : (F i).1 = true) {M : ℕ} (hx : ‖(F i).2‖ + 1 < (M : ℝ)) : i ∈ front N M :=
  Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx),
    Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

theorem encode (X : Config) (N : ℕ → ℕ) (hN : ∀ j : ℕ, (X.window (j : ℝ)).card ≤ N j) :
    ∃ F : Family, Valid N F ∧ Represents F X := by
  have hex : ∀ i : X.Site, ∃ j : ℕ, ‖X.pos i‖ < (j : ℝ) := fun i => exists_nat_gt ‖X.pos i‖
  let r : X.Site → ℕ := fun i => Nat.find (hex i)
  have hr : ∀ i : X.Site, ‖X.pos i‖ < (r i : ℝ) := fun i => Nat.find_spec (hex i)
  let number : ∀ j : ℕ, ↥(X.window (j : ℝ)) ≃ Fin (X.window (j : ℝ)).card :=
    fun j => Fintype.equivFinOfCardEq (Fintype.card_coe (X.window (j : ℝ)))
  have decode : ∀ (j k : ℕ) (x : ↥(X.window (j : ℝ))) (y : ↥(X.window (k : ℝ))),
      (j, (number j x).val) = (k, (number k y).val) → x.val = y.val := by
    intro j k x y h
    have hjk : j = k := congrArg Prod.fst h
    subst k
    exact congrArg Subtype.val ((number j).injective (Fin.ext (congrArg Prod.snd h)))
  let label : X.Site → Index := fun i => (r i, (number (r i) ⟨i, ConfigD.mem_window.mpr (hr i)⟩).val)
  have hinj : Function.Injective label := fun i k h =>
    decode (r i) (r k) ⟨i, ConfigD.mem_window.mpr (hr i)⟩ ⟨k, ConfigD.mem_window.mpr (hr k)⟩ h
  let F : Family := fun a => if h : ∃ i : X.Site, label i = a then (true, X.pos h.choose) else (false, 0)
  have hon : ∀ i : X.Site, F (label i) = (true, X.pos i) := fun i => by
    have h : ∃ j : X.Site, label j = label i := ⟨i, rfl⟩
    dsimp only [F]; rw [dif_pos h, hinj h.choose_spec]
  have ho : ∀ a : Index, (F a).1 = true → ∃ i : X.Site, label i = a := fun a ha => by
    by_contra h; simp [F, h] at ha
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    by_cases h : ∃ i : X.Site, label i = a
    · obtain ⟨i, rfl⟩ := h; rw [hon]; exact (hr i).le
    · simp [F, h]
  · intro a ha; obtain ⟨i, rfl⟩ := ho a ha
    exact (number (r i) ⟨i, ConfigD.mem_window.mpr (hr i)⟩).isLt.trans_le (hN (r i))
  · intro a ha; obtain ⟨i, rfl⟩ := ho a ha; rw [hon]
    change (r i : ℝ) ≤ ‖X.pos i‖ + 1
    cases he : r i with
    | zero => rw [Nat.cast_zero]; linarith [norm_nonneg (X.pos i)]
    | succ j =>
      have hj : (j : ℝ) ≤ ‖X.pos i‖ := le_of_not_gt fun hlt => by
        have hle : r i ≤ j := Nat.find_min' (hex i) hlt; rw [he] at hle; omega
      rw [Nat.cast_succ]; linarith
  · let g : X.Site → Live F := fun i => ⟨label i, by rw [hon]⟩
    have hg : Function.Bijective g :=
      ⟨fun i j h => hinj (congrArg Subtype.val h), fun a => by obtain ⟨i, hi⟩ := ho a.val a.2; exact ⟨i, Subtype.ext hi⟩⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, fun a => ?_⟩
    obtain ⟨i, rfl⟩ := E.surjective a
    rw [E.symm_apply_apply]; change X.pos i = (F (label i)).2; rw [hon]

def onSlot (F : Family) (f : E4 → ℝ) (i : Index) : ℝ :=
  if (F i).1 = true then f (F i).2 else 0

theorem window_sum {N : ℕ → ℕ} {F : Family} {X : Config} (h : Valid N F) (hr : Represents F X)
    {f : E4 → ℝ} {M : ℕ} (hf : ∀ x : E4, f x ≠ 0 → ‖x‖ + 1 < (M : ℝ)) :
    (∑' i : X.Site, f (X.pos i)) = ∑ i ∈ front N M, onSlot F f i := by
  obtain ⟨e, he⟩ := hr
  rw [← e.tsum_eq (fun i => f (X.pos i))]
  simp_rw [he]
  have heq : (∑' i : Live F, f (F i.val).2) = ∑' i : Index, onSlot F f i := by
    refine (tsum_subtype {i : Index | (F i).1 = true} (fun i => f (F i).2)).trans (tsum_congr fun i => ?_)
    by_cases hi : (F i).1 = true <;> simp [Set.indicator, onSlot, hi]
  rw [heq]
  refine tsum_eq_sum fun i hi => ?_
  unfold onSlot; split_ifs with hact
  · by_contra hn; exact hi (h.in_front hact (hf _ hn))
  · rfl

end PointLimit

/-- Uniform counting bounds on all integer windows give a vaguely convergent subsequence. -/
theorem vague_compact_counting {X : ℕ → Config}
    (hn : ∀ j : ℕ, ∃ N : ℕ, ∀ k, ((X k).window (j : ℝ)).card ≤ N) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ ConfigD.Vague (X ∘ s) Y := by
  choose N hN using hn
  have hh : ∀ k : ℕ, ∃ F : PointLimit.Family, PointLimit.Valid N F ∧ PointLimit.Represents F (X k) :=
    fun k => PointLimit.encode (X k) N (fun j => hN j k)
  choose F hF hr using hh
  have hcomp : IsCompact {G : PointLimit.Family | PointLimit.InBounds G} := by
    have he : {G : PointLimit.Family | PointLimit.InBounds G} =
        Set.univ.pi fun i : PointLimit.Index => Set.univ ×ˢ Metric.closedBall (0 : E4) (i.1 : ℝ) := by
      ext G; simp [PointLimit.InBounds, Set.mem_pi, Metric.mem_closedBall]
    rw [he]; exact isCompact_univ_pi fun _ => isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨G, hG, s, hs, ht⟩ := hcomp.tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hlive : ∀ i : PointLimit.Index, ∀ᶠ n in atTop, (F (s n) i).1 = (G i).1 := fun i =>
    ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)).eventually
      ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))
  have hpos : ∀ i : PointLimit.Index, Tendsto (fun n => (F (s n) i).2) atTop (𝓝 (G i).2) := fun i =>
    (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have hv : PointLimit.Valid N G := ⟨hG,
    fun i hi => by obtain ⟨n, hn⟩ := (by simpa [hi] using hlive i : ∀ᶠ n in atTop, (F (s n) i).1 = true).exists; exact (hF (s n)).rank i hn,
    fun i hi => ge_of_tendsto ((hpos i).norm.add_const 1)
      ((by simpa [hi] using hlive i : ∀ᶠ n in atTop, (F (s n) i).1 = true).mono fun n hn => (hF (s n)).far i hn)⟩
  have hfin : ∀ r : ℝ, {i : PointLimit.Live G | ‖(G i.val).2‖ < r}.Finite := fun r => by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    exact ((PointLimit.front N M).finite_toSet.preimage Subtype.val_injective.injOn).subset fun i hi =>
      hv.in_front i.2 (by change ‖(G i.val).2‖ < r at hi; linarith)
  let Y : Config := ⟨PointLimit.Live G, fun i => (G i.val).2, hfin⟩
  have hy : PointLimit.Represents G Y := ⟨Equiv.refl _, fun _ => rfl⟩
  refine ⟨s, Y, hs, fun f hc hk => ?_⟩
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hm : ∀ x : E4, f x ≠ 0 → ‖x‖ + 1 < (M : ℝ) := fun x hx => by
    have he := hR (subset_tsupport _ hx); rw [Metric.mem_ball, dist_zero_right] at he; linarith
  rw [PointLimit.window_sum hv hy hm]
  have hlim : Tendsto (fun n => ∑ i ∈ PointLimit.front N M, PointLimit.onSlot (F (s n)) f i) atTop
      (𝓝 (∑ i ∈ PointLimit.front N M, PointLimit.onSlot G f i)) :=
    tendsto_finsetSum _ fun i _ => by
      by_cases hi : (G i).1 = true
      · rw [PointLimit.onSlot, if_pos hi]
        refine ((hc.tendsto _).comp (hpos i)).congr' ?_
        filter_upwards [hlive i] with n hn; simp [PointLimit.onSlot, hn, hi]
      · rw [PointLimit.onSlot, if_neg hi]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlive i] with n hn; simp [PointLimit.onSlot, hn, hi]
  exact hlim.congr fun n => (PointLimit.window_sum (hF (s n)) (hr (s n)) hm).symm

/-! ### 4. Schwartz vague convergence under common polynomial window bounds -/

theorem schwartz_vague_limit {X : ℕ → Config} {Y : Config}
    (hv : ConfigD.Vague X Y) {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hX : ∀ (n j : ℕ), (((X n).window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (hY : ∀ j : ℕ, ((Y.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (f : 𝓢(E4, ℂ)) :
    Summable (fun i : Y.Site => f (Y.pos i)) ∧
      Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
        (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  let sw : E4 → ℝ := fun x => (1 + ‖x‖) * ‖f x‖
  let B : ℝ := (2 : ℝ) ^ (d + 3) * ((Finset.Iic (d + 3, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec : ∀ x : E4, (1 + ‖x‖) ^ (d + 2) * sw x ≤ B := fun x => by
    dsimp only [sw, B]; rw [← mul_assoc, ← pow_succ]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 3, 0)) (k := d + 3) (n := 0) le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by dsimp only [sw]; positivity) (hdec 0)
  have hsq_ser : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
    have hr := (Real.summable_one_div_nat_rpow (p := ((2 : ℕ) : ℝ))).mpr (by norm_num)
    have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by simpa only [Real.rpow_natCast] using hr
    refine ((summable_nat_add_iff 1 (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs).congr fun j => ?_
    simp [add_comm]
  let q : ℕ → ℝ := fun j => (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2)
  have hq : Summable q := hsq_ser.mul_left _
  let M : ℝ := (∑' j : ℕ, q j) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg fun j => by dsimp only [q]; positivity) one_pos
  have hbound : ∀ W : Config, (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      ∀ s : Finset W.Site, (∑ i ∈ s, sw (W.pos i)) ≤ M := by
    intro W hW s
    let k : W.Site → ℕ := fun i => ⌊‖W.pos i‖⌋₊
    rw [← Finset.sum_fiberwise_of_maps_to (g := k) (fun i hi => Finset.mem_image_of_mem k hi)]
    refine (Finset.sum_le_sum fun j _ => ?_).trans ((hq.sum_le_tsum _ fun _ _ => by dsimp only [q]; positivity).trans (le_add_of_nonneg_right zero_le_one))
    let sf := s.filter fun i => k i = j
    have hsub : sf ⊆ W.window ((j + 1 : ℕ) : ℝ) := fun i hi => by
      rw [ConfigD.mem_window, Nat.cast_add, Nat.cast_one, ← (Finset.mem_filter.mp hi).2]
      exact Nat.lt_floor_add_one ‖W.pos i‖
    have hcard : (sf.card : ℝ) ≤ C * (2 * (1 + (j : ℝ))) ^ d := by
      have h1 : (sf.card : ℝ) ≤ ((W.window ((j + 1 : ℕ) : ℝ)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := h1.trans (hW (j + 1)); push_cast at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hC.le)
    have hpt : ∀ i ∈ sf, sw (W.pos i) ≤ B / (1 + (j : ℝ)) ^ (d + 2) := fun i hi => by
      have hj : (j : ℝ) ≤ ‖W.pos i‖ := by rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (norm_nonneg _)
      have hp : (1 + (j : ℝ)) ^ (d + 2) ≤ (1 + ‖W.pos i‖) ^ (d + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hp (by dsimp only [sw]; positivity)).trans (hdec (W.pos i))
    calc
      ∑ i ∈ sf, sw (W.pos i) ≤ (sf.card : ℝ) * (B / (1 + (j : ℝ)) ^ (d + 2)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
      _ ≤ (C * (2 * (1 + (j : ℝ))) ^ d) * (B / (1 + (j : ℝ)) ^ (d + 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = q j := by
        dsimp only [q]; have hp : (0 : ℝ) < 1 + (j : ℝ) := by positivity
        rw [mul_pow, pow_add]; field_simp [hp.ne']
  have hs : ∀ W : Config, (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      Summable (fun i : W.Site => f (W.pos i)) := fun W hW =>
    Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (c := M) fun s =>
      (Finset.sum_le_sum fun i _ => by dsimp only [sw]; rw [add_mul, one_mul]; exact le_add_of_nonneg_right (by positivity)).trans (hbound W hW s))
  refine ⟨hs Y hY, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let a : ℝ := (ε / 3) / M
  have ha : 0 < a := div_pos (by positivity) hM
  let g : E4 → ℂ := fun x => (max 0 (1 - a * ‖x‖) : ℝ) • f x
  have hg_cont : Continuous g :=
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm))).smul f.continuous
  have hg_zero : ∀ x : E4, 1 / a ≤ ‖x‖ → g x = 0 := fun x hx => by
    have hax : 1 ≤ ‖x‖ * a := (div_le_iff₀ ha).mp hx
    dsimp only [g]; rw [max_eq_left (by linarith : 1 - a * ‖x‖ ≤ 0), zero_smul]
  have hg_dist : ∀ x : E4, dist (f x) (g x) ≤ a * sw x := fun x => by
    have hu : max 0 (1 - a * ‖x‖) ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
    have hl : 1 - a * ‖x‖ ≤ max 0 (1 - a * ‖x‖) := le_max_right _ _
    calc
      dist (f x) (g x) = ‖((1 : ℝ) - max 0 (1 - a * ‖x‖)) • f x‖ := by
        dsimp only [g]; rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - max 0 (1 - a * ‖x‖)) * ‖f x‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
      _ ≤ (a * (1 + ‖x‖)) * ‖f x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = a * sw x := mul_assoc _ _ _
  have hdist : ∀ W : Config, (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      dist (∑' i : W.Site, f (W.pos i)) (∑' i : W.Site, g (W.pos i)) ≤ ε / 3 := fun W hW => by
    have hsg : Summable (fun i : W.Site => g (W.pos i)) :=
      summable_of_ne_finset_zero (s := W.window (1 / a)) fun i hi =>
        hg_zero _ (le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h))
    refine le_of_tendsto_of_tendsto ((hs W hW).hasSum.dist hsg.hasSum) tendsto_const_nhds
      (Eventually.of_forall fun s => ?_)
    calc
      dist (∑ i ∈ s, f (W.pos i)) (∑ i ∈ s, g (W.pos i))
          ≤ ∑ i ∈ s, a * sw (W.pos i) := dist_sum_sum_le_of_le s fun i _ => hg_dist (W.pos i)
      _ = a * ∑ i ∈ s, sw (W.pos i) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * M := mul_le_mul_of_nonneg_left (hbound W hW s) ha.le
      _ = ε / 3 := div_mul_cancel₀ (ε / 3) hM.ne'
  have hglim : Tendsto (fun n => ∑' i : (X n).Site, g ((X n).pos i)) atTop (𝓝 (∑' i : Y.Site, g (Y.pos i))) := by
    have hcomp : ∀ (p : ℂ → ℝ), p 0 = 0 → HasCompactSupport (fun x : E4 => p (g x)) := fun p hp =>
      HasCompactSupport.intro (isCompact_closedBall 0 (1 / a)) fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [hg_zero x (lt_of_not_ge hx).le, hp]
    have hsg : ∀ W : Config, Summable (fun i : W.Site => g (W.pos i)) := fun W =>
      summable_of_ne_finset_zero (s := W.window (1 / a)) fun i hi =>
        hg_zero _ (le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h))
    have hre : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).re) atTop
        (𝓝 ((∑' i : Y.Site, g (Y.pos i)).re)) := by
      simp_rw [Complex.re_tsum (hsg _)]
      exact hv (fun x => (g x).re) (Complex.continuous_re.comp hg_cont) (hcomp Complex.re rfl)
    have him : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).im) atTop
        (𝓝 ((∑' i : Y.Site, g (Y.pos i)).im)) := by
      simp_rw [Complex.im_tsum (hsg _)]
      exact hv (fun x => (g x).im) (Complex.continuous_im.comp hg_cont) (hcomp Complex.im rfl)
    have hre' : Tendsto (fun n => ((∑' i : (X n).Site, g ((X n).pos i)).re : ℂ)) atTop
        (𝓝 ((∑' i : Y.Site, g (Y.pos i)).re : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hre
    have him' : Tendsto (fun n => ((∑' i : (X n).Site, g ((X n).pos i)).im : ℂ)) atTop
        (𝓝 ((∑' i : Y.Site, g (Y.pos i)).im : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp him
    simpa only [Complex.re_add_im] using hre'.add (him'.mul (tendsto_const_nhds (x := Complex.I)))
  filter_upwards [Metric.tendsto_nhds.mp hglim (ε / 3) (by positivity)] with n hn
  have h1 := hdist (X n) (hX n)
  have h2 := hdist Y hY
  rw [dist_comm] at h2
  calc
    dist (∑' i : (X n).Site, f ((X n).pos i)) (∑' i : Y.Site, f (Y.pos i))
        ≤ dist (∑' i : (X n).Site, f ((X n).pos i)) (∑' i : (X n).Site, g ((X n).pos i)) +
          dist (∑' i : (X n).Site, g ((X n).pos i)) (∑' i : Y.Site, f (Y.pos i)) := dist_triangle _ _ _
    _ ≤ ε / 3 + (dist (∑' i : (X n).Site, g ((X n).pos i)) (∑' i : Y.Site, g (Y.pos i)) +
          dist (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i))) :=
        add_le_add h1 (dist_triangle _ _ _)
    _ < ε := by linarith

/-! ### 5. Eventual `Good θ` from vague convergence to a rigid `D₄` -/

theorem good_of_rigid_limit {X : ℕ → Config} {Y : Config}
    (hv : ConfigD.Vague X Y) (hY : Y.Rigid) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in atTop, (X k).Good θ := by
  obtain ⟨g, e, he⟩ := hY
  have hinj : Function.Injective Y.pos := fun i j hij => by
    rw [he i, he j] at hij; exact e.injective (Subtype.ext (g.injective hij))
  have hcube : ∀ x : E4, Metric.infDist x originCube ≤ 20 → ‖x‖ < 23 := fun x hx => by
    have hne : originCube.Nonempty := ⟨0, fun i => ⟨le_rfl, zero_lt_one⟩⟩
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp (hx.trans_lt (by norm_num : (20 : ℝ) < 21))
    have hsq : ‖y‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖y i‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hy i).1]; nlinarith [(hy i).1, (hy i).2]
        _ = 4 := by norm_num
    have hy2 : ‖y‖ ≤ 2 := by nlinarith [sq_nonneg (‖y‖ - 2)]
    have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa only [dist_zero_right] using dist_triangle x y (0 : E4)
    linarith
  have hrad : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < θ ∧
      (∀ i : ↥(Y.window 24), ‖Y.pos i.val‖ + r ≤ 24 - r) ∧
      ∀ i j : ↥(Y.window 24), dist (Y.pos i.val) (Y.pos j.val) < r + r → i = j := by
    have hsmall : ∀ a : ℝ, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a := fun a ha =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
    have hmargin : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : ↥(Y.window 24), ‖Y.pos i.val‖ + r ≤ 24 - r :=
      Filter.eventually_all.mpr fun i => by
        have hi : ‖Y.pos i.val‖ < 24 := ConfigD.mem_window.mp i.2
        filter_upwards [hsmall ((24 - ‖Y.pos i.val‖) / 2) (by linarith)] with r hr; linarith
    have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : ↥(Y.window 24),
        dist (Y.pos i.val) (Y.pos j.val) < r + r → i = j :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ _ => hij
        · have hd : 0 < dist (Y.pos i.val) (Y.pos j.val) := dist_pos.mpr fun h => hij (Subtype.ext (hinj h))
          filter_upwards [hsmall (dist (Y.pos i.val) (Y.pos j.val) / 2) (half_pos hd)] with r hr hlt
          linarith
    have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    exact (hpos.and ((hsmall 1 one_pos).and ((hsmall θ hθ).and (hmargin.and hsep)))).exists
  obtain ⟨r, hr, hr1, hrθ, hmargin, hsep⟩ := hrad
  have hnear : ∀ᶠ k in atTop, ∀ i : ↥(Y.window 24), ∃ j : (X k).Site, dist ((X k).pos j) (Y.pos i.val) < r := by
    refine Filter.eventually_all.mpr fun i => ?_
    let f : E4 → ℝ := fun x => max 0 (r - dist x (Y.pos i.val))
    have hf : Continuous f := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hf0 : ∀ x, r ≤ dist x (Y.pos i.val) → f x = 0 := fun x hx => max_eq_left (sub_nonpos.mpr hx)
    have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (Y.pos i.val) r) fun x hx => by
      rw [Metric.mem_closedBall] at hx; exact hf0 x (lt_of_not_ge hx).le
    have hpos : 0 < ∑' j : Y.Site, f (Y.pos j) := by
      have hfin_sum : ∑' j : Y.Site, f (Y.pos j) = ∑ j ∈ Y.window (r + ‖Y.pos i.val‖), f (Y.pos j) :=
        tsum_eq_sum fun j hj => hf0 _ (by
          have hge : r + ‖Y.pos i.val‖ ≤ ‖Y.pos j‖ := le_of_not_gt fun h => hj (ConfigD.mem_window.mpr h)
          have ht : ‖Y.pos j‖ ≤ dist (Y.pos j) (Y.pos i.val) + ‖Y.pos i.val‖ := by
            simpa [dist_zero_right] using dist_triangle (Y.pos j) (Y.pos i.val) 0
          linarith)
      rw [hfin_sum]
      refine Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨i.val, ConfigD.mem_window.mpr (by linarith), ?_⟩
      dsimp only [f]; rw [dist_self, sub_zero]; exact hr.trans_le (le_max_right _ _)
    filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt (hv f hf hfc) hpos] with k hk
    by_contra hn
    have hz : ∀ j : (X k).Site, f ((X k).pos j) = 0 := fun j => hf0 _ (le_of_not_gt fun hi => hn ⟨j, hi⟩)
    simp [hz] at hk
  have hcard_le : ∀ᶠ k in atTop, ((X k).window (24 - r)).card ≤ (Y.window 24).card := by
    let f : E4 → ℝ := fun x => max 0 (min 1 ((24 - ‖x‖) / r))
    have hf : Continuous f := continuous_const.max (continuous_const.min ((continuous_const.sub continuous_norm).div_const r))
    have hf0 : ∀ x, 24 ≤ ‖x‖ → f x = 0 := fun x hx =>
      max_eq_left ((min_le_right _ _).trans ((div_le_iff₀ hr).mpr (by linarith)))
    have hf1 : ∀ x, ‖x‖ < 24 - r → f x = 1 := fun x hx => by
      dsimp only [f]; rw [min_eq_left ((le_div_iff₀ hr).mpr (by linarith)), max_eq_right zero_le_one]
    have hfc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 24) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; exact hf0 x (lt_of_not_ge hx).le
    have hupper : ∑' i : Y.Site, f (Y.pos i) ≤ ((Y.window 24).card : ℝ) := by
      rw [tsum_eq_sum (s := Y.window 24) fun i hi => hf0 _ (le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h))]
      calc _ ≤ ∑ _i ∈ Y.window 24, (1 : ℝ) := Finset.sum_le_sum fun _ _ => max_le zero_le_one (min_le_left _ _)
        _ = ((Y.window 24).card : ℝ) := by simp
    filter_upwards [(hv f hf hfc).eventually_lt tendsto_const_nhds (lt_add_of_le_of_pos hupper one_pos)] with k hk
    have hlo : (((X k).window (24 - r)).card : ℝ) ≤ ∑' i : (X k).Site, f ((X k).pos i) := by
      have hsub : (X k).window (24 - r) ⊆ (X k).window 24 := fun i hi =>
        ConfigD.mem_window.mpr ((ConfigD.mem_window.mp hi).trans (by linarith))
      rw [tsum_eq_sum (s := (X k).window 24) fun i hi => hf0 _ (le_of_not_gt fun h => hi (ConfigD.mem_window.mpr h))]
      calc
        (((X k).window (24 - r)).card : ℝ) = ∑ i ∈ (X k).window (24 - r), f ((X k).pos i) := by
          rw [Finset.sum_congr rfl fun i hi => hf1 _ (ConfigD.mem_window.mp hi), Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ (X k).window 24, f ((X k).pos i) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
    have hnat : ((X k).window (24 - r)).card < (Y.window 24).card + 1 := by exact_mod_cast hlo.trans_lt hk
    omega
  let b : ↥(Y.window 24) ≃ {v : D4 // ‖g (v : E4)‖ < 24} :=
    Equiv.subtypeEquiv (p := fun i : Y.Site => i ∈ Y.window 24) (q := fun v : D4 => ‖g (v : E4)‖ < 24) e
      fun i => by rw [ConfigD.mem_window, he i]
  filter_upwards [hnear, hcard_le] with k hk hc
  have hex : ∀ i : ↥(Y.window 24), ∃ j : ↥((X k).window (24 - r)), dist ((X k).pos j.val) (Y.pos i.val) < r := fun i => by
    obtain ⟨j, hj⟩ := hk i
    have ht : ‖(X k).pos j‖ ≤ dist ((X k).pos j) (Y.pos i.val) + ‖Y.pos i.val‖ := by
      simpa [dist_zero_right] using dist_triangle ((X k).pos j) (Y.pos i.val) 0
    exact ⟨⟨j, ConfigD.mem_window.mpr (by linarith [hmargin i])⟩, hj⟩
  choose p hp using hex
  have hpinj : Function.Injective p := fun i j hij => hsep i j (by
    have hi := hp i; rw [hij, dist_comm] at hi
    exact (dist_triangle (Y.pos i.val) ((X k).pos (p j).val) (Y.pos j.val)).trans_lt (add_lt_add hi (hp j)))
  have hpbij : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨hpinj, le_antisymm (Fintype.card_le_of_injective p hpinj) (by simpa [Fintype.card_coe] using hc)⟩
  let a : ↥(Y.window 24) ≃ ↥((X k).window (24 - r)) := Equiv.ofBijective p hpbij
  refine ⟨g, {i : (X k).Site | i ∈ (X k).window (24 - r)}, {v : D4 | ‖g (v : E4)‖ < 24},
    a.symm.trans b, ?_, ?_, ?_⟩
  · intro i hi; exact ConfigD.mem_window.mpr (by linarith [hcube _ hi])
  · intro v hv'; exact (hcube _ hv').trans (by norm_num)
  · intro i; change dist ((X k).pos i.val) (g (e (a.symm i).val : E4)) < θ
    rw [← he (a.symm i).val]
    have hi := hp (a.symm i)
    change dist ((X k).pos (a (a.symm i)).val) (Y.pos (a.symm i).val) < r at hi
    rw [a.apply_symm_apply] at hi
    exact hi.trans hrθ

/-! ### 6. Positive probe, general population/window bounds, and Fourier pairing control -/

/-- Existence of a nonnegative band-limited probe `φ₀ : 𝓢(E4, ℂ)` with `tsupport φ₀ ⊆ B_{1/50}(0) ⊆ B_1(0)`,
`((𝓕 φ₀) x).im = 0`, `0 ≤ ((𝓕 φ₀) x).re`, and `c ≤ ((𝓕 φ₀) x).re` on `‖x‖ ≤ 5` (`c > 0`). -/
theorem exists_positive_probe :
    ∃ (φ₀ : 𝓢(E4, ℂ)) (c : ℝ), 0 < c ∧
      HasCompactSupport (φ₀ : E4 → ℂ) ∧
      tsupport (φ₀ : E4 → ℂ) ⊆ Metric.ball (0 : E4) (1 / 40) ∧
      (∀ x : E4, ((𝓕 φ₀) x).im = 0 ∧ 0 ≤ ((𝓕 φ₀) x).re) ∧
      (∀ x : E4, ‖x‖ ≤ 5 → c ≤ ((𝓕 φ₀) x).re) := by
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := (1 / 200 : ℝ) ^ 2
      rOut := (1 / 100 : ℝ) ^ 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let b : 𝓢(E4, ℂ) := radialBumpSchwartz cut
  have hb0 : ∀ y : E4, 1 / 100 ≤ ‖y‖ → b y = 0 := fun y hy => by
    change ((cut (‖y‖ ^ 2) : ℝ) : ℂ) = 0
    rw [Complex.ofReal_eq_zero]
    exact cut.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (by norm_num) hy 2)
  have hmass : 0 < ∫ y : E4, (b y).re :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4))
      (Complex.continuous_re.comp b.continuous) (b.integrable (μ := volume)).re
      (fun y => by change 0 ≤ ((cut (‖y‖ ^ 2) : ℝ) : ℂ).re; rw [Complex.ofReal_re]; exact cut.nonneg)
      (by
        have h1 : cut 0 = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
        change ((cut (‖(0 : E4)‖ ^ 2) : ℝ) : ℂ).re ≠ 0; simp [h1])
  have him : ∀ x : E4, ((𝓕 b) x).im = 0 := fun x => by
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change starRingEnd ℂ (Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • ((cut (‖y‖ ^ 2) : ℝ) : ℂ)) =
      Complex.exp (((-2 * π * ⟪-y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • ((cut (‖-y‖ ^ 2) : ℝ) : ℂ)
    simp only [smul_eq_mul, norm_neg, inner_neg_left, map_mul, ← Complex.exp_conj, map_neg,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]
  have hlower : ∀ x : E4, ‖x‖ ≤ 5 → Real.cos (π / 4) * (∫ y : E4, (b y).re) ≤ ((𝓕 b) x).re := by
    intro x hx
    let H : E4 → ℂ := fun y => Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * b y
    have hH : Integrable H := (b.integrable (μ := volume)).norm.mono'
      (((Continuous.cexp (by fun_prop)).mul b.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun y => by dsimp only [H]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hre : ((𝓕 b) x).re = ∫ y : E4, (H y).re := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hH).symm
    rw [hre, ← integral_const_mul]
    refine integral_mono ((b.integrable (μ := volume)).re.const_mul _) hH.re fun y => ?_
    by_cases hy : 1 / 100 ≤ ‖y‖
    · simp [H, hb0 y hy]
    · push Not at hy
      have hcos : Real.cos (π / 4) ≤ Real.cos (-2 * π * ⟪y, x⟫_ℝ) := by
        rw [← Real.cos_abs (-2 * π * ⟪y, x⟫_ℝ)]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
        have hi : |⟪y, x⟫_ℝ| ≤ 1 / 100 * 5 := (abs_real_inner_le_norm y x).trans (mul_le_mul hy.le hx (norm_nonneg _) (by norm_num))
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      change Real.cos (π / 4) * ((cut (‖y‖ ^ 2) : ℝ) : ℂ).re ≤
        (Complex.exp (((-2 * π * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * ((cut (‖y‖ ^ 2) : ℝ) : ℂ)).re
      simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hcos cut.nonneg
  let φ₀ : 𝓢(E4, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b b
  have hsupp : tsupport (φ₀ : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (1 / 50) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hx; dsimp only [φ₀]; rw [SchwartzMap.convolution_apply]
    change ∫ y : E4, b y * b (x - y) = 0
    have hz : ∀ y : E4, b y * b (x - y) = 0 := fun y => by
      by_cases hy : 1 / 100 ≤ ‖y‖
      · rw [hb0 y hy, zero_mul]
      · push Not at hy
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
        rw [hb0 (x - y) (by linarith), mul_zero]
    simp [hz]
  have hcomp : HasCompactSupport (φ₀ : E4 → ℂ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 (1 / 50)) (isClosed_tsupport _) hsupp
  have hfourier : ∀ x : E4, (𝓕 φ₀) x = (𝓕 b) x * (𝓕 b) x := fun x => by
    dsimp only [φ₀]; rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]; rfl
  let a : ℝ := Real.cos (π / 4) * ∫ y : E4, (b y).re
  have ha : 0 < a := mul_pos (by rw [Real.cos_pi_div_four]; positivity) hmass
  refine ⟨φ₀, a ^ 2, pow_pos ha 2, hcomp, hsupp.trans (Metric.closedBall_subset_ball (by norm_num)), ?_, ?_⟩
  · intro x
    rw [hfourier x, Complex.mul_im, Complex.mul_re, him x]
    exact ⟨by ring, by nlinarith⟩
  · intro x hx
    rw [hfourier x, Complex.mul_re, him x, mul_zero, sub_zero, ← sq]
    exact pow_le_pow_left₀ ha.le (hlower x hx) 2

/-- **General translation-bounded probe count bound:**
Works for EVERY `X.TranslationBounded` (periodic OR nonperiodic!). -/
theorem probe_count_general {φ₀ : 𝓢(E4, ℂ)} {c : ℝ} (hc : 0 < c)
    (hp : ∀ x : E4, 0 ≤ ((𝓕 φ₀) x).re)
    (hb : ∀ x : E4, ‖x‖ ≤ 5 → c ≤ ((𝓕 φ₀) x).re) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Config), X.TranslationBounded → ∀ p : E4,
      (((X.translate (-p)).window 3).card : ℝ) ^ 2 ≤
        K * (1 + (2 + ‖p‖) ^ 8 * discrepancyError φ₀ X) := by
  let a : ℂ := (1 / 2 : ℂ) * φ₀ 0
  let V : ℝ := volume.real (Metric.ball (0 : E4) 1)
  have hV : 0 < V := by
    dsimp only [V]
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩
  refine ⟨2 * (V * ‖a‖ ^ 2 + 1) / (V * c ^ 2), by positivity, fun X hTB p => ?_⟩
  haveI : Countable X.Site := countable_site X
  let W : Finset X.Site := (X.translate (-p)).window 3
  let S : E4 → ℂ := fun x => ∑' j : X.Site, (𝓕 φ₀) (x - X.pos j)
  let D : E4 → ℂ := fun x => S x - a
  let F : E4 → ℝ := fun x => (1 + ‖x‖)⁻¹ ^ 8 * ‖D x‖ ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by dsimp only [F]; positivity
  -- Uniform bound on S x from uniform_schwartz_sum_bound (no periodicity needed!)
  have hF_int : Integrable F volume := by
    obtain ⟨M, hM, hMb⟩ := uniform_schwartz_sum_bound hTB
      ((𝓕 φ₀).compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E4)))
    have hS_bound : ∀ x : E4, ‖S x‖ ≤ M := fun x => by
      have h1 := hMb x
      have hrew : ∀ j : X.Site, (𝓕 φ₀) (x - X.pos j) =
          ((𝓕 φ₀).compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E4))) (X.pos j - x) := fun j => by
        change (𝓕 φ₀) (x - X.pos j) = (𝓕 φ₀) (-(X.pos j - x)); rw [neg_sub]
      dsimp only [S]; simp_rw [hrew]
      exact (norm_tsum_le_tsum_norm h1.1).trans h1.2
    have hS_meas : Measurable S :=
      Measurable.tsum fun j => ((𝓕 φ₀).continuous.comp (continuous_id.sub continuous_const)).measurable
    have hw_int : Integrable (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) volume := by
      have h1 : Integrable (fun x : E4 => (1 + ‖x‖) ^ (-(8 : ℝ))) volume :=
        integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    refine (hw_int.mul_const ((M + ‖a‖) ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hw_m : Measurable (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) :=
        ((continuous_const.add continuous_norm).inv₀ (fun x => (by positivity : (0 : ℝ) < 1 + ‖x‖).ne')).pow 8 |>.measurable
      exact (hw_m.mul ((hS_meas.sub measurable_const).norm.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hF0 x)]
      have hD_le : ‖D x‖ ≤ M + ‖a‖ := (norm_sub_le (S x) a).trans (add_le_add (hS_bound x) le_rfl)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD_le 2) (by positivity)
  have hs : ∀ x : E4, Summable (fun j : X.Site => (𝓕 φ₀) (x - X.pos j)) := fun x => by
    have hsum := hTB.summable_schwartz
      (((𝓕 φ₀).compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E4))).compSubConstCLM ℂ x)
    refine hsum.congr fun j => ?_
    change (𝓕 φ₀) (-(X.pos j - x)) = (𝓕 φ₀) (x - X.pos j); rw [neg_sub]
  have hcount : ∀ x ∈ Metric.ball p 1, (W.card : ℝ) * c ≤ (S x).re := by
    intro x hx
    refine ge_of_tendsto ((Complex.continuous_re.tendsto (S x)).comp (hs x).hasSum) ?_
    filter_upwards [eventually_ge_atTop W] with s hWs
    have hre : (∑ j ∈ s, (𝓕 φ₀) (x - X.pos j)).re = ∑ j ∈ s, ((𝓕 φ₀) (x - X.pos j)).re :=
      map_sum Complex.reCLM _ s
    change (W.card : ℝ) * c ≤ (∑ j ∈ s, (𝓕 φ₀) (x - X.pos j)).re
    rw [hre]
    have h1 : ∑ _j ∈ W, c ≤ ∑ j ∈ W, ((𝓕 φ₀) (x - X.pos j)).re :=
      Finset.sum_le_sum fun j hj => hb _ (by
        have hj' : ‖X.pos j + -p‖ < 3 := (Set.Finite.mem_toFinset ((X.translate (-p)).finite 3)).mp hj
        rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm] at hj'
        rw [← dist_eq_norm]; linarith [Metric.mem_ball.mp hx, dist_triangle x p (X.pos j)])
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hWs fun j _ _ => hp _)
  let R : ℝ := (2 + ‖p‖) ^ 8
  let L : ℝ := ((W.card : ℝ) * c) ^ 2 - 2 * ‖a‖ ^ 2
  have hlocal : ∀ x ∈ Metric.ball p 1, L ≤ 2 * R * F x := fun x hx => by
    have hsc : (W.card : ℝ) * c ≤ ‖D x‖ + ‖a‖ :=
      (hcount x hx).trans ((Complex.re_le_norm _).trans (by dsimp only [D]; simpa using norm_add_le (S x - a) a))
    have hsq : ((W.card : ℝ) * c) ^ 2 ≤ (‖D x‖ + ‖a‖) ^ 2 := pow_le_pow_left₀ (by positivity) hsc 2
    have hxp : ‖x - p‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hnorm : 1 + ‖x‖ ≤ 2 + ‖p‖ := by have := norm_add_le (x - p) p; rw [sub_add_cancel] at this; linarith
    have hw : ‖D x‖ ^ 2 ≤ R * F x := by
      have heq : ‖D x‖ ^ 2 = (1 + ‖x‖) ^ 8 * F x := by
        dsimp only [F]; rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [heq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm 8) (hF0 x)
    dsimp only [L]; nlinarith [sq_nonneg (‖D x‖ - ‖a‖)]
  have hvol : volume.real (Metric.ball p 1) = V := by
    simp only [V, Measure.real_def, InnerProductSpace.volume_ball]
  have hbound : V * L ≤ 2 * R * discrepancyError φ₀ X := by
    have hmeas : MeasurableSet (Metric.ball p 1) := Metric.isOpen_ball.measurableSet
    have hi : Integrable ((Metric.ball p 1).indicator (fun _ : E4 => L)) volume :=
      (integrable_indicator_iff hmeas).mpr (integrableOn_const (hs := measure_ball_lt_top.ne))
    calc
      V * L = ∫ x : E4, (Metric.ball p 1).indicator (fun _ : E4 => L) x := by
        rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul]; change V * L = volume.real (Metric.ball p 1) * L; rw [hvol]
      _ ≤ ∫ x : E4, 2 * R * F x := integral_mono hi (hF_int.const_mul (2 * R)) fun x => by
        by_cases hx : x ∈ Metric.ball p 1
        · rw [Set.indicator_of_mem hx]; exact hlocal x hx
        · rw [Set.indicator_of_notMem hx]; exact mul_nonneg (by positivity) (hF0 x)
      _ = 2 * R * discrepancyError φ₀ X := integral_const_mul _ _
  have herr : 0 ≤ discrepancyError φ₀ X := integral_nonneg hF0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < V * c ^ 2)]
  calc
    (((X.translate (-p)).window 3).card : ℝ) ^ 2 * (V * c ^ 2)
        = V * L + 2 * V * ‖a‖ ^ 2 := by
      change (W.card : ℝ) ^ 2 * (V * c ^ 2) = V * L + 2 * V * ‖a‖ ^ 2
      dsimp only [L]; ring
    _ ≤ 2 * R * discrepancyError φ₀ X + 2 * V * ‖a‖ ^ 2 := add_le_add hbound le_rfl
    _ ≤ 2 * R * discrepancyError φ₀ X + 2 * V * ‖a‖ ^ 2 +
          (2 + 2 * V * ‖a‖ ^ 2 * (R * discrepancyError φ₀ X)) :=
        le_add_of_nonneg_right (by dsimp only [R]; positivity)
    _ = 2 * (V * ‖a‖ ^ 2 + 1) * (1 + (2 + ‖p‖) ^ 8 * discrepancyError φ₀ X) := by dsimp only [R]; ring

theorem population_le_window_three (X : Config) : X.population ≤ (X.window 3).card := by
  have hsub : {i : X.Site | X.pos i ∈ originCube} ⊆ (X.window 3 : Set X.Site) := by
    intro i hi
    rw [Finset.mem_coe, ConfigD.mem_window]
    have hsq : ‖X.pos i‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ r : Fin 4, ‖X.pos i r‖ ^ 2 ≤ ∑ _r : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hi r).1]; nlinarith [(hi r).1, (hi r).2]
        _ = 4 := by norm_num
    nlinarith [norm_nonneg (X.pos i)]
  have hcard := Set.ncard_le_ncard hsub (X.window 3).finite_toSet
  rwa [Set.ncard_coe_finset] at hcard

/-- Uniform polynomial window bound for ANY `X.TranslationBounded` from `probe_count_general`. -/
theorem window_poly_bound_of_probe {φ₀ : 𝓢(E4, ℂ)} {K : ℝ} (hK : 0 < K)
    (hprobe : ∀ (X : Config), X.TranslationBounded → ∀ p : E4,
      (((X.translate (-p)).window 3).card : ℝ) ^ 2 ≤ K * (1 + (2 + ‖p‖) ^ 8 * discrepancyError φ₀ X)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (X : Config), X.TranslationBounded → discrepancyError φ₀ X ≤ 1 →
      ∀ j : ℕ, ((X.window j).card : ℝ) ≤ C_p * (1 + (j : ℝ)) ^ 8 := by
  refine ⟨81 * (K + 1) * 4 ^ 4, by positivity, fun X hTB herr j => ?_⟩
  -- Cover open ball B_j(0) by integer grid points z ∈ [-j, j]^4 with balls of radius 3!
  let G : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(j : ℤ)) (j : ℤ)
  have hcov : X.window j ⊆ G.biUnion fun z => (X.translate (-intVec z)).window 3 := by
    intro i hi
    have hlt : ‖X.pos i‖ < (j : ℝ) := ConfigD.mem_window.mp hi
    let z : Fin 4 → ℤ := fun r => ⌊X.pos i r⌋
    refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
      have hr : |X.pos i r| < (j : ℝ) := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (X.pos i) r).trans_lt hlt
      have hfl1 : (z r : ℝ) ≤ X.pos i r := Int.floor_le _
      have hfl2 : X.pos i r < (z r : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : (-(j : ℤ) : ℝ) ≤ (z r : ℝ) := by
        have hlt' : -(j : ℝ) < (z r : ℝ) + 1 := by linarith [(abs_lt.mp hr).1]
        have h1 : -(j : ℤ) - 1 < z r := by exact_mod_cast (by push_cast; linarith : ((-(j : ℤ) - 1 : ℤ) : ℝ) < (z r : ℝ))
        exact_mod_cast (by omega : -(j : ℤ) ≤ z r)
      have hhi : (z r : ℝ) ≤ (j : ℝ) := by linarith [(abs_lt.mp hr).2]
      exact ⟨(Int.cast_le (R := ℝ)).mp (by simpa using hlo), (Int.cast_le (R := ℝ)).mp (by simpa using hhi)⟩
    · refine (Set.Finite.mem_toFinset ((X.translate (-intVec z)).finite 3)).mpr ?_
      change ‖X.pos i + -intVec z‖ < 3
      have hsq : ‖X.pos i + -intVec z‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin 4, ‖(X.pos i + -intVec z) r‖ ^ 2 ≤ ∑ _r : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
              have hfl1 : (z r : ℝ) ≤ X.pos i r := Int.floor_le _
              have hfl2 : X.pos i r < (z r : ℝ) + 1 := Int.lt_floor_add_one _
              change ‖X.pos i r + -(z r : ℝ)‖ ^ 2 ≤ 1
              rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; nlinarith
          _ = 4 := by norm_num
      nlinarith [norm_nonneg (X.pos i + -intVec z)]
  have hcard_le : ((X.window j).card : ℝ) ≤ ∑ z ∈ G, (((X.translate (-intVec z)).window 3).card : ℝ) := by
    have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hG_card : (G.card : ℝ) ≤ (3 * (1 + (j : ℝ))) ^ 4 := by
    have h1 : G.card = (2 * j + 1) ^ 4 := by
      simp [G, Fintype.card_piFinset, Int.card_Icc]
      have htn : ((j : ℤ) + 1 + (j : ℤ)).toNat = 2 * j + 1 := by omega
      rw [htn]
    rw [h1]; push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hterm : ∀ z ∈ G, (((X.translate (-intVec z)).window 3).card : ℝ) ≤ (K + 1) * (4 * (1 + (j : ℝ))) ^ 4 := by
    intro z hz
    have hz_norm : ‖intVec z‖ ≤ 2 * (j : ℝ) := by
      have hsq : ‖intVec z‖ ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin 4, ‖(z r : ℝ)‖ ^ 2 ≤ ∑ _r : Fin 4, (j : ℝ) ^ 2 := Finset.sum_le_sum fun r _ => by
              have hmem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz r)
              have habs : |(z r : ℝ)| ≤ (j : ℝ) := abs_le.mpr
                ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 4 * (j : ℝ) ^ 2 := by simp
      nlinarith [norm_nonneg (intVec z)]
    have h2z : 2 + ‖intVec z‖ ≤ 2 * (1 + (j : ℝ)) := by linarith
    have hpb := hprobe X hTB (intVec z)
    have h1 : 1 + (2 + ‖intVec z‖) ^ 8 * discrepancyError φ₀ X ≤ (4 * (1 + (j : ℝ))) ^ 8 := by
      have hpow : (2 + ‖intVec z‖) ^ 8 ≤ (2 * (1 + (j : ℝ))) ^ 8 := pow_le_pow_left₀ (by positivity) h2z 8
      have herr0 : 0 ≤ discrepancyError φ₀ X := integral_nonneg fun _ => by positivity
      have hge1 : (1 : ℝ) ≤ (2 * (1 + (j : ℝ))) ^ 8 := one_le_pow₀ (by linarith)
      have h4 : (4 * (1 + (j : ℝ))) ^ 8 = 256 * (2 * (1 + (j : ℝ))) ^ 8 := by ring
      nlinarith
    have hsq_le : (((X.translate (-intVec z)).window 3).card : ℝ) ^ 2 ≤
        ((K + 1) * (4 * (1 + (j : ℝ))) ^ 4) ^ 2 := by
      have hK_le : K ≤ (K + 1) ^ 2 := by nlinarith
      calc
        (((X.translate (-intVec z)).window 3).card : ℝ) ^ 2
            ≤ K * (4 * (1 + (j : ℝ))) ^ 8 := hpb.trans (mul_le_mul_of_nonneg_left h1 hK.le)
        _ ≤ (K + 1) ^ 2 * (4 * (1 + (j : ℝ))) ^ 8 := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = ((K + 1) * (4 * (1 + (j : ℝ))) ^ 4) ^ 2 := by ring
    have hpos_rhs : 0 ≤ (K + 1) * (4 * (1 + (j : ℝ))) ^ 4 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) ((X.translate (-intVec z)).window 3).card, hpos_rhs]
  calc
    ((X.window j).card : ℝ)
        ≤ (G.card : ℝ) * ((K + 1) * (4 * (1 + (j : ℝ))) ^ 4) := by
      exact hcard_le.trans (by simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm)
    _ ≤ (3 * (1 + (j : ℝ))) ^ 4 * ((K + 1) * (4 * (1 + (j : ℝ))) ^ 4) :=
      mul_le_mul_of_nonneg_right hG_card (by positivity)
    _ = 81 * (K + 1) * 4 ^ 4 * (1 + (j : ℝ)) ^ 8 := by ring

theorem bounded_limit_of_probe {X : ℕ → Config} {Y : Config} {φ₀ : 𝓢(E4, ℂ)} {K : ℝ}
    (hv : ConfigD.Vague X Y) (hK : 0 < K)
    (hprobe : ∀ (W : Config), W.TranslationBounded → ∀ p : E4,
      (((W.translate (-p)).window 3).card : ℝ) ^ 2 ≤ K * (1 + (2 + ‖p‖) ^ 8 * discrepancyError φ₀ W))
    (hTB : ∀ n, (X n).TranslationBounded)
    (he : Tendsto (fun n => discrepancyError φ₀ (X n)) atTop (𝓝 0)) : Y.TranslationBounded := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * K + 1)
  refine ⟨M, fun t => ?_⟩
  suffices (((Y.translate t).window 1).card : ℝ) ≤ M by exact_mod_cast this
  apply window_bound_limit (vague_translate hv t)
  have ht := he.const_mul ((2 + ‖-t‖) ^ 8)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  have hb := hprobe (X n) (hTB n) (-t)
  rw [neg_neg] at hb
  have hcard : (((X n).translate t).window (1 + 1)).card ≤ (((X n).translate t).window 3).card :=
    Finset.card_le_card fun _ hi => ConfigD.mem_window.mpr ((ConfigD.mem_window.mp hi).trans (by norm_num))
  refine (Nat.cast_le.mpr hcard).trans ?_
  have h1 := mul_lt_mul_of_pos_left (add_lt_add_right hn (1 : ℝ)) hK
  have h2 := sq_nonneg ((((X n).translate t).window 3).card - (1 : ℝ) / 2)
  nlinarith

/-- Fourier transform of reflected Schwartz function `φ(-·)` equals `(𝓕 φ)(-·)`. -/
theorem fourier_comp_neg (φ : 𝓢(E4, ℂ)) (y : E4) :
    (𝓕 (φ.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E4)))) y =
      (𝓕 φ) (-y) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change Complex.exp (((-2 * π * ⟪-ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ (-(-ξ)) =
    Complex.exp (((-2 * π * ⟪ξ, -y⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ ξ
  simp only [inner_neg_left, inner_neg_right, neg_neg]

/-- **General Fourier pairing control from `discrepancyError` (Sections 6 & 7):**
If `φ, f : 𝓢(E4, ℂ)` with `∀ ξ, φ (-ξ) * f ξ = f ξ` and `(f 0 = 0 ∨ φ 0 = 1)`, then there exists
`C_f ≥ 0` (independent of `X`) such that for EVERY `X.TranslationBounded`:
`‖(∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0‖ ≤ C_f * Real.sqrt (discrepancyError φ X)`. -/
theorem pairing_le_discrepancy (φ f : 𝓢(E4, ℂ))
    (hcov : ∀ ξ : E4, φ (-ξ) * f ξ = f ξ) (h0 : f 0 = 0 ∨ φ 0 = 1) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ (X : Config), X.TranslationBounded →
      ‖(∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0‖ ≤
        C_f * Real.sqrt (discrepancyError φ X) := by
  let g : E4 → ℝ := fun x => (1 + ‖x‖) ^ 4 * ‖(𝓕 f) x‖
  have hg_mem : MemLp g 2 volume := by
    obtain ⟨B, hB⟩ := (𝓕 f).decay' 0 0
    obtain ⟨B2, hB2⟩ := (𝓕 f).decay' 10 0
    have hdom : ∀ x : E4, ‖g x‖ ≤ (2 ^ 10 * (max B 0 + max B2 0)) * (1 + ‖x‖) ^ (-(6 : ℝ)) := by
      intro x
      dsimp only [g]
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h10 : (1 + ‖x‖) ^ 10 * ‖(𝓕 f) x‖ ≤ 2 ^ 10 * (max B 0 + max B2 0) := by
        have hi0 : ‖(𝓕 f) x‖ ≤ max B 0 := by
          have := hB x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        have hi2 : ‖x‖ ^ 10 * ‖(𝓕 f) x‖ ≤ max B2 0 := by
          have := hB2 x; simp only [norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
        by_cases hx1 : ‖x‖ ≤ 1
        · have hp : (1 + ‖x‖) ^ 10 ≤ 2 ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
          nlinarith [le_max_right B2 0, norm_nonneg ((𝓕 f) x)]
        · push Not at hx1
          have hp : (1 + ‖x‖) ^ 10 ≤ (2 * ‖x‖) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
          rw [mul_pow] at hp
          nlinarith [le_max_right B 0, norm_nonneg ((𝓕 f) x)]
      have hpos : 0 < (1 + ‖x‖) ^ 6 := by positivity
      calc
        (1 + ‖x‖) ^ 4 * ‖(𝓕 f) x‖ = ((1 + ‖x‖) ^ 10 * ‖(𝓕 f) x‖) * ((1 + ‖x‖) ^ 6)⁻¹ := by
          field_simp [hpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right h10 (by positivity)
    have hint_sq : Integrable (fun x : E4 => ((2 ^ 10 * (max B 0 + max B2 0)) * (1 + ‖x‖) ^ (-(6 : ℝ))) ^ 2) volume := by
      have h1 : Integrable (fun x : E4 => (1 + ‖x‖) ^ (-(12 : ℝ))) volume :=
        integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
      refine (h1.const_mul ((2 ^ 10 * (max B 0 + max B2 0)) ^ 2)).congr (Eventually.of_forall fun x => ?_)
      dsimp only; symm
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖x‖) ^ (-(6 : ℝ))) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    refine (memLp_two_iff_integrable_sq (by fun_prop : Continuous g).aestronglyMeasurable).mpr ?_
    refine hint_sq.mono' ((by fun_prop : Continuous g).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hgx : 0 ≤ g x := by dsimp only [g]; positivity
    exact pow_le_pow_left₀ hgx (by simpa [Real.norm_of_nonneg hgx] using hdom x) 2
  refine ⟨Real.sqrt (∫ x : E4, g x ^ 2), Real.sqrt_nonneg _, fun X hTB => ?_⟩
  haveI : Countable X.Site := countable_site X
  let φ_neg : 𝓢(E4, ℂ) := φ.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ (M := E4))
  have hmul_eq : mulSchwartz φ_neg f = f := by
    ext ξ; rw [mulSchwartz_apply]; exact hcov ξ
  have hsum_id : ∑' j : X.Site, (𝓕 f) (X.pos j) =
      ∫ x : E4, (∑' j : X.Site, (𝓕 φ) (x - X.pos j)) * (𝓕 f) x := by
    have hts : ∑' j : X.Site, (𝓕 (mulSchwartz φ_neg f)) (X.pos j) =
        ∫ y : E4, (∑' j : X.Site, (𝓕 φ_neg) (X.pos j - y)) * (𝓕 f) y :=
      tsum_fourier_mulSchwartz (n := 4) hTB φ_neg f
    have h1 : (∑' j : X.Site, (𝓕 f) (X.pos j)) =
        ∑' j : X.Site, (𝓕 (mulSchwartz φ_neg f)) (X.pos j) := by
      congr 1; funext j; rw [hmul_eq]
    rw [h1, hts]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact congrArg (· * (𝓕 f) x) (tsum_congr fun j => (fourier_comp_neg φ (X.pos j - x)).trans (by rw [neg_sub]))
  have hconst_id : (1 / 2 : ℂ) * f 0 = ∫ x : E4, ((1 / 2 : ℂ) * φ 0) * (𝓕 f) x := by
    rw [integral_const_mul]
    have hinv : ∫ x : E4, (𝓕 f) x = f 0 := by
      have h1 : (𝓕⁻ (𝓕 f)) 0 = f 0 := by rw [FourierPair.fourierInv_fourier_eq]
      rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [hinv]
    rcases h0 with hf0 | hφ0
    · rw [hf0, mul_zero, mul_zero]
    · rw [hφ0, mul_one]
  -- Combine into ∫ x, (S x - (1/2) φ 0) * (𝓕 f) x and apply Cauchy-Schwarz!
  obtain ⟨M, hM, hMb⟩ := uniform_schwartz_sum_bound hTB (𝓕 φ_neg)
  let S : E4 → ℂ := fun x => ∑' j : X.Site, (𝓕 φ) (x - X.pos j)
  let D : E4 → ℂ := fun x => S x - (1 / 2 : ℂ) * φ 0
  have hS_bound : ∀ x : E4, ‖S x‖ ≤ M := fun x => by
    have hrew : ∀ j : X.Site, (𝓕 φ) (x - X.pos j) = (𝓕 φ_neg) (X.pos j - x) := fun j =>
      ((fourier_comp_neg φ (X.pos j - x)).trans (by rw [neg_sub])).symm
    dsimp only [S]; simp_rw [hrew]
    exact (norm_tsum_le_tsum_norm (hMb x).1).trans (hMb x).2
  have hS_meas : Measurable S :=
    Measurable.tsum fun j => ((𝓕 φ).continuous.comp (continuous_id.sub continuous_const)).measurable
  have hint_S : Integrable (fun x : E4 => S x * (𝓕 f) x) volume :=
    ((𝓕 f).integrable (μ := volume)).norm.const_mul M |>.mono'
      (hS_meas.aestronglyMeasurable.mul (𝓕 f).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS_bound x) (norm_nonneg _))
  have hint_c : Integrable (fun x : E4 => ((1 / 2 : ℂ) * φ 0) * (𝓕 f) x) volume :=
    ((𝓕 f).integrable (μ := volume)).const_mul _
  have hdiff_eq : (∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0 = ∫ x : E4, D x * (𝓕 f) x := by
    rw [hsum_id, hconst_id, ← integral_sub hint_S hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [D]; ring
  rw [hdiff_eq]
  let u : E4 → ℝ := fun x => (1 + ‖x‖)⁻¹ ^ 4 * ‖D x‖
  have hu_mem : MemLp u 2 volume := by
    have hw_int : Integrable (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) volume := by
      have h1 : Integrable (fun x : E4 => (1 + ‖x‖) ^ (-(8 : ℝ))) volume :=
        integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    have hu_meas : AEStronglyMeasurable u volume :=
      ((((continuous_const.add continuous_norm).inv₀ fun x =>
          (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)).ne').pow 4).measurable.mul
        (hS_meas.sub measurable_const).norm).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hu_meas).mpr ?_
    refine (hw_int.mul_const ((M + ‖(1 / 2 : ℂ) * φ 0‖) ^ 2)).mono' (hu_meas.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hD_le : ‖D x‖ ≤ M + ‖(1 / 2 : ℂ) * φ 0‖ :=
      (norm_sub_le _ _).trans (add_le_add (hS_bound x) le_rfl)
    have hsq : u x ^ 2 = (1 + ‖x‖)⁻¹ ^ 8 * ‖D x‖ ^ 2 := by dsimp only [u]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD_le 2) (by positivity)
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => by show 0 ≤ u x; dsimp only [u]; positivity)
    (Eventually.of_forall fun x => by show 0 ≤ g x; dsimp only [g]; positivity)
    (by simpa using hu_mem) (by simpa using hg_mem)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hu_sq_eq : ∫ x : E4, u x ^ 2 = discrepancyError φ X := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [u, D, S]; ring
  rw [hu_sq_eq] at hcs
  calc
    ‖∫ x : E4, D x * (𝓕 f) x‖ ≤ ∫ x : E4, ‖D x * (𝓕 f) x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : E4, u x * g x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [u, g]
      rw [norm_mul, inv_pow]
      field_simp [show (1 + ‖x‖) ^ 4 ≠ 0 by positivity]
    _ ≤ Real.sqrt (discrepancyError φ X) * Real.sqrt (∫ x : E4, g x ^ 2) := hcs
    _ = Real.sqrt (∫ x : E4, g x ^ 2) * Real.sqrt (discrepancyError φ X) := mul_comm _ _

/-! ### 7. Bad-cube selection (from companion 309-G) -/

theorem select_bad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D e q : Ω → ℝ} {bad : Ω → Prop} {K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (he : ∀ x, 0 ≤ e x) (hq : ∀ x, 0 ≤ q x)
    (hD : Integrable D μ) (hi : Integrable e μ) (hj : Integrable q μ)
    (hb : ∀ x, bad x → D x ≤ K * (1 + e x))
    (hg : ∀ x, ¬ bad x → D x = 0)
    (hsmall : K * ((∫ x, q x ∂μ) + (1 + ε⁻¹) * (∫ x, e x ∂μ)) < ∫ x, D x ∂μ) :
    ∃ x, bad x ∧ q x < 1 ∧ e x < ε := by
  by_contra hn
  have hle : ∀ x : Ω, D x ≤ K * (q x + (1 + ε⁻¹) * e x) := fun x => by
    have hx := he x; have hy := hq x
    by_cases h : bad x
    · refine (hb x h).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      rcases lt_or_ge (q x) 1 with hq' | hq'
      · have ht : ε ≤ e x := le_of_not_gt fun h' => hn ⟨x, h, hq', h'⟩
        have : 1 ≤ ε⁻¹ * e x := by rwa [le_inv_mul_iff₀ hε, mul_one]
        linarith
      · linarith [mul_nonneg (inv_nonneg.mpr hε.le) hx]
    · rw [hg x h]; positivity
  have h := integral_mono hD ((hj.add (hi.const_mul (1 + ε⁻¹))).const_mul K) hle
  simp only [Pi.add_apply, integral_const_mul, integral_add hj (hi.const_mul (1 + ε⁻¹))] at h
  exact hsmall.not_ge h

theorem badMass_eq_integral {X : Config} (P : Presentation X) (θ : ℝ) :
    P.badMass θ = ∫ t, Config.defect (X.translate t) θ ∂P.law := by
  rw [Presentation.law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem positive_bad_mass {E J gain S b c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hS : 0 ≤ S) (hJ : 0 ≤ J) (hGain : 0 ≤ gain)
    (hs : c * S - C * b ≤ E) (hbetter : E + J ≤ -gain)
    (hn : b = 0 → S = 0 → gain ≠ 0) :
    0 < b ∧ J + gain + c * S ≤ C * b ∧ J ≤ C * b ∧ gain ≤ C * b := by
  have hcs := mul_nonneg hc.le hS
  have h : J + gain + c * S ≤ C * b := by linarith
  refine ⟨?_, h, by linarith, by linarith⟩
  by_contra hb; push Not at hb
  have h' := mul_nonpos_of_nonneg_of_nonpos hC.le hb
  have hb0 : b = 0 := (mul_eq_zero.mp (by linarith : C * b = 0)).resolve_left hC.ne'
  have hs0 : S = 0 := (mul_eq_zero.mp (by linarith : c * S = 0)).resolve_left hc.ne'
  exact hn hb0 hs0 (by linarith)

theorem select_translation {X : Config} (P : Presentation X) {e q : E4 → ℝ}
    {K ε θ : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (he : ∀ x, 0 ≤ e x) (hq : ∀ x, 0 ≤ q x)
    (hD : Integrable (fun t => Config.defect (X.translate t) θ) P.law)
    (hi : Integrable e P.law) (hj : Integrable q P.law)
    (hb : ∀ t, 1 + (Config.population (X.translate t) : ℝ) ^ 2 ≤ K * (1 + e t))
    (hs : K * ((∫ t, q t ∂P.law) + (1 + ε⁻¹) * (∫ t, e t ∂P.law)) < P.badMass θ) :
    ∃ t, ¬ Config.Good (X.translate t) θ ∧ q t < 1 ∧ e t < ε := by
  rw [badMass_eq_integral] at hs
  exact select_bad P.law hK hε he hq hD hi hj (fun x h => by simpa [Config.defect, h] using hb x)
    (fun x h => by simp [Config.defect, not_not.mp h]) hs

end AnnularFourierD4.LimitTools
