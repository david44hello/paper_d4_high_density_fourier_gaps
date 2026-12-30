-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinHeights
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two combs at the critical line gap (Part V, §4)

The logarithmic field is independent of the window inside the gap. This
gives a single entire product whose remainder has arbitrarily small
exponential type in the imaginary direction. A half-plane maximum principle
makes the remainder constant, and the two progressions count all zeros.
-/

@[expose] public section
noncomputable section
namespace Projected

set_option autoImplicit false

open FourierGaps FourierGaps.Line MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff Classical

variable {f : ℂ → ℂ}

/-! ## Zero exponential type -/

-- Damp on the right half-plane. The constant in the growth hypothesis
-- can depend on ε, whereas the bound on the imaginary axis stays fixed.
private theorem right_bound {M : ℝ} (hf : Differentiable ℂ f)
    (haxis : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re →
      ‖f z‖ ≤ C * Real.exp (ε * z.re))
    (z : ℂ) (hz : 0 ≤ z.re) : ‖f z‖ ≤ M := by
  have hlim : Tendsto (fun ε : ℝ => ‖Complex.exp (-(ε : ℂ) * z) * f z‖)
      (𝓝[>] 0) (𝓝 ‖f z‖) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC⟩ := h ε hε
  let g (w : ℂ) := Complex.exp (-(ε : ℂ) * w) * f w
  have hg : Differentiable ℂ g := ((differentiable_id.const_mul _).cexp).mul hf
  have norm_g (w : ℂ) : ‖g w‖ = Real.exp (-(ε * w.re)) * ‖f w‖ := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  have gb (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ C := by
    rw [norm_g]
    refine (mul_le_mul_of_nonneg_left (hC w hw) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g) (z := z)
    hg.diffContOnCl ⟨0, by norm_num, 0, .of_bound C ?_⟩ ?_ ?_ hz
  · refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    simpa using gb w (le_of_lt hw)
  · refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact gb x hx
  · intro x
    have hx : ((x : ℂ) * Complex.I).re = 0 := by simp
    rw [norm_g, hx, mul_zero, neg_zero, Real.exp_zero, one_mul]
    exact haxis _ hx

private theorem upper_bound {M : ℝ} (hf : Differentiable ℂ f)
    (haxis : ∀ z : ℂ, z.im = 0 → ‖f z‖ ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (ε * |z.im|))
    (z : ℂ) (hz : 0 ≤ z.im) : ‖f z‖ ≤ M := by
  let g (w : ℂ) := f (w * Complex.I)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.mul_const _)
  have hrot : g (-(z * Complex.I)) = f z := by simp [g, mul_assoc]
  rw [← hrot]
  refine right_bound hg (fun w hw => haxis _ (by simpa using hw)) ?_ _ (by simpa)
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun w hw => by simpa [g, abs_of_nonneg hw] using hC (w * Complex.I)⟩

/-- An entire function of arbitrarily small exponential type in the imaginary
direction, uniformly in the real coordinate, is constant. -/
theorem zero_bandwidth_liouville (hf : Differentiable ℂ f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (ε * |z.im|)) :
    ∀ z w, f z = f w := by
  obtain ⟨M, hM⟩ := h 1 one_pos
  have haxis (z : ℂ) (hz : z.im = 0) : ‖f z‖ ≤ M := by simpa [hz] using hM z
  apply hf.apply_eq_apply_of_bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_total 0 z.im with hz | hz
  · exact upper_bound hf haxis h z hz
  have hneg : Differentiable ℂ (fun w => f (-w)) := hf.comp differentiable_id.neg
  rw [← neg_neg z]
  refine upper_bound hneg (fun w hw => haxis _ (by simp [hw])) ?_ _ (by simpa)
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun w => by simpa only [Complex.neg_im, abs_neg] using hC (-w)⟩

/-! ## Independence of the logarithmic field from the window -/

private theorem cutoff_continuous (W : Window) (z : ℂ) :
    Continuous (fun s => W.cutoff s * freq s z) := by
  apply W.smooth.continuous.mul
  unfold freq
  fun_prop

private theorem extend_integral (W : Window) {d : ℝ} (hd : W.c ≤ d) (z : ℂ) :
    W.J z = 2 * Real.pi * Complex.I * (∫ s in (0 : ℝ)..d, W.cutoff s * freq s z) := by
  have ht : (∫ s in W.c..d, W.cutoff s * freq s z) = ∫ _ in W.c..d, (0 : ℂ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hd
    intro s hs
    dsimp only
    rw [W.outside s (hs.1.le.trans (le_abs_self _)), zero_mul]
  have hc := cutoff_continuous W z
  rw [Window.J, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 W.c) (hc.intervalIntegrable W.c d), ht]
  simp

-- Only the positive frequencies of the difference enter J. Both cutoffs
-- equal one near the origin, so a smooth step selects exactly this half.
private theorem window_difference_test (W V : Window) (z : ℂ) :
    ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧ tsupport φ ⊆ Set.Icc 0 (max W.c V.c) ∧
      φ 0 = 0 ∧ ∀ t : ℝ, W.J (z - t) - V.J (z - t) =
        2 * Real.pi * Complex.I * (𝓕 φ) t := by
  let a := min W.a V.a
  let d := max W.c V.c
  have ha : 0 < a := lt_min W.pos V.pos
  have hd : 0 ≤ d := (W.pos.trans W.lt).le.trans (le_max_left _ _)
  let χ (s : ℝ) := (Real.smoothTransition (s / a) : ℂ) * (W.cutoff s - V.cutoff s)
  have hχ : ContDiff ℝ ∞ χ := by
    apply ContDiff.mul _ (W.smooth.sub V.smooth)
    exact Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const a))
  have hn (s : ℝ) (hs : s ≤ 0) : χ s = 0 := by
    simp [χ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs ha.le)]
  have hp (s : ℝ) (hs : 0 ≤ s) : χ s = W.cutoff s - V.cutoff s := by
    rcases le_total s a with hl | hl
    · rw [← abs_of_nonneg hs] at hl
      simp [χ, W.inside s (hl.trans (min_le_left _ _)), V.inside s (hl.trans (min_le_right _ _))]
    · simp [χ, Real.smoothTransition.one_of_one_le ((one_le_div ha).mpr hl)]
  have hout (s : ℝ) (hs : s ∉ Set.Icc 0 d) : χ s = 0 := by
    rcases le_total s 0 with h | h
    · exact hn s h
    have ht : d ≤ |s| := (le_of_not_ge fun h' => hs ⟨h, h'⟩).trans (le_abs_self _)
    rw [hp s h, W.outside s ((le_max_left _ _).trans ht),
      V.outside s ((le_max_right _ _).trans ht), sub_self]
  let F (s : ℝ) := χ s * freq s z
  have hsupp : tsupport F ⊆ Set.Icc 0 d := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    by_contra h
    exact hs (by simp [F, hout s h])
  have hk : HasCompactSupport F :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport F) hsupp
  have hF : ContDiff ℝ ∞ F := by
    have coe_smooth : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
    exact hχ.mul ((contDiff_const.mul coe_smooth).mul contDiff_const).cexp
  let φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hk hF
  have hφ (s : ℝ) : φ s = χ s * freq s z := rfl
  refine ⟨φ, hk, hsupp, by rw [hφ, hn 0 le_rfl, zero_mul], ?_⟩
  intro t
  have hi : (∫ s in (0 : ℝ)..d,
      W.cutoff s * freq s (z - t) - V.cutoff s * freq s (z - t)) =
      ∫ s : ℝ, χ s * freq s (z - t) := by
    rw [intervalIntegral.integral_of_le hd, ← integral_Icc_eq_integral_Ioc]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc 0 d)
      (fun s hs => by rw [hout s hs, zero_mul]))
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    rw [hp s hs.1, sub_mul]
  rw [extend_integral W (le_max_left W.c V.c), extend_integral V (le_max_right W.c V.c),
    ← mul_sub, ← intervalIntegral.integral_sub
      ((cutoff_continuous W _).intervalIntegrable 0 d)
      ((cutoff_continuous V _).intervalIntegrable 0 d), hi,
    SchwartzMap.fourier_coe, Real.fourier_eq']
  apply congrArg (fun u : ℂ => 2 * Real.pi * Complex.I * u)
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, Real.inner_apply, hφ, freq]
  rw [mul_left_comm _ (χ s) _, ← Complex.exp_add]
  apply congrArg (fun u : ℂ => χ s * Complex.exp u)
  push_cast
  ring

variable {I : Type} {p : I → ℝ} {q b : ℝ}

/-- The open gap annihilates the difference of any two admissible windows.
This fixes the normalization when the cutoff tends to the gap radius. -/
theorem field_eq_of_heightGap (W V : Window) (hW : W.c < b) (hV : V.c < b)
    (ht : LineTB p) (hg : heightGap p (fun _ => 1) q b) :
    field W p = field V p := by
  funext z
  obtain ⟨φ, hφ, hs, hzero, htest⟩ := window_difference_test W V z
  have hb := (W.pos.trans W.lt).trans hW
  have hsum := hg φ hφ (hs.trans (Set.Icc_subset_Ioo (neg_lt_zero.mpr hb) (max_lt hW hV)))
  simp only [one_mul, hzero, mul_zero] at hsum
  have hk (i : I) : W.K (z - p i) - V.K (z - p i) =
      2 * Real.pi * Complex.I * (𝓕 φ) (p i) := by
    rw [Window.K, Window.K, add_sub_add_left_eq_sub, htest]
  apply sub_eq_zero.mp
  rw [field, field, ← (field_sum W ht z).tsum_sub (field_sum V ht z),
    tsum_congr hk, tsum_mul_left, hsum.tsum_eq, mul_zero]

/-! ## A single leading coefficient at all subcritical rates -/

private theorem leading_limit {A : ℂ} {a : ℝ} (ha : 0 < a)
    (h : UpBound (Real.pi * q - a) (fun z => f z - A * Complex.exp (-spin q * z))) :
    Tendsto (fun y : ℝ => f (y * Complex.I) * Complex.exp (spin q * (y * Complex.I)))
      atTop (𝓝 A) := by
  have wave : UpBound (-(Real.pi * q)) (fun z => Complex.exp (spin q * z)) :=
    ⟨1, one_pos, fun z _ => by rw [exp_spin, one_mul]⟩
  have hdec : UpBound (-a) (fun z => f z * Complex.exp (spin q * z) - A) := by
    rw [show -a = Real.pi * q - a + -(Real.pi * q) by ring]
    apply (h.mul wave).congr
    intro z _
    rw [sub_mul, mul_assoc A, ← Complex.exp_add, neg_mul, neg_add_cancel,
      Complex.exp_zero, mul_one]
  obtain ⟨B, _, hB⟩ := hdec
  have ht : Tendsto (fun y : ℝ => -a * y) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
  have hlim : Tendsto (fun y : ℝ => B * Real.exp (-a * y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [Complex.mul_I_im, Complex.ofReal_re] using hB (y * Complex.I) (by simpa)

private theorem near_endpoint_window (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Window, V.c < q / 2 ∧ Real.pi * q - 2 * Real.pi * V.a ≤ ε := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hr : max (q / 4) (q / 2 - ε / (2 * Real.pi)) < q / 2 :=
    max_lt (by linarith only [hq]) (sub_lt_self _ (div_pos hε hp))
  obtain ⟨V, ha, hc⟩ := window_exists (lt_max_of_lt_left (by positivity)) hr
  have hl := (max_lt_iff.mp ha).2
  have hm := mul_lt_mul_of_pos_left hl hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at hm
  exact ⟨V, hc, by linarith only [hm]⟩

private theorem uniform_leading_term (W : Window) (hq : 0 < q) (hW : W.c < q / 2)
    (ht : LineTB p) (hg : heightGap p (fun _ => 1) q (q / 2))
    (hf : Solution p (fun z => field W p z - spin q) f) :
    (∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖f z‖ ≤ M) ∧
    ∃ A : ℂ, A ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      UpBound ε (fun z => f z - A * Complex.exp (-spin q * z)) := by
  obtain ⟨hs, A, G, C, hA, hC, he, hG⟩ := leading_exp W ht hq hf
  have ha : 0 < 2 * Real.pi * W.a := mul_pos (by positivity) W.pos
  obtain ⟨hu, hmain⟩ := leading_growth (u := q) ha hC he hG
  obtain ⟨M, _, hM⟩ := middle_bound hf.hol hf.mirror hs (mul_pos Real.pi_pos hq) hu
  refine ⟨⟨M, fun z hz => hM z (hz.trans (by norm_num))⟩, A, hA, ?_⟩
  intro ε hε
  obtain ⟨V, hV, hr⟩ := near_endpoint_window hq hε
  rw [field_eq_of_heightGap W V hW hV ht hg] at hf
  obtain ⟨_, A', G', C', _, hC', he', hG'⟩ := leading_exp V ht hq hf
  have ha' : 0 < 2 * Real.pi * V.a := mul_pos (by positivity) V.pos
  have hmain' := (leading_growth (u := q) ha' hC' he' hG').2
  have heq : A = A' := tendsto_nhds_unique (leading_limit ha hmain) (leading_limit ha' hmain')
  rw [heq]
  exact hmain'.mono hr

/-! ## Critical cosine and its zeros -/

private theorem mirror_growth {ε M : ℝ} (hε : 0 < ε)
    (hm : ∀ z, conj (f (conj z)) = f z)
    (hs : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖f z‖ ≤ M)
    (hu : UpBound ε f) :
    ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (ε * |z.im|) := by
  obtain ⟨B, hB, hb⟩ := hu
  let C := max M B
  have hC : 0 < C := hB.trans_le (le_max_right _ _)
  have hup (z : ℂ) (hz : 0 ≤ z.im) : ‖f z‖ ≤ C * Real.exp (ε * z.im) := by
    rcases le_total z.im 1 with ht | ht
    · refine ((hs z hz ht).trans (le_max_left M B)).trans ?_
      exact le_mul_of_one_le_right hC.le (Real.one_le_exp_iff.mpr (mul_nonneg hε.le hz))
    · exact (hb z ht).trans (mul_le_mul_of_nonneg_right (le_max_right M B) (Real.exp_pos _).le)
  refine ⟨C, fun z => ?_⟩
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact hup z hz
  · rw [← hm z, Complex.norm_conj, abs_of_nonpos hz, ← Complex.conj_im]
    exact hup _ (by rw [Complex.conj_im]; exact neg_nonneg.mpr hz)

/-- At the endpoint the canonical product has only two extreme frequencies
and a real constant term. The same product works as the window widens. -/
theorem endpoint_cosine (W : Window) (hq : 0 < q) (hW : W.c < q / 2)
    (ht : LineTB p) (hg : heightGap p (fun _ => 1) q (q / 2))
    (hf : Solution p (fun z => field W p z - spin q) f) :
    ∃ (A : ℂ) (C : ℝ), A ≠ 0 ∧ ∀ z, f z = A * Complex.exp (-spin q * z) +
      conj A * Complex.exp (spin q * z) + C := by
  obtain ⟨⟨M, hM⟩, A, hA, hmain⟩ := uniform_leading_term W hq hW ht hg hf
  let g (z : ℂ) := f z - (A * Complex.exp (-spin q * z) + conj A * Complex.exp (spin q * z))
  have hd : Differentiable ℂ g := by
    have hlin (a : ℂ) : Differentiable ℂ (fun z : ℂ => a * z) := differentiable_id.const_mul a
    exact hf.hol.fun_sub (((hlin (-spin q)).cexp.const_mul A).fun_add
      ((hlin (spin q)).cexp.const_mul (conj A)))
  have hm (z : ℂ) : conj (g (conj z)) = g z := by
    simp only [g, map_sub, hf.mirror, map_add, map_mul, ← Complex.exp_conj,
      map_neg, spin_conj, neg_neg, starRingEnd_self_apply]
    rw [add_comm]
  have hp := mul_pos Real.pi_pos hq
  let R := ‖A‖ * Real.exp (Real.pi * q)
  have hs (z : ℂ) (hz : 0 ≤ z.im) (hz' : z.im ≤ 1) : ‖g z‖ ≤ M + (R + R) := by
    refine (norm_sub_le _ _).trans (add_le_add (hM z (by rwa [abs_of_nonneg hz]))
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_mul, exp_spin_neg]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hp.le hz')) (norm_nonneg A)
    · rw [norm_mul, Complex.norm_conj, exp_spin]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hz).trans hp.le)) (norm_nonneg A)
  have htype (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (ε * |z.im|) := by
    apply mirror_growth hε hm hs
    have wave : UpBound (-(Real.pi * q)) (fun z => Complex.exp (spin q * z)) :=
      ⟨1, one_pos, fun z _ => by rw [exp_spin, one_mul]⟩
    have hw := (wave.scale (conj A)).mono ((neg_nonpos.mpr hp.le).trans hε.le)
    exact ((hmain ε hε).sub hw).congr (fun z _ => sub_add_eq_sub_sub _ _ _)
  have hc := zero_bandwidth_liouville hd htype
  have hr : ((g 0).re : ℂ) = g 0 := Complex.conj_eq_iff_re.mp (by simpa using hm 0)
  refine ⟨A, (g 0).re, hA, fun z => ?_⟩
  rw [hr, ← hc z 0]
  exact (add_sub_cancel _ _).symm

/-- Part V, §4. A translation-bounded family of heights of positive density
`q` with open gap of radius `q / 2` consists of two translated progressions
of spacing `2 / q`. The indexing equivalence keeps both copies when they coincide. -/
theorem endpoint_comb (hq : 0 < q) (ht : LineTB p)
    (hg : heightGap p (fun _ => 1) q (q / 2)) : Twins (q / 2) p := by
  obtain ⟨W, _, hW⟩ := window_exists (half_pos (half_pos hq))
    (half_lt_self (half_pos hq))
  have hi : Nonempty I := by
    by_contra! h
    obtain ⟨φ, hφ, hs, h0, _⟩ := W.test 0
    have hz := (hg φ hφ (hs.trans (Set.Icc_subset_Ioo (neg_lt_neg hW) hW))).tsum_eq
    rw [h0, mul_one, tsum_empty] at hz
    exact (Complex.ofReal_ne_zero.mpr hq.ne') hz.symm
  obtain ⟨i⟩ := hi
  obtain ⟨f, hf⟩ := entire_line W hW ht hg
  obtain ⟨A, C, hA, he⟩ := endpoint_cosine W hq hW ht hg hf
  have hz (x : ℝ) : f x = 0 ↔ ∃ j, x = p j := by
    rw [hf.zeros]
    simp only [Complex.ofReal_inj]
  obtain ⟨τ, hτ, hτ', hm, hd⟩ := twin_roots hq hA he ((hz (p i)).mpr ⟨i, rfl⟩)
  refine twin_index (half_pos hq) hτ hτ' (fun x => (hz x).symm.trans (hm x)) ?_
  intro x hx
  obtain ⟨S, hS⟩ := fiber_exists ht x
  have hroot := (hz x).mpr hx
  obtain ⟨h1, h2⟩ := hf.count (u := q) W ht hroot hS
  refine ⟨S, hS, ?_⟩
  split
  · rename_i hzero
    have hder := (hd x hroot).mpr hzero
    exact h2 hder (waves_simple_or_double hq hA he _ hder)
  · rename_i hn
    exact h1 (mt (hd x hroot).mp hn)

end Projected
