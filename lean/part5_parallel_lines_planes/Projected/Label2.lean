-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Spectrum
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-!
# Extracting a transverse label
Version 1.00. Shrinking smooth tests select one frequency modulo one. The
uniform bound on the periodized tests allows passage to the limit in the row sum.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform Filter
open scoped Topology ContDiff

set_option autoImplicit false

theorem label_atInt_summable (f : Test) : Summable (atInt f) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

private theorem label_poisson (g : Test) (x : ℝ) :
    HasSum (fun m : ℤ => freq x (m : ℂ) * atInt g m) (∑' k : ℤ, g (x + k)) := by
  have hs : Summable (fun m : ℤ => freq x (m : ℂ) * atInt g m) := by
    refine Summable.of_norm_bounded (label_atInt_summable g).norm fun m => ?_
    simp [norm_freq]
  suffices (∑' k : ℤ, g (x + k)) = ∑' m : ℤ, freq x (m : ℂ) * atInt g m by
    rw [this]
    exact hs.hasSum
  refine (SchwartzMap.tsum_eq_tsum_fourier g x).trans (tsum_congr fun m => ?_)
  rw [mul_comm (freq x _)]
  simp only [atInt, AddCircle.fourier_coe_apply, freq, Complex.ofReal_one, div_one]
  rw [mul_right_comm _ (m : ℂ) (x : ℂ)]

private theorem label_bump (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Test, HasCompactSupport g ∧ tsupport g ⊆ Metric.ball r δ ∧
      g r = 1 ∧ ∀ x, ‖g x‖ ≤ 1 := by
  let b : ContDiffBump r :=
    { rIn := δ / 2 / 2
      rOut := δ / 2
      rIn_pos := half_pos (half_pos hδ)
      rIn_lt_rOut := half_lt_self (half_pos hδ) }
  let f : ℝ → ℂ := fun x => (b x : ℂ)
  have hc : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hd, hc, ?_, ?_, ?_⟩
  · have hs : tsupport f ⊆ Metric.closedBall r (δ / 2) := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      change (b x : ℂ) ≠ 0 at hx
      exact Metric.mem_closedBall.mpr (le_of_not_gt fun h =>
        hx (Complex.ofReal_eq_zero.mpr (b.zero_of_le_dist h.le)))
    exact hs.trans (Metric.closedBall_subset_ball (half_lt_self hδ))
  · change (b r : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · intro x
    change ‖(b x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one

/-- Periodized tests on a prescribed interval converge to the indicator of
the chosen label on the half-open fundamental interval. -/
theorem label_tests {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℕ → Test) (P : ℕ → ℝ → ℂ),
      (∀ l, HasCompactSupport (g l)) ∧
      (∀ l, tsupport (g l) ⊆ Set.Ioo (r - ε) (r + ε)) ∧
      (∀ l x, HasSum (fun m : ℤ =>
        freq x (m : ℂ) * atInt (g l) m) (P l x)) ∧
      (∀ l x, ‖P l x‖ ≤ 1) ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1,
        Tendsto (fun l => P l x) atTop (𝓝 (if x = r then 1 else 0)) := by
  let δ (l : ℕ) := min ε (1 / 2) / ((l : ℝ) + 1)
  have hδ (l) : 0 < δ l := by unfold δ; positivity
  have hle (l) : δ l ≤ min ε (1 / 2) :=
    div_le_self (by positivity) (le_add_of_nonneg_left (by positivity))
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun l : ℕ => (show (l : ℝ) ≤ l + 1 from le_add_of_nonneg_right zero_le_one))
      tendsto_natCast_atTop_atTop)
  choose g hc hs hval hn using fun l => label_bump r (hδ l)
  let y (x : ℝ) := x + (round (r - x) : ℝ)
  refine ⟨g, fun l x => g l (y x), hc, ?_, ?_, fun l x => hn l (y x), ?_⟩
  · intro l
    rw [← Real.ball_eq_Ioo]
    exact (hs l).trans (Metric.ball_subset_ball ((hle l).trans (min_le_left _ _)))
  · intro l x
    have he : (∑' k : ℤ, g l (x + k)) = g l (y x) := by
      refine tsum_eq_single (round (r - x)) fun k hk => ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hd := (Metric.mem_ball.mp (hs l hmem)).trans_le ((hle l).trans (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at hd
      exact hk (round_eq_iff.mpr ⟨by linarith only [hd.2], by linarith only [hd.1]⟩).symm
    simpa only [he] using label_poisson (g l) x
  · intro x hx
    by_cases hxr : x = r
    · subst x
      simp [y, hval]
    rw [ite_eq_right hxr]
    have hy : y x ≠ r := by
      intro he
      have hk := congrArg (fun t : ℝ => ⌊t⌋) he
      simp only [y, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hx,
        Int.floor_eq_zero_iff.mpr hr, zero_add] at hk
      exact hxr (by simpa only [y, hk, Int.cast_zero, add_zero] using he)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds (dist_pos.mpr hy))] with l hl
    exact (image_eq_zero_of_notMem_tsupport fun hm =>
      (not_lt_of_ge hl.le) (Metric.mem_ball.mp (hs l hm))).symm

/-- Passing a zero pairing to the limit uses only a uniform bound on the
coefficients, independently of how many labels are being selected. -/
theorem label_limit (f : Test) (B : ℕ → ℤ → ℂ) {C : ℤ → ℂ}
    (hb : ∀ l n, ‖B l n‖ ≤ 1)
    (hl : ∀ n, Tendsto (fun l => B l n) atTop (𝓝 (C n)))
    (hz : ∀ l, HasSum (fun n => B l n * atInt f n) 0) :
    HasSum (fun n => C n * atInt f n) 0 := by
  have hdom (l n) : ‖B l n * atInt f n‖ ≤ ‖atInt f n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb l n)
  have ht (n) : Tendsto (fun l => B l n * atInt f n) atTop (𝓝 (C n * atInt f n)) :=
    (hl n).mul tendsto_const_nhds
  have hs := (label_atInt_summable f).norm
  have hc : Summable (fun n => C n * atInt f n) :=
    Summable.of_norm_bounded hs fun n =>
      le_of_tendsto (ht n).norm (Eventually.of_forall fun l => hdom l n)
  have hlim : Tendsto (fun l => ∑' n, B l n * atInt f n) atTop
      (𝓝 (∑' n, C n * atInt f n)) :=
    tendsto_tsum_of_dominated_convergence hs ht (Eventually.of_forall hdom)
  have hzero : Tendsto (fun l => ∑' n, B l n * atInt f n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun l => (hz l).tsum_eq.symm
  exact (tendsto_nhds_unique hlim hzero) ▸ hc.hasSum

/-- A wave of the coefficients with second frequency `r` lies outside the
original open gap at every reciprocal translate of `(t, r)`. -/
theorem label_wave₂ {A : Label → ℂ} {a b : E4} {R : ℝ}
    (h : BoxGap₂ A a b R) (ha : ∀ z, ‖A z‖ = 1)
    (η : ℤ → ℝ) (hη : ∀ n, η n ∈ Set.Ico (0 : ℝ) 1)
    (he : ∀ n m : ℤ, A (n, m) = A (n, 0) * freq (η n) (m : ℂ))
    (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (t : ℝ)
    (hw : Wave (fun n => if η n = r then A (n, 0) else 0) t) :
    ¬ Near₂ a b R t r := by
  rintro ⟨i, j, hij⟩
  have ho : IsOpen {p : ℝ × ℝ | ‖(p.1 - i) • a + (p.2 - j) • b‖ ^ 2 < R} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho (t, r) hij
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hsub
  obtain ⟨f, hf, hfs, hnonzero⟩ := hw ε hε
  obtain ⟨g, P, hg, hgs, hsum, hbound, hlim⟩ := label_tests hr hε
  apply hnonzero
  refine label_limit f (fun l n => A (n, 0) * P l (η n))
    (C := fun n => if η n = r then A (n, 0) else 0) ?_ ?_ ?_
  · intro l n
    rw [norm_mul, ha, one_mul]
    exact hbound l (η n)
  · intro n
    simpa only [mul_ite, mul_one, mul_zero] using
      (hlim (η n) (hη n)).const_mul (A (n, 0))
  · intro l
    have hbox := h f (g l) hf (hg l) fun s hs u hu =>
      ⟨i, j, @hsub (s, u) ⟨hfs hs, hgs l hu⟩⟩
    refine hbox.prod_fiberwise fun n => ?_
    refine (((hsum l (η n)).mul_left (A (n, 0))).mul_right (atInt f n)).congr_fun ?_
    intro m
    dsimp only
    rw [he n m]
    ring

end Projected
