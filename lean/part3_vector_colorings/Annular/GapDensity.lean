-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.EvenTest
public import Annular.GapDensityBounds

/-!
# Centered density from the unit gap

Integrate a nonnegative convolution on balls enlarged or shrunk by a fixed radius.
The two errors come from the mass of a single kernel far from the origin and the
uniform tail of the translated sums over occurrences.
-/

@[expose] public section
noncomputable section

namespace Annular

open FourierGaps MeasureTheory Metric Filter FourierTransform
open scoped ENNReal Topology SchwartzMap

variable {X : Config} {k : V → ℝ} {d : ℝ}

private theorem integrable_shift (hi : Integrable k) (p : V) :
    Integrable (fun t => k (p + t)) :=
  ((measurePreserving_add_left volume p).integrable_comp_emb
    (measurableEmbedding_addLeft p)).mpr hi

/-- Integrate the finite convolution by translating the integration domain for each
occurrence. Repeated positions give separate terms. -/
theorem integral_sum_translates (hi : Integrable k) (s : Finset X.Site) (U : Set V) :
    (∫ t in U, ∑ i ∈ s, k (X.pos i + t)) =
      ∑ i ∈ s, ∫ x in (fun t => X.pos i + t) '' U, k x := by
  rw [integral_finsetSum s (fun i _ => (integrable_shift hi (X.pos i)).integrableOn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((measurePreserving_add_left volume (X.pos i)).setIntegral_image_emb
    (measurableEmbedding_addLeft _) k U).symm

/-- Every occurrence in the window contributes at least the kernel mass of the
radius-`R` ball to the integral on the enlarged window. -/
theorem window_mass_upper (hi : Integrable k) (hn : ∀ x, 0 ≤ k x)
    (hs : ∀ t : V, HasSum (fun i : X.Site => k (X.pos i + t)) d) (r R : ℝ) :
    ((X.window r).card : ℝ) * (∫ x in ball (0 : V) R, k x) ≤
      volume.real (ball (0 : V) (r + R)) * d := by
  let U := ball (0 : V) (r + R)
  calc
    _ = ∑ _i ∈ X.window r, ∫ x in ball (0 : V) R, k x := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ X.window r, ∫ x in (fun t => X.pos i + t) '' U, k x := by
      refine Finset.sum_le_sum fun i hiw => setIntegral_mono_set hi.integrableOn
        (Eventually.of_forall hn) (Eventually.of_forall fun x hx => ?_)
      refine ⟨x - X.pos i, ?_, add_sub_cancel _ _⟩
      rw [mem_ball, dist_zero_right] at hx
      rw [mem_ball, dist_zero_right]
      exact (norm_sub_le _ _).trans_lt (by linarith [Config.mem_window.mp hiw])
    _ = ∫ t in U, ∑ i ∈ X.window r, k (X.pos i + t) :=
      (integral_sum_translates hi _ _).symm
    _ ≤ ∫ _t in U, d := by
      refine setIntegral_mono_on
        (integrable_finsetSum _ fun i _ => (integrable_shift hi (X.pos i)).integrableOn)
        (integrableOn_const measure_ball_ne_top) measurableSet_ball fun t _ => ?_
      exact sum_le_hasSum _ (fun _ _ => hn _) (hs t)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- Inside the shrunken ball, all omitted occurrences are at least `R` away.
The full convolution therefore exceeds the window sum by at most `ε` there. -/
theorem window_mass_lower (ht : X.TranslationBounded) (hk : Rapid k) (hi : Integrable k)
    (hn : ∀ x, 0 ≤ k x) (hs : ∀ t : V, HasSum (fun i : X.Site => k (X.pos i + t)) d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ r : ℝ, volume.real (ball (0 : V) (r - R)) * (d - ε) ≤
      ((X.window r).card : ℝ) * ∫ x, k x := by
  filter_upwards [hk.translated_sum_approx ht hε] with R hR r
  let U := ball (0 : V) (r - R)
  calc
    _ = ∫ _t in U, d - ε := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in U, ∑ i ∈ X.window r, k (X.pos i + t) := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
        (integrable_finsetSum _ fun i _ => (integrable_shift hi (X.pos i)).integrableOn)
        measurableSet_ball fun t htU => ?_
      have hnear (i : X.Site) (h : ‖X.pos i + t‖ < R) : i ∈ X.window r := by
        rw [mem_ball, dist_zero_right] at htU
        have htri := norm_sub_le (X.pos i + t) t
        rw [add_sub_cancel_right] at htri
        exact Config.mem_window.mpr (by linarith)
      have he := hR t (X.window r) hnear d (hs t)
      rw [Real.norm_eq_abs] at he
      linarith [(abs_lt.mp he).2]
    _ = ∑ i ∈ X.window r, ∫ x in (fun t => X.pos i + t) '' U, k x :=
      integral_sum_translates hi _ _
    _ ≤ ∑ _i ∈ X.window r, ∫ x, k x :=
      Finset.sum_le_sum fun _ _ => setIntegral_le_integral hi (Eventually.of_forall hn)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A constant sum of translates of a nonnegative, normalized, rapidly decreasing
kernel determines the centered ball density. -/
theorem density_of_constant_sum (ht : X.TranslationBounded) (hk : Rapid k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hs : ∀ t : V, HasSum (fun i : X.Site => k (X.pos i + t)) d) :
    Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / volume.real (ball (0 : V) r))
      atTop (𝓝 d) := by
  have hi : Integrable k := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · let ε := (d - b) / 2
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨R, hR⟩ := (window_mass_lower ht hk hi hn hs hε).exists
    have hlim := (ball_volume_ratio (-R)).mul_const (d - ε)
    have hlt : b < 1 * (d - ε) := by unfold ε; linarith
    filter_upwards [hlim.eventually_const_lt hlt] with r hr
    refine hr.trans_le ?_
    rw [div_mul_eq_mul_div, ← sub_eq_add_neg]
    have h := hR r
    rw [hm, mul_one] at h
    exact div_le_div_of_nonneg_right h measureReal_nonneg
  · have hmass : Tendsto (fun n : ℕ => ∫ x in ball (0 : V) n, k x) atTop (𝓝 1) := by
      have hlim := tendsto_setIntegral_of_monotone (s := fun n : ℕ => ball (0 : V) n)
        (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h))
        hi.integrableOn
      simpa only [iUnion_ball_nat, setIntegral_univ, hm] using hlim
    obtain ⟨R, hpos, hlt⟩ := ((hmass.eventually_const_lt zero_lt_one).and
      ((hmass.const_mul b).eventually_const_lt (by simpa using hb : d < b * 1))).exists
    have hlim := (ball_volume_ratio R).mul_const d
    filter_upwards [hlim.eventually_lt_const (lt_of_eq_of_lt (one_mul d) hlt)] with r hr
    apply (mul_lt_mul_iff_of_pos_right hpos).mp
    rw [div_mul_eq_mul_div] at hr ⊢
    exact (div_le_div_of_nonneg_right (window_mass_upper hi hn hs r R)
      measureReal_nonneg).trans_lt hr

/-- The unit gap fixes the centered density of any translation-bounded configuration. -/
theorem gap_density {X : Config} (ht : X.TranslationBounded) (hg : X.UnitGap) :
    X.HalfDensity := by
  obtain ⟨f, hf⟩ := lowPassExists
  have hk : Rapid (fun x : V => ((𝓕 f) x).re) := by
    obtain ⟨hc, A, hA⟩ := rapid_schwartz (𝓕 f)
    refine ⟨Complex.continuous_re.comp hc, A, fun x => ?_⟩
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans (hA x)
  exact density_of_constant_sum ht hk hf.nonneg hf.integral (hf.sum hg)

end Annular
