-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Tangency

/-!
# The annular cost and pointwise domination
Version 1.00. The low-frequency error is absorbed uniformly in the weight.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real Filter MeasureTheory
open scoped Topology Classical

structure ProfileContinuity (g : Profiles) : Prop where
  direct : ContinuousOn (F g) (Set.Ici 0)
  other : ContinuousOn (J g) (Set.Ici 0)

namespace Cutoffs
variable {g : Profiles} {r β : ℝ} (u : Cutoffs g r)

def ramp (β r t : ℝ) := min 1 (max 0 ((t - β^2) / (r - β^2)))

def weightAt (β t : ℝ) := ramp β r t * max (F g t - u.χ t * J g t) 0 +
  max (t - β^2) 0 * max (2 - t) 0

def weight (β : ℝ) (x : V) := u.weightAt β (‖x‖ ^ 2)

lemma ramp_nonneg (β r t : ℝ) : 0 ≤ ramp β r t :=
  le_min zero_le_one (le_max_left _ _)

lemma ramp_one {t : ℝ} (hr : β^2 < r) (ht : r ≤ t) : ramp β r t = 1 := by
  unfold ramp
  exact min_eq_left ((one_le_div (sub_pos.mpr hr)).mpr
    (sub_le_sub ht le_rfl) |>.trans (le_max_right _ _))

theorem window (hg : Magic g) (hc : ProfileContinuity g) (hb : 0 < β)
    (hr : β^2 < r) : Window β (u.weight β) where
  cont := by
    have hF : Continuous (fun x : V => F g (‖x‖^2)) :=
      hc.direct.comp_continuous (continuous_norm.pow 2) (fun x => sq_nonneg _)
    have hJ : Continuous (fun x : V => J g (‖x‖^2)) :=
      hc.other.comp_continuous (continuous_norm.pow 2) (fun x => sq_nonneg _)
    have := u.cont
    unfold weight weightAt ramp
    fun_prop
  radial x y he := by simp only [weight, he]
  pos x hx := by
    have ht : β^2 < ‖x‖^2 := by nlinarith [hx.1]
    have hu : ‖x‖^2 < 2 := (lt_sqrt (norm_nonneg _)).mp hx.2
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (ramp_nonneg _ _ _) (le_max_right _ _))
      (mul_pos ((sub_pos.mpr ht).trans_le (le_max_left _ _))
        ((sub_pos.mpr hu).trans_le (le_max_left _ _)))
  off x hx := by
    change ¬ (β < ‖x‖ ∧ ‖x‖ < √2) at hx
    unfold weight weightAt
    by_cases h : ‖x‖ ≤ β
    · have ht : ‖x‖^2 - β^2 ≤ 0 := by nlinarith [norm_nonneg x]
      have hp : ramp β r (‖x‖^2) = 0 := by
        unfold ramp
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hr.le)),
          min_eq_right zero_le_one]
      rw [hp, zero_mul, max_eq_right ht, zero_mul, add_zero]
    · have ht : 2 ≤ ‖x‖^2 :=
        (sqrt_le_iff.mp (le_of_not_gt fun hh => hx ⟨lt_of_not_ge h, hh⟩)).2
      have hz : u.χ (‖x‖^2) = 0 := by
        by_contra he
        linarith [(u.χ_near _ he).2]
      simp [hz, max_eq_right (F_nonpos hg ht), max_eq_right (sub_nonpos.mpr ht)]

lemma mix_bound (hg : Magic g) (hr : β^2 < r) {h : V → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x : V) (ht : r ≤ ‖x‖^2) :
    mix g h x ≤ u.χ (‖x‖^2) * J g (‖x‖^2) + u.weight β x * h x := by
  let t := ‖x‖ ^ 2
  have hj : J g t ≤ u.χ t * J g t := by
    rcases le_total t 1 with h1 | h1
    · rw [u.χ_one t ht h1, one_mul]
    · simpa using mul_le_mul_of_nonpos_right (u.χ_bounds t).2 (J_nonpos hg h1)
  have hw : F g t - u.χ t * J g t ≤ u.weight β x := by
    unfold weight weightAt
    rw [ramp_one hr ht, one_mul]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
  have hl := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (hh x).2)
  have hu := mul_le_mul_of_nonneg_right hw (hh x).1
  change h x * F g t + (1 - h x) * J g t ≤ u.χ t * J g t + u.weight β x * h x
  linarith only [hl, hu]

lemma bounded_low (hc : ProfileContinuity g) (r : ℝ) :
    ∃ N : ℝ, ∀ (h : V → ℝ), (∀ x, h x ∈ Set.Icc (0 : ℝ) 1) → ∀ x, ‖x‖^2 ≤ r → mix g h x ≤ N := by
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn
    (hc.direct.mono Set.Icc_subset_Ici_self)
  obtain ⟨L, hl⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn
    (hc.other.mono Set.Icc_subset_Ici_self)
  refine ⟨max M L, fun h hh x hx => ?_⟩
  have hi : ‖x‖ ^ 2 ∈ Set.Icc 0 r := ⟨sq_nonneg _, hx⟩
  have hF : F g (‖x‖^2) ≤ max M L := (le_norm_self _).trans ((hm _ hi).trans (le_max_left _ _))
  have hJ : J g (‖x‖^2) ≤ max M L := (le_norm_self _).trans ((hl _ hi).trans (le_max_right _ _))
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hF (hh x).1,
    mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr (hh x).2)]

/-- The residual bounds fifteen times the mixed test minus fifteen
times the annular cost integrand, plus two where the squared norm is at most r. -/
theorem domination (hg : Magic g) (hc : ProfileContinuity g) (hb : 0 < β)
    (hr : β^2 < r) (hr' : r < 1) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, |c| ≤ M → ∀ h, (∀ x, h x ∈ Set.Icc (0 : ℝ) 1) → ∀ x : V,
      15 * mix g h x - 15 * (u.weight β x * h x) + (if ‖x‖^2 ≤ r then 2 else 0) ≤
        residual T (u.k T c) (‖x‖^2) := by
  obtain ⟨N, hn⟩ := bounded_low hc r
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (4 * u.B),
    exponential_gain hr' M (15 * N + 2)] with T hT hT' hgain
  intro c hc' h hh x
  split
  · next hx =>
      refine le_trans ?_ (hgain.trans (u.low hr' hx hT hc'))
      have hw := mul_nonneg ((u.window hg hc hb hr).nonneg x) (hh x).1
      linarith only [hn h hh x hx, hw]
  · next hx =>
      refine le_trans ?_ (u.high hT (lt_of_not_ge hx) hT')
      linarith only [u.mix_bound hg hr hh x (lt_of_not_ge hx).le]

end Cutoffs
end Annular
