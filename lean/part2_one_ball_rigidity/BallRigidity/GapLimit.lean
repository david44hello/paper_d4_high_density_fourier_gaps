-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.GapShift
public import FourierGaps.ProbeLimit

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped SchwartzMap Topology Classical

private theorem eventually_gap_ball {K : Set E4} (hk : IsCompact K)
    (hs : K ⊆ Metric.ball (0 : E4) 1) {δ : ℕ → ℝ}
    (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, K ⊆ Metric.ball (0 : E4) (1 - δ n) := by
  rcases K.eq_empty_or_nonempty with he | hn
  · rw [he]
    exact Eventually.of_forall fun _ => Set.empty_subset _
  obtain ⟨z, hz, hmax⟩ := hk.exists_isMaxOn hn continuous_norm.continuousOn
  have hz1 := hs hz
  rw [Metric.mem_ball, dist_zero_right] at hz1
  have hev : ∀ᶠ n in atTop, δ n < 1 - ‖z‖ :=
    ht.eventually (gt_mem_nhds (sub_pos.mpr hz1))
  filter_upwards [hev] with n hnδ
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hle : ‖x‖ ≤ ‖z‖ := hmax hx
  exact hle.trans_lt (by linarith only [hnδ])

private theorem unitGap_of_vague_gap {X : ℕ → Config} {Y : Config}
    {δ : ℕ → ℝ} (hv : Config.Vague X Y)
    (h : ∀ n, Gap (X n) (δ n)) (ht : Tendsto δ atTop (𝓝 0))
    {C : ℝ} (hc : 0 < C)
    (hg : ∀ n j : ℕ, (((X n).window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ 12) :
    Y.UnitGap := by
  intro f hk hs
  have hbig (n j : ℕ) : (((X n).window j).card : ℝ) ≤
      C * 2 ^ 12 * (1 + (j : ℝ)) ^ 12 := by
    refine (hg n j).trans ?_
    gcongr
    nlinarith
  have hY (j : ℕ) : ((Y.window j).card : ℝ) ≤
      C * 2 ^ 12 * (1 + (j : ℝ)) ^ 12 := by
    apply window_bound_limit hv
    filter_upwards with n
    have hb := hg n (j + 1)
    rw [Nat.cast_add, Nat.cast_one] at hb
    refine hb.trans ?_
    rw [mul_assoc C, ← mul_pow]
    gcongr
    linarith
  obtain ⟨hsum, hlim⟩ := schwartz_vague_limit hv (by positivity) hbig hY (𝓕 f)
  have hvalue : (∑' i : Y.Site, (𝓕 f) (Y.pos i)) = (1 / 2 : ℂ) * f 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
    filter_upwards [eventually_gap_ball hk.isCompact hs ht] with n hn
    exact (h n f hk hn).tsum_eq
  rw [← hvalue]
  exact hsum.hasSum

theorem gap_limit {X : ℕ → Config} {δ : ℕ → ℝ} (h : ∀ n, Gap (X n) (δ n))
    (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ Config.Vague (X ∘ s) Y ∧
      Y.TranslationBounded ∧ Y.UnitGap := by
  have hsmall : ∀ᶠ n in atTop, δ n < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let u : ℕ → ℕ := fun n => n + N
  have hu : StrictMono u := by
    intro m n hmn
    change m + N < n + N
    omega
  let Z : ℕ → Config := X ∘ u
  obtain ⟨M, hM⟩ := gap_window_bound
  have hb (n : ℕ) (t : E4) : (((Z n).translate t).window 3).card ≤ M :=
    hM (Z n) (δ (u n)) (hN (u n) (Nat.le_add_left N n)).le (h (u n)) t
  obtain ⟨C, hc, hcount⟩ :=
    window_growth (K := ((M : ℝ) + 1) ^ 2) (by positivity)
  have hg (n j : ℕ) : (((Z n).window j).card : ℝ) ≤
      C * (1 + (j : ℝ)) ^ 12 := by
    apply hcount
    intro p
    have hlocal : ((((Z n).translate (-p)).window 3).card : ℝ) ≤
        (M : ℝ) + 1 := by
      refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
      exact Nat.cast_le.mpr (hb n (-p))
    refine (pow_le_pow_left₀ (by positivity) hlocal 2).trans ?_
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))
  have hbound (j : ℕ) : ∃ L : ℕ, ∀ k, ((Z k).window (j : ℝ)).card ≤ L := by
    obtain ⟨L, hL⟩ := exists_nat_gt (C * (1 + (j : ℝ)) ^ 12)
    exact ⟨L, fun k => by exact_mod_cast ((hg k j).trans hL.le)⟩
  obtain ⟨s, Y, hs, hv⟩ := vague_compact_counting (X := Z) hbound
  refine ⟨u ∘ s, Y, hu.comp hs, hv, ?_, ?_⟩
  · refine ⟨M, fun t => ?_⟩
    suffices (((Y.translate t).window 1).card : ℝ) ≤ M by exact_mod_cast this
    apply window_bound_limit (FourierGaps.Config.Vague.translate hv t)
    filter_upwards with n
    have hcard : (((Z (s n)).translate t).window (1 + 1)).card ≤
        (((Z (s n)).translate t).window 3).card :=
      Finset.card_le_card (fun _ hi => Config.mem_window.mpr
        ((Config.mem_window.mp hi).trans (by norm_num)))
    exact Nat.cast_le.mpr (hcard.trans (hb (s n) t))
  · exact unitGap_of_vague_gap (δ := δ ∘ (u ∘ s)) hv
      (fun n => h (u (s n))) (ht.comp (hu.comp hs).tendsto_atTop)
      hc (fun n => hg (s n))

end BallRigidity
