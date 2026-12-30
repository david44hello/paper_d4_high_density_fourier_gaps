-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import AnnularFourierD4.Proofs.Projections
public import AnnularFourierD4.Proofs.LimitTools
public import AnnularFourierD4.Proofs.RelaxedAnnulus

/-!
# Section 7: Bad-Cube Detection and Quantitative Periodic Defect (Theorem 3)
Version 1.00. Proves:
* Sequential compactness of `√3/2`-spaced center sets in `clos(𝒜)` (`spacedCenterSet_subseq`).
* Bad-Cube Detection (`bad_cube_detection`, inequality (4) of Section 7).
* Quantitative periodic defect bound (`theorem3_quantitative_periodic_defect`, Theorem 3 of the paper).
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.PeriodicDefect

open Real MeasureTheory Filter FourierTransform Sampling Projections LimitTools RelaxedAnnulus
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Compactness of `√3/2`-spaced center sets in `clos(𝒜)` -/

theorem spacedCenterSet_card_bdd (β : ℝ) :
    ∃ N_max : ℕ, ∀ S : Finset E4, SpacedCenterSet β S → S.card ≤ N_max := by
  have hcomp : IsCompact (Metric.closedBall (0 : E4) (4 / 3)) := isCompact_closedBall _ _
  have hsig : 0 < sigmaConst / 2 := by unfold sigmaConst; positivity
  obtain ⟨C, _, hCfin, hCcov⟩ := hcomp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := sigmaConst / 2))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hsig))
  let Cf : Finset E4 := hCfin.toFinset
  refine ⟨Cf.card, fun S hS => ?_⟩
  have hmap : ∀ p ∈ S, ∃ x ∈ Cf, p ∈ Metric.ball x (sigmaConst / 2) := fun p hp => by
    have hmem : p ∈ Metric.closedBall (0 : E4) (4 / 3) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hS.1 p hp).2
    have h := hCcov hmem
    simp only [Set.mem_iUnion] at h
    rcases h with ⟨x, hxC, hxb⟩
    exact ⟨x, hCfin.mem_toFinset.mpr hxC, hxb⟩
  let f : E4 → E4 := fun p => if hp : p ∈ S then (hmap p hp).choose else 0
  refine Finset.card_le_card_of_injOn f (fun p hp => by
    have hpS : p ∈ S := hp
    simp only [f, dif_pos hpS]; exact Finset.mem_coe.mpr (hmap p hpS).choose_spec.1) ?_
  intro p hp q hq heq
  by_contra hne
  have hpS : p ∈ S := hp
  have hqS : q ∈ S := hq
  simp only [f, dif_pos hpS, dif_pos hqS] at heq
  have hp1 : dist p (hmap p hpS).choose < sigmaConst / 2 := (hmap p hpS).choose_spec.2
  have hq1 : dist q (hmap p hpS).choose < sigmaConst / 2 := by
    rw [heq]; exact (hmap q hqS).choose_spec.2
  have hsep := hS.2 p hpS q hqS hne
  linarith [dist_triangle_right p q (hmap p hpS).choose]

theorem spacedCenterSet_subseq {β : ℝ} (S : ℕ → Finset E4) (hS : ∀ k, SpacedCenterSet β (S k)) :
    ∃ (s : ℕ → ℕ) (S_inf : Finset E4), StrictMono s ∧ SpacedCenterSet β S_inf ∧
      ∀ (x : E4) (η : ℝ), 0 < η → (∀ p ∈ S_inf, η < dist x p) →
        ∀ᶠ k in atTop, ∀ p ∈ S (s k), η / 2 < dist x p := by
  obtain ⟨N_max, hN⟩ := spacedCenterSet_card_bdd β
  let cardFn : ℕ → Fin (N_max + 1) := fun k => ⟨(S k).card, Nat.lt_succ_of_le (hN (S k) (hS k))⟩
  obtain ⟨M, hMinf⟩ := Finite.exists_infinite_fiber cardFn
  -- Extract strictly increasing subsequence s₁ where (S (s₁ k)).card = M.1
  have hInf : {k : ℕ | cardFn k = M}.Infinite := Set.infinite_coe_iff.mp hMinf
  let s₁ : ℕ → ℕ := Nat.rec hInf.nonempty.some fun _ prev =>
    (Set.infinite_iff_exists_gt.mp hInf prev).choose
  have hs₁_mem : ∀ k : ℕ, cardFn (s₁ k) = M := fun k => by
    induction k with
    | zero => exact hInf.nonempty.some_mem
    | succ k _ => exact (Set.infinite_iff_exists_gt.mp hInf (s₁ k)).choose_spec.1
  have hs₁_mono : StrictMono s₁ := strictMono_nat_of_lt_succ fun k =>
    (Set.infinite_iff_exists_gt.mp hInf (s₁ k)).choose_spec.2
  have hs₁_card : ∀ k : ℕ, (S (s₁ k)).card = M.1 := fun k => congrArg Fin.val (hs₁_mem k)
  let enumEquiv : ∀ k : ℕ, ↥(S (s₁ k)) ≃ Fin M.1 := fun k =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs₁_card k])
  let enum : ∀ k : ℕ, Fin M.1 → E4 := fun k i => ((enumEquiv k).symm i).1
  have henum_mem : ∀ k i, enum k i ∈ S (s₁ k) := fun k i => ((enumEquiv k).symm i).2
  have henum_inj : ∀ k, Function.Injective (enum k) := fun k i j h =>
    (enumEquiv k).symm.injective (Subtype.ext h)
  have henum_surj : ∀ k, ∀ p ∈ S (s₁ k), ∃ i : Fin M.1, enum k i = p := fun k p hp =>
    ⟨enumEquiv k ⟨p, hp⟩, congrArg Subtype.val ((enumEquiv k).symm_apply_apply ⟨p, hp⟩)⟩
  have hcl_comp : IsCompact (closedAnnulus β) := by
    have hcl : IsClosed (closedAnnulus β) :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (4 / 3)) hcl fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
  have hpi_comp : IsCompact (Set.univ.pi fun _ : Fin M.1 => closedAnnulus β) :=
    isCompact_univ_pi fun _ => hcl_comp
  obtain ⟨p_inf, hp_inf_mem, s₂, hs₂_mono, hp_tend⟩ :=
    hpi_comp.tendsto_subseq (x := enum) fun k i _ => (hS (s₁ k)).1 (enum k i) (henum_mem k i)
  let s : ℕ → ℕ := s₁ ∘ s₂
  let S_inf : Finset E4 := Finset.univ.image p_inf
  have hp_pt : ∀ i : Fin M.1, Tendsto (fun k => enum (s₂ k) i) atTop (𝓝 (p_inf i)) := fun i =>
    tendsto_pi_nhds.mp hp_tend i
  have hS_inf_sp : SpacedCenterSet β S_inf := by
    refine ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hp_inf_mem i (Set.mem_univ i)
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hdist_tend : Tendsto (fun k => dist (enum (s₂ k) i) (enum (s₂ k) j)) atTop
          (𝓝 (dist (p_inf i) (p_inf j))) := (hp_pt i).dist (hp_pt j)
      exact ge_of_tendsto' hdist_tend fun k =>
        (hS (s₁ (s₂ k))).2 _ (henum_mem _ i) _ (henum_mem _ j) (fun h => hij (henum_inj _ h))
  refine ⟨s, S_inf, hs₁_mono.comp hs₂_mono, hS_inf_sp, fun x η hη hfar => ?_⟩
  have hev_all : ∀ᶠ k in atTop, ∀ i : Fin M.1, dist (enum (s₂ k) i) (p_inf i) < η / 2 :=
    Filter.eventually_all.mpr fun i =>
      (Metric.tendsto_nhds.mp (hp_pt i)) (η / 2) (half_pos hη)
  filter_upwards [hev_all] with k hk p hp
  obtain ⟨i, rfl⟩ := henum_surj (s₂ k) p hp
  have h1 : η < dist x (p_inf i) := hfar (p_inf i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h2 : dist (enum (s₂ k) i) (p_inf i) < η / 2 := hk i
  rw [dist_comm] at h2
  linarith [dist_triangle_right x (p_inf i) (enum (s₂ k) i)]

/-! ### 2. Countable annulus probe family `annulusProbe` -/

/-- Rational-center, rational-radius concentric ball data strictly inside `openAnnulus β`. -/
def AnnBall (β : ℝ) : Type :=
  {q : (Fin 4 → ℚ) × ℚ × ℚ //
    0 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < (q.2.2 : ℝ) ∧
    Metric.closedBall (WithLp.toLp 2 (fun i => (q.1 i : ℝ))) (q.2.2 : ℝ) ⊆ openAnnulus β}

theorem nonempty_annBall {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1) : Nonempty (AnnBall β) := by
  obtain ⟨r₂, hr₂0, hr₂lt⟩ := exists_rat_btwn (lt_min (sub_pos.mpr hβ1) (by norm_num : (0 : ℝ) < 1 / 3))
  have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := hr₂0
  have hr₂_lt1 : (r₂ : ℝ) < 1 - β := hr₂lt.trans_le (min_le_left _ _)
  have hr₂_lt2 : (r₂ : ℝ) < 1 / 3 := hr₂lt.trans_le (min_le_right _ _)
  refine ⟨⟨(![1, 0, 0, 0], r₂ / 2, r₂), ?_, ?_, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    let c : E4 := WithLp.toLp 2 (fun i => ((![(1 : ℚ), 0, 0, 0] : Fin 4 → ℚ) i : ℝ))
    have hc_norm : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [c]
      nlinarith [norm_nonneg c]
    have h1 : ‖c‖ - ‖x‖ ≤ ‖x - c‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h2 : ‖x‖ - ‖c‖ ≤ ‖x - c‖ := norm_sub_norm_le _ _
    exact ⟨by linarith, by linarith⟩

/-- Enumerated countable family of smooth compactly supported Schwartz cutoffs inside `openAnnulus β`. -/
def annulusProbeEnum (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : ℕ → AnnBall β :=
  haveI : Nonempty (AnnBall β) := nonempty_annBall hβ0 hβ1
  haveI : Countable (AnnBall β) := Subtype.countable
  (exists_surjective_nat (AnnBall β)).choose

theorem annulusProbeEnum_surjective {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Function.Surjective (annulusProbeEnum β hβ0 hβ1) := by
  haveI : Nonempty (AnnBall β) := nonempty_annBall hβ0 hβ1
  haveI : Countable (AnnBall β) := Subtype.countable
  exact (exists_surjective_nat (AnnBall β)).choose_spec

def annulusProbe {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) : 𝓢(E4, ℂ) :=
  let b := annulusProbeEnum β hβ0 hβ1 n
  bumpAt (WithLp.toLp 2 (fun i => (b.1.1 i : ℝ))) (r₁ := (b.1.2.1 : ℝ)) (r₂ := (b.1.2.2 : ℝ))
    b.2.1 b.2.2.1

theorem annulusProbe_hasCompactSupport {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    HasCompactSupport (annulusProbe hβ0 hβ1 n : E4 → ℂ) :=
  bumpAt_hasCompactSupport _ (annulusProbeEnum β hβ0 hβ1 n).2.1 (annulusProbeEnum β hβ0 hβ1 n).2.2.1

theorem annulusProbe_tsupport_subset {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ) ⊆ openAnnulus β :=
  (bumpAt_tsupport_subset _ (annulusProbeEnum β hβ0 hβ1 n).2.1 (annulusProbeEnum β hβ0 hβ1 n).2.2.1).trans
    (Metric.ball_subset_closedBall.trans (annulusProbeEnum β hβ0 hβ1 n).2.2.2)

/-- Given any `ξ ∈ openAnnulus β` with `-ξ ∉ S_inf`, there exists `n : ℕ` and `δ > 0` such that:
1. Every point of `tsupport (annulusProbe n)` lies at distance `> δ` from every `p ∈ S_inf`;
2. `annulusProbe n (-ζ) = 1` for all `ζ ∈ Metric.ball ξ δ`. -/
theorem annulusProbe_separates {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {S_inf : Finset E4} {ξ : E4} (hξ : ξ ∈ openAnnulus β) (hnot : -ξ ∉ S_inf) :
    ∃ (n : ℕ) (δ : ℝ), 0 < δ ∧
      (∀ ζ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S_inf, δ < dist ζ p) ∧
      (∀ ζ ∈ Metric.ball ξ δ, annulusProbe hβ0 hβ1 n (-ζ) = 1) ∧
      Metric.ball ξ δ ⊆ openAnnulus β := by
  have hneg_ann : -ξ ∈ openAnnulus β := by simpa [openAnnulus, norm_neg] using hξ
  -- Pick margin m > 0 so closedBall (-ξ) (2m) ⊆ openAnnulus β and dist (-ξ) p ≥ 2m for all p ∈ S_inf
  have hex_m : ∃ m > 0, Metric.closedBall (-ξ) (2 * m) ⊆ openAnnulus β ∧
      ∀ p ∈ S_inf, 2 * m ≤ dist (-ξ) p := by
    let S_d : Finset ℝ := S_inf.image fun p => dist (-ξ) p / 2
    let m0 : ℝ := min ((‖ξ‖ - β) / 4) ((4 / 3 - ‖ξ‖) / 4)
    let S_all : Finset ℝ := insert m0 S_d
    have hSall_ne : S_all.Nonempty := ⟨m0, Finset.mem_insert_self _ _⟩
    let m : ℝ := S_all.min' hSall_ne
    have hm_le : ∀ a ∈ S_all, m ≤ a := fun a ha => Finset.min'_le S_all a ha
    have hm_pos : 0 < m := by
      refine (Finset.lt_min'_iff S_all hSall_ne).mpr fun a ha => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact lt_min (by linarith [hξ.1]) (by linarith [hξ.2])
      · rcases Finset.mem_image.mp ha' with ⟨p, hp, rfl⟩
        have hne : -ξ ≠ p := fun h => hnot (h ▸ hp)
        linarith [dist_pos.mpr hne]
    refine ⟨m, hm_pos, fun ζ hζ => ?_, fun p hp => ?_⟩
    · have hm1 : m ≤ (‖ξ‖ - β) / 4 := (hm_le m0 (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
      have hm2 : m ≤ (4 / 3 - ‖ξ‖) / 4 := (hm_le m0 (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      have h1 : ‖-ξ‖ - ‖ζ‖ ≤ ‖ζ - -ξ‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2 : ‖ζ‖ - ‖-ξ‖ ≤ ‖ζ - -ξ‖ := norm_sub_norm_le _ _
      rw [norm_neg] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · have hle : m ≤ dist (-ξ) p / 2 :=
        hm_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
      linarith
  obtain ⟨m, hm_pos, hm_ann, hm_sep⟩ := hex_m
  -- Pick rational center c_q with dist c (-ξ) < m / 8, rational r₁ ∈ (m/4, m/3), r₂ ∈ (m/3, m/2)
  have hex_cq : ∀ i : Fin 4, ∃ q : ℚ, |((q : ℝ) - (-ξ) i)| < m / 16 := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : (-ξ) i - m / 16 < (-ξ) i + m / 16)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose cq hcq using hex_cq
  let c : E4 := WithLp.toLp 2 (fun i => (cq i : ℝ))
  have hc_dist : dist c (-ξ) < m / 8 := by
    rw [dist_eq_norm]
    have hsq : ‖c - -ξ‖ ^ 2 < (m / 8) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖(c - -ξ) i‖ ^ 2
          < ∑ _i : Fin 4, (m / 16) ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
            change ‖(cq i : ℝ) - (-ξ) i‖ ^ 2 < (m / 16) ^ 2
            rw [Real.norm_eq_abs]; exact pow_lt_pow_left₀ (hcq i) (abs_nonneg _) two_ne_zero
        _ = 4 * (m / 16) ^ 2 := by simp
        _ = (m / 8) ^ 2 := by ring
    nlinarith [norm_nonneg (c - -ξ)]
  obtain ⟨r₁, hr₁1, hr₁2⟩ := exists_rat_btwn (by linarith : m / 4 < m / 3)
  obtain ⟨r₂, hr₂1, hr₂2⟩ := exists_rat_btwn (by linarith : m / 3 < m / 2)
  have hb_valid : Metric.closedBall c (r₂ : ℝ) ⊆ openAnnulus β := fun ζ hζ =>
    hm_ann (by
      rw [Metric.mem_closedBall] at hζ ⊢
      linarith [dist_triangle ζ c (-ξ)])
  let ab : AnnBall β := ⟨(cq, r₁, r₂), by linarith, by linarith, hb_valid⟩
  obtain ⟨n, hn⟩ := annulusProbeEnum_surjective hβ0 hβ1 ab
  refine ⟨n, m / 8, by linarith, ?_, ?_, ?_⟩
  · intro ζ hζ p hp
    have hζ_ball : ζ ∈ Metric.ball c (r₂ : ℝ) := by
      have hsub := bumpAt_tsupport_subset (WithLp.toLp 2 (fun i => ((annulusProbeEnum β hβ0 hβ1 n).1.1 i : ℝ)))
        (annulusProbeEnum β hβ0 hβ1 n).2.1 (annulusProbeEnum β hβ0 hβ1 n).2.2.1 hζ
      simpa [hn, ab, c] using hsub
    have hζ_d : dist ζ (-ξ) < m := by
      have h1 : dist ζ c < (r₂ : ℝ) := Metric.mem_ball.mp hζ_ball
      linarith [dist_triangle ζ c (-ξ)]
    have hsep := hm_sep p hp
    linarith [dist_triangle_left (-ξ) p ζ]
  · intro ζ hζ
    have hd : dist (-ζ) c ≤ (r₁ : ℝ) := by
      have h1 : dist (-ζ) (-ξ) < m / 8 := by simpa [Metric.mem_ball, dist_neg_neg] using hζ
      rw [dist_comm c (-ξ)] at hc_dist
      linarith [dist_triangle (-ζ) (-ξ) c]
    unfold annulusProbe
    simp only [hn, ab]
    exact bumpAt_eq_one c _ _ hd
  · intro ζ hζ
    have hneg : -ζ ∈ openAnnulus β := hm_ann (by
      rw [Metric.mem_closedBall, dist_neg_neg]
      have h1 : dist ζ ξ < m / 8 := Metric.mem_ball.mp hζ
      linarith)
    simpa [openAnnulus, norm_neg] using hneg

/-! ### 3. Bad-Cube Detection (Inequality (4) of Section 7) -/

set_option maxHeartbeats 400000 in
/-- **Bad-Cube Detection (Section 7, eq. (4)):**
For any `0 < β < 1`, given `Input309K_LinesProjection` and `0 < θ`, there exist `0 < ε < 1`,
`C₁ > 0`, `0 < r < 1`, and finite families of indices `F_fin` (for `unitBallProbe φ₀`) and
`H_fin` (for `annulusProbe β`) such that for EVERY `μ : Config` with `μ.TranslationBounded`
and EVERY `SpacedCenterSet β S`, inequality (4) holds. -/
theorem bad_cube_detection (hK : Input309K_LinesProjection) {θ : ℝ} (hθ : 0 < θ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (φ₀ : 𝓢(E4, ℂ)) (ε C₁ r : ℝ) (F_fin H_fin : Finset ℕ),
      HasCompactSupport (φ₀ : E4 → ℂ) ∧
      0 < ε ∧ ε < 1 ∧ 0 < C₁ ∧ 0 < r ∧ r < 1 ∧
      (∀ m ∈ F_fin, tsupport (unitBallProbe φ₀ m : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) r) ∧
      ∀ (μ : Config) (S : Finset E4), μ.TranslationBounded → SpacedCenterSet β S →
        Config.defect μ θ ≤ C₁ *
          ((∑ m ∈ F_fin, discrepancyError (unitBallProbe φ₀ m) μ) +
           ∑ n ∈ H_fin, if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p)
             then discrepancyError (annulusProbe hβ0 hβ1 n) μ else 0) := by
  obtain ⟨φ₀, c_p, hc_p, hφ₀_comp, hφ₀_supp, hφ₀_nn, hφ₀_lo⟩ := exists_positive_probe
  obtain ⟨K_p, hK_p, hprobe⟩ := probe_count_general hc_p (fun x => (hφ₀_nn x).2) hφ₀_lo
  obtain ⟨C_p, hC_p, hpoly⟩ := window_poly_bound_of_probe hK_p hprobe
  let K₁ : ℝ := K_p * 2 ^ 8 + 1
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hpop_bound : ∀ W : Config, W.TranslationBounded →
      1 + (Config.population W : ℝ) ^ 2 ≤ K₁ * (1 + discrepancyError φ₀ W) := fun W hTB => by
    have h1 := hprobe W hTB 0
    rw [neg_zero] at h1
    simp only [norm_zero, add_zero] at h1
    have htr : W.translate 0 = W := by cases W; simp [ConfigD.translate]
    rw [htr] at h1
    have h2 : (Config.population W : ℝ) ≤ ((W.window 3).card : ℝ) := by exact_mod_cast population_le_window_three W
    have h3 : (Config.population W : ℝ) ^ 2 ≤ ((W.window 3).card : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    have herr : 0 ≤ discrepancyError φ₀ W := integral_nonneg fun _ => by positivity
    dsimp only [K₁]; nlinarith
  have hite_nn : ∀ (p : Prop) (φ : 𝓢(E4, ℂ)) (X : Config),
      0 ≤ if p then discrepancyError φ X else 0 := fun p φ X => by
    split_ifs
    · exact integral_nonneg fun _ => by positivity
    · exact le_rfl
  -- Proof by contradiction: suppose for every j ≥ 1, ε = 1/(j+2), C₁ = j+1, F = range(j+1), H = range(j+1) fails!
  by_contra hfail
  have hce : ∀ j : ℕ, ∃ (μ : Config) (S : Finset E4),
      μ.TranslationBounded ∧ SpacedCenterSet β S ∧ ¬ Config.Good μ θ ∧
      ((j : ℝ) + 1) * ((∑ m ∈ Finset.range (j + 1), discrepancyError (unitBallProbe φ₀ m) μ) +
        ∑ n ∈ Finset.range (j + 1),
          if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, 1 / ((j : ℝ) + 2) < dist ξ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) μ else 0) <
        1 + (Config.population μ : ℝ) ^ 2 := by
    intro j
    let r_j : ℝ := 1 - 1 / ((j : ℝ) + 4)
    have hnot := mt (fun h => hfail ⟨φ₀, 1 / ((j : ℝ) + 2), (j : ℝ) + 1, r_j,
      Finset.range (j + 1), Finset.range (j + 1), hφ₀_comp, by positivity,
      by rw [div_lt_one (by positivity)]; linarith, by positivity,
      by dsimp only [r_j]; rw [sub_pos, div_lt_one (by positivity)]; linarith,
      by dsimp only [r_j]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (j : ℝ) + 4)],
      fun m hm => (unitBallProbe_support_radius hφ₀_supp m).trans (Metric.closedBall_subset_closedBall (by
        have hmj : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        dsimp only [r_j]
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 4) (by linarith : (m : ℝ) + 4 ≤ (j : ℝ) + 4)])),
      h⟩) not_false
    push Not at hnot
    obtain ⟨μ, S, hμTB, hS, hlt⟩ := hnot
    have hbad : ¬ Config.Good μ θ := by
      intro hgood
      have h0 : Config.defect μ θ = 0 := by simp [Config.defect, hgood]
      rw [h0] at hlt
      have hnn : 0 ≤ ((j : ℝ) + 1) * ((∑ m ∈ Finset.range (j + 1), discrepancyError (unitBallProbe φ₀ m) μ) +
          ∑ n ∈ Finset.range (j + 1),
            if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, 1 / ((j : ℝ) + 2) < dist ξ p)
              then discrepancyError (annulusProbe hβ0 hβ1 n) μ else 0) :=
        mul_nonneg (by positivity) (add_nonneg
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
          (Finset.sum_nonneg fun _ _ => hite_nn _ _ _))
      linarith
    simp only [Config.defect, if_neg hbad] at hlt
    exact ⟨μ, S, hμTB, hS, hbad, hlt⟩
  choose μ S hμTB hS hbad hlt using hce
  -- Step 1: Large j forces discrepancyError φ₀ (μ j) → 0 and uniform bound on 1 + population²!
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (2 * K₁)
  have hsum_bound : ∀ j ≥ J₀,
      ((∑ m ∈ Finset.range (j + 1), discrepancyError (unitBallProbe φ₀ m) (μ j)) +
        ∑ n ∈ Finset.range (j + 1),
          if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S j, 1 / ((j : ℝ) + 2) < dist ξ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) (μ j) else 0) ≤
        2 * K₁ / ((j : ℝ) + 1) := by
    intro j hj
    have hj_gt : 2 * K₁ < (j : ℝ) := lt_of_lt_of_le hJ₀ (by exact_mod_cast hj)
    have h0_le : discrepancyError φ₀ (μ j) ≤
        (∑ m ∈ Finset.range (j + 1), discrepancyError (unitBallProbe φ₀ m) (μ j)) +
        ∑ n ∈ Finset.range (j + 1),
          if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S j, 1 / ((j : ℝ) + 2) < dist ξ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) (μ j) else 0 := by
      have h1 : discrepancyError φ₀ (μ j) ≤ ∑ m ∈ Finset.range (j + 1), discrepancyError (unitBallProbe φ₀ m) (μ j) := by
        change discrepancyError (unitBallProbe φ₀ 0) (μ j) ≤ _
        exact Finset.single_le_sum (f := fun m => discrepancyError (unitBallProbe φ₀ m) (μ j))
          (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos j))
      have h2 : 0 ≤ ∑ n ∈ Finset.range (j + 1),
          if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S j, 1 / ((j : ℝ) + 2) < dist ξ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) (μ j) else 0 :=
        Finset.sum_nonneg fun _ _ => hite_nn _ _ _
      linarith
    have hpop := hpop_bound (μ j) (hμTB j)
    have hlt_j := hlt j
    have hφ0_le1 : discrepancyError φ₀ (μ j) ≤ 1 := by
      have : ((j : ℝ) + 1) * discrepancyError φ₀ (μ j) < K₁ * (1 + discrepancyError φ₀ (μ j)) := by
        nlinarith
      nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1), mul_comm]
    nlinarith
  -- Shift index by J₀ so all j ≥ 0 have discrepancyError φ₀ ≤ 1!
  let μ' : ℕ → Config := fun k => μ (k + J₀)
  let S' : ℕ → Finset E4 := fun k => S (k + J₀)
  have hμ'_poly : ∀ k r : ℕ, (((μ' k).window r).card : ℝ) ≤ C_p * (1 + (r : ℝ)) ^ 8 := fun k r => by
    have h0_le : discrepancyError φ₀ (μ' k) ≤ 2 * K₁ / ((k + J₀ : ℕ) + 1 : ℝ) := by
      have h1 := hsum_bound (k + J₀) (Nat.le_add_left J₀ k)
      have h2 : discrepancyError φ₀ (μ' k) ≤ ∑ m ∈ Finset.range (k + J₀ + 1), discrepancyError (unitBallProbe φ₀ m) (μ' k) := by
        change discrepancyError (unitBallProbe φ₀ 0) (μ' k) ≤ _
        exact Finset.single_le_sum (f := fun m => discrepancyError (unitBallProbe φ₀ m) (μ' k))
          (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos _))
      have h3 : 0 ≤ ∑ n ∈ Finset.range (k + J₀ + 1),
          if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S' k, 1 / (((k + J₀ : ℕ) : ℝ) + 2) < dist ξ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) (μ' k) else 0 :=
        Finset.sum_nonneg fun _ _ => hite_nn _ _ _
      dsimp only [μ', S'] at h2 h3 ⊢
      linarith
    have hle1 : discrepancyError φ₀ (μ' k) ≤ 1 := h0_le.trans (div_le_one_of_le₀ (by
      push_cast; linarith only [hJ₀, Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    exact hpoly (μ' k) (hμTB (k + J₀)) hle1 r
  -- Extract convergent subsequence of (μ', S')!
  have hμ'_unif : ∀ r : ℕ, ∃ N : ℕ, ∀ k : ℕ, ((μ' k).window (r : ℝ)).card ≤ N := fun r => by
    obtain ⟨N, hN⟩ := exists_nat_gt (C_p * (1 + (r : ℝ)) ^ 8)
    exact ⟨N, fun k => by exact_mod_cast (hμ'_poly k r).trans hN.le⟩
  obtain ⟨s₁, Z, hs₁_mono, hμ_vague1⟩ := vague_compact_counting hμ'_unif
  obtain ⟨s₂, S_inf, hs₂_mono, hS_inf_sp, hS_inf_sep⟩ := spacedCenterSet_subseq (fun k => S' (s₁ k)) (fun k => hS _)
  let s : ℕ → ℕ := s₁ ∘ s₂
  have hs_mono : StrictMono s := hs₁_mono.comp hs₂_mono
  have hs_tend : Tendsto s atTop atTop := hs_mono.tendsto_atTop
  have hZ_vague : ConfigD.Vague (μ' ∘ s) Z := vague_comp hμ_vague1 hs₂_mono.tendsto_atTop
  let C_lim : ℝ := C_p * 2 ^ 8
  have hC_lim : 0 < C_lim := by dsimp only [C_lim]; positivity
  have hZ_poly : ∀ r : ℕ, ((Z.window r).card : ℝ) ≤ C_lim * (1 + (r : ℝ)) ^ 8 := fun r => by
    apply window_bound_limit hZ_vague
    refine Eventually.of_forall fun k => ?_
    have h1 := hμ'_poly (s k) (r + 1); push_cast at h1 ⊢
    calc
      _ ≤ C_p * (2 * (1 + (r : ℝ))) ^ 8 := h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 8) hC_p.le)
      _ = C_lim * (1 + (r : ℝ)) ^ 8 := by dsimp only [C_lim]; rw [mul_pow]; ring
  have hμ_poly' : ∀ k r : ℕ, (((μ' (s k)).window r).card : ℝ) ≤ C_lim * (1 + (r : ℝ)) ^ 8 := fun k r =>
    (hμ'_poly (s k) r).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC_p.le (by norm_num : (1 : ℝ) ≤ 2 ^ 8)) (by positivity))
  -- 1) Z.TranslationBounded
  have hZ_TB : Z.TranslationBounded := by
    have he0 : Tendsto (fun k => discrepancyError φ₀ (μ' (s k))) atTop (𝓝 0) := by
      have hbound0 : ∀ k, discrepancyError φ₀ (μ' (s k)) ≤ 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ) := fun k => by
        have h1 := hsum_bound (s k + J₀) (Nat.le_add_left J₀ (s k))
        have h2 : discrepancyError φ₀ (μ' (s k)) ≤ ∑ m ∈ Finset.range (s k + J₀ + 1), discrepancyError (unitBallProbe φ₀ m) (μ' (s k)) := by
          change discrepancyError (unitBallProbe φ₀ 0) (μ' (s k)) ≤ _
          exact Finset.single_le_sum (f := fun m => discrepancyError (unitBallProbe φ₀ m) (μ' (s k)))
            (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos _))
        have h3 : 0 ≤ ∑ n ∈ Finset.range (s k + J₀ + 1),
            if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S' (s k), 1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ξ p)
              then discrepancyError (annulusProbe hβ0 hβ1 n) (μ' (s k)) else 0 :=
          Finset.sum_nonneg fun _ _ => hite_nn _ _ _
        dsimp only [μ', S'] at h2 h3 ⊢
        linarith
      have ht0 : Tendsto (fun k : ℕ => 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (2 * K₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * K₁)
        have h2 := h1.comp (tendsto_add_atTop_nat J₀ |>.comp hs_tend)
        exact h2.congr fun k => by simp [div_eq_mul_inv]
      exact squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) hbound0 ht0
    exact bounded_limit_of_probe hZ_vague hK_p hprobe (fun k => hμTB (s k + J₀)) he0
  -- 2) Z.UnitGap
  have hZ_Gap : Z.UnitGap := by
    intro f hfc hfs
    obtain ⟨m, hcov, hφ0_1⟩ := unitBallProbe_covers φ₀ hfc hfs
    obtain ⟨C_f, hCf, hpair⟩ := pairing_le_discrepancy (unitBallProbe φ₀ (m + 1)) f hcov (Or.inr hφ0_1)
    obtain ⟨hsum, hlim⟩ := schwartz_vague_limit hZ_vague hC_lim hμ_poly' hZ_poly (𝓕 f)
    have hdiff0 : Tendsto (fun k => (∑' i : (μ' (s k)).Site, (𝓕 f) ((μ' (s k)).pos i)) - (1 / 2 : ℂ) * f 0)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht0 : Tendsto (fun k : ℕ => C_f * Real.sqrt (2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (2 * K₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * K₁)
        have h2 : Tendsto (fun k : ℕ => 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
          (h1.comp (tendsto_add_atTop_nat J₀ |>.comp hs_tend)).congr fun k => by simp [div_eq_mul_inv]
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h2).const_mul C_f
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht0
      filter_upwards [hs_tend.eventually (eventually_ge_atTop (m + 1))] with k hk
      have hm_mem : m + 1 ∈ Finset.range (s k + J₀ + 1) := Finset.mem_range.mpr (by omega)
      have hdis_le : discrepancyError (unitBallProbe φ₀ (m + 1)) (μ' (s k)) ≤ 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ) := by
        have h1 := hsum_bound (s k + J₀) (Nat.le_add_left J₀ (s k))
        have h2 := Finset.single_le_sum (f := fun l => discrepancyError (unitBallProbe φ₀ l) (μ' (s k)))
          (fun _ _ => integral_nonneg fun _ => by positivity) hm_mem
        have h3 : 0 ≤ ∑ n ∈ Finset.range (s k + J₀ + 1),
            if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S' (s k), 1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ξ p)
              then discrepancyError (annulusProbe hβ0 hβ1 n) (μ' (s k)) else 0 :=
          Finset.sum_nonneg fun _ _ => hite_nn _ _ _
        dsimp only [μ', S'] at h2 h3 ⊢
        linarith
      exact (hpair (μ' (s k)) (hμTB (s k + J₀))).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdis_le) hCf)
    have hzero := tendsto_nhds_unique (hlim.sub_const ((1 / 2 : ℂ) * f 0)) hdiff0
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl, ← sub_eq_zero.mp hzero]
    exact hsum.hasSum
  -- 3) AnnularSpaced Z via proving ∀ ξ ∈ Z.fourierSupport ∩ openAnnulus β, -ξ ∈ S_inf!
  have hZ_neg_in : ∀ ξ ∈ Z.fourierSupport ∩ openAnnulus β, -ξ ∈ S_inf := by
    intro ξ hξ
    by_contra hnot
    obtain ⟨n, δ, hδ_pos, hsep_n, hone_n, hball_ann⟩ := annulusProbe_separates hβ0 hβ1 hξ.2 hnot
    -- Because tsupport (annulusProbe n) is compact and misses S_inf by > δ, eventually for all large k it misses S' (s k) by > δ/2 > 1/(s k + J₀ + 2)!
    have hsupp_far : ∀ᶠ k in atTop,
        ∀ ζ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S' (s k),
          1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ζ p := by
      have hcomp_n : IsCompact (tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ)) :=
        annulusProbe_hasCompactSupport hβ0 hβ1 n
      obtain ⟨C, hCsub, hCfin, hCcov⟩ := hcomp_n.elim_finite_subcover_image
        (fun x _ => Metric.isOpen_ball (x := x) (ε := δ / 4))
        (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (by linarith)))
      let Cf : Finset E4 := hCfin.toFinset
      have hev_C : ∀ᶠ k in atTop, ∀ x ∈ Cf, ∀ p ∈ S' (s k), δ / 2 < dist x p := by
        refine (Filter.eventually_all_finset Cf).mpr fun x hx => ?_
        exact hS_inf_sep x δ hδ_pos (fun p hp => hsep_n x (hCsub (hCfin.mem_toFinset.mp hx)) p hp)
      have hev_eps : ∀ᶠ k in atTop, 1 / (((s k + J₀ : ℕ) : ℝ) + 2) < δ / 4 := by
        have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 := h1.comp ((tendsto_add_atTop_nat (J₀ + 1)).comp hs_tend)
        have h3 : Tendsto (fun k : ℕ => 1 / (((s k + J₀ : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
          h2.congr fun k => by
            change 1 / (((s k + (J₀ + 1) : ℕ) : ℝ) + 1) = 1 / (((s k + J₀ : ℕ) : ℝ) + 2)
            rw [show (((s k + (J₀ + 1) : ℕ) : ℝ) + 1) = (((s k + J₀ : ℕ) : ℝ) + 2) by push_cast; ring]
        exact h3.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hev_C, hev_eps] with k hkC hkε ζ hζ p hp
      have hmem := hCcov hζ
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨x, hxC, hζx⟩
      have h1 : dist ζ x < δ / 4 := Metric.mem_ball.mp hζx
      have h2 : δ / 2 < dist x p := hkC x (hCfin.mem_toFinset.mpr hxC) p hp
      linarith [dist_triangle_left x p ζ]
    -- Test Z.fourierSupport at ξ with a test f supported in Metric.ball ξ δ!
    obtain ⟨f, hfc, hfs, hfne⟩ := hξ.1 (Metric.ball ξ δ) Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)
    have hf0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport fun h0 => by
      have h0ann := hball_ann (hfs h0)
      rw [openAnnulus, Set.mem_ofPred_eq, norm_zero] at h0ann; linarith
    have hcov_f : ∀ ζ : E4, annulusProbe hβ0 hβ1 n (-ζ) * f ζ = f ζ := fun ζ => by
      by_cases hζ : ζ ∈ tsupport (f : E4 → ℂ)
      · rw [hone_n ζ (hfs hζ), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hζ, mul_zero]
    obtain ⟨C_f, hCf, hpair⟩ := pairing_le_discrepancy (annulusProbe hβ0 hβ1 n) f hcov_f (Or.inl hf0)
    have hlim_f := (schwartz_vague_limit hZ_vague hC_lim hμ_poly' hZ_poly (𝓕 f)).2
    have hzero_f : Tendsto (fun k => ∑' i : (μ' (s k)).Site, (𝓕 f) ((μ' (s k)).pos i)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht0 : Tendsto (fun k : ℕ => C_f * Real.sqrt (2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => (2 * K₁) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * K₁)
        have h2 : Tendsto (fun k : ℕ => 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
          (h1.comp (tendsto_add_atTop_nat J₀ |>.comp hs_tend)).congr fun k => by simp [div_eq_mul_inv]
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h2).const_mul C_f
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht0
      filter_upwards [hs_tend.eventually (eventually_ge_atTop n), hsupp_far] with k hk hfar_k
      have hn_mem : n ∈ Finset.range (s k + J₀ + 1) := Finset.mem_range.mpr (by omega)
      have hdis_le : discrepancyError (annulusProbe hβ0 hβ1 n) (μ' (s k)) ≤ 2 * K₁ / ((s k + J₀ : ℕ) + 1 : ℝ) := by
        have h1 := hsum_bound (s k + J₀) (Nat.le_add_left J₀ (s k))
        have h2 : (if (∀ ζ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S' (s k),
            1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ζ p)
            then discrepancyError (annulusProbe hβ0 hβ1 n) (μ' (s k)) else 0) ≤
          ∑ l ∈ Finset.range (s k + J₀ + 1),
            if (∀ ζ ∈ tsupport (annulusProbe hβ0 hβ1 l : E4 → ℂ), ∀ p ∈ S' (s k),
              1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ζ p)
              then discrepancyError (annulusProbe hβ0 hβ1 l) (μ' (s k)) else 0 :=
          Finset.single_le_sum
            (f := fun l => if (∀ ζ ∈ tsupport (annulusProbe hβ0 hβ1 l : E4 → ℂ), ∀ p ∈ S' (s k),
              1 / (((s k + J₀ : ℕ) : ℝ) + 2) < dist ζ p)
              then discrepancyError (annulusProbe hβ0 hβ1 l) (μ' (s k)) else 0)
            (fun _ _ => hite_nn _ _ _) hn_mem
        rw [if_pos hfar_k] at h2
        have h3 : 0 ≤ ∑ m ∈ Finset.range (s k + J₀ + 1), discrepancyError (unitBallProbe φ₀ m) (μ' (s k)) :=
          Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
        dsimp only [μ', S'] at h2 h3 ⊢
        linarith
      have hp := hpair (μ' (s k)) (hμTB (s k + J₀))
      rw [hf0, mul_zero, sub_zero] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdis_le) hCf)
    exact hfne (tendsto_nhds_unique hlim_f hzero_f)
  have hZ_Sp : AnnularSpaced Z := by
    intro ξ₁ h₁ ξ₂ h₂ hne
    have h1' : -ξ₁ ∈ S_inf := hZ_neg_in ξ₁ ⟨h₁.1, by linarith [h₁.2.1], h₁.2.2⟩
    have h2' : -ξ₂ ∈ S_inf := hZ_neg_in ξ₂ ⟨h₂.1, by linarith [h₂.2.1], h₂.2.2⟩
    have hne' : -ξ₁ ≠ -ξ₂ := fun h => hne (neg_inj.mp h)
    simpa [dist_neg_neg] using hS_inf_sp.2 (-ξ₁) h1' (-ξ₂) h2' hne'
  have hZ_rig : Z.Rigid := theorem1_exact_gap_rigidity hK hZ_TB hZ_Gap hZ_Sp
  obtain ⟨k, hk⟩ := (good_of_rigid_limit hZ_vague hZ_rig hθ).exists
  exact hbad (s k + J₀) hk

/-! ### 4. Theorem 3: Quantitative periodic defect estimate -/

set_option maxHeartbeats 400000 in
/-- **Theorem 3 (`theorem3_quantitative_periodic_defect`):**
Fix `0 < β < 1`. Given companion inputs 309-K and 309-G, there exist `c, C, ε > 0` and
`T_thr ≥ T₀` such that for all periodic density-`1/2` configurations `(X, P)` and all `a > 0`
with `T = π²/a ≥ T_thr`, inequality (3) holds and every non-rigid competitor at or below `D₄`
has `0 < b + S` and `(c / C) (b + S) ≤ W_ε(X)`. -/
theorem theorem3_quantitative_periodic_defect
    (hK : Input309K_LinesProjection) {θ : ℝ} (hG : Input309G θ)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c C ε T_thr : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ T₀ ≤ T_thr ∧
      ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      ∀ a : ℝ, 0 < a → T_thr ≤ scale a →
        (a / Real.pi) ^ 2 * (Real.exp (scale a) / scale a) *
            ((X.energy a).toReal - energyD4 a) ≥
          c * (P.badMass θ + P.strain θ) - C * P.annularResidue β ε ∧
        (X.energy a ≤ reference a → ¬ X.Rigid →
          0 < P.badMass θ + P.strain θ ∧
          (c / C) * (P.badMass θ + P.strain θ) ≤ P.annularResidue β ε) := by
  obtain ⟨φ₀, ε, C₁, r, F_fin, H_fin, hφ₀_comp, hε0, _hε1, hC₁, hr0, hr1, hF_supp, hdetect⟩ :=
    bad_cube_detection hK hG.θ_pos hβ0 hβ1
  obtain ⟨c₀, C₀, T₁, hc₀, hC₀, hT₁, hsigned⟩ := hG.signed_estimate
  obtain ⟨c₁, c₂, T₂, hc₁, hc₂, hT₂, hgrow⟩ := hG.residual_growth (r ^ 2) (sq_nonneg r) (by nlinarith)
  -- Uniform L∞ bounds on the finite test families F_fin and H_fin
  have hsw_nn : 0 ≤ spatialWeight := integral_nonneg fun _ => by positivity
  have hex_MF : ∃ M_F : ℝ, 0 < M_F ∧ ∀ m ∈ F_fin, ∀ ξ : E4, (spatialWeight / 4) * ‖unitBallProbe φ₀ m ξ‖ ^ 2 ≤ M_F := by
    have h1 : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ ξ : E4, (spatialWeight / 4) * ‖unitBallProbe φ₀ m ξ‖ ^ 2 ≤ B := fun m => by
      obtain ⟨b, hb⟩ := (unitBallProbe φ₀ m).decay' 0 0
      refine ⟨(spatialWeight / 4) * (max b 0) ^ 2 + 1,
        add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hsw_nn (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)) one_pos,
        fun ξ => ?_⟩
      have hle : ‖unitBallProbe φ₀ m ξ‖ ≤ max b 0 := by
        have := hb ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
      have hsq : ‖unitBallProbe φ₀ m ξ‖ ^ 2 ≤ (max b 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith only [hsw_nn, hsq]
    let M_F : ℝ := 1 + ∑ m ∈ F_fin, (h1 m).choose
    refine ⟨M_F, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => (h1 l).choose_spec.1.le), fun m hm ξ => ?_⟩
    have hle := (h1 m).choose_spec.2 ξ
    have hsum : (h1 m).choose ≤ ∑ l ∈ F_fin, (h1 l).choose :=
      Finset.single_le_sum (fun l _ => (h1 l).choose_spec.1.le) hm
    dsimp only [M_F]; linarith
  have hex_MH : ∃ M_H : ℝ, 0 < M_H ∧ ∀ n ∈ H_fin, ∀ ξ : E4, (spatialWeight / 4) * ‖annulusProbe hβ0 hβ1 n ξ‖ ^ 2 ≤ M_H := by
    have h1 : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ ξ : E4, (spatialWeight / 4) * ‖annulusProbe hβ0 hβ1 n ξ‖ ^ 2 ≤ B := fun n => by
      obtain ⟨b, hb⟩ := (annulusProbe hβ0 hβ1 n).decay' 0 0
      refine ⟨(spatialWeight / 4) * (max b 0) ^ 2 + 1,
        add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hsw_nn (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)) one_pos,
        fun ξ => ?_⟩
      have hle : ‖annulusProbe hβ0 hβ1 n ξ‖ ≤ max b 0 := by
        have := hb ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_left _ _)
      have hsq : ‖annulusProbe hβ0 hβ1 n ξ‖ ^ 2 ≤ (max b 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith only [hsw_nn, hsq]
    let M_H : ℝ := 1 + ∑ n ∈ H_fin, (h1 n).choose
    refine ⟨M_H, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => (h1 l).choose_spec.1.le), fun n hn ξ => ?_⟩
    have hle := (h1 n).choose_spec.2 ξ
    have hsum : (h1 n).choose ≤ ∑ l ∈ H_fin, (h1 l).choose :=
      Finset.single_le_sum (fun l _ => (h1 l).choose_spec.1.le) hn
    dsimp only [M_H]; linarith
  obtain ⟨M_F, hM_F_pos, hM_F⟩ := hex_MF
  obtain ⟨M_H, hM_H_pos, hM_H⟩ := hex_MH
  let C₃ : ℝ := C₁ * max ((F_fin.card : ℝ) * M_F + 1) ((H_fin.card : ℝ) * M_H + 1)
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  -- Choose T_thr ≥ max T₁ T₂ so (C₀ + 1) * C₃ ≤ (1 / 2) * c₁ * exp (c₂ * T_thr)!
  let A_exp : ℝ := 2 * (C₀ + 1) * C₃ / c₁ + 1
  have hA_pos : 0 < A_exp := by dsimp only [A_exp]; positivity
  let T_thr : ℝ := max (max T₁ T₂) (Real.log A_exp / c₂ + 1)
  let c_out : ℝ := min 1 c₀
  let C_out : ℝ := (C₀ + 1) * C₃
  refine ⟨c_out, C_out, ε, T_thr, lt_min one_pos hc₀, by positivity, hε0,
    hT₁.trans ((le_max_left T₁ T₂).trans (le_max_left _ _)), fun X P hHD a ha hT => ?_⟩
  have hT_T₁ : T₁ ≤ scale a := (le_max_left T₁ T₂).trans ((le_max_left _ _).trans hT)
  have hT_T₂ : T₂ ≤ scale a := (le_max_right T₁ T₂).trans ((le_max_left _ _).trans hT)
  have hT_T₀ : T₀ ≤ scale a := hT₁.trans hT_T₁
  have hX_TB : X.TranslationBounded := presentation_translationBounded P
  have hmodes_fin : ∀ R : ℝ, {ξ : P.modes | ‖ξ.val‖ ≤ R}.Finite := by
    intro R
    let B : ℝ := ∑ i : Fin 4, ‖P.basis i‖
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 * B)
    let Box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    let toInt : P.modes → (Fin 4 → ℤ) := fun ξ i => (ξ.2.2 i).choose
    have htoInt_inj : Function.Injective toInt := fun ξ₁ ξ₂ heq => by
      apply Subtype.ext
      have hdiff : ∀ i : Fin 4, ⟪ξ₁.val - ξ₂.val, P.basis i⟫_ℝ = 0 := fun i => by
        have hch : (ξ₁.2.2 i).choose = (ξ₂.2.2 i).choose := congrFun heq i
        rw [inner_sub_left, (ξ₁.2.2 i).choose_spec, (ξ₂.2.2 i).choose_spec, hch, sub_self]
      have hspan : Submodule.span ℝ (Set.range P.basis) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card P.independent, Fintype.card_fin, finrank_euclideanSpace_fin]
      have hself : ⟪ξ₁.val - ξ₂.val, ξ₁.val - ξ₂.val⟫_ℝ = 0 := by
        have hmem : ξ₁.val - ξ₂.val ∈ Submodule.span ℝ (Set.range P.basis) := by rw [hspan]; trivial
        refine Submodule.span_induction (p := fun w _ => ⟪ξ₁.val - ξ₂.val, w⟫_ℝ = 0)
          (fun y hy => by rcases hy with ⟨i, rfl⟩; exact hdiff i)
          (inner_zero_right _)
          (fun y z _ _ hy hz => by rw [inner_add_right, hy, hz, add_zero])
          (fun c y _ hy => by rw [real_inner_smul_right, hy, mul_zero]) hmem
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    refine (Box.finite_toSet.preimage htoInt_inj.injOn).subset fun ξ hξ => ?_
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi_le : |(toInt ξ i : ℝ)| ≤ (N : ℝ) := by
      rw [← (ξ.2.2 i).choose_spec]
      have h1 : |⟪ξ.val, P.basis i⟫_ℝ| ≤ ‖ξ.val‖ * ‖P.basis i‖ := abs_real_inner_le_norm _ _
      have h2 : ‖P.basis i‖ ≤ B := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have h3 : ‖ξ.val‖ ≤ max R 0 := (show ‖ξ.val‖ ≤ R from hξ).trans (le_max_left _ _)
      exact h1.trans ((mul_le_mul h3 h2 (norm_nonneg _) (le_max_right _ _)).trans hN.le)
    exact ⟨(Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi_le).1),
           (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi_le).2)⟩
  -- Step 1: Averaging eq. (4) over P.law gives P.badMass θ ≤ C₃ * (P.lowFreqMass r + P.annularResidue β ε)!
  have hbad_le_S : ∀ S : Finset E4, SpacedCenterSet β S →
      P.badMass θ ≤ C₃ * (P.lowFreqMass r + P.annularMassOutside β ε S) := by
    intro S hS
    rw [badMass_eq_integral]
    let RHS : E4 → ℝ := fun t => C₁ *
      ((∑ m ∈ F_fin, discrepancyError (unitBallProbe φ₀ m) (X.translate t)) +
       ∑ n ∈ H_fin, if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p)
         then discrepancyError (annulusProbe hβ0 hβ1 n) (X.translate t) else 0)
    have hRHS_int : Integrable RHS P.law := by
      refine ((integrable_finsetSum F_fin fun m _ =>
        (hG.periodic_parseval X P hHD (unitBallProbe φ₀ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).1).add
        (integrable_finsetSum H_fin fun n _ => ?_)).const_mul C₁
      by_cases hcond : ∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p
      · simp only [if_pos hcond]
        exact (hG.periodic_parseval X P hHD (annulusProbe hβ0 hβ1 n) (annulusProbe_hasCompactSupport hβ0 hβ1 n)).1
      · simp only [if_neg hcond]; exact integrable_zero _ _ _
    have hmono : (∫ t, Config.defect (X.translate t) θ ∂P.law) ≤ ∫ t, RHS t ∂P.law :=
      integral_mono (defect_integrable_of_presentation P θ) hRHS_int fun t => hdetect (X.translate t) S (hX_TB.translate t) hS
    -- Evaluate ∫ RHS via periodic_parseval!
    have hRHS_eval : ∫ t, RHS t ∂P.law = C₁ *
        ((∑ m ∈ F_fin, ∫ t, discrepancyError (unitBallProbe φ₀ m) (X.translate t) ∂P.law) +
         ∑ n ∈ H_fin, if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p)
           then ∫ t, discrepancyError (annulusProbe hβ0 hβ1 n) (X.translate t) ∂P.law else 0) := by
      dsimp only [RHS]
      rw [integral_const_mul, integral_add
        (integrable_finsetSum F_fin fun m _ => (hG.periodic_parseval X P hHD (unitBallProbe φ₀ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).1)
        (integrable_finsetSum H_fin fun n _ => by
          by_cases hcond : ∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p
          · simp only [if_pos hcond]; exact (hG.periodic_parseval X P hHD _ (annulusProbe_hasCompactSupport hβ0 hβ1 n)).1
          · simp only [if_neg hcond]; exact integrable_zero _ _ _),
        integral_finsetSum F_fin fun m _ => (hG.periodic_parseval X P hHD (unitBallProbe φ₀ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).1,
        integral_finsetSum H_fin fun n _ => by
          by_cases hcond : ∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p
          · simp only [if_pos hcond]; exact (hG.periodic_parseval X P hHD _ (annulusProbe_hasCompactSupport hβ0 hβ1 n)).1
          · simp only [if_neg hcond]; exact integrable_zero _ _ _]
      congr 2; refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hcond : ∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p
      · simp only [if_pos hcond]
      · simp only [if_neg hcond, integral_zero]
    have hlow_sum : Summable (fun ξ : {ξ : P.modes // ‖ξ.val‖ ≤ r} => ‖P.amplitude ξ.val.val‖ ^ 2) := by
      have : Finite {ξ : P.modes // ‖ξ.val‖ ≤ r} := (hmodes_fin r).to_subtype
      exact Summable.of_finite
    have hann_sum : Summable (fun ξ : {ξ : P.modes // ξ.val ∈ openAnnulus β ∧ ∀ p ∈ S, ε < dist ξ.val p} =>
        ‖P.amplitude ξ.val.val‖ ^ 2) := by
      have hfin : {ξ : P.modes | ξ.val ∈ openAnnulus β ∧ ∀ p ∈ S, ε < dist ξ.val p}.Finite :=
        (hmodes_fin (4 / 3)).subset fun ξ hξ => hξ.1.2.le
      have : Finite {ξ : P.modes // ξ.val ∈ openAnnulus β ∧ ∀ p ∈ S, ε < dist ξ.val p} := hfin.to_subtype
      exact Summable.of_finite
    have hF_term : ∀ m ∈ F_fin, ∫ t, discrepancyError (unitBallProbe φ₀ m) (X.translate t) ∂P.law ≤
        M_F * P.lowFreqMass r := by
      intro m hm
      have hpars := (hG.periodic_parseval X P hHD (unitBallProbe φ₀ m) (unitBallProbe_hasCompactSupport hφ₀_comp m)).2
      rw [← hpars.tsum_eq]
      let A : Set P.modes := {ξ | ‖ξ.val‖ ≤ r}
      have htsum_eq : ∑' ξ : P.modes, (spatialWeight / 4 * ‖unitBallProbe φ₀ m ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2 =
          ∑' ξ : A, (spatialWeight / 4 * ‖unitBallProbe φ₀ m ξ.val.val‖ ^ 2) * ‖P.amplitude ξ.val.val‖ ^ 2 := by
        rw [tsum_subtype A (fun ξ : P.modes => (spatialWeight / 4 * ‖unitBallProbe φ₀ m ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)]
        refine tsum_congr fun ξ => ?_
        by_cases hξ : ξ ∈ A
        · rw [Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem hξ]
          have hnot : ξ.val ∉ tsupport (unitBallProbe φ₀ m : E4 → ℂ) := fun hmem =>
            hξ (show ‖ξ.val‖ ≤ r by simpa [Metric.mem_closedBall, dist_zero_right] using hF_supp m hm hmem)
          rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
      rw [htsum_eq]
      have : Finite A := (hmodes_fin r).to_subtype
      rw [Presentation.lowFreqMass, ← tsum_mul_left]
      exact Summable.of_finite.tsum_le_tsum
        (fun ξ => mul_le_mul_of_nonneg_right (hM_F m hm ξ.val.val) (sq_nonneg _))
        (hlow_sum.mul_left M_F)
    have hH_term : ∀ n ∈ H_fin,
        (if (∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p)
          then ∫ t, discrepancyError (annulusProbe hβ0 hβ1 n) (X.translate t) ∂P.law else 0) ≤
        M_H * P.annularMassOutside β ε S := by
      intro n hn
      by_cases hcond : ∀ ξ ∈ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ), ∀ p ∈ S, ε < dist ξ p
      · rw [if_pos hcond]
        have hpars := (hG.periodic_parseval X P hHD (annulusProbe hβ0 hβ1 n) (annulusProbe_hasCompactSupport hβ0 hβ1 n)).2
        rw [← hpars.tsum_eq]
        let B : Set P.modes := {ξ | ξ.val ∈ openAnnulus β ∧ ∀ p ∈ S, ε < dist ξ.val p}
        have htsum_eq : ∑' ξ : P.modes, (spatialWeight / 4 * ‖annulusProbe hβ0 hβ1 n ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2 =
            ∑' ξ : B, (spatialWeight / 4 * ‖annulusProbe hβ0 hβ1 n ξ.val.val‖ ^ 2) * ‖P.amplitude ξ.val.val‖ ^ 2 := by
          rw [tsum_subtype B (fun ξ : P.modes => (spatialWeight / 4 * ‖annulusProbe hβ0 hβ1 n ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)]
          refine tsum_congr fun ξ => ?_
          by_cases hξ : ξ ∈ B
          · rw [Set.indicator_of_mem hξ]
          · rw [Set.indicator_of_notMem hξ]
            have hnot : ξ.val ∉ tsupport (annulusProbe hβ0 hβ1 n : E4 → ℂ) := fun hmem =>
              hξ ⟨annulusProbe_tsupport_subset hβ0 hβ1 n hmem, hcond _ hmem⟩
            rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
        rw [htsum_eq]
        have hfinB : B.Finite := (hmodes_fin (4 / 3)).subset fun ξ hξ => hξ.1.2.le
        have : Finite B := hfinB.to_subtype
        rw [Presentation.annularMassOutside, ← tsum_mul_left]
        exact Summable.of_finite.tsum_le_tsum
          (fun ξ => mul_le_mul_of_nonneg_right (hM_H n hn ξ.val.val) (sq_nonneg _))
          (hann_sum.mul_left M_H)
      · rw [if_neg hcond]
        exact mul_nonneg hM_H_pos.le (tsum_nonneg fun _ => sq_nonneg _)
    have hlow_nn : 0 ≤ P.lowFreqMass r := tsum_nonneg fun _ => sq_nonneg _
    have hann_nn : 0 ≤ P.annularMassOutside β ε S := tsum_nonneg fun _ => sq_nonneg _
    calc
      ∫ t, Config.defect (X.translate t) θ ∂P.law
          ≤ C₁ * ((∑ m ∈ F_fin, M_F * P.lowFreqMass r) + ∑ n ∈ H_fin, M_H * P.annularMassOutside β ε S) := by
        rw [hRHS_eval] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum hF_term) (Finset.sum_le_sum hH_term)) hC₁.le)
      _ = C₁ * (((F_fin.card : ℝ) * M_F) * P.lowFreqMass r + ((H_fin.card : ℝ) * M_H) * P.annularMassOutside β ε S) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ C₃ * (P.lowFreqMass r + P.annularMassOutside β ε S) := by
        dsimp only [C₃]
        rw [mul_assoc C₁]
        have h1 : (F_fin.card : ℝ) * M_F ≤ max ((F_fin.card : ℝ) * M_F + 1) ((H_fin.card : ℝ) * M_H + 1) :=
          (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
        have h2 : (H_fin.card : ℝ) * M_H ≤ max ((F_fin.card : ℝ) * M_F + 1) ((H_fin.card : ℝ) * M_H + 1) :=
          (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left (by nlinarith only [h1, h2, hlow_nn, hann_nn]) hC₁.le
  have hbad_le_res : P.badMass θ ≤ C₃ * (P.lowFreqMass r + P.annularResidue β ε) := by
    have hres_ge : (P.badMass θ / C₃) - P.lowFreqMass r ≤ P.annularResidue β ε := by
      unfold Presentation.annularResidue
      refine le_csInf ⟨P.annularMassOutside β ε ∅, ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩⟩ ?_
      rintro v ⟨S, hS, rfl⟩
      have h1 := hbad_le_S S hS
      rw [sub_le_iff_le_add', div_le_iff₀ hC₃_pos]
      linarith
    have := mul_le_mul_of_nonneg_left hres_ge hC₃_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hC₃_pos.ne'] at this
    linarith
  -- Step 2: Exponential lower bound (C₀ + 1) * C₃ * P.lowFreqMass r ≤ P.remainder (scale a)!
  have hrem_ge_low : (C₀ + 1) * C₃ * P.lowFreqMass r ≤ P.remainder (scale a) := by
    have hexp_ge : A_exp ≤ Real.exp (c₂ * scale a) := by
      have h1 : Real.log A_exp ≤ c₂ * scale a := by
        have := (le_max_right (max T₁ T₂) (Real.log A_exp / c₂ + 1)).trans hT
        have h2 := mul_le_mul_of_nonneg_left this hc₂.le
        rw [mul_add, mul_div_cancel₀ _ hc₂.ne'] at h2; linarith
      calc A_exp = Real.exp (Real.log A_exp) := (Real.exp_log hA_pos).symm
        _ ≤ Real.exp (c₂ * scale a) := Real.exp_le_exp.mpr h1
    have hcoef_le : (C₀ + 1) * C₃ ≤ (1 / 2 : ℝ) * (c₁ * Real.exp (c₂ * scale a)) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_ge hc₁.le
      dsimp only [A_exp] at h1
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne'] at h1
      linarith
    have hrem_sum := hG.residual_expansion X P hHD (scale a) hT_T₀
    rw [← hrem_sum.tsum_eq]
    let A : Set P.modes := {ξ | ‖ξ.val‖ ≤ r}
    have hA_fin : A.Finite := hmodes_fin r
    let Afin : Finset P.modes := hA_fin.toFinset
    have hlow_eq : P.lowFreqMass r = ∑ ξ ∈ Afin, ‖P.amplitude ξ.val‖ ^ 2 := by
      change ∑' (ξ : A), ‖P.amplitude ξ.val.val‖ ^ 2 = ∑ ξ ∈ Afin, ‖P.amplitude ξ.val‖ ^ 2
      rw [tsum_subtype A (fun ξ : P.modes => ‖P.amplitude ξ.val‖ ^ 2)]
      rw [tsum_eq_sum (s := Afin) fun ξ hξ => Set.indicator_of_notMem (fun hm => hξ (hA_fin.mem_toFinset.mpr hm)) _]
      refine Finset.sum_congr rfl fun ξ hξ => Set.indicator_of_mem (hA_fin.mem_toFinset.mp hξ) _
    rw [hlow_eq, Finset.mul_sum]
    calc
      ∑ ξ ∈ Afin, (C₀ + 1) * C₃ * ‖P.amplitude ξ.val‖ ^ 2
          ≤ ∑ ξ ∈ Afin, (1 / 2 : ℝ) * residual (scale a) (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2 := by
        refine Finset.sum_le_sum fun ξ hξ => ?_
        have hξr : ‖ξ.val‖ ≤ r := hA_fin.mem_toFinset.mp hξ
        have hres := hgrow (scale a) hT_T₂ (‖ξ.val‖ ^ 2) (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hξr 2)
        have h1 : (C₀ + 1) * C₃ ≤ (1 / 2 : ℝ) * residual (scale a) (‖ξ.val‖ ^ 2) :=
          hcoef_le.trans (mul_le_mul_of_nonneg_left hres (by norm_num))
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ ∑' ξ : P.modes, (1 / 2 : ℝ) * residual (scale a) (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2 :=
        hrem_sum.summable.sum_le_tsum Afin fun ξ _ =>
          mul_nonneg (mul_nonneg (by norm_num) (hG.residual_nonneg (scale a) hT_T₀ _ (sq_nonneg _))) (sq_nonneg _)
  -- Step 3: Assemble inequality (3) and the non-rigid competitor consequence!
  have ⟨hsig_ineq, hrig_zero⟩ := hsigned (scale a) hT_T₁ X P hHD
  have hnorm_id := hG.signed_normalization P hHD a ha hT_T₀
  have ⟨hE_eq, hrows_ge1⟩ := hG.periodic_energy P hHD a ha
  have hE_toReal : (X.energy a).toReal = P.rows (gaussian a) - 1 := by
    rw [hE_eq, ENNReal.toReal_ofReal (by linarith)]
  have hb_nn : 0 ≤ P.badMass θ := by
    unfold Presentation.badMass Presentation.mean
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun t => by
      dsimp only [Config.defect]; split_ifs <;> positivity)
  have hS_nn : 0 ≤ P.strain θ := strain_nonneg P θ
  have hineq3 : (a / Real.pi) ^ 2 * (Real.exp (scale a) / scale a) * ((X.energy a).toReal - energyD4 a) ≥
      c_out * (P.badMass θ + P.strain θ) - C_out * P.annularResidue β ε := by
    rw [hE_toReal, ← hnorm_id]
    have h1 : (C₀ + 1) * P.badMass θ ≤ P.remainder (scale a) + C_out * P.annularResidue β ε := by
      have hmul := mul_le_mul_of_nonneg_left hbad_le_res (by positivity : 0 ≤ C₀ + 1)
      dsimp only [C_out]; nlinarith
    have hc1 : c_out ≤ 1 := min_le_left 1 c₀
    have hc2 : c_out ≤ c₀ := min_le_right 1 c₀
    nlinarith
  refine ⟨hineq3, fun hle hnot_rig => ?_⟩
  have hpos_sum : 0 < P.badMass θ + P.strain θ := by
    by_contra hle0; push Not at hle0
    have hb0 : P.badMass θ = 0 := by linarith
    have hS0 : P.strain θ = 0 := by linarith
    exact hnot_rig (hrig_zero hb0 hS0)
  have hE_le : (X.energy a).toReal ≤ energyD4 a := by
    have hD4_nn : 0 ≤ energyD4 a := tsum_nonneg fun _ => (Real.exp_pos _).le
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (show X.energy a ≤ ENNReal.ofReal (energyD4 a) from hle)
    rwa [ENNReal.toReal_ofReal hD4_nn] at h1
  have hlhs_le0 : (a / Real.pi) ^ 2 * (Real.exp (scale a) / scale a) * ((X.energy a).toReal - energyD4 a) ≤ 0 := by
    have hTpos : 0 < scale a := by unfold scale; positivity
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine ⟨hpos_sum, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by dsimp only [C_out]; positivity : 0 < C_out)]
  linarith

end AnnularFourierD4.PeriodicDefect
