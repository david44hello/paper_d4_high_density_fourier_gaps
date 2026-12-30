-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.TrigBounds
public import AnnularFourierD4.Proofs.Geometry4D
public import AnnularFourierD4.Proofs.ConePacking
public import AnnularFourierD4.Proofs.TripleBallVol
public import AnnularFourierD4.Proofs.SamplingLemma

/-!
# Section 4: Finding the First Saturated Frequency
Version 1.00. At `R = 0.57`, `D = 2R = 1.14`, removes all triple ball intersections
`B̄_R(0) ∩ B̄_R(v) ∩ B̄_R(w)` from `B_R(0)`. Combines `s3_cap_packing_le_70` (`≤ 70` labels),
`s2_cap_packing_le_18` (`≤ 18` partners per label, hence `≤ 630` unordered pairs), and
`triple_ball_intersection_vol_lt` (`< 6 * (0.01721)^3` per pair) to retain volume `> 1/2`,
then invokes `sampling_lemma` to produce a saturated frequency of length `1 ≤ k < 1.14`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.FirstSaturated

open Real MeasureTheory Filter TrigBounds Geometry4D ConePacking TripleBallVol Sampling
open scoped InnerProductSpace Topology ENNReal Classical

/-- Any `σ`-spaced subset of a bounded ball `B_D(0)` in `ℝ⁴` is finite (by disjoint open balls of
radius `σ / 2` inside `B_{D + σ}(0)`). -/
theorem finite_of_spaced_in_ball {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    {S : Set E4} (hsub : S ⊆ Metric.ball (0 : E4) D)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ dist x y) :
    S.Finite := by
  by_contra hinf
  have hinf' : S.Infinite := hinf
  -- Volume of B_{D + σ}(0) is finite, while disjoint balls B(x, σ / 2) all have equal positive volume!
  have hvol_pos : 0 < volume (Metric.ball (0 : E4) (σ / 2)) :=
    Metric.measure_ball_pos volume 0 (half_pos hσ)
  have hvol_lt : volume (Metric.ball (0 : E4) (D + σ)) < ⊤ := measure_ball_lt_top
  obtain ⟨N, hN⟩ := exists_nat_gt ((volume (Metric.ball (0 : E4) (D + σ))).toReal /
    (volume (Metric.ball (0 : E4) (σ / 2))).toReal)
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hdisj : Set.PairwiseDisjoint (F : Set E4) (fun x => Metric.ball x (σ / 2)) := by
    intro x hx y hy hxy
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball] at hzx hzy
    have h1 := hsep x (hFS hx) y (hFS hy) hxy
    linarith [dist_triangle_left x y z]
  have hball_sub : (⋃ x ∈ F, Metric.ball x (σ / 2)) ⊆ Metric.ball (0 : E4) (D + σ) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨x, hxF, hzx⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    have hxD : ‖x‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hsub (hFS hxF)
    calc ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
      _ < D + σ := by linarith
  have hle : ∑ x ∈ F, volume (Metric.ball x (σ / 2)) ≤ volume (Metric.ball (0 : E4) (D + σ)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    exact measure_mono hball_sub
  have heq : ∑ x ∈ F, volume (Metric.ball x (σ / 2)) = F.card * volume (Metric.ball (0 : E4) (σ / 2)) := by
    calc
      ∑ x ∈ F, volume (Metric.ball x (σ / 2)) = ∑ _x ∈ F, volume (Metric.ball (0 : E4) (σ / 2)) :=
        Finset.sum_congr rfl fun x _ => Measure.addHaar_ball_center volume x (σ / 2)
      _ = F.card * volume (Metric.ball (0 : E4) (σ / 2)) := by simp
  rw [heq, hFcard] at hle
  have hto := ENNReal.toReal_mono hvol_lt.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have hpos_real : 0 < (volume (Metric.ball (0 : E4) (σ / 2))).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' measure_ball_lt_top.ne
  have hdiv := (div_lt_iff₀ hpos_real).mp hN
  linarith

set_option maxHeartbeats 400000 in
/-- **Section 4 Main Result (`first_saturated_frequency`):**
Every translation-bounded counting measure `X` in `ℝ⁴` satisfying `X.UnitGap` and `AnnularSpaced X`
admits a saturated frequency `v₁ ∈ X.fourierSupport` with `1 ≤ ‖v₁‖ < 1.14`. -/
theorem first_saturated_frequency {X : Config}
    (hTB : X.TranslationBounded) (hGap : X.UnitGap) (hSpace : AnnularSpaced X) :
    ∃ v₁ ∈ X.fourierSupport, 1 ≤ ‖v₁‖ ∧ ‖v₁‖ < 1.14 ∧ X.Saturated v₁ := by
  let R : ℝ := 0.57
  let D : ℝ := 1.14
  -- Step 1: F_nz = X.fourierSupport ∩ {0 < ‖ξ‖ < D} is finite (and every element has 1 ≤ ‖ξ‖ < 1.14)
  have hnz_ge1 : ∀ ξ ∈ X.fourierSupport, ξ ≠ 0 → 1 ≤ ‖ξ‖ := by
    intro ξ hξ h0
    by_contra hlt; push Not at hlt
    exact ConfigD.notMem_fourierSupport_of_gap hGap h0 hlt hξ
  let Vset : Set E4 := {ξ | ξ ∈ X.fourierSupport ∧ ξ ≠ 0 ∧ ‖ξ‖ < D}
  have hV_fin : Vset.Finite := by
    refine finite_of_spaced_in_ball (D := D) (σ := sigmaConst) (by norm_num [D])
      (by unfold sigmaConst; positivity)
      (fun ξ hξ => by simpa [Metric.mem_ball, dist_zero_right] using hξ.2.2) ?_
    intro ξ₁ h₁ ξ₂ h₂ hne
    have hm1 : ξ₁ ∈ X.fourierSupport ∩ unitAnnulus :=
      ⟨h₁.1, hnz_ge1 ξ₁ h₁.1 h₁.2.1, lt_trans h₁.2.2 (by norm_num [D])⟩
    have hm2 : ξ₂ ∈ X.fourierSupport ∩ unitAnnulus :=
      ⟨h₂.1, hnz_ge1 ξ₂ h₂.1 h₂.2.1, lt_trans h₂.2.2 (by norm_num [D])⟩
    exact hSpace ξ₁ hm1 ξ₂ hm2 hne
  let V : Finset E4 := hV_fin.toFinset
  have hV_mem : ∀ ξ, ξ ∈ V ↔ ξ ∈ X.fourierSupport ∧ ξ ≠ 0 ∧ ‖ξ‖ < D := fun ξ => by
    simp [V, Vset]; tauto
  have hF_fin : (X.fourierSupport ∩ Metric.ball (0 : E4) D).Finite := by
    refine (hV_fin.union (Set.finite_singleton (0 : E4))).subset ?_
    intro ξ ⟨hξS, hξB⟩
    by_cases h0 : ξ = 0
    · exact Or.inr h0
    · exact Or.inl ⟨hξS, h0, by simpa [Metric.mem_ball, dist_zero_right] using hξB⟩
  -- Step 2: Participating labels Vpart and partner sets W_v
  let triple (v w : E4) : Set E4 :=
    Metric.closedBall (0 : E4) R ∩ Metric.closedBall v R ∩ Metric.closedBall w R
  let partner (v w : E4) : Prop := v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ (triple v w).Nonempty
  let Vpart : Finset E4 := V.filter (fun v => ∃ w ∈ V, v ≠ w ∧ (triple v w).Nonempty)
  let W (v : E4) : Finset E4 := V.filter (fun w => v ≠ w ∧ (triple v w).Nonempty)
  -- Helper: any partner pair (v, w) satisfies the Section 4 triangle bounds:
  -- 1 ≤ ‖v‖, ‖w‖ < 1.07, √3/2 ≤ ‖v - w‖ ≤ 1.14, and angle α ∈ (0.86, 1.004)!
  have hpair_geom : ∀ v w : E4, partner v w →
      1 ≤ ‖v‖ ∧ ‖v‖ < 1.07 ∧ 1 ≤ ‖w‖ ∧ ‖w‖ < 1.07 ∧
      Real.sqrt 3 / 2 ≤ ‖v - w‖ ∧ ‖v - w‖ ≤ 1.14 ∧
      let α := Real.arccos (⟪v, w⟫_ℝ / (‖v‖ * ‖w‖))
      (0.86 : ℝ) < α ∧ α < 1.004 := by
    intro v w ⟨hvV, hwV, hvw, ⟨p₀, ⟨hp0, hpv⟩, hpw⟩⟩
    obtain ⟨hvS, hv0, hvD⟩ := (hV_mem v).mp hvV
    obtain ⟨hwS, hw0, hwD⟩ := (hV_mem w).mp hwV
    have hv1 : 1 ≤ ‖v‖ := hnz_ge1 v hvS hv0
    have hw1 : 1 ≤ ‖w‖ := hnz_ge1 w hwS hw0
    have hvw1 : Real.sqrt 3 / 2 ≤ ‖v - w‖ := by
      have := hSpace v ⟨hvS, hv1, lt_trans hvD (by norm_num [D])⟩
        w ⟨hwS, hw1, lt_trans hwD (by norm_num [D])⟩ hvw
      simpa [sigmaConst, dist_eq_norm] using this
    have hvw2 : ‖v - w‖ ≤ 1.14 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hpv hpw
      calc ‖v - w‖ = ‖(p₀ - w) - (p₀ - v)‖ := by congr 1; abel
        _ ≤ ‖p₀ - w‖ + ‖p₀ - v‖ := norm_sub_le _ _
        _ ≤ 0.57 + 0.57 := add_le_add hpw hpv
        _ = 1.14 := by norm_num
    have hA1 : 3 / 4 ≤ ‖v - w‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hvw1 2
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this; linarith
    have hA2 : ‖v - w‖ ^ 2 ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvw2 2
    have hB1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
    have hB2 : ‖w‖ ^ 2 ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwD.le 2
    have hC1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith
    have hC2 : ‖v‖ ^ 2 ≤ (1.14 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvD.le 2
    obtain ⟨hHpos, _⟩ := circumradius_sq_ge_four_thirteenths hA1 (by linarith) hB1 (by linarith)
      hC1 (by linarith)
    obtain ⟨hl_sum, _, _, _, hbary⟩ := circumcenter_barycentric hHpos
    have hrc_hi : ‖v - w‖ ^ 2 * ‖w‖ ^ 2 * ‖v‖ ^ 2 / heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2) ≤ (0.57 : ℝ) ^ 2 := by
      have hp0' : ‖p₀‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hp0
        exact pow_le_pow_left₀ (norm_nonneg _) hp0 2
      have hpv' : ‖p₀ - v‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hpv
        exact pow_le_pow_left₀ (norm_nonneg _) hpv 2
      have hpw' : ‖p₀ - w‖ ^ 2 ≤ (0.57 : ℝ) ^ 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hpw
        exact pow_le_pow_left₀ (norm_nonneg _) hpw 2
      have hl0 : 0 < ‖v - w‖ ^ 2 * (‖w‖ ^ 2 + ‖v‖ ^ 2 - ‖v - w‖ ^ 2) / heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2) := by
        have : 0 < ‖w‖ ^ 2 + ‖v‖ ^ 2 - ‖v - w‖ ^ 2 := by linarith
        have : 0 < ‖v - w‖ ^ 2 := by linarith
        positivity
      have hl1 : 0 < ‖w‖ ^ 2 * (‖v‖ ^ 2 + ‖v - w‖ ^ 2 - ‖w‖ ^ 2) / heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2) := by
        have : 0 < ‖v‖ ^ 2 + ‖v - w‖ ^ 2 - ‖w‖ ^ 2 := by linarith
        have : 0 < ‖w‖ ^ 2 := by linarith
        positivity
      have hl2 : 0 < ‖v‖ ^ 2 * (‖v - w‖ ^ 2 + ‖w‖ ^ 2 - ‖v‖ ^ 2) / heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2) := by
        have : 0 < ‖v - w‖ ^ 2 + ‖w‖ ^ 2 - ‖v‖ ^ 2 := by linarith
        have : 0 < ‖v‖ ^ 2 := by linarith
        positivity
      have hcomb := hbary p₀
      nlinarith [sq_nonneg ‖p₀ - ((‖w‖ ^ 2 * (‖v‖ ^ 2 + ‖v - w‖ ^ 2 - ‖w‖ ^ 2) /
        heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2)) • v +
        (‖v‖ ^ 2 * (‖v - w‖ ^ 2 + ‖w‖ ^ 2 - ‖v‖ ^ 2) /
        heron4 (‖v - w‖ ^ 2) (‖w‖ ^ 2) (‖v‖ ^ 2)) • w)‖]
    obtain ⟨hα1, hα2, _, _, _, _, _, hB_lt, hC_lt⟩ :=
      acute_angle_bounds hA1 hA2 hB1 hB2 hC1 hC2 hrc_hi
    have hcos_eq : (‖w‖ ^ 2 + ‖v‖ ^ 2 - ‖v - w‖ ^ 2) / (2 * Real.sqrt (‖w‖ ^ 2 * ‖v‖ ^ 2)) =
        ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖) := by
      have hsub := norm_sub_sq_real v w
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)]
      have hnum : ‖w‖ ^ 2 + ‖v‖ ^ 2 - ‖v - w‖ ^ 2 = 2 * ⟪v, w⟫_ℝ := by linarith
      rw [hnum]
      field_simp [show ‖v‖ ≠ 0 by linarith, show ‖w‖ ≠ 0 by linarith]
    rw [Real.sqrt_sq (norm_nonneg w)] at hB_lt
    rw [Real.sqrt_sq (norm_nonneg v)] at hC_lt
    rw [hcos_eq] at hα1 hα2
    exact ⟨hv1, hC_lt, hw1, hB_lt, hvw1, hvw2, hα1, hα2⟩
  -- Step 3: Vpart.card ≤ 70 via s3_cap_packing_le_70!
  have hVpart_card : Vpart.card ≤ 70 := by
    let dirs : Finset E4 := Vpart.image (fun v => ‖v‖⁻¹ • v)
    have hinj : Set.InjOn (fun v : E4 => ‖v‖⁻¹ • v) (Vpart : Set E4) := by
      intro v₁ hv₁ v₂ hv₂ heq
      by_contra hne
      rcases (Finset.mem_filter.mp hv₁) with ⟨hv₁V, ⟨w₁, hw₁V, hvw₁, htr₁⟩⟩
      rcases (Finset.mem_filter.mp hv₂) with ⟨hv₂V, ⟨w₂, hw₂V, hvw₂, htr₂⟩⟩
      have hg₁ := hpair_geom v₁ w₁ ⟨hv₁V, hw₁V, hvw₁, htr₁⟩
      have hg₂ := hpair_geom v₂ w₂ ⟨hv₂V, hw₂V, hvw₂, htr₂⟩
      -- If directions are equal, ⟪u₁, u₂⟫ = 1 ≥ cos 0.83, contradicting ‖v₁ - v₂‖² ≥ 3/4!
      have hu1 : ‖‖v₁‖⁻¹ • v₁‖ = 1 := by
        simp [norm_smul, abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖v₁‖)),
          inv_mul_cancel₀ (by linarith : ‖v₁‖ ≠ 0)]
      have hinner : ⟪v₁, v₂⟫_ℝ = ‖v₁‖ * ‖v₂‖ := by
        dsimp only at heq
        have h1 : ⟪‖v₁‖⁻¹ • v₁, ‖v₂‖⁻¹ • v₂⟫_ℝ = 1 := by
          rw [← heq, real_inner_self_eq_norm_sq, hu1, one_pow]
        rw [real_inner_smul_left, real_inner_smul_right] at h1
        have hne1 : ‖v₁‖ ≠ 0 := by linarith
        have hne2 : ‖v₂‖ ≠ 0 := by linarith
        field_simp [hne1, hne2] at h1
        linarith
      have hsq : ‖v₁ - v₂‖ ^ 2 < 3 / 4 := by
        rw [norm_sub_sq_real, hinner]
        have h1 := dist_sq_lt_three_quarters hg₁.1 hg₁.2.1.le hg₂.1 hg₂.2.1.le (Real.cos_le_one 0.83)
        linarith
      have hge : 3 / 4 ≤ ‖v₁ - v₂‖ ^ 2 := by
        have h1 := hSpace v₁ ⟨((hV_mem v₁).mp hv₁V).1, hg₁.1, lt_trans ((hV_mem v₁).mp hv₁V).2.2 (by norm_num [D])⟩
          v₂ ⟨((hV_mem v₂).mp hv₂V).1, hg₂.1, lt_trans ((hV_mem v₂).mp hv₂V).2.2 (by norm_num [D])⟩ hne
        rw [sigmaConst, dist_eq_norm] at h1
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2; linarith
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    apply s3_cap_packing_le_70 dirs
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hvV, ⟨w, hwV, hvw, htr⟩⟩
      have hg := hpair_geom v w ⟨hvV, hwV, hvw, htr⟩
      simp [norm_smul, abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖v‖)),
        inv_mul_cancel₀ (by linarith : ‖v‖ ≠ 0)]
    · intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_image.mp hu₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨v₂, hv₂, rfl⟩
      have hvne : v₁ ≠ v₂ := fun h => hne (by rw [h])
      rcases Finset.mem_filter.mp hv₁ with ⟨hv₁V, ⟨w₁, hw₁V, hvw₁, htr₁⟩⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨hv₂V, ⟨w₂, hw₂V, hvw₂, htr₂⟩⟩
      have hg₁ := hpair_geom v₁ w₁ ⟨hv₁V, hw₁V, hvw₁, htr₁⟩
      have hg₂ := hpair_geom v₂ w₂ ⟨hv₂V, hw₂V, hvw₂, htr₂⟩
      by_contra hgt; push Not at hgt
      have hinner : ⟪v₁, v₂⟫_ℝ = ‖v₁‖ * ‖v₂‖ * ⟪‖v₁‖⁻¹ • v₁, ‖v₂‖⁻¹ • v₂⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
        field_simp [show ‖v₁‖ ≠ 0 by linarith, show ‖v₂‖ ≠ 0 by linarith]
      have hsq : ‖v₁ - v₂‖ ^ 2 < 3 / 4 := by
        rw [norm_sub_sq_real, hinner]
        have h1 := dist_sq_lt_three_quarters hg₁.1 hg₁.2.1.le hg₂.1 hg₂.2.1.le hgt.le
        linarith
      have hge : 3 / 4 ≤ ‖v₁ - v₂‖ ^ 2 := by
        have h1 := hSpace v₁ ⟨((hV_mem v₁).mp hv₁V).1, hg₁.1, lt_trans ((hV_mem v₁).mp hv₁V).2.2 (by norm_num [D])⟩
          v₂ ⟨((hV_mem v₂).mp hv₂V).1, hg₂.1, lt_trans ((hV_mem v₂).mp hv₂V).2.2 (by norm_num [D])⟩ hvne
        rw [sigmaConst, dist_eq_norm] at h1
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2; linarith
      linarith
  -- Step 4: For each v ∈ Vpart, (W v).card ≤ 18 via s2_cap_packing_le_18!
  have hW_card : ∀ v ∈ Vpart, (W v).card ≤ 18 := by
    intro v hvP
    rcases Finset.mem_filter.mp hvP with ⟨hvV, ⟨w₀, hw₀V, hvw₀, htr₀⟩⟩
    have hv_geom := hpair_geom v w₀ ⟨hvV, hw₀V, hvw₀, htr₀⟩
    let ev : E4 := ‖v‖⁻¹ • v
    have hev : ‖ev‖ = 1 := by
      simp [ev, norm_smul, abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖v‖)),
        inv_mul_cancel₀ (by linarith : ‖v‖ ≠ 0)]
    -- Map e₀ to ev via Householder reflection unitToUnit, giving perpendicular projection perp : E4 → E 3
    let e0 : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let U : E4 ≃ₗᵢ[ℝ] E4 := unitToUnit e0 ev he0 hev
    have hU0 : U e0 = ev := unitToUnit_apply e0 ev he0 hev
    let perp : E4 → E 3 := fun w => WithLp.toLp 2 (fun i : Fin 3 => (U.symm w).ofLp i.succ)
    have hperp_sq : ∀ w : E4, ⟪w, ev⟫_ℝ ^ 2 + ‖perp w‖ ^ 2 = ‖w‖ ^ 2 := by
      intro w
      have h1 : ‖U.symm w‖ ^ 2 = ‖w‖ ^ 2 := by rw [U.symm.norm_map]
      have h0 : (U.symm w).ofLp 0 = ⟪w, ev⟫_ℝ := by
        have := EuclideanSpace.inner_single_right (0 : Fin 4) (1 : ℝ) (U.symm w)
        have h2 : ⟪U.symm w, e0⟫_ℝ = ⟪w, U e0⟫_ℝ := by
          simpa using (U.inner_map_map (U.symm w) e0).symm
        rw [hU0] at h2
        simpa [e0] using this.symm.trans h2
      rw [← h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [perp, h0, Real.norm_eq_abs, sq_abs, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      change ⟪w, ev⟫_ℝ ^ 2 + ((U.symm w).ofLp 1 ^ 2 + (U.symm w).ofLp 2 ^ 2 + (U.symm w).ofLp 3 ^ 2) =
        ⟪w, ev⟫_ℝ ^ 2 + (U.symm w).ofLp 1 ^ 2 + (U.symm w).ofLp 2 ^ 2 + (U.symm w).ofLp 3 ^ 2
      ring
    have hperp_sub : ∀ w₁ w₂ : E4, (⟪w₁, ev⟫_ℝ - ⟪w₂, ev⟫_ℝ) ^ 2 + ‖perp w₁ - perp w₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
      intro w₁ w₂
      have hlin : perp (w₁ - w₂) = perp w₁ - perp w₂ := by
        ext i; simp [perp]
      rw [← hlin, ← inner_sub_left]
      exact hperp_sq (w₁ - w₂)
    -- Bounds on axial and perpendicular components for every partner w ∈ W v
    have hcomp_bounds : ∀ w ∈ W v,
        (0.53 : ℝ) < ⟪w, ev⟫_ℝ ∧ ⟪w, ev⟫_ℝ < 0.70 ∧
        (0.75 : ℝ) < ‖perp w‖ ∧ ‖perp w‖ < 0.905 := by
      intro w hwW
      rcases Finset.mem_filter.mp hwW with ⟨hwV, hvw, htr⟩
      obtain ⟨hv1, hv2, hw1, hw2, hvw1, hvw2, hα1, hα2⟩ := hpair_geom v w ⟨hvV, hwV, hvw, htr⟩
      let α := Real.arccos (⟪v, w⟫_ℝ / (‖v‖ * ‖w‖))
      have hα1' : (0.86 : ℝ) < α := hα1
      have hα2' : α < 1.004 := hα2
      have hcos_eq : Real.cos α = ⟪v, w⟫_ℝ / (‖v‖ * ‖w‖) := by
        apply Real.cos_arccos
        · have hcs := abs_real_inner_le_norm v w
          rw [le_div_iff₀ (by nlinarith : 0 < ‖v‖ * ‖w‖)]
          linarith [neg_le_of_abs_le hcs]
        · have hcs := abs_real_inner_le_norm v w
          rw [div_le_one (by nlinarith : 0 < ‖v‖ * ‖w‖)]
          exact (le_abs_self _).trans hcs
      have hax : ⟪w, ev⟫_ℝ = ‖w‖ * Real.cos α := by
        rw [hcos_eq]; dsimp only [ev]
        rw [real_inner_smul_right, real_inner_comm]
        field_simp [show ‖v‖ ≠ 0 by linarith, show ‖w‖ ≠ 0 by linarith]
      have hsin_eq : ‖perp w‖ = ‖w‖ * Real.sin α := by
        have hsq : ‖perp w‖ ^ 2 = (‖w‖ * Real.sin α) ^ 2 := by
          have := hperp_sq w
          rw [hax, mul_pow] at this
          have hsc := Real.sin_sq_add_cos_sq α
          nlinarith
        have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hα1'])
          (by linarith only [hα2', Real.pi_gt_three])
        nlinarith only [hsq, norm_nonneg (perp w), mul_nonneg (norm_nonneg w) hsin_nn]
      have hcos_lo : Real.cos (1.004 : ℝ) < Real.cos α :=
        Real.strictAntiOn_cos ⟨by linarith [hα1'], by linarith [hα2', pi_gt_314159]⟩
          ⟨by norm_num, by linarith [pi_gt_314159]⟩ hα2'
      have hcos_hi : Real.cos α < Real.cos (0.86 : ℝ) :=
        Real.strictAntiOn_cos ⟨by norm_num, by linarith [pi_gt_314159]⟩
          ⟨by linarith [hα1'], by linarith [hα2', pi_gt_314159]⟩ hα1'
      have hsin_lo : Real.sin (0.86 : ℝ) < Real.sin α :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [Real.pi_gt_three])
          (by linarith only [hα2', Real.pi_gt_three]) hα1'
      have hsin_hi : Real.sin α < Real.sin (1.004 : ℝ) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hα1', Real.pi_gt_three])
          (by linarith only [Real.pi_gt_three]) hα2'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hax]; nlinarith only [hcos_lo, cos_1004_gt, hw1]
      · rw [hax]; nlinarith only [hcos_hi, cos_086_lt, hw2, hw1]
      · rw [hsin_eq]; nlinarith only [hsin_lo, sin_086_gt, hw1]
      · rw [hsin_eq]; nlinarith only [hsin_hi, sin_1004_lt, hw2, hw1]
    -- Map W v to unit vectors in E 3: u(w) = ‖perp w‖⁻¹ • perp w
    let umap : E4 → E 3 := fun w => ‖perp w‖⁻¹ • perp w
    have hsep_u : ∀ w₁ ∈ W v, ∀ w₂ ∈ W v, w₁ ≠ w₂ → (0.90 : ℝ) < dist (umap w₁) (umap w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨hax1_lo, hax1_hi, hp1_lo, hp1_hi⟩ := hcomp_bounds w₁ hw₁
      obtain ⟨hax2_lo, hax2_hi, hp2_lo, hp2_hi⟩ := hcomp_bounds w₂ hw₂
      have hw₁V := (Finset.mem_filter.mp hw₁).1
      have hw₂V := (Finset.mem_filter.mp hw₂).1
      obtain ⟨hw1S, hw10, hw1D⟩ := (hV_mem w₁).mp hw₁V
      obtain ⟨hw2S, hw20, hw2D⟩ := (hV_mem w₂).mp hw₂V
      have hge34 : 3 / 4 ≤ ‖w₁ - w₂‖ ^ 2 := by
        have h1 := hSpace w₁ ⟨hw1S, hnz_ge1 w₁ hw1S hw10, by dsimp only [D] at hw1D; linarith only [hw1D]⟩
          w₂ ⟨hw2S, hnz_ge1 w₂ hw2S hw20, by dsimp only [D] at hw2D; linarith only [hw2D]⟩ hne
        rw [sigmaConst, dist_eq_norm] at h1
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2; linarith only [h2]
      -- ‖p₁ - p₂‖² = (r₁ - r₂)² + r₁ r₂ ‖u₁ - u₂‖²!
      have hp1_pos : 0 < ‖perp w₁‖ := by linarith only [hp1_lo]
      have hp2_pos : 0 < ‖perp w₂‖ := by linarith only [hp2_lo]
      have hperp_id : ‖perp w₁ - perp w₂‖ ^ 2 =
          (‖perp w₁‖ - ‖perp w₂‖) ^ 2 + ‖perp w₁‖ * ‖perp w₂‖ * ‖umap w₁ - umap w₂‖ ^ 2 := by
        have hu1 : ‖umap w₁‖ = 1 := by
          dsimp only [umap]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp1_pos), inv_mul_cancel₀ hp1_pos.ne']
        have hu2 : ‖umap w₂‖ = 1 := by
          dsimp only [umap]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp2_pos), inv_mul_cancel₀ hp2_pos.ne']
        have hinner : ⟪perp w₁, perp w₂⟫_ℝ = ‖perp w₁‖ * ‖perp w₂‖ * ⟪umap w₁, umap w₂⟫_ℝ := by
          dsimp only [umap]
          rw [real_inner_smul_left, real_inner_smul_right]
          field_simp [hp1_pos.ne', hp2_pos.ne']
        rw [norm_sub_sq_real, norm_sub_sq_real, hu1, hu2, hinner]
        ring
      have hax_diff : (⟪w₁, ev⟫_ℝ - ⟪w₂, ev⟫_ℝ) ^ 2 ≤ (0.17 : ℝ) ^ 2 := by nlinarith only [hax1_lo, hax1_hi, hax2_lo, hax2_hi]
      have hrad_diff : (‖perp w₁‖ - ‖perp w₂‖) ^ 2 ≤ (0.155 : ℝ) ^ 2 := by nlinarith only [hp1_lo, hp1_hi, hp2_lo, hp2_hi]
      have hprod_le : ‖perp w₁‖ * ‖perp w₂‖ ≤ (0.905 : ℝ) ^ 2 := by nlinarith only [hp1_lo, hp1_hi, hp2_lo, hp2_hi]
      have hsub_eq := hperp_sub w₁ w₂
      have hu_sq_gt : (0.90 : ℝ) ^ 2 < ‖umap w₁ - umap w₂‖ ^ 2 := by
        have hnum : 3 / 4 - (0.17 : ℝ) ^ 2 - (0.155 : ℝ) ^ 2 ≤ ‖perp w₁‖ * ‖perp w₂‖ * ‖umap w₁ - umap w₂‖ ^ 2 := by
          linarith only [hge34, hsub_eq, hperp_id, hax_diff, hrad_diff]
        have hdiv : (3 / 4 - (0.17 : ℝ) ^ 2 - (0.155 : ℝ) ^ 2) / (0.905 : ℝ) ^ 2 ≤ ‖umap w₁ - umap w₂‖ ^ 2 := by
          rw [div_le_iff₀ (by norm_num)]
          nlinarith only [hnum, hprod_le, sq_nonneg ‖umap w₁ - umap w₂‖]
        linarith only [hdiv, s2_chord_bound]
      rw [dist_eq_norm]
      nlinarith only [hu_sq_gt, norm_nonneg (umap w₁ - umap w₂)]
    have hinj_u : Set.InjOn umap (W v : Set E4) := by
      intro w₁ hw₁ w₂ hw₂ heq
      by_contra hne
      have := hsep_u w₁ hw₁ w₂ hw₂ hne
      rw [heq, dist_self] at this
      linarith
    rw [← Finset.card_image_of_injOn hinj_u]
    apply s2_cap_packing_le_18 ((W v).image umap)
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hwW, rfl⟩
      have hpw : 0 < ‖perp w‖ := by linarith only [(hcomp_bounds w hwW).2.2.1]
      dsimp only [umap]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpw), inv_mul_cancel₀ hpw.ne']
    · intro u₁ hu₁ u₂ hu₂ hne
      rcases Finset.mem_image.mp hu₁ with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨w₂, hw₂, rfl⟩
      exact hsep_u w₁ hw₁ w₂ hw₂ (fun h => hne (by rw [h]))
  -- Step 5: Ordered partner pairs ≤ 70 * 18 = 1260; choose one ordered representative per unordered pair -> ≤ 630!
  let ordPairs : Finset (E4 × E4) := Vpart.biUnion (fun v => (W v).image (fun w => (v, w)))
  have hord_card : ordPairs.card ≤ 1260 := by
    calc
      ordPairs.card ≤ ∑ v ∈ Vpart, ((W v).image (fun w => (v, w))).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Vpart, (W v).card := Finset.sum_le_sum fun v _ => Finset.card_image_le
      _ ≤ ∑ _v ∈ Vpart, 18 := Finset.sum_le_sum fun v hv => hW_card v hv
      _ = Vpart.card * 18 := by simp
      _ ≤ 70 * 18 := Nat.mul_le_mul_right 18 hVpart_card
  let unordPairs : Finset (Sym2 E4) := ordPairs.image (fun p => s(p.1, p.2))
  have hunord_card : unordPairs.card ≤ 630 := by
    -- Every unordered pair s(v, w) ∈ unordPairs has 2 preimages (v, w) and (w, v) in ordPairs!
    have h2 : 2 * unordPairs.card ≤ ordPairs.card := by
      have hfib : ∀ e ∈ unordPairs, 2 ≤ (ordPairs.filter (fun p => s(p.1, p.2) = e)).card := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨p, hvw_mem, rfl⟩
        rcases Finset.mem_biUnion.mp hvw_mem with ⟨v, hvP, hw_img⟩
        rcases Finset.mem_image.mp hw_img with ⟨w, hwW, rfl⟩
        have hvV : v ∈ V := (Finset.mem_filter.mp hvP).1
        rcases Finset.mem_filter.mp hwW with ⟨hwV, hne, htr⟩
        have htr_symm : (triple w v).Nonempty := by
          rcases htr with ⟨q, ⟨h1, h2⟩, h3⟩; exact ⟨q, ⟨h1, h3⟩, h2⟩
        have hwP : w ∈ Vpart := Finset.mem_filter.mpr ⟨hwV, ⟨v, hvV, hne.symm, htr_symm⟩⟩
        have hvW : v ∈ W w := Finset.mem_filter.mpr ⟨hvV, hne.symm, htr_symm⟩
        have hrev_mem : (w, v) ∈ ordPairs :=
          Finset.mem_biUnion.mpr ⟨w, hwP, Finset.mem_image.mpr ⟨v, hvW, rfl⟩⟩
        have hsub : ({(v, w), (w, v)} : Finset (E4 × E4)) ⊆ ordPairs.filter (fun q => s(q.1, q.2) = s(v, w)) := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact Finset.mem_filter.mpr ⟨hvw_mem, rfl⟩
          · rw [Finset.mem_singleton.mp hq']
            exact Finset.mem_filter.mpr ⟨hrev_mem, Sym2.eq_swap⟩
        have h2c : ({(v, w), (w, v)} : Finset (E4 × E4)).card = 2 :=
          Finset.card_pair (fun h => hne (congrArg Prod.fst h))
        rw [← h2c]
        exact Finset.card_le_card hsub
      calc
        2 * unordPairs.card = ∑ _e ∈ unordPairs, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ unordPairs, (ordPairs.filter (fun p => s(p.1, p.2) = e)).card := Finset.sum_le_sum hfib
        _ = (unordPairs.biUnion (fun e => ordPairs.filter (fun p => s(p.1, p.2) = e))).card := by
            rw [Finset.card_biUnion]
            intro e₁ _ e₂ _ hne
            exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
        _ ≤ ordPairs.card := Finset.card_le_card (fun p hp => (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1)
    omega
  -- Step 6: Cut all triple intersections from B_R(0) to form Ω
  let cutSet : Set E4 := ⋃ p ∈ ordPairs, triple p.1 p.2
  let Ω : Set E4 := Metric.ball (0 : E4) R \ cutSet
  have hcut_closed : IsClosed cutSet :=
    isClosed_biUnion_finset fun p _ =>
      (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall).inter Metric.isClosed_closedBall
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.sdiff hcut_closed
  have hΩ_sub : Ω ⊆ Metric.ball (0 : E4) (D / 2) := by
    have hRD : R = D / 2 := by norm_num [R, D]
    rw [← hRD]
    exact Set.sdiff_subset
  -- Each triple p.1 p.2 depends only on s(p.1, p.2), so cutSet = ⋃ e ∈ unordPairs, tripleOfSym2 e!
  have hcut_vol : volume.real cutSet ≤ 630 * (6 * (0.01721 : ℝ) ^ 3) := by
    let rep : Sym2 E4 → E4 × E4 := fun e =>
      if h : ∃ p ∈ ordPairs, s(p.1, p.2) = e then h.choose else (0, 0)
    have hcut_eq : cutSet ⊆ ⋃ e ∈ unordPairs, triple (rep e).1 (rep e).2 := by
      intro x hx
      simp only [cutSet, Set.mem_iUnion] at hx
      rcases hx with ⟨p, hp, hxp⟩
      have he : s(p.1, p.2) ∈ unordPairs := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hex : ∃ q ∈ ordPairs, s(q.1, q.2) = s(p.1, p.2) := ⟨p, hp, rfl⟩
      refine Set.mem_biUnion he ?_
      have hsym : s((rep s(p.1, p.2)).1, (rep s(p.1, p.2)).2) = s(p.1, p.2) := by
        simp only [rep, dif_pos hex]; exact hex.choose_spec.2
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rw [h1, h2]; rcases hxp with ⟨⟨ha, hb⟩, hc⟩; exact ⟨⟨ha, hc⟩, hb⟩
    have hvol_each : ∀ e ∈ unordPairs, volume.real (triple (rep e).1 (rep e).2) ≤ 6 * (0.01721 : ℝ) ^ 3 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      have hex : ∃ q ∈ ordPairs, s(q.1, q.2) = s(p.1, p.2) := ⟨p, hp, rfl⟩
      have hq : rep s(p.1, p.2) ∈ ordPairs := by simp only [rep, dif_pos hex]; exact hex.choose_spec.1
      rcases Finset.mem_biUnion.mp hq with ⟨v, hvP, hw_img⟩
      rcases Finset.mem_image.mp hw_img with ⟨w, hwW, hpair_eq⟩
      have hvV := (Finset.mem_filter.mp hvP).1
      rcases Finset.mem_filter.mp hwW with ⟨hwV, hne, htr⟩
      have hg := hpair_geom v w ⟨hvV, hwV, hne, htr⟩
      have hv_eq : (rep s(p.1, p.2)).1 = v := (congrArg Prod.fst hpair_eq).symm
      have hw_eq : (rep s(p.1, p.2)).2 = w := (congrArg Prod.snd hpair_eq).symm
      rw [hv_eq, hw_eq]
      exact (triple_ball_intersection_vol_lt hg.1 (by linarith [hg.2.1]) hg.2.2.1 (by linarith [hg.2.2.2.1])
        hg.2.2.2.2.1 hg.2.2.2.2.2.1).le
    have hvol_le : volume cutSet ≤ ∑ e ∈ unordPairs, volume (triple (rep e).1 (rep e).2) :=
      (measure_mono hcut_eq).trans (measure_biUnion_finset_le _ _)
    have hfin_sum : (∑ e ∈ unordPairs, volume (triple (rep e).1 (rep e).2)) ≠ ⊤ := by
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun e _ => ?_)
      exact lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)) measure_closedBall_lt_top
    have hreal := ENNReal.toReal_mono hfin_sum hvol_le
    rw [ENNReal.toReal_sum (fun e _ => ne_of_lt (lt_of_le_of_lt
      (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)) measure_closedBall_lt_top))] at hreal
    calc
      volume.real cutSet ≤ ∑ e ∈ unordPairs, volume.real (triple (rep e).1 (rep e).2) := hreal
      _ ≤ ∑ _e ∈ unordPairs, (6 * (0.01721 : ℝ) ^ 3) := Finset.sum_le_sum hvol_each
      _ = (unordPairs.card : ℝ) * (6 * (0.01721 : ℝ) ^ 3) := by simp
      _ ≤ 630 * (6 * (0.01721 : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hunord_card) (by positivity)
  have hball_vol : volume.real (Metric.ball (0 : E4) R) = (π ^ 2 / 2) * (0.57 : ℝ) ^ 4 := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
      show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Nat.factorial_two, Nat.cast_ofNat,
      show (Real.sqrt π) ^ 4 = π ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le],
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num [R]),
      ENNReal.toReal_ofReal (by positivity)]
    dsimp only [R]; ring
  have hΩ_vol : (1 / 2 : ℝ) < volume.real Ω := by
    have hadd : volume (Metric.ball (0 : E4) R) ≤ volume Ω + volume cutSet := by
      have hsub : Metric.ball (0 : E4) R ⊆ Ω ∪ cutSet := fun x hx => by
        by_cases hxc : x ∈ cutSet
        · exact Or.inr hxc
        · exact Or.inl ⟨hx, hxc⟩
      exact (measure_mono hsub).trans (measure_union_le Ω cutSet)
    have hfin_Ω : volume Ω ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
    have hfin_cut : volume cutSet ≠ ⊤ := by
      have : cutSet ⊆ Metric.closedBall (0 : E4) R := fun x hx => by
        simp only [cutSet, Set.mem_iUnion] at hx
        rcases hx with ⟨_, _, ⟨h1, _⟩, _⟩; exact h1
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono this)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_Ω, hfin_cut⟩) hadd
    rw [ENNReal.toReal_add hfin_Ω hfin_cut] at hreal
    change volume.real (Metric.ball (0 : E4) R) ≤ volume.real Ω + volume.real cutSet at hreal
    have hret := retained_volume_gt_half
    have hcut' : volume.real cutSet ≤ 630 * 6 * (0.01721 : ℝ) ^ 3 :=
      hcut_vol.trans_eq (by ring)
    rw [hball_vol] at hreal
    norm_num at hcut' hret hreal
    linarith only [hret, hcut', hreal]
  -- Step 7: Verify at-most-one-partner condition on Ω and apply sampling_lemma!
  have hone : ∀ t ∈ Ω, ∀ s₁ ∈ Ω, ∀ s₂ ∈ Ω, s₁ ≠ t → s₂ ≠ t →
      t - s₁ ∈ X.fourierSupport ∩ Metric.ball (0 : E4) D →
      t - s₂ ∈ X.fourierSupport ∩ Metric.ball (0 : E4) D → s₁ = s₂ := by
    intro t ht s₁ hs₁ s₂ hs₂ h1t h2t hv₁ hv₂
    by_contra h12
    let v := t - s₁
    let w := t - s₂
    have hvV : v ∈ V := (hV_mem v).mpr ⟨hv₁.1, sub_ne_zero.mpr h1t.symm,
      by simpa [Metric.mem_ball, dist_zero_right] using hv₁.2⟩
    have hwV : w ∈ V := (hV_mem w).mpr ⟨hv₂.1, sub_ne_zero.mpr h2t.symm,
      by simpa [Metric.mem_ball, dist_zero_right] using hv₂.2⟩
    have hvw : v ≠ w := fun h => h12 (by have := congrArg (fun z => t - z) h; simpa [v, w] using this)
    have ht_triple : t ∈ triple v w := by
      refine ⟨⟨Metric.ball_subset_closedBall ht.1, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, show t - v = s₁ by dsimp only [v]; abel]
        exact (by simpa [Metric.mem_ball, dist_zero_right] using hs₁.1 : ‖s₁‖ < R).le
      · rw [Metric.mem_closedBall, dist_eq_norm, show t - w = s₂ by dsimp only [w]; abel]
        exact (by simpa [Metric.mem_ball, dist_zero_right] using hs₂.1 : ‖s₂‖ < R).le
    have hvP : v ∈ Vpart := Finset.mem_filter.mpr ⟨hvV, ⟨w, hwV, hvw, ⟨t, ht_triple⟩⟩⟩
    have hwW : w ∈ W v := Finset.mem_filter.mpr ⟨hwV, hvw, ⟨t, ht_triple⟩⟩
    have hord : (v, w) ∈ ordPairs :=
      Finset.mem_biUnion.mpr ⟨v, hvP, Finset.mem_image.mpr ⟨w, hwW, rfl⟩⟩
    exact ht.2 (Set.mem_biUnion hord ht_triple)
  obtain ⟨v₁, hv₁_mem, hv₁_ne, hv₁_sat⟩ :=
    sampling_lemma (q := 1 / 2) (r := 1) (D := D) (by norm_num) (by norm_num) (by norm_num [D])
      hTB hGap hΩ_open hΩ_sub hΩ_vol hF_fin hone
  exact ⟨v₁, hv₁_mem.1, hnz_ge1 v₁ hv₁_mem.1 hv₁_ne,
    by simpa [Metric.mem_ball, dist_zero_right] using hv₁_mem.2, hv₁_sat⟩

end AnnularFourierD4.FirstSaturated
