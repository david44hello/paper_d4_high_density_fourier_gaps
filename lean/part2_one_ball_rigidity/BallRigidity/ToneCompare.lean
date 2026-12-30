-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData
public import BallRigidity.ToneSum
public import BallRigidity.ToneGeometry
public import BallRigidity.TonePowers
public import BallRigidity.ToneIdentity
public import BallRigidity.ToneIntegral
public import BallRigidity.ToneSmall
public import BallRigidity.ToneSupport
public import BallRigidity.Attenuation

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem compare_tone_data (n : E4) {A : ℝ → ℂ} (ha : rapid A)
    {Q : E4 → ℝ} (hd : Decays Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Config, X.UnitGap → ∀ y : E4,
    ∀ P R : ℝ, 1 ≤ P → 1 ≤ R →
      HasSum (fun i : X.Site => packet n A Q P R (X.pos i-y))
        (∫ s in Set.Ioi (0 : ℝ), A s * ∑' i, tone n Q P R s (X.pos i-y)) ∧
      Integrable (fun s => A s * ∑' i, tone n Q P R s (X.pos i-y))
        (volume.restrict (Set.Ioi 0)) ∧
      ∀ s : ℝ, ‖∑' i, tone n Q P R s (X.pos i-y)‖ ≤ C * (P*R)^4 := by
  obtain ⟨C, hC, hdec⟩ := decays_sum hd
  refine ⟨C, hC, ?_⟩
  intro X hX y P R hP hR
  letI : Countable X.Site := FourierGaps.Config.countable X
  have h1 : ‖(1 : ℂ)‖ ≤ 2 := by
    rw [norm_one]
    norm_num
  obtain ⟨hs, hb⟩ := hdec X hX y P R hP hR (fun _ => 1) (fun _ => h1)
  have hsum := tone_sum n ha Q P R (fun i : X.Site => X.pos i-y)
    (fun _ => 1) hs
  simp only [one_mul] at hsum
  simp only [norm_one, one_mul] at hs hb
  have hbound (s : ℝ) :
      ‖∑' i, tone n Q P R s (X.pos i-y)‖ ≤ C * (P*R)^4 := by
    have hn : Summable (fun i => ‖tone n Q P R s (X.pos i-y)‖) := by
      simpa only [tone_norm] using hs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    simpa only [tone_norm] using hb
  refine ⟨hsum, ?_, hbound⟩
  have hA : Integrable A (volume.restrict (Set.Ioi 0)) := ha.2.1
  refine (hA.norm.mul_const (C * (P*R)^4)).mono' ?_
    (Eventually.of_forall fun s => ?_)
  · have hm (i : X.Site) :
        AEStronglyMeasurable (fun s : ℝ => A s * tone n Q P R s (X.pos i-y))
          (volume.restrict (Set.Ioi 0)) := by
      have hc : Continuous (fun s : ℝ => tone n Q P R s (X.pos i-y)) := by
        unfold tone waveFactor
        fun_prop
      exact (ha.1.mul hc).aestronglyMeasurable
    simpa only [tsum_mul_left] using AEStronglyMeasurable.tsum hm
  · change ‖A s * (∑' i, tone n Q P R s (X.pos i-y))‖ ≤
      ‖A s‖ * (C * (P*R)^4)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound s) (norm_nonneg _)

theorem compare_test {X : Config} {n : E4} (D : Fixed X n)
    {A : ℝ → ℂ} (ha : rapid A) {Q : E4 → ℝ} (hb : realBand Q) (hd : Decays Q) :
    compareSmall D A Q := by
  obtain ⟨C, hC, hsum⟩ := compare_tone_data n ha hd
  obtain ⟨B, hB, hsupp⟩ := tone_support hb
  obtain ⟨K, hK, hint⟩ := tone_integral ha
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨L, hL, hpow⟩ := spectral_powers (a := 0) le_rfl hhalf
  have hKC : 0 < K * (C+C) := mul_pos hK (add_pos hC hC)
  refine ⟨K * (C+C) * L, mul_pos hKC hL, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), plain_cone D.unit hB] with P hP hc
  intro R hR y
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hR1 : 1 ≤ R := (one_le_pow₀ hP).trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨hX, hXi, hXb⟩ := hsum X D.gap y P R hP hR1
  obtain ⟨hD, hDi, hDb⟩ :=
    hsum checkerboard FourierGaps.checkerboard_gap y P R hP hR1
  refine ⟨hX.summable, hD.summable, ?_⟩
  let f (s : ℝ) : ℂ :=
    (∑' i, tone n Q P R s (X.pos i-y)) -
      (∑' x : D4, tone n Q P R s (x.val-y))
  have hf (s : ℝ) : ‖f s‖ ≤ (C+C) * (P*R)^4 := by
    unfold f
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hXb s) (hDb s))
  have hz (s : ℝ) (hs : 0 < s) (hsR : s < (1/2)*R) : f s = 0 := by
    obtain ⟨ψ, hψc, hψ, hψs⟩ := hsupp n P R hP0 hR0 s
    have hball : ∀ k ∈ tsupport ψ, ‖k‖ < 1 :=
      fun k hk => hc R hR s hs hsR k (hψs k hk)
    have he := equal_tone hψc hball D.gap y
    simp only [hψ] at he
    exact sub_eq_zero.mpr he
  have hdiff :
      (∑' i, packet n A Q P R (X.pos i-y)) -
        (∑' x : D4, packet n A Q P R (x.val-y)) =
      ∫ s in Set.Ioi (0 : ℝ), A s * f s := by
    refine (congrArg₂ (fun u v : ℂ => u - v) hX.tsum_eq hD.tsum_eq).trans ?_
    refine (integral_sub hXi hDi).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact (mul_sub (A s) _ _).symm
  have hM : 0 ≤ (C+C) * (P*R)^4 :=
    mul_nonneg (add_pos hC hC).le (pow_nonneg (mul_pos hP0 hR0).le 4)
  have htail := hint f ((C+C) * (P*R)^4) 0 ((1/2)*R)
    hM le_rfl (mul_pos hhalf hR0) hf hz
  rw [zero_pow (by decide : 280 ≠ 0), zero_add] at htail
  rw [hdiff]
  calc
    _ ≤ R * (K * ((C+C) * (P*R)^4) * (1/((1/2)*R)^12)) :=
      mul_le_mul_of_nonneg_left htail hR0.le
    _ = K * (C+C) * (R * ((P*R)^4 * (1/((1/2)*R)^12))) := by
      ac_rfl
    _ ≤ K * (C+C) * (L * spectralError P R) :=
      mul_le_mul_of_nonneg_left (hpow hP hR).2 hKC.le
    _ = K * (C+C) * L * spectralError P R := (mul_assoc _ _ _).symm

end BallRigidity

end

end
