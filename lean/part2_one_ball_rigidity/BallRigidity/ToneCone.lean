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

theorem cone_test {X : Config} {n : E4} (D : Fixed X n) {A : ℝ → ℂ}
    (ha : rapid A) {Q : E4 → ℝ} (hb : realBand Q) (hd : Decays Q)
    {w : E4} {B : E4 → ℂ} (hc : ConeForm n w B) :
    coneSmall D B A Q := by
  letI : Countable X.Site := FourierGaps.Config.countable X
  refine coneSmall_extend D ?_ hc
  intro v hv hvn
  let b (i : X.Site) : ℂ := 1 - phase v (D.u i)
  have hbnd (i : X.Site) : ‖b i‖ ≤ 2 := by
    unfold b
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, BallRigidity.phase_norm]
    norm_num
  obtain ⟨C, hC, hdecay⟩ := decays_sum hd
  obtain ⟨K, hK, hsupp⟩ := tone_support hb
  obtain ⟨a, d, ha0, hd0, hcone⟩ := dual_cone D.unit hv.1 hvn hK
  obtain ⟨T, hT, hint⟩ := tone_integral ha
  obtain ⟨L, hL, hpow⟩ := spectral_powers ha0.le hd0
  refine ⟨T * C * L, mul_pos (mul_pos hT hC) hL, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with P hP
  intro R hR y
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hR1 : 1 ≤ R := (one_le_pow₀ hP).trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨hs, hbound⟩ := hdecay X D.gap y P R hP hR1 b hbnd
  have hpacket := tone_sum n ha Q P R (fun i : X.Site => X.pos i - y) b hs
  let M : ℝ := C * (P * R)^4
  have hM : 0 ≤ M :=
    mul_nonneg hC.le (pow_nonneg (mul_pos hP0 hR0).le 4)
  let f (s : ℝ) : ℂ := ∑' i : X.Site, b i * tone n Q P R s (X.pos i - y)
  have hf (s : ℝ) : ‖f s‖ ≤ M := by
    have hn : Summable (fun i : X.Site =>
        ‖b i * tone n Q P R s (X.pos i - y)‖) := by
      simpa only [norm_mul, tone_norm] using hs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    simpa only [M, norm_mul, tone_norm] using hbound
  have hzero (s : ℝ) (hs₁ : a / P < s) (hs₂ : s < d * R) : f s = 0 := by
    obtain ⟨ψ, hψc, hψ, hψs⟩ := hsupp n P R hP0 hR0 s
    have hz := zero_tone hv hψc
      (fun k hk => hcone hP0 hR0 hs₁ hs₂ k (hψs k hk)) D y
    simpa only [f, b, hψ] using hz.tsum_eq
  refine ⟨hpacket.summable, ?_⟩
  change ‖∑' i : X.Site, b i * packet n A Q P R (X.pos i - y)‖ ≤ _
  rw [hpacket.tsum_eq]
  refine (hint f M (a / P) (d * R) hM (div_pos ha0 hP0).le
    (mul_pos hd0 hR0) hf hzero).trans ?_
  simpa only [M, mul_assoc] using
    mul_le_mul_of_nonneg_left (hpow hP hR).1 (mul_pos hT hC).le

end BallRigidity

end

end
