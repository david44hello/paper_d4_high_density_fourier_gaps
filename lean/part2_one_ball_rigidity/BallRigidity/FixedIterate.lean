-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedEnergy
public import BallRigidity.FixedTail
public import BallRigidity.FixedFirstMoment
public import BallRigidity.SampleDrop
public import BallRigidity.FixedFluxUse
public import BallRigidity.FixedGrowth
public import BallRigidity.FixedExist
public import BallRigidity.FixedStart
public import BallRigidity.Improve

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace Fixed
variable {X : Config} {n : E4} (D : Fixed X n)

private theorem power_step (b k : ℕ) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    C * (((128*k:ℕ)+1:ℝ) * (A / unitScale k^(b+1)) + B/unitScale k^(b+1)) ≤
      C * (129*A + B) * 2^b / unitScale (k+1)^b := by
  have hu := unitScale_one k
  have hp := unitScale_pos k
  have hk : (k:ℝ) + 1 ≤ unitScale k := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) k
    norm_num at h
    unfold unitScale
    linarith
  have hs : unitScale (k+1) = unitScale k * 2 := pow_succ (2:ℝ) k
  rw [hs, mul_pow, pow_succ (unitScale k)]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hk hA.le, le_mul_of_one_le_right hB.le hu,
    mul_pos hp hA, hA]

theorem improve_point {m b : ℕ} (hp : D.PointDecay m) (hw : D.WeightedDecay (b+1))
    (hb : b+1 ≤ 2*m) : D.PointDecay b := by
  obtain ⟨φ,hφ,hrec⟩ := Sample.recovery_exists
  obtain ⟨C,hC,hrec'⟩ := recover_point hφ hrec
  obtain ⟨A,hA,h₁⟩ := D.sample_energy hp hw hb
  obtain ⟨B,hB,h₂⟩ := D.terminal_moment hw
  obtain ⟨H,hH⟩ := D.unique
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (h₁.and (h₂.and (bigScale_top.eventually (eventually_ge_atTop H))))
  refine ⟨C*(129*A+B)*2^b, by positivity, eventually_atTop.mpr ⟨K+1, ?_⟩⟩
  rintro (_ | k) hk i hi
  · omega
  obtain ⟨h1,h2,h3⟩ := hK k (by omega)
  have hscale : 4*bigScale k ≤ bigScale (k+1) := by
    rw [bigScale, bigScale, show unitScale (k+1) = unitScale k*2 from pow_succ (2:ℝ) k,
      mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (unitScale_pos k).le _)
  have hdeep := hscale.trans hi
  have huniq := hH i (show H ≤ ⟪X.pos i,n⟫_ℝ by linarith [bigScale_pos k])
  have hpos := unitScale_pos k
  obtain ⟨F,hiF,hg⟩ := D.sample_good (o := i)
    (show 0 < A/unitScale k^(b+1) by positivity) (128*k) (h1 i hdeep)
  have hone (j : X.Site) (_ : j ∈ F) : ((D.sample F i).l j).val = 0 ↔ j = i := by
    change (D.label j).val - (D.label i).val = 0 ↔ j = i
    rw [sub_eq_zero]
    exact ⟨fun h => huniq j (Subtype.ext h), fun h => h ▸ rfl⟩
  have hsmall (j : X.Site) (_ : j ∈ F) : ‖(D.sample F i).u j‖ ≤ 1 := by
    rw [D.sample_u]; exact D.u_le _
  have hr := hrec' (D.sample F i) i hiF hone hsmall (128*k) _ (by positivity) hg
  rw [D.sample_u] at hr
  exact hr.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (h2 i hdeep F)) hC.le).trans
    (power_step b k hA hB hC))

theorem iterate_decay (hf : D.Flux) {m b : ℕ} (hp : D.PointDecay m)
    (hb : b+1+4 ≤ 2*m) (hb' : b+1 ≤ 270) : D.PointDecay b :=
  D.improve_point hp (D.weighted_of_ball (D.ball_of_flux hf hp hb hb')) (by omega)

theorem rigid_of_flux (hf : D.Flux) (ha : Aligned X n (IsometryEquiv.refl E4)) : X.Rigid := by
  have h₀ := D.first_decay ha
  have h₁ := D.iterate_decay (b := 27) hf h₀ (by decide) (by decide)
  have h₂ := D.iterate_decay (b := 49) hf h₁ (by decide) (by decide)
  have h₃ := D.iterate_decay (b := 93) hf h₂ (by decide) (by decide)
  have h₄ := D.iterate_decay (b := 181) hf h₃ (by decide) (by decide)
  exact D.rigid_of_ball (m := 270) (by decide) (D.ball_of_flux hf h₄ (by decide) (by decide))

end Fixed

theorem fixed_of_flux (h : ∀ {X : Config} {n : E4} (D : Fixed X n), D.Flux) :
    FixedRigidity := by
  intro X n hu hn hr ha
  obtain ⟨D⟩ := Fixed.from_alignment hu hn hr ha
  exact D.rigid_of_flux (h D) ha

end BallRigidity
