-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleStep
public import BallRigidity.SampleWindow
public import BallRigidity.SampleCarrier
public import BallRigidity.SamplePatch
public import BallRigidity.SampleUniform
public import BallRigidity.SampleCardinal
public import BallRigidity.CutExist

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace Sample

theorem recovery_of_cut {χ η φ : Probe4} {a : ℝ} (ha : 0 < a)
    (hc : CutData χ η φ a) : Recovery φ := by
  have h0 := hc.2.2.2.1.2.2.1
  obtain ⟨A,hA,hAnn⟩ := uniform_directions (patch ha φ η hc.2.2.1
    (fun _ _ hin => carrier ha h0 hin))
  obtain ⟨B,hB,hCard⟩ := cardinal_estimate hc.1
  obtain ⟨D,hD,hEnd⟩ := modified_decay (θ := χ) h0
  refine ⟨A+B+D, by positivity, ?_⟩
  intro ι P o ho hz hu N J hNJ E hE hG w hw
  choose ψ hψ using fun j : ℕ => make_modified hc.1.1 φ (ratio N j)
  let F (j : ℕ) := P.eval (ψ j) ((2:ℝ)^j) w
  have htel (j : ℕ) (hj : j ≤ J) :
      |F 0 - F j| ≤ (j:ℝ) * (A*E) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ J := by omega
      obtain ⟨b,hb⟩ := make_modified hc.2.2.1.1 φ (bandFactor N j)
      obtain ⟨ht,ht1,_⟩ := bandFactor_bound N j
      have hb' := hAnn P (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        hE (hG j hj') ht ht1 hb w hw
      have hstep : F j = P.eval b ((2:ℝ)^j) w + F (j+1) :=
        P.step w ha hc (hψ j) (hψ (j+1)) hb
      rw [Nat.cast_succ, add_mul, one_mul, abs_le]
      have hi := abs_le.mp (ih hj')
      have hb'' := abs_le.mp hb'
      constructor <;> linarith only [hstep,hi.1,hi.2,hb''.1,hb''.2]
  have ht := ratio_pos N J
  have ht1 : ratio N J ≤ 1 := by
    rw [ratio, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hNJ
  have hf : |F J| ≤ D * ratio N J * P.firstMoment ((2:ℝ)^J) :=
    P.terminal_bound (one_le_pow₀ (by norm_num)) (by positivity)
      (hEnd _ _ ht ht1 (hψ J)) hw
  have hi : F 0 = P.eval χ 1 w - 2 * P.eval φ ((2:ℝ)^N) w := by
    simpa only [F, pow_zero] using P.initial w ha hc (hψ 0)
  have he0 : P.energy 1 ≤ E := by simpa using (hG 0 (Nat.zero_le _)).energy_le
  have hb := (hCard P o ho hz hu w hw).trans (mul_le_mul_of_nonneg_left he0 hB.le)
  have hM : 0 ≤ P.firstMoment ((2:ℝ)^J) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (weight_nonneg (by positivity) _)
  have hsum : |⟪w,P.u o⟫_ℝ - 2 * P.eval φ ((2:ℝ)^N) w| ≤
      B*E + J*(A*E) + D*ratio N J*P.firstMoment ((2:ℝ)^J) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (htel J le_rfl)
    obtain ⟨h3,h4⟩ := abs_le.mp hf
    obtain ⟨h5,h6⟩ := abs_le.mp hb
    exact abs_le.mpr (by constructor <;> linarith only [h1,h2,h3,h4,h5,h6,hi])
  refine hsum.trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem recovery_exists : ∃ φ : Probe4, ProbeAt 1 φ ∧ Recovery φ := by
  obtain ⟨χ,η,φ,a,ha,_,hd⟩ := cut_exists
  exact ⟨φ,hd.2.2.2.1,recovery_of_cut ha hd⟩

end Sample

end BallRigidity
