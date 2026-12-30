-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.CoordDual
public import Projected.CosetPoisson
public import Projected.Packet

/-!
# A frequency test on one Bravais fiber
Version 1.00. Work on the ambient reciprocal lattice, retaining the translation phase at each atom.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

variable {X : Config} {S : Set X.Site} {a b u : Pair} {y : E4} {R ε : ℝ} {g h : Test}

def dualSample (u : Pair) (g h : Test) (w : E4) : ℂ :=
  g (hcoords u w 0) * h (hcoords u w 1)

def planarTransform (a b u : Pair) (p : E4) (g h : Test) : ℂ :=
  ∑' w : planeDual a b, dualSample u g h w.val * phase4 (-w.val) p

theorem coset_sum (hc : Coset X S a b) (hu : Axes a u) (ha : LinearIndependent ℝ a)
    (i : S) (g h : Test) :
    HasSum (fun j : S => planarValue u g h (X.pos j.val))
      ((↑((area b)⁻¹) : ℂ) * planarTransform a b u (X.pos i.val) g h) := by
  have hb : InPlane a b := ⟨hc.1,hc.2.1⟩
  have H := hasSum_cosetPoisson hc hu ha i g h
  unfold planarTransform
  rw [← (planeDualEquiv hu ha hb).tsum_eq]
  convert H using 2
  congr 1
  funext m
  rw [planeDualEquiv_apply,dualSample,hcoords_horizontalPoint hu,phase4,inner_neg_left,
    real_inner_comm (X.pos i.val),asPlane,inner_hcoords]
  push_cast
  congr 2
  ring

theorem transform_isolated (hP : Packet a u y R ε g h)
    (hi : ∀ w ∈ planeDual a b, ‖w-y‖ < ε → w = y) (p : E4) :
    planarTransform a b u p g h = if y ∈ planeDual a b then phase4 (-y) p else 0 := by
  unfold planarTransform
  by_cases hy : y ∈ planeDual a b
  · rw [ite_eq_left hy, tsum_eq_single (⟨y,hy⟩ : planeDual a b)]
    · simp only [dualSample,hP.value₁,hP.value₂,one_mul]
    intro w hw
    have hn : w.val ≠ y := fun he => hw (Subtype.ext he)
    rw [dualSample,hP.isolated hi _ w.property,ite_eq_right hn,zero_mul]
  · rw [ite_eq_right hy]
    have hw (w : planeDual a b) : dualSample u g h w.val = 0 := by
      have hn : w.val ≠ y := fun he => hy (he ▸ w.property)
      rw [dualSample,hP.isolated hi _ w.property,ite_eq_right hn]
    simp [hw]

theorem transform_bounded {M : ℝ} (hM : 1/4 ≤ M) (hP : Packet a u y R ε g h) (he : ε ≤ 1/4)
    (hm : ∀ w ∈ planeDual a b, w ≠ 0 → M ≤ ‖w‖^2) (p : E4) :
    ‖planarTransform a b u p g h‖ ≤ 1 := by
  unfold planarTransform
  by_cases hw : ∃ w : planeDual a b, dualSample u g h w.val ≠ 0
  · obtain ⟨w,hw⟩ := hw
    rw [tsum_eq_single w]
    · rw [norm_mul,phase_norm,mul_one,dualSample,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hP.bound₁ _)).trans (hP.bound₂ _)
    intro z hz
    have heq : dualSample u g h z.val = 0 := by
      by_contra hn
      exact hz (Subtype.ext (hP.unique he (fun w hw hn => hM.trans (hm w hw hn)) z.property w.property hn hw))
    rw [heq,zero_mul]
  · push Not at hw
    simp [hw]

theorem value_at_dual {q M : ℝ} (hc : Coset X S a b) (ha : LinearIndependent ℝ a)
    (hu : Axes a u) (hg : DiskGap X S a q M)
    (i : S) (hy : y ∈ planeDual a b) (hsmall : ‖y‖^2 < M) :
    (area b)⁻¹ = q ∧ y = 0 := by
  have hb : InPlane a b := ⟨hc.1,hc.2.1⟩
  obtain ⟨δ,hδ,hiso⟩ := planeDual_isolate ha hb hy.1
  let ε := if y = 0 then δ else min δ ‖y‖
  have hp : 0 < ε := by
    unfold ε
    split
    · exact hδ
    · rename_i hn; exact lt_min hδ (norm_pos_iff.mpr hn)
  have he : ε ≤ δ := by unfold ε; split; exact le_rfl; exact min_le_left _ _
  obtain ⟨g,h,hP⟩ := packet_exists ha hu hy.1 hsmall hp
  have h₁ := coset_sum hc hu ha i g h
  rw [transform_isolated hP (fun w hw hl => hiso w hw (hl.trans_le he)),ite_eq_left hy] at h₁
  have h₂ := hg u hu 0 g h hP.compact₁ hP.compact₂ hP.disk
  simp only [sub_zero] at h₂
  have hh := h₁.unique h₂
  by_cases hzero : y = 0
  · subst y
    have hg0 : g 0 = 1 := by simpa [hcoords] using hP.value₁
    have hh0 : h 0 = 1 := by simpa [hcoords] using hP.value₂
    have hphase : phase4 (-(0:E4)) (X.pos i.val) = 1 := by simp [phase4]
    rw [hg0,hh0,hphase,mul_one,mul_one,mul_one] at hh
    exact ⟨Complex.ofReal_injective hh,rfl⟩
  have hne : ε ≤ ‖y‖ := by unfold ε; rw [ite_eq_right hzero]; exact min_le_right _ _
  rw [mul_assoc, hP.zero hne, mul_zero] at hh
  have hpos := area_pos_iff.mpr hc.1
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')) (phase4_nz _ _) hh).elim

theorem coset_parameters {q M : ℝ} (hM : 0 < M) (hc : Coset X S a b) (ha : LinearIndependent ℝ a)
    (hg : DiskGap X S a q M) (i : S) :
    (area b)⁻¹ = q ∧ ∀ y ∈ planeDual a b, y ≠ 0 → M ≤ ‖y‖^2 := by
  obtain ⟨u,hu⟩ := axes_exists ha
  have hz : (0:E4) ∈ planeDual a b :=
    ⟨fun _ => inner_zero_right _,fun k => ⟨0,by simp⟩⟩
  exact ⟨(value_at_dual hc ha hu hg i hz (by simpa using hM)).1,
    fun y hy hn => le_of_not_gt fun h => hn (value_at_dual hc ha hu hg i hy h).2⟩

end Projected
