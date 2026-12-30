-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.PairGeometry

/-!
# A stable pair of frequencies
Version 1.00. Pick two frequencies in the first column and shrink both
neighborhoods until the separation and the normal estimates hold uniformly.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {X : Config} {S : Set X.Site} {a : Pair} {q M : ℝ}

structure ProbeRadius (w : E4) (ε : ℝ) : Prop where
  low : ε ≤ ‖w‖
  high : ‖w‖ + ε ≤ Real.sqrt 0.635

theorem ProbeRadius.bound {w x : E4} {ε : ℝ} (h : ProbeRadius w ε)
    (he : dist x w < ε) : ‖x‖^2 < 0.635 := by
  apply (Real.lt_sqrt (norm_nonneg _)).mp
  linarith [h.high,dist_triangle x w 0,dist_zero_right x,dist_zero_right w]

namespace FiberRows

variable (G : FiberRows X S a q M)

def point (t : ℝ) : E4 := synth G.u G.α (G.k*t)

theorem point_horiz (t : ℝ) : horizontal a (G.point t) :=
  G.axes.synth_horizontal _ _

theorem point_coords (t : ℝ) :
    ⟪G.u 0,G.point t⟫_ℝ = G.α ∧ ⟪G.u 1,G.point t⟫_ℝ = G.k*t :=
  G.axes.synth_coords _ _

theorem ordered_waves (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    (hb : ¬ Bravais X S a) :
    ∃ t s, Wave G.phase t ∧ Wave G.phase s ∧ t < s ∧ |t| ≤ 1/2 ∧ |s| ≤ 1/2 ∧ s-t ≤ 3/4 := by
  obtain ⟨t,s,ht,ht',hs,hs',hne⟩ := G.exists_two_phase_waves ha hf hb
  have hne' : s ≠ t := sub_ne_zero.mp (by simpa using hne 0)
  obtain ⟨htl,htu⟩ := abs_le.mp ht'
  obtain ⟨hsl,hsu⟩ := abs_le.mp hs'
  rcases lt_or_gt_of_ne hne' with h|h
  · exact ⟨s,t,hs,ht,h,hs',by linarith,by linarith⟩
  · exact ⟨t,s,ht,hs,h,by linarith,hs',by linarith⟩

private theorem point_bounds (hk : G.k^2 < 0.536) (hu : G.α^2 ≤ 1/2)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    0 < ‖G.point t‖ ∧ ‖G.point t‖ < Real.sqrt 0.635 := by
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at ht'
  constructor
  · apply norm_pos_iff.mpr
    intro he
    have h := (G.point_coords t).1
    rw [he, inner_zero_right] at h
    exact G.pos.ne h
  · rw [Real.lt_sqrt (norm_nonneg _), point, G.axes.synth_sq, mul_pow]
    linarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg G.k)]

private theorem point_distance (hk : G.k^2 < 0.536) {t s : ℝ}
    (hlt : t < s) (hd : s-t ≤ 3/4) :
    0 < dist (G.point t) (G.point s) ∧ dist (G.point t) (G.point s) < 0.56 := by
  have he : dist (G.point t) (G.point s) = G.k*(s-t) := by
    rw [dist_comm,dist_eq_norm,point,point,synth,synth,add_sub_add_left_eq_sub,
      ← sub_smul, ← mul_sub,norm_smul,G.axes.1.norm_eq_one,mul_one,Real.norm_eq_abs,
      abs_of_pos (mul_pos G.kpos (sub_pos.mpr hlt))]
  rw [he]
  refine ⟨mul_pos G.kpos (sub_pos.mpr hlt), ?_⟩
  have hu : G.k < 0.74 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hd G.kpos.le).trans_lt (by linarith)

/-- This choice of radius works simultaneously for every other fiber. -/
theorem choose_probes (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    (hb : ¬ Bravais X S a) (hg : DiskGap X S a q M) (hD : DiskData q M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t s ε, Wave G.phase t ∧ Wave G.phase s ∧ 0 < ε ∧ ε ≤ 0.025 ∧
      ProbeRadius (G.point t) ε ∧ ProbeRadius (G.point s) ε ∧
      ∀ x y, dist x (G.point t) < ε → dist y (G.point s) < ε →
        x ≠ y ∧ dist x y < 0.56 ∧ dist (normalOf q x y) G.normal < δ := by
  obtain ⟨hk,hk',_,hu⟩ := G.length_bounds ha hf hb hg hD
  obtain ⟨t,s,ht,hs,hlt,ht',hs',hd⟩ := G.ordered_waves ha hf hb
  have ht₁ := G.point_coords t
  have hs₁ := G.point_coords s
  obtain ⟨r,hr,hr'⟩ := G.axes.normalOf_stable ha (G.point_horiz t) (G.point_horiz s)
    (ht₁.1.trans hs₁.1.symm) (by rw [ht₁.1,abs_of_pos G.pos]) G.pos G.density.symm
    (by rw [ht₁.2,hs₁.2]; exact mul_lt_mul_of_pos_left hlt G.kpos) δ hδ
  obtain ⟨h₁,h₂⟩ := G.point_bounds (hk.trans_lt hk') hu ht'
  obtain ⟨h₃,h₄⟩ := G.point_bounds (hk.trans_lt hk') hu hs'
  obtain ⟨h₅,h₆⟩ := G.point_distance (hk.trans_lt hk') hlt hd
  let x₀ := G.point t
  let y₀ := G.point s
  let ε := min r (min 0.025 (min ‖x₀‖ (min ‖y₀‖ (min (Real.sqrt 0.635 - ‖x₀‖)
    (min (Real.sqrt 0.635 - ‖y₀‖) (min (dist x₀ y₀ / 2) ((0.56 - dist x₀ y₀)/2)))))))
  have he : 0 < ε := by
    simp only [ε, x₀, y₀, lt_min_iff]
    exact ⟨hr,by norm_num,h₁,h₃,sub_pos.mpr h₂,sub_pos.mpr h₄,half_pos h₅,
      half_pos (sub_pos.mpr h₆)⟩
  have he' : ε ≤ ε := le_rfl
  conv_rhs at he' => unfold ε
  simp only [le_min_iff, x₀, y₀] at he'
  obtain ⟨her,hec,hea,heb,hea',heb',hed,hed'⟩ := he'
  refine ⟨t,s,ε,ht,hs,he,hec,⟨hea,by linarith only [hea']⟩,
    ⟨heb,by linarith only [heb']⟩,fun x y hx hy => ⟨?_,?_,hr' x y (hx.trans_le her) (hy.trans_le her)⟩⟩
  · intro h
    subst y
    linarith only [hed,hx,hy,dist_triangle_left (G.point t) (G.point s) x]
  · linarith only [hed',hx,hy,dist_triangle x (G.point t) y,dist_triangle_right (G.point t) y (G.point s)]

end FiberRows

end Projected
