-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection

/-!
# Two support points on one column
Version 1.00. Two points closer than either step determine the normal
of a row grid, even when its axes differ from the axes used for testing.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps FourierGaps.Line D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

namespace FiberRows
variable {X : Config} {S : Set X.Site} {a : Pair} {q M : ℝ} (G : FiberRows X S a q M)

theorem norm_normal : ‖G.normal‖ = G.k := by
  rw [normal, norm_smul, G.axes.1.norm_eq_one, Real.norm_eq_abs, abs_of_pos G.kpos, mul_one]

theorem normal_saturated (n : ℤ) : Saturated X S a (n • G.normal) := by
  refine ⟨G.horizontal_zsmul_normal n, _, ?_, G.phase4_neg_zsmul_normal n⟩
  simp [verticalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def OnColumn (w : E4) : Prop :=
  (∃ n : ℤ, n ≠ 0 ∧ ⟪G.u 0,w⟫_ℝ = (n:ℝ)*G.α) ∨ ∃ n : ℤ, w = n • G.normal

variable {G} {x y : E4}

private theorem OnColumn.coordinate (h : G.OnColumn x) (ha : 0.466 < G.α^2)
    (hx : ‖x‖^2 < 0.635) :
    ∃ n : ℤ, ⟪G.u 0,x⟫_ℝ = (n:ℝ)*G.α ∧
      (n = 0 → ∃ m : ℤ, x = m • G.normal) ∧ |(n:ℝ)| ≤ 1 := by
  rcases h with ⟨n,hn,he⟩|⟨m,rfl⟩
  · refine ⟨n,he,fun h => (hn h).elim,?_⟩
    have hb := abs_real_inner_le_norm (G.u 0) x
    rw [G.axes.1.norm_eq_one,one_mul,he,abs_mul,abs_of_pos G.pos] at hb
    suffices |n| ≤ 1 by exact_mod_cast this
    by_contra! hn'
    have hl : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (2:ℤ) ≤ |n| by omega)
    have ht : 2*G.α ≤ ‖x‖ := (mul_le_mul_of_nonneg_right hl G.pos.le).trans hb
    nlinarith only [ha,hx,pow_le_pow_left₀ (mul_nonneg (by norm_num) G.pos.le) ht 2]
  · refine ⟨0,?_,fun _ => ⟨m,rfl⟩,by norm_num⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, normal, real_inner_smul_right, real_inner_smul_right,
      G.axes.1.inner_eq_zero (by decide : (0:Fin 2) ≠ 1)]
    simp

private theorem separated_normals (hM : 1/2 ≤ M) {m n : ℤ}
    (he : m • G.normal ≠ n • G.normal) : 0.56 ≤ dist (m • G.normal) (n • G.normal) := by
  have hn : m - n ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [h]))
  have hl : (1:ℝ) ≤ |((m-n:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [dist_eq_norm,← sub_smul,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,G.norm_normal]
  exact le_trans (by nlinarith [G.kpos,G.low] : 0.56 ≤ G.k)
    (le_mul_of_one_le_left G.kpos.le hl)

theorem OnColumn.saturated_pair (h : G.OnColumn x) (h' : G.OnColumn y)
    (hi : LinearIndependent ℝ a) (hM : 1/2 ≤ M) (ha : 0.466 < G.α^2)
    (hx : horizontal a x) (hy : horizontal a y) (h₁ : ‖x‖^2 < 0.635)
    (h₂ : ‖y‖^2 < 0.635) (hne : x ≠ y) (hd : dist x y < 0.56) :
    Saturated X S a (normalOf q x y) := by
  obtain ⟨m,hm,hm₀,hm₁⟩ := h.coordinate ha h₁
  obtain ⟨n,hn,hn₀,_⟩ := h'.coordinate ha h₂
  have he : m = n := by
    by_contra hmn
    have hb := abs_real_inner_le_norm (G.u 0) (x-y)
    rw [inner_sub_right,hm,hn,← sub_mul,← Int.cast_sub,abs_mul,abs_of_pos G.pos,
      G.axes.1.norm_eq_one,one_mul,← dist_eq_norm] at hb
    have hl : (1:ℝ) ≤ |((m-n:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    have hup := (le_mul_of_one_le_left G.pos.le hl).trans_lt (hb.trans_lt hd)
    nlinarith [G.pos]
  subst n
  have hne' : m ≠ 0 := by
    intro h0
    obtain ⟨i,rfl⟩ := hm₀ h0
    obtain ⟨j,rfl⟩ := hn₀ h0
    exact hd.not_ge (separated_normals hM hne)
  have habs : |(m:ℝ)| = 1 := le_antisymm hm₁ (by exact_mod_cast Int.one_le_abs hne')
  have heq := hm.trans hn.symm
  have hα : |⟪G.u 0,x⟫_ℝ| = G.α := by rw [hm,abs_mul,habs,one_mul,abs_of_pos G.pos]
  rcases G.axes.normalOf_eq_or_neg hi hx hy heq hα G.pos G.density.symm hne with hh|hh
  · rw [hh]
    simpa [normal] using G.normal_saturated 1
  · rw [hh]
    simpa [normal] using G.normal_saturated (-1)

end FiberRows

end Projected
