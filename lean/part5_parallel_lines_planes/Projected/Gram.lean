-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Rounding
public import FourierGaps.ShadowBasic
public import FourierGaps.HermiteThree

/-!
# Successive lengths of a rank-three lattice
Version 1.00. The first shortest vector and a shortest shadow give the lift bounds for the next two lengths.
-/

@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix

private theorem perp {x : E4} (hx : x ≠ 0) (y : E4) : ⟪x,shadow x y⟫_ℝ = 0 := by
  rw [shadow, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self]

private theorem gram_product (a b c : E4) (α β γ : ℝ)
    (hab : ⟪a,b⟫_ℝ = 0) (hac : ⟪a,c⟫_ℝ = 0) (hbc : ⟪b,c⟫_ℝ = 0) :
    (Matrix.gram ℝ ![a, b + α • a, c + β • b + γ • a]).det =
      ‖a‖^2 * ‖b‖^2 * ‖c‖^2 := by
  have hba : ⟪b,a⟫_ℝ = 0 := (real_inner_comm _ _).trans hab
  have hca : ⟪c,a⟫_ℝ = 0 := (real_inner_comm _ _).trans hac
  have hcb : ⟪c,b⟫_ℝ = 0 := (real_inner_comm _ _).trans hbc
  rw [Matrix.det_fin_three]
  have h₂ : (![a, b + α • a, c + β • b + γ • a] : Frame) 2 = c + β • b + γ • a := rfl
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h₂,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hab, hac, hbc, hba, hca, hcb, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def orthThird (a b c : E4) := shadow (shadow a b) (shadow a c)

private theorem outer_perp {a : E4} (ha : a ≠ 0) (b c : E4) : ⟪a,orthThird a b c⟫_ℝ = 0 := by
  unfold orthThird
  rw [shadow, inner_sub_right, real_inner_smul_right, perp ha, perp ha, mul_zero, sub_zero]

private theorem decompose (x y : E4) :
    y = shadow x y + (⟪x,y⟫_ℝ / ‖x‖ ^ 2) • x := (sub_add_cancel _ _).symm

private theorem decompose_third (x y z : E4) :
    z = orthThird x y z +
      (⟪shadow x y, shadow x z⟫_ℝ / ‖shadow x y‖ ^ 2) • shadow x y +
      (⟪x,z⟫_ℝ / ‖x‖ ^ 2) • x := by
  unfold orthThird
  rw [← decompose (shadow x y) (shadow x z), ← decompose x z]

theorem lengths_product {a b c : E4} (hi : LinearIndependent ℝ ![a,b,c])
    (ha : a ≠ 0) (hb : shadow a b ≠ 0) :
    ‖a‖^2 * ‖shadow a b‖^2 * ‖orthThird a b c‖^2 = covol ![a,b,c]^2 := by
  have he : covol ![a,b,c] ^ 2 = (Matrix.gram ℝ ![a,b,c]).det :=
    Real.sq_sqrt (LayerFrame.det_pos hi).le
  let α := ⟪a,b⟫_ℝ / ‖a‖ ^ 2
  let β := ⟪shadow a b,shadow a c⟫_ℝ / ‖shadow a b‖ ^ 2
  let γ := ⟪a,c⟫_ℝ / ‖a‖ ^ 2
  have hdet := gram_product a (shadow a b) (orthThird a b c) α β γ (perp ha b)
    (outer_perp ha b c) (perp hb (shadow a c))
  rw [he, ← hdet, show shadow a b + α • a = b from (decompose a b).symm,
    show orthThird a b c + β • shadow a b + γ • a = c from (decompose_third a b c).symm]

theorem lengths_bounds {a b c : E4} (hi : LinearIndependent ℝ ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) ‖a‖)
    (hb : shadow a b ≠ 0)
    (hs : ∀ w ∈ Set.range (shift ![a,b,c]), shadow a w ≠ 0 → ‖shadow a b‖ ≤ ‖shadow a w‖) :
    3 * ‖a‖^2 / 4 ≤ ‖shadow a b‖^2 ∧
    3 * ‖shadow a b‖^2 / 4 ≤ ‖orthThird a b c‖^2 := by
  have ha : a ≠ 0 := norm_pos_iff.mp hm.1
  have hc : orthThird a b c ≠ 0 := by
    intro he
    have h := lengths_product hi ha hb
    rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact (sq_pos_of_pos (LayerFrame.covol_pos hi)).ne h
  constructor
  · obtain ⟨m, _, h⟩ := reduce_along ha b
    have hmem : b + (m:ℝ) • a ∈ Set.range (shift ![a,b,c]) :=
      ⟨![m,1,0], by simp [shift, Fin.sum_univ_three, add_comm]⟩
    have hne : b + (m:ℝ) • a ≠ 0 := by
      intro he
      have hh := congrArg (shadow a) he
      simp [shadow_add, shadow_smul, shadow_self, shadow_zero, hb] at hh
    linarith only [h, pow_le_pow_left₀ hm.1.le (hm.2 _ hmem hne) 2]
  · obtain ⟨m, _, h⟩ := reduce_along hb (shadow a c)
    have hmem : c + (m:ℝ) • b ∈ Set.range (shift ![a,b,c]) :=
      ⟨![0,m,1], by simp [shift, Fin.sum_univ_three, add_comm]⟩
    have hne : shadow a (c + (m:ℝ) • b) ≠ 0 := by
      intro he
      have hh := congrArg (shadow (shadow a b)) he
      rw [shadow_add a, shadow_smul, shadow_add, shadow_smul, shadow_self,
        smul_zero, add_zero, shadow_zero] at hh
      exact hc hh
    have hlow := hs _ hmem hne
    rw [shadow_add, shadow_smul] at hlow
    unfold orthThird
    linarith only [h, pow_le_pow_left₀ (norm_nonneg _) hlow 2]

theorem shortest_rounding {a b c v : E4} (hn : NormalFrame v ![a,b,c])
    (hm : MinLength (Set.range (shift ![a,b,c])) ‖a‖)
    (hb : shadow a b ≠ 0) (w : E4) :
    ∃ n, ‖w - shift ![a,b,c] n‖^2 ≤ ⟪v,w⟫_ℝ^2 +
      (‖a‖^2 + ‖shadow a b‖^2 + ‖orthThird a b c‖^2) / 4 := by
  have ha := norm_pos_iff.mp hm.1
  exact exists_shift_rounding (u := ![a, shadow a b, orthThird a b c]) hn
    (perp ha b) (outer_perp ha b c) (perp hb (shadow a c)) rfl
    (decompose a b) (decompose_third a b c) rfl rfl rfl w

end Projected
