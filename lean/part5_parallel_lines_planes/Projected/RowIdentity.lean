-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.RowModel
public import Projected.PlaneTest
public import Projected.Axes

/-!
# Taking a row coefficient
Version 1.00. The choice of transverse coordinates depends on the selected row. Other rows vanish before their first coordinate is used.
-/

@[expose] public section
noncomputable section
namespace Projected.Rows
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Classical

variable {X : Config} (G : Rows X) {u : Pair}

def reciprocalPair (j : ℤ) : Pair := ![G.q j • G.a 0, (G.b)⁻¹ • G.a 1]

theorem pairArea (j : ℤ) : area (G.reciprocalPair j) = G.q j / G.b := by
  have hq := G.qpos j
  have hb := G.bpos
  have ho := G.ortho.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)
  simp [area, reciprocalPair, real_inner_smul_right, real_inner_smul_left, ho, norm_smul,
    G.ortho.norm_eq_one, Real.norm_eq_abs, div_eq_mul_inv, abs_of_pos hb, abs_of_pos hq]
  rw [← inv_pow, ← mul_pow, Real.sqrt_sq (by positivity)]

theorem pair_axes (j : ℤ) (hu : Axes G.a u) : Axes (G.reciprocalPair j) u := by
  refine ⟨hu.1, fun i k => ?_⟩
  fin_cases k <;> simp [reciprocalPair, real_inner_smul_left, hu.2 i 0, hu.2 i 1]

theorem chart_norm (j : ℤ) (hu : Axes G.a u) (s t x y : ℝ) :
    ‖s • G.reciprocalPair j 0 + t • G.reciprocalPair j 1 + x • u 0 + y • u 1‖^2 =
      (G.q j*s)^2 + (t/G.b)^2 + x^2 + y^2 := by
  have h := (G.pair_axes j hu).split_norm s t x y (0,0)
  simp only [shift₂, Int.cast_zero, zero_smul, add_zero, sub_zero] at h
  rw [h]
  congr 2
  have ho := G.ortho.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)
  simp [reciprocalPair, norm_add_sq_real, norm_smul, real_inner_smul_left,
    real_inner_smul_right, G.ortho.norm_eq_one, ho, Real.norm_eq_abs, mul_pow, sq_abs,
    div_eq_mul_inv, mul_comm]

theorem chart_origin (j : ℤ) (hu : Axes G.a u) (p : E4) :
    ∃ o : E4, (∀ i k, ⟪u k,X.pos i-o⟫_ℝ = ⟪u k,X.pos i-p⟫_ℝ) ∧
      (∀ i, ⟪G.reciprocalPair j 1,X.pos i-o⟫_ℝ = ((G.f i).2:ℝ)) ∧
      ∀ i, (G.f i).2 = j → ⟪G.reciprocalPair j 0,X.pos i-o⟫_ℝ = ((G.f i).1:ℝ) := by
  let r := ⟪u 0,p-G.p⟫_ℝ • u 0 + ⟪u 1,p-G.p⟫_ℝ • u 1
  let s := G.t j • G.a 0 + r
  have hr : horizontal G.a r := by
    intro k
    simp [r, inner_add_right, real_inner_smul_right, hu.2 0 k, hu.2 1 k]
  have hs (k : Fin 2) : ⟪u k,s⟫_ℝ = ⟪u k,p-G.p⟫_ℝ := by
    have ho : ⟪u k,G.a 0⟫_ℝ = 0 := (real_inner_comm _ _).trans (hu.2 k 0)
    rw [show s = G.t j • G.a 0 + r from rfl, inner_add_right,
      real_inner_smul_right,ho,mul_zero,zero_add]
    fin_cases k <;> simp [r,inner_add_right,real_inner_smul_right,hu.1.norm_eq_one,
      orthonormal_iff_ite.mp hu.1]
  refine ⟨G.p+s,fun i k => ?_,fun i => ?_,fun i hi => ?_⟩
  · rw [sub_add_eq_sub_sub,inner_sub_right,hs,← inner_sub_right,sub_sub_sub_cancel_right]
  · change ⟪(G.b)⁻¹ • G.a 1, _⟫_ℝ = _
    have he : ⟪G.a 1,s⟫_ℝ = 0 := by
      simp [s,inner_add_right,real_inner_smul_right,hr 1,G.ortho.inner_eq_zero (by decide : (1:Fin 2) ≠ 0)]
    rw [real_inner_smul_left,sub_add_eq_sub_sub,inner_sub_right,G.second,he,sub_zero,
      inv_mul_cancel_left₀ G.bpos.ne']
  · change ⟪G.q j • G.a 0, _⟫_ℝ = _
    have he : ⟪G.a 0,s⟫_ℝ = G.t j := by
      simp [s,inner_add_right,real_inner_smul_right,hr 0,G.ortho.norm_eq_one]
    rw [real_inner_smul_left,sub_add_eq_sub_sub,inner_sub_right,G.first,hi,he,add_sub_cancel_right,
      mul_div_cancel₀ _ (G.qpos j).ne']

theorem row_test_identity (hg : X.UnitGap) : G.TestIdentity := by
  intro j u hu p l r g h hl hr hgc hh hreg hr0 hsel
  have ha := area_pos_iff.mp (show 0 < area (G.reciprocalPair j) from
    (G.pairArea j).symm ▸ div_pos (G.qpos j) G.bpos)
  obtain ⟨hi,hvol⟩ := pair_volume ha hu.1.linearIndependent (G.pair_axes j hu).2
  rw [hu.area_eq_one, mul_one, G.pairArea] at hvol
  let H : Fin 4 → Test := ![l,r,g,h]
  have hcH : ∀ i, HasCompactSupport (H i) := by
    intro i
    fin_cases i
    · exact hl
    · exact hr
    · exact hgc
    · exact hh
  obtain ⟨F,hFc,he,hF⟩ := tensor_in_basis hi H hcH
  let e := latticeLinearEquiv (pairFrame (G.reciprocalPair j) u) hi
  have hs (k : Fin 4) : tsupport F ⊆ (fun x => e.symm x k) ⁻¹' tsupport (H k) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by fun_prop))
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    change F (e y) ≠ 0 at hx
    rw [show F (e y) = _ from he y] at hx
    change e.symm (e y) k ∈ tsupport (H k)
    rw [e.symm_apply_apply]
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ _))
  have hball : tsupport F ⊆ Metric.ball 0 1 := by
    intro x hx
    let y := e.symm x
    have h := hreg (y 0) (hs 0 hx) (y 1) (hs 1 hx) (y 2) (hs 2 hx) (y 3) (hs 3 hx)
    rw [Metric.mem_ball, dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    have hex : x = e y := (e.apply_symm_apply x).symm
    rw [hex,show e y = _ from latticeLinearEquiv_apply _ hi y,Fin.sum_univ_four,one_pow]
    exact (G.chart_norm j hu _ _ _ _).trans_lt h
  obtain ⟨o,ho,hsecond,hfirst⟩ := G.chart_origin j hu p
  have hf0 : F 0 = l 0 * g 0 * h 0 := by
    have h0 := he 0
    rw [map_zero,Fin.prod_univ_four] at h0
    change F 0 = l 0 * r 0 * g 0 * h 0 at h0
    rwa [hr0,mul_one] at h0
  have hsum := ((gap_recenter hg o) F hFc hball).mul_left ((G.q j/G.b : ℝ):ℂ)⁻¹
  rw [hf0,show ((G.q j/G.b:ℝ):ℂ)⁻¹ * ((1/2:ℂ)*(l 0*g 0*h 0)) =
    (G.density j:ℂ) * l 0 * g 0 * h 0 by
      unfold density
      push_cast
      rw [inv_div]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring] at hsum
  refine (hasSum_subtype_iff_indicator (s := G.row j) (f := fun i : X.Site =>
    atInt l (G.f i).1 * planarValue u g h (X.pos i - p))).mpr ?_
  refine hsum.congr_fun ?_
  intro i'
  let i : X.Site := i'
  change (G.row j).indicator (fun w => atInt l (G.f w).1 * planarValue u g h (X.pos w - p)) i =
    ((G.q j/G.b:ℝ):ℂ)⁻¹ * (𝓕 F) (X.pos i + -o)
  rw [← sub_eq_add_neg, ← hvol, hF, Fin.prod_univ_four]
  change _ = (𝓕 l) ⟪G.reciprocalPair j 0,X.pos i-o⟫_ℝ *
    (𝓕 r) ⟪G.reciprocalPair j 1,X.pos i-o⟫_ℝ *
    (𝓕 g) ⟪u 0,X.pos i-o⟫_ℝ * (𝓕 h) ⟪u 1,X.pos i-o⟫_ℝ
  have heq := hsel (G.f i).2
  unfold atInt at heq
  rw [hsecond i,heq]
  by_cases hi' : (G.f i).2 = j
  · rw [Set.indicator_of_mem (show i ∈ G.row j from hi'),ite_eq_left hi',
      mul_one,hfirst i hi',ho,ho,mul_assoc]
    rfl
  · rw [Set.indicator_of_notMem (show i ∉ G.row j from hi'),ite_eq_right hi',
      mul_zero,zero_mul,zero_mul]

end Projected.Rows
