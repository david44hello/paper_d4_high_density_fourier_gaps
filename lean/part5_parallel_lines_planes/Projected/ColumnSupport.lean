-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Detection
public import Projected.BravaisSupport
public import Projected.PairGeometry

/-!
# Support of a product test on a row grid
Version 1.00. Part IV, §10. Poisson summation along a row detects an axial
multiple even when the test axes differ from the axes of the grid.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

variable {X : Config} {u : Pair} {p ν : E4} {ε : ℝ} {g h : Test} {z : Label}

namespace FiberRows
variable {S : Set X.Site} {a : Pair} {q M : ℝ} (G : FiberRows X S a q M)

/-- Moving along a row changes the position only along its first axis. -/
theorem column_displacement (ha : LinearIndependent ℝ a) (hf : Flat X S a) (i j : ℤ) :
    X.pos (G.e (i,j)).val - X.pos (G.e (0,j)).val = ((i : ℝ) / G.α) • G.u 0 := by
  have he := G.axes.eq_sum_hcoords ha (hf (G.e (i,j)) (G.e (0,j)))
  simpa [Fin.sum_univ_two, hcoords, inner_sub_right, G.first, G.second] using he

private theorem row_sample (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    (v p : E4) (i j : ℤ) :
    ⟪v, X.pos (G.e (i,j)).val - p⟫_ℝ =
      ⟪v, X.pos (G.e (0,j)).val - p⟫_ℝ + (i : ℝ) * (⟪v, G.u 0⟫_ℝ / G.α) := by
  have hd := congrArg (fun x => ⟪v, x⟫_ℝ) (G.column_displacement ha hf i j)
  simp only [inner_sub_right, real_inner_smul_right] at hd
  rw [inner_sub_right, inner_sub_right, sub_eq_iff_eq_add.mp hd]
  ring

private theorem row_direction (ha : LinearIndependent ℝ a) (hu : Axes a u) :
    ⟪u 0, G.u 0⟫_ℝ / G.α ≠ 0 ∨ ⟪u 1, G.u 0⟫_ℝ / G.α ≠ 0 := by
  by_contra! hz
  have he := hu.sum_sq_hcoords ha (G.axes.2 0)
  simp [Fin.sum_univ_two, hcoords, (div_eq_zero_iff.mp hz.1).resolve_right G.pos.ne',
    (div_eq_zero_iff.mp hz.2).resolve_right G.pos.ne', G.axes.1.norm_eq_one] at he

/-- For a nonzero row sum, the projection of the support along the row
contains an integer multiple of the reciprocal spacing. -/
theorem row_poisson_support (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    (hu : Axes a u) (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    (j : ℤ) {A : ℂ}
    (hs : HasSum (fun i : ℤ => planarValue u g h (X.pos (G.e (i,j)).val - p)) A)
    (hne : A ≠ 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h, ∃ n : ℤ, ⟪G.u 0, synth u s t⟫_ℝ = n * G.α := by
  have hs' : HasSum (fun i : ℤ =>
      (𝓕 g) (⟪u 0, X.pos (G.e (0,j)).val - p⟫_ℝ + (i : ℝ) * (⟪u 0, G.u 0⟫_ℝ / G.α)) *
      (𝓕 h) (⟪u 1, X.pos (G.e (0,j)).val - p⟫_ℝ + (i : ℝ) * (⟪u 1, G.u 0⟫_ℝ / G.α))) A := by
    refine hs.congr_fun fun i => ?_
    rw [planarValue, G.row_sample ha hf (u 0) p i j, G.row_sample ha hf (u 1) p i j]
  obtain ⟨s, hs, t, ht, n, hn⟩ := product_poisson_support hg hh (G.row_direction ha hu) hs' hne
  refine ⟨s, hs, t, ht, n, ?_⟩
  rw [synth, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (u 0) (G.u 0), real_inner_comm (u 1) (G.u 0), ← hn]
  have hα := G.pos.ne'
  field_simp

private theorem zero_column (ha : LinearIndependent ℝ a) {w : E4} (hw : horizontal a w)
    (hzero : ⟪G.u 0, w⟫_ℝ = 0) : w = (⟪G.u 1, w⟫_ℝ / G.k) • G.normal := by
  rw [normal, smul_smul, div_mul_cancel₀ _ G.kpos.ne']
  simpa only [Fin.sum_univ_two, hcoords, hzero, zero_smul, zero_add] using
    G.axes.eq_sum_hcoords ha hw

/-- On the zero column every frequency lies within half a normal spacing
of an integer harmonic. -/
theorem round_normal (ha : LinearIndependent ℝ a) {w : E4} (hw : horizontal a w)
    (hzero : ⟪G.u 0, w⟫_ℝ = 0) : ∃ n : ℤ, dist w (n • G.normal) ≤ G.k / 2 := by
  have hline : ∃ r : ℝ, w = r • G.normal := ⟨_, G.zero_column ha hw hzero⟩
  obtain ⟨r, rfl⟩ := hline
  refine ⟨round r, ?_⟩
  rw [dist_eq_norm, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs,
    G.norm_normal]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub_round r) G.kpos.le]

-- A row grid can itself be Bravais. In that case (6) need not hold, but
-- duality gives integrality on the two displacements from the origin site.
private theorem column_of_dual (ha : LinearIndependent ℝ a) (hf : Flat X S a)
    {b : Pair} (hc : Coset X S a b) {w : E4} (hw : w ∈ planeDual a b) : G.OnColumn w := by
  have hi (i : S) : ∃ n : ℤ, ⟪w, X.pos i.val - X.pos (G.e (0,0)).val⟫_ℝ = (n : ℝ) := by
    obtain ⟨e, he⟩ := hc.equiv_at (G.e (0,0))
    obtain ⟨m, rfl⟩ := e.surjective i
    obtain ⟨r, hr⟩ := hw.2 0
    obtain ⟨s, hs⟩ := hw.2 1
    rw [he, add_sub_cancel_left]
    exact ⟨m.1*r + m.2*s, by simp [shift₂, inner_add_right, real_inner_smul_right, hr, hs]⟩
  obtain ⟨n, hn⟩ := hi (G.e (1,0))
  rw [G.column_displacement ha hf, Int.cast_one, real_inner_smul_right,
    real_inner_comm (G.u 0) w, one_div, inv_mul_eq_div, div_eq_iff G.pos.ne'] at hn
  by_cases hz : n = 0
  · rw [hz, Int.cast_zero, zero_mul] at hn
    obtain ⟨m, hm⟩ := hi (G.e (0,1))
    have he := G.zero_column ha hw.1 hn
    conv_lhs at hm => rw [he, real_inner_smul_left, normal, real_inner_smul_left,
      inner_sub_right, G.second, G.second]
    have hstep : G.k * (G.τ + ((1:ℤ) : ℝ) / G.k - (G.τ + ((0:ℤ) : ℝ) / G.k)) = 1 := by
      simp [G.kpos.ne']
    rw [hstep, mul_one] at hm
    right
    refine ⟨m, he.trans ?_⟩
    rw [hm, Int.cast_smul_eq_zsmul]
  · exact Or.inl ⟨n, hz, hn⟩

end FiberRows

namespace Mixed
variable (D : Mixed X) (G : FiberRows X (D.fiber z) D.a D.q D.M)

/-- A nonzero fiber sum has at least one nonzero row sum. -/
theorem axial_support (hu : Axes D.a u) (hg : HasCompactSupport g) (hh : HasCompactSupport h)
    (hne : D.eval u p g h z ≠ 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h, ∃ n : ℤ, ⟪G.u 0, synth u s t⟫_ℝ = n * G.α := by
  let e := (Equiv.prodComm ℤ ℤ).trans G.e
  have hs := e.hasSum_iff.mpr (D.eval_sum hu p g h z)
  by_contra hn
  have hz : HasSum (fun _ : ℤ => (0 : ℂ)) ((D.q : ℂ) * D.eval u p g h z) := by
    refine hs.prod_fiberwise fun j => ?_
    obtain ⟨A, hj⟩ := hs.summable.prod_factor j
    have hzero : A = 0 := by
      by_contra hrow
      exact hn (G.row_poisson_support D.ha (D.flat z) hu hg hh j hj hrow)
    exact hzero ▸ hj
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr D.data.pos.ne') hne) (hz.unique hasSum_zero)

-- The whole box lies in the disk centered on the rounded harmonic. The
-- shifted gap identity then forces both factors to be nonzero there.
private theorem rounded_support (hk : G.k ^ 2 < 0.536) (hu : Axes D.a u)
    (hn : NearTest u ν ε g h) (he : ε ≤ 0.025) (hne : D.eval u p g h z ≠ 0)
    {w : E4} (hw : horizontal D.a w) (hd : dist w ν < ε) (hzero : ⟪G.u 0, w⟫_ℝ = 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h, ∃ n : ℤ, synth u s t = n • G.normal := by
  obtain ⟨n, hround⟩ := G.round_normal D.ha hw hzero
  have hv := G.horizontal_zsmul_normal n
  have hrec := hu.coords_synth D.ha hv
  have hdist : dist ν (n • G.normal) < 0.4 := by
    have hk' : G.k < 0.74 := by nlinarith only [hk, sq_nonneg (G.k - 0.74)]
    linarith only [dist_triangle_left ν (n • G.normal) w, hd, he, hk', hround]
  have H := (D.disk z).shift D.ha (D.flat z) hu hv (G.phase4_neg_zsmul_normal n)
    p hn.1 hn.2.1 (by
      intro s hs t ht
      have hlt : dist (synth u s t) (n • G.normal) < 0.5 := by
        linarith only [dist_triangle (synth u s t) ν (n • G.normal), hn.2.2 s hs t ht, he, hdist]
      have hsub : synth u (s - hcoords u (n • G.normal) 0) (t - hcoords u (n • G.normal) 1) =
          synth u s t - n • G.normal := by
        unfold synth at hrec ⊢
        rw [sub_smul, sub_smul, sub_add_sub_comm, hrec]
      rw [← hu.synth_sq, hsub, ← dist_eq_norm]
      exact (pow_lt_pow_left₀ hlt dist_nonneg (by decide : 2 ≠ 0)).trans_le
        (by linarith only [D.data.low]))
  have hval := mul_ne_zero (Complex.ofReal_ne_zero.mpr D.data.pos.ne') hne
  rw [(D.eval_sum hu p g h z).unique H] at hval
  have hprod := left_ne_zero_of_mul (left_ne_zero_of_mul hval)
  exact ⟨_, subset_tsupport g (right_ne_zero_of_mul (left_ne_zero_of_mul hprod)),
    _, subset_tsupport h (right_ne_zero_of_mul hprod), n, hrec⟩

/-- With the bound from (6), rounding on the zero column locates an actual
normal harmonic in the test box. -/
theorem column_support_of_length (hk : G.k ^ 2 < 0.536) (hu : Axes D.a u)
    (hn : NearTest u ν ε g h) (he : ε ≤ 0.025) (hne : D.eval u p g h z ≠ 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h, G.OnColumn (synth u s t) := by
  obtain ⟨s, hs, t, ht, n, hax⟩ := D.axial_support G hu hn.1 hn.2.1 hne
  by_cases hzero : n = 0
  · rw [hzero, Int.cast_zero, zero_mul] at hax
    obtain ⟨r, hr, v, hv, hrv⟩ := D.rounded_support G hk hu hn he hne
      (hu.synth_horizontal s t) (hn.2.2 s hs t ht) hax
    exact ⟨r, hr, v, hv, Or.inr hrv⟩
  · exact ⟨s, hs, t, ht, Or.inl ⟨n, hzero, hax⟩⟩

/-- A nonzero evaluation on a row grid detects a nonzero axial column or an
integer multiple of the normal, for arbitrary test axes and physical origin. -/
theorem column_support (hu : Axes D.a u) (hn : NearTest u ν ε g h)
    (he : ε ≤ 0.025) (hne : D.eval u p g h z ≠ 0) :
    ∃ s ∈ tsupport g, ∃ t ∈ tsupport h, G.OnColumn (synth u s t) := by
  by_cases hb : Bravais X (D.fiber z) D.a
  · obtain ⟨b, hc, s, hs, t, ht, hw, _⟩ := D.bravais_support hb hu hn hne
    exact ⟨s, hs, t, ht, G.column_of_dual D.ha (D.flat z) hc hw⟩
  · obtain ⟨hk, hk', _⟩ := G.length_bounds D.ha (D.flat z) hb (D.disk z) D.data
    exact D.column_support_of_length G (hk.trans_lt hk') hu hn he hne

end Mixed
end Projected
