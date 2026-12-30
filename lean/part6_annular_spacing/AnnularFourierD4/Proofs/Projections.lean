-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.TrigBounds
public import AnnularFourierD4.Proofs.ProjectionsAlgebra
public import AnnularFourierD4.Proofs.ConePacking
public import AnnularFourierD4.Proofs.FirstSaturated
public import AnnularFourierD4.Proofs.FiberDescent

/-!
# Section 5: The Remaining Two Projections and Theorem 1
Version 1.00. Proves `theorem1_exact_gap_rigidity` (Theorem 1 of the paper):
every translation-bounded counting measure in `ℝ⁴` with `X̂ = (1/2) δ₀` on `B₁(0)` and
`√3/2`-spaced Fourier support on `{1 ≤ ‖ξ‖ < 4/3}` is a rigid image of `D₄`, given the
lines-projection input `Input309K_LinesProjection`.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Projections

open Real MeasureTheory Filter FourierTransform TrigBounds ProjectionsAlgebra ConePacking
  FirstSaturated FiberDescent Sampling
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Translation and rotation invariance of Theorem 1 hypotheses and conclusion -/

theorem translate_unitGap {X : Config} (t : E4) (hGap : X.UnitGap) :
    Config.UnitGap (X.translate t) := by
  intro f hfc hfs
  obtain ⟨g, hg_apply, hg_supp, hg_fourier⟩ := ConfigD.schwartz_modulate (-t) f
  have hg_comp : HasCompactSupport (g : E4 → ℂ) := by
    rw [HasCompactSupport, hg_supp]; exact hfc
  have hg_ball : tsupport (g : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := hg_supp ▸ hfs
  have hg0 : g 0 = f 0 := by rw [hg_apply 0]; simp
  have hsum := hGap g hg_comp hg_ball
  rw [hg0] at hsum
  refine hsum.congr_fun fun i => ?_
  change (𝓕 f) (X.pos i + t) = (𝓕 g) (X.pos i)
  rw [hg_fourier, sub_neg_eq_add]

theorem translate_annularSpaced {X : Config} (t : E4) (hSp : AnnularSpaced X) :
    AnnularSpaced (X.translate t) := by
  intro ξ₁ h₁ ξ₂ h₂ hne
  rw [ConfigD.fourierSupport_translate] at h₁ h₂
  exact hSp ξ₁ h₁ ξ₂ h₂ hne

theorem rigid_of_translate {X : Config} {t : E4} (h : Config.Rigid (X.translate t)) : X.Rigid := by
  rcases h with ⟨g, e, hg⟩
  let g' : E4 ≃ᵢ E4 := g.trans (IsometryEquiv.addRight (-t))
  refine ⟨g', e, fun i => ?_⟩
  have hi := hg i
  change X.pos i + t = g (e i : E4) at hi
  change X.pos i = g (e i : E4) + -t
  rw [← hi, add_neg_cancel_right]

theorem rigid_of_rotate {X : Config} {V : E4 ≃ₗᵢ[ℝ] E4} (h : Config.Rigid (rotateConfig X V)) :
    X.Rigid := by
  rcases h with ⟨g, e, hg⟩
  let g' : E4 ≃ᵢ E4 := g.trans V.symm.toIsometryEquiv
  refine ⟨g', e, fun i => ?_⟩
  have hi := hg i
  change V (X.pos i) = g (e i : E4) at hi
  change X.pos i = V.symm (g (e i : E4))
  rw [← hi, V.symm_apply_apply]

theorem exists_site_of_unitGap {X : Config} (hGap : X.UnitGap) : Nonempty X.Site := by
  by_contra hne
  have : IsEmpty X.Site := not_nonempty_iff.mp hne
  let f := bumpAt (0 : E4) (r₁ := 1 / 4) (r₂ := 1 / 2) (by norm_num) (by norm_num)
  have hsum := hGap f (bumpAt_hasCompactSupport 0 _ _)
    ((bumpAt_tsupport_subset 0 _ _).trans (Metric.ball_subset_ball (by norm_num)))
  have hts := hsum.tsum_eq
  rw [tsum_empty, bumpAt_eq_one 0 _ _ (by rw [dist_self]; norm_num), mul_one] at hts
  norm_num at hts

/-! ### 2. 2D triangle circumradius covering lemma and reduced basis -/

/-- For any triangle `v₀, v₁, v₂ ∈ E 2` with circumcenter `O` and squared circumradius `Rsq`,
every convex combination `p = w₀ v₀ + w₁ v₁ + w₂ v₂` lies within squared distance `Rsq` of
at least one vertex `v₀, v₁, v₂`. -/
theorem triangle_vertex_dist_le_circumradius {v₀ v₁ v₂ O p : E 2} {w₀ w₁ w₂ Rsq : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hp : p = w₀ • v₀ + w₁ • v₁ + w₂ • v₂)
    (h0 : ‖v₀ - O‖ ^ 2 = Rsq) (h1 : ‖v₁ - O‖ ^ 2 = Rsq) (h2 : ‖v₂ - O‖ ^ 2 = Rsq) :
    ‖p - v₀‖ ^ 2 ≤ Rsq ∨ ‖p - v₁‖ ^ 2 ≤ Rsq ∨ ‖p - v₂‖ ^ 2 ≤ Rsq := by
  have hcomb : w₀ • (v₀ - O) + w₁ • (v₁ - O) + w₂ • (v₂ - O) = p - O := by
    have : w₀ • (v₀ - O) + w₁ • (v₁ - O) + w₂ • (v₂ - O) =
        (w₀ • v₀ + w₁ • v₁ + w₂ • v₂) - (w₀ + w₁ + w₂) • O := by module
    rw [this, ← hp, hsum, one_smul]
  have hid : w₀ * ‖p - v₀‖ ^ 2 + w₁ * ‖p - v₁‖ ^ 2 + w₂ * ‖p - v₂‖ ^ 2 = Rsq - ‖p - O‖ ^ 2 := by
    have e0 : ‖p - v₀‖ ^ 2 = ‖p - O‖ ^ 2 - 2 * ⟪p - O, v₀ - O⟫_ℝ + Rsq := by
      have := norm_sub_sq_real (p - O) (v₀ - O)
      rwa [show (p - O) - (v₀ - O) = p - v₀ by abel, h0] at this
    have e1 : ‖p - v₁‖ ^ 2 = ‖p - O‖ ^ 2 - 2 * ⟪p - O, v₁ - O⟫_ℝ + Rsq := by
      have := norm_sub_sq_real (p - O) (v₁ - O)
      rwa [show (p - O) - (v₁ - O) = p - v₁ by abel, h1] at this
    have e2 : ‖p - v₂‖ ^ 2 = ‖p - O‖ ^ 2 - 2 * ⟪p - O, v₂ - O⟫_ℝ + Rsq := by
      have := norm_sub_sq_real (p - O) (v₂ - O)
      rwa [show (p - O) - (v₂ - O) = p - v₂ by abel, h2] at this
    have hinner : w₀ * ⟪p - O, v₀ - O⟫_ℝ + w₁ * ⟪p - O, v₁ - O⟫_ℝ + w₂ * ⟪p - O, v₂ - O⟫_ℝ =
        ‖p - O‖ ^ 2 := by
      have := congrArg (fun z : E 2 => ⟪p - O, z⟫_ℝ) hcomb
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
      exact this
    rw [e0, e1, e2]
    nlinarith [hsum, hinner]
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hgt0, hgt1, hgt2⟩
  have hpos : 0 < w₀ ∨ 0 < w₁ ∨ 0 < w₂ := by
    by_contra h; push Not at h; linarith
  rcases hpos with h | h | h <;> nlinarith [sq_nonneg ‖p - O‖]

/-- Covering radius bound for a 2D lattice generated by `(k, 0)` and `(p k, √y)` (`k, y > 0`):
every `s ∈ E 2` lies within squared distance `(y + p² k²)(y + (1 - p)² k²) / (4 y)` of some
lattice vector `latShift ![g₁, g₂] m`. -/
theorem parallelogram_covering_radius {k y p : ℝ} (hk : 0 < k) (hy : 0 < y) (s : E 2) :
    let g₁ : E 2 := WithLp.toLp 2 ![k, 0]
    let g₂ : E 2 := WithLp.toLp 2 ![p * k, Real.sqrt y]
    ∃ m : Fin 2 → ℤ,
      ‖s - latShift ![g₁, g₂] m‖ ^ 2 ≤ (y + p ^ 2 * k ^ 2) * (y + (1 - p) ^ 2 * k ^ 2) / (4 * y) := by
  intro g₁ g₂
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  let β : ℝ := s 1 / Real.sqrt y
  let α : ℝ := (s 0 - β * (p * k)) / k
  have hs_decomp : s = α • g₁ + β • g₂ := by
    apply PiLp.ext; intro i; fin_cases i
    · change s.ofLp 0 = α * k + β * (p * k)
      dsimp only [α, β]
      field_simp [hk.ne']
      ring
    · change s.ofLp 1 = α * 0 + β * Real.sqrt y
      dsimp only [α, β]
      field_simp [hsqy.ne']
      ring
  let a0 : ℤ := ⌊α⌋
  let b0 : ℤ := ⌊β⌋
  let u : ℝ := α - a0
  let v : ℝ := β - b0
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le α)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le β)
  have hv1 : v < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one β)
  let q : E 2 := u • g₁ + v • g₂
  have hq_shift : ∀ c₁ c₂ : ℤ,
      s - latShift ![g₁, g₂] ![a0 + c₁, b0 + c₂] = q - ((c₁ : ℝ) • g₁ + (c₂ : ℝ) • g₂) := by
    intro c₁ c₂
    simp only [latShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add]
    rw [hs_decomp]
    dsimp only [q, u, v]
    module
  -- Circumcenter O of triangle (0, g₁, g₂)
  let O : E 2 := WithLp.toLp 2 ![k / 2, (y + p * (p - 1) * k ^ 2) / (2 * Real.sqrt y)]
  let Rsq : ℝ := (y + p ^ 2 * k ^ 2) * (y + (1 - p) ^ 2 * k ^ 2) / (4 * y)
  have hO0 : ‖(0 : E 2) - O‖ ^ 2 = Rsq := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [O, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [Rsq]
    rw [div_pow, div_pow, mul_pow, hsqy2]
    field_simp [hy.ne']
    ring
  have hO1 : ‖g₁ - O‖ ^ 2 = Rsq := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [g₁, O, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [Rsq]
    rw [zero_sub, neg_sq, div_pow, mul_pow, hsqy2]
    field_simp [hy.ne']
    ring
  have hO2 : ‖g₂ - O‖ ^ 2 = Rsq := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [g₂, O, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [Rsq]
    have hrew : Real.sqrt y - (y + p * (p - 1) * k ^ 2) / (2 * Real.sqrt y) =
        (y - p * (p - 1) * k ^ 2) / (2 * Real.sqrt y) := by
      field_simp [hsqy.ne']; nlinarith [hsqy2]
    rw [hrew, div_pow, mul_pow, hsqy2]
    field_simp [hy.ne']
    ring
  by_cases huv : u + v ≤ 1
  · have htri := triangle_vertex_dist_le_circumradius (v₀ := 0) (v₁ := g₁) (v₂ := g₂)
      (O := O) (p := q) (w₀ := 1 - u - v) (w₁ := u) (w₂ := v) (Rsq := Rsq)
      (by linarith) hu0 hv0 (by ring) (by dsimp only [q]; module) hO0 hO1 hO2
    rcases htri with h0 | h1 | h2
    · refine ⟨![a0 + 0, b0 + 0], ?_⟩; rw [hq_shift]; simpa using h0
    · refine ⟨![a0 + 1, b0 + 0], ?_⟩; rw [hq_shift]; simpa using h1
    · refine ⟨![a0 + 0, b0 + 1], ?_⟩; rw [hq_shift]; simpa using h2
  · push Not at huv
    let q' : E 2 := (1 - u) • g₁ + (1 - v) • g₂
    have htri := triangle_vertex_dist_le_circumradius (v₀ := 0) (v₁ := g₁) (v₂ := g₂)
      (O := O) (p := q') (w₀ := u + v - 1) (w₁ := 1 - u) (w₂ := 1 - v) (Rsq := Rsq)
      (by linarith) (by linarith) (by linarith) (by ring) (by dsimp only [q']; module) hO0 hO1 hO2
    rcases htri with h0 | h1 | h2
    · refine ⟨![a0 + 1, b0 + 1], ?_⟩
      rw [hq_shift]
      have heq : q - ((1 : ℝ) • g₁ + (1 : ℝ) • g₂) = -(q' - 0) := by dsimp only [q, q']; module
      rw [Int.cast_one, heq, norm_neg]; exact h0
    · refine ⟨![a0 + 0, b0 + 1], ?_⟩
      rw [hq_shift]
      have heq : q - ((0 : ℝ) • g₁ + (1 : ℝ) • g₂) = -(q' - g₁) := by dsimp only [q, q']; module
      rw [Int.cast_zero, Int.cast_one, heq, norm_neg]; exact h1
    · refine ⟨![a0 + 1, b0 + 0], ?_⟩
      rw [hq_shift]
      have heq : q - ((1 : ℝ) • g₁ + (0 : ℝ) • g₂) = -(q' - g₂) := by dsimp only [q, q']; module
      rw [Int.cast_one, Int.cast_zero, heq, norm_neg]; exact h2

set_option maxHeartbeats 400000 in
/-- Existence of a Gauss-reduced basis `(e₁, e₂)` of a 2D lattice `Λ = latShift b` with
minimum nonzero length `≥ 1` and covolume `δ = |(basisMat b).det| > 0`, together with an
isometry `Q : E 2 ≃ₗᵢ[ℝ] E 2` putting `e₁ ↦ (√s, 0)` and `e₂ ↦ (p' √s, √t)`. -/
theorem reduced_basis_2d {b : Fin 2 → E 2} (hb : LinearIndependent ℝ b)
    (hmin : ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖latShift b m‖) :
    let δ := |(basisMat b).det|
    ∃ (e₁ e₂ : E 2) (Q : E 2 ≃ₗᵢ[ℝ] E 2) (s p' : ℝ),
      1 ≤ s ∧ s ≤ 2 * δ / Real.sqrt 3 ∧ 0 ≤ p' ∧ p' ≤ 1 / 2 ∧
      δ ^ 2 / s + p' ^ 2 * s ≥ s ∧
      Q e₁ = WithLp.toLp 2 ![Real.sqrt s, 0] ∧
      Q e₂ = WithLp.toLp 2 ![p' * Real.sqrt s, Real.sqrt (δ ^ 2 / s)] ∧
      (∀ m : Fin 2 → ℤ, ∃ n : Fin 2 → ℤ, latShift ![e₁, e₂] m = latShift b n) ∧
      (∀ n : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ, latShift b n = latShift ![e₁, e₂] m) := by
  intro δ
  have hdet_ne : (basisMat b).det ≠ 0 := basisMat_det_ne_zero b hb
  have hδ_pos : 0 < δ := abs_pos.mpr hdet_ne
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E 2 := (basisMatEquiv b hb).toContinuousLinearEquiv
  have heL_shift : ∀ m : Fin 2 → ℤ, eL (fun r => (m r : ℝ)) = latShift b m := fun m => by
    change basisMatEquiv b hb (fun r => (m r : ℝ)) = latShift b m
    rw [basisMatEquiv_apply]; rfl
  -- Finite nonempty set of nonzero lattice vectors of norm ≤ ‖b 0‖
  obtain ⟨M, hM⟩ := exists_nat_gt (‖eL.symm.toContinuousLinearMap‖ * ‖b 0‖)
  let Box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(M : ℤ)) (M : ℤ)
  let Cand : Finset (Fin 2 → ℤ) := Box.filter fun m => m ≠ 0 ∧ ‖latShift b m‖ ≤ ‖b 0‖
  have hcand_mem : ∀ m : Fin 2 → ℤ, m ≠ 0 → ‖latShift b m‖ ≤ ‖b 0‖ → m ∈ Cand := by
    intro m hm0 hle
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_, hm0, hle⟩
    have hmn : ‖(fun r : Fin 2 => (m r : ℝ))‖ ≤ (M : ℝ) := by
      calc
        ‖(fun r : Fin 2 => (m r : ℝ))‖ = ‖eL.symm.toContinuousLinearMap (latShift b m)‖ := by
          change _ = ‖eL.symm (latShift b m)‖; rw [← heL_shift m, eL.symm_apply_apply]
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖latShift b m‖ := eL.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖b 0‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ ≤ (M : ℝ) := hM.le
    have hr : |(m r : ℝ)| ≤ (M : ℝ) := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (fun r : Fin 2 => (m r : ℝ)) r).trans hmn
    exact ⟨(Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hr).1),
           (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hr).2)⟩
  have h10_ne : (![(1 : ℤ), 0] : Fin 2 → ℤ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  have h10_shift : latShift b ![1, 0] = b 0 := by simp [latShift, Fin.sum_univ_two]
  have hCand_ne : Cand.Nonempty := ⟨![1, 0], hcand_mem ![1, 0] h10_ne (by rw [h10_shift])⟩
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Cand.exists_min_image (fun m => ‖latShift b m‖) hCand_ne
  have hm₀_ne : m₀ ≠ 0 := (Finset.mem_filter.mp hm₀_mem).2.1
  have hm₀_le : ‖latShift b m₀‖ ≤ ‖b 0‖ := (Finset.mem_filter.mp hm₀_mem).2.2
  have hm₀_short : ∀ m : Fin 2 → ℤ, m ≠ 0 → ‖latShift b m₀‖ ≤ ‖latShift b m‖ := by
    intro m hm
    by_cases hle : ‖latShift b m‖ ≤ ‖b 0‖
    · exact hm₀_min m (hcand_mem m hm hle)
    · push Not at hle; linarith
  -- m₀ is primitive: Int.gcd (m₀ 0) (m₀ 1) = 1
  have hgcd1 : Int.gcd (m₀ 0) (m₀ 1) = 1 := by
    let g : ℕ := Int.gcd (m₀ 0) (m₀ 1)
    have hg_pos : 0 < g := by
      dsimp only [g]
      rw [Nat.pos_iff_ne_zero]
      intro hgcd0
      rw [Int.gcd_eq_zero_iff] at hgcd0
      rcases hgcd0 with ⟨h0, h1⟩
      apply hm₀_ne; ext i; fin_cases i <;> simp [h0, h1]
    by_contra hne1
    have hg_ge2 : 2 ≤ g := by omega
    let m' : Fin 2 → ℤ := ![m₀ 0 / (g : ℤ), m₀ 1 / (g : ℤ)]
    have hdiv0 : (g : ℤ) ∣ m₀ 0 := Int.gcd_dvd_left (m₀ 0) (m₀ 1)
    have hdiv1 : (g : ℤ) ∣ m₀ 1 := Int.gcd_dvd_right (m₀ 0) (m₀ 1)
    have hm'_scale : ∀ i : Fin 2, (g : ℤ) * m' i = m₀ i := fun i => by
      fin_cases i
      · exact Int.mul_ediv_cancel' hdiv0
      · exact Int.mul_ediv_cancel' hdiv1
    have hm'_ne : m' ≠ 0 := by
      intro h0; apply hm₀_ne; ext i; rw [← hm'_scale i, h0]; simp
    have hlat_scale : latShift b m₀ = (g : ℝ) • latShift b m' := by
      simp only [latShift, Fin.sum_univ_two, smul_add, smul_smul]
      have h0 : (g : ℝ) * (m' 0 : ℝ) = (m₀ 0 : ℝ) := by exact_mod_cast hm'_scale 0
      have h1 : (g : ℝ) * (m' 1 : ℝ) = (m₀ 1 : ℝ) := by exact_mod_cast hm'_scale 1
      rw [h0, h1]
    have hshort := hm₀_short m' hm'_ne
    rw [hlat_scale, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg g)] at hshort
    have hpos : 0 < ‖latShift b m'‖ := lt_of_lt_of_le one_pos (hmin m' hm'_ne)
    have hg_real : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge2
    nlinarith
  -- Extend m₀ to a SL₂(ℤ) unimodular basis via Bezout
  let a : ℤ := m₀ 0
  let c : ℤ := m₀ 1
  let u : ℤ := Int.gcdA a c
  let v : ℤ := Int.gcdB a c
  have hbez : a * u + c * v = 1 := by
    have := Int.gcd_eq_gcd_ab a c
    rw [hgcd1, Nat.cast_one] at this
    exact this.symm
  let e₁ : E 2 := latShift b m₀
  let e₂_raw : E 2 := latShift b ![-v, u]
  have he₁_ge1 : 1 ≤ ‖e₁‖ := hmin m₀ hm₀_ne
  let s : ℝ := ‖e₁‖ ^ 2
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  -- Reduce e₂_raw along e₁ and choose sign so ⟪e₁, e₂⟫ ∈ [0, s / 2]
  let k_red : ℤ := ⌊⟪e₁, e₂_raw⟫_ℝ / s + 1 / 2⌋
  let e₂_mid : E 2 := e₂_raw - (k_red : ℝ) • e₁
  have hmid_abs : |⟪e₁, e₂_mid⟫_ℝ| ≤ s / 2 := by
    have hfl1 : (k_red : ℝ) ≤ ⟪e₁, e₂_raw⟫_ℝ / s + 1 / 2 := Int.floor_le _
    have hfl2 : ⟪e₁, e₂_raw⟫_ℝ / s + 1 / 2 < (k_red : ℝ) + 1 := Int.lt_floor_add_one _
    have hin : ⟪e₁, e₂_mid⟫_ℝ = ⟪e₁, e₂_raw⟫_ℝ - (k_red : ℝ) * s := by
      dsimp only [e₂_mid, s]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin, abs_le]
    have h1 : (k_red : ℝ) * s ≤ ⟪e₁, e₂_raw⟫_ℝ + s / 2 := by
      have := mul_le_mul_of_nonneg_right hfl1 hs_pos.le
      rw [add_mul, div_mul_cancel₀ _ hs_pos.ne'] at this; linarith
    have h2 : ⟪e₁, e₂_raw⟫_ℝ + s / 2 < ((k_red : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right hfl2 hs_pos
      rw [add_mul, div_mul_cancel₀ _ hs_pos.ne'] at this; linarith
    exact ⟨by linarith, by linarith⟩
  let sgn : ℤ := if 0 ≤ ⟪e₁, e₂_mid⟫_ℝ then 1 else -1
  let e₂ : E 2 := (sgn : ℝ) • e₂_mid
  have hsgn_sq : (sgn : ℝ) ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_abs : |(sgn : ℝ)| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hin_nn : 0 ≤ ⟪e₁, e₂⟫_ℝ := by
    dsimp only [e₂, sgn]; rw [real_inner_smul_right]; split_ifs with h <;> simp <;> linarith
  have hin_le : ⟪e₁, e₂⟫_ℝ ≤ s / 2 := by
    dsimp only [e₂]; rw [real_inner_smul_right]
    have : (sgn : ℝ) * ⟪e₁, e₂_mid⟫_ℝ ≤ |(sgn : ℝ) * ⟪e₁, e₂_mid⟫_ℝ| := le_abs_self _
    rw [abs_mul, hsgn_abs, one_mul] at this
    exact this.trans hmid_abs
  -- Unimodular change-of-basis matrix U : Matrix (Fin 2) (Fin 2) ℤ with basisMat ![e₁, e₂] = basisMat b * U
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![a, sgn * (-v - k_red * a)], ![c, sgn * (u - k_red * c)]]
  have hU_det : U.det = sgn := by
    simp only [U, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination sgn * hbez
  have he₂_lat : e₂ = latShift b ![sgn * (-v - k_red * a), sgn * (u - k_red * c)] := by
    dsimp only [e₂, e₂_mid, e₂_raw, e₁, latShift]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, c]
    push_cast; module
  have hmat_mul : basisMat ![e₁, e₂] = basisMat b * U.map (Int.cast : ℤ → ℝ) := by
    ext r i
    fin_cases i
    · change (latShift b m₀).ofLp r = _
      simp only [basisMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, U,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, latShift,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, c]
      push_cast; ring
    · change e₂.ofLp r = _
      rw [he₂_lat]
      simp only [basisMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, U,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, latShift,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
  have hdet_eq : |(basisMat ![e₁, e₂]).det| = δ := by
    rw [hmat_mul, Matrix.det_mul, abs_mul]
    have hUm : (U.map (Int.cast : ℤ → ℝ)).det = (sgn : ℝ) := by
      change ((Int.castRingHom ℝ).mapMatrix U).det = (sgn : ℝ)
      rw [← RingHom.map_det, hU_det]; rfl
    rw [hUm, hsgn_abs, mul_one]
  -- Lattice equivalence (since det U = sgn = ±1)
  have hlat_fwd : ∀ m : Fin 2 → ℤ, ∃ n : Fin 2 → ℤ, latShift ![e₁, e₂] m = latShift b n := by
    intro m
    refine ⟨U.mulVec m, ?_⟩
    rw [he₂_lat]
    simp only [latShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, U, Matrix.of_apply, e₁, a, c]
    push_cast; module
  have hlat_bwd : ∀ n : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ, latShift b n = latShift ![e₁, e₂] m := by
    intro n
    let Uinv : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![sgn * (sgn * (u - k_red * c)), -sgn * (sgn * (-v - k_red * a))], ![-sgn * c, sgn * a]]
    refine ⟨Uinv.mulVec n, ?_⟩
    have hUU : U * Uinv = 1 := by
      have hs2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> decide
      ext r j; fin_cases r <;> fin_cases j <;>
        simp only [U, Uinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · calc a * (sgn * (sgn * (u - k_red * c))) + sgn * (-v - k_red * a) * (-sgn * c)
            = (sgn * sgn) * (a * u + c * v) := by ring
          _ = 1 := by rw [hs2, hbez, mul_one]
      · ring
      · ring
      · calc c * (-sgn * (sgn * (-v - k_red * a))) + sgn * (u - k_red * c) * (sgn * a)
            = (sgn * sgn) * (a * u + c * v) := by ring
          _ = 1 := by rw [hs2, hbez, mul_one]
    -- Wait: easier to verify U * Uinv * n = n directly!
    have hmul_eq : U.mulVec (Uinv.mulVec n) = n := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have h1 : latShift ![e₁, e₂] (Uinv.mulVec n) = latShift b (U.mulVec (Uinv.mulVec n)) := by
      rw [he₂_lat]
      simp only [latShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mulVec, dotProduct, U, Matrix.of_apply, e₁, a, c]
      push_cast; module
    rw [h1, hmul_eq]
  -- Minimality: s ≤ ‖e₂‖²
  have he₂_nz : ![sgn * (-v - k_red * a), sgn * (u - k_red * c)] ≠ 0 := by
    intro h0
    have h1 : U.det = 0 := by
      have h00 : sgn * (-v - k_red * a) = 0 := congrFun h0 0
      have h01 : sgn * (u - k_red * c) = 0 := congrFun h0 1
      simp [U, Matrix.det_fin_two, h00, h01]
    rw [hU_det] at h1
    dsimp only [sgn] at h1; split_ifs at h1 <;> norm_num at h1
  have he₂_ge : s ≤ ‖e₂‖ ^ 2 := by
    have h := hm₀_short ![sgn * (-v - k_red * a), sgn * (u - k_red * c)] he₂_nz
    rw [← he₂_lat] at h
    dsimp only [s]; nlinarith [norm_nonneg e₁, norm_nonneg e₂]
  -- Construct orthogonal frame Q : E 2 ≃ₗᵢ[ℝ] E 2 putting e₁ ↦ (√s, 0) and e₂ ↦ (p' √s, √(δ²/s))
  let p' : ℝ := ⟪e₁, e₂⟫_ℝ / s
  have hp'0 : 0 ≤ p' := div_nonneg hin_nn hs_pos.le
  have hp'1 : p' ≤ 1 / 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
  -- Orthogonal complement u₁ = e₁ / √s, u₂ = (e₂ - p' • e₁) / √(δ²/s)
  let t : ℝ := δ ^ 2 / s
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hgram2 : s * ‖e₂‖ ^ 2 - ⟪e₁, e₂⟫_ℝ ^ 2 = δ ^ 2 := by
    have hdet2 : (basisMat ![e₁, e₂]).det ^ 2 = δ ^ 2 := by
      rw [← sq_abs, hdet_eq]
    rw [← hdet2]
    have hd : (basisMat ![e₁, e₂]).det = e₁ 0 * e₂ 1 - e₂ 0 * e₁ 1 := by
      simp [basisMat, Matrix.det_fin_two]
    have h1 : s = e₁ 0 ^ 2 + e₁ 1 ^ 2 := by
      dsimp only [s]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have h2 : ‖e₂‖ ^ 2 = e₂ 0 ^ 2 + e₂ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have h12 : ⟪e₁, e₂⟫_ℝ = e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [hd, h1, h2, h12]; ring
  have he₂_sq_eq : ‖e₂‖ ^ 2 = t + p' ^ 2 * s := by
    dsimp only [t, p']; field_simp [hs_pos.ne']; linarith [hgram2]
  have hred : t + p' ^ 2 * s ≥ s := by linarith
  have hs_le : s ≤ 2 * δ / Real.sqrt 3 := by
    have hsq3 : 3 * s ^ 2 ≤ 4 * δ ^ 2 := by
      have hp4 : p' ^ 2 ≤ 1 / 4 := by nlinarith
      have ht_ge : (3 / 4 : ℝ) * s ≤ t := by nlinarith
      dsimp only [t] at ht_ge
      have := (le_div_iff₀ hs_pos).mp ht_ge
      linarith
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (s * Real.sqrt 3) ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [Real.sqrt_nonneg 3]
  let u₁ : E 2 := (Real.sqrt s)⁻¹ • e₁
  let e₂_perp : E 2 := e₂ - p' • e₁
  have he₂_perp_sq : ‖e₂_perp‖ ^ 2 = t := by
    dsimp only [e₂_perp]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e₁ e₂, norm_smul p' e₁,
      Real.norm_of_nonneg hp'0, mul_pow]
    have hin_eq : ⟪e₁, e₂⟫_ℝ = p' * s := by dsimp only [p']; field_simp [hs_pos.ne']
    rw [hin_eq, show ‖e₁‖ ^ 2 = s from rfl, he₂_sq_eq]; ring
  have he₂_perp_norm : ‖e₂_perp‖ = Real.sqrt t := by
    have : ‖e₂_perp‖ ^ 2 = Real.sqrt t ^ 2 := by rw [he₂_perp_sq, Real.sq_sqrt ht_pos.le]
    nlinarith [norm_nonneg e₂_perp, Real.sqrt_nonneg t]
  let u₂ : E 2 := (Real.sqrt t)⁻¹ • e₂_perp
  have hu₁ : ‖u₁‖ = 1 := by
    have hs_eq : ‖e₁‖ = Real.sqrt s := (Real.sqrt_sq (norm_nonneg e₁)).symm
    dsimp only [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)), hs_eq,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne']
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht_pos)),
      he₂_perp_norm, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne']
  have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
    have hp : ⟪e₁, e₂_perp⟫_ℝ = 0 := by
      dsimp only [e₂_perp]
      rw [inner_sub_right, real_inner_smul_right e₁ e₁ p', real_inner_self_eq_norm_sq]
      change ⟪e₁, e₂⟫_ℝ - (⟪e₁, e₂⟫_ℝ / s) * s = 0
      rw [div_mul_cancel₀ _ hs_pos.ne', sub_self]
    dsimp only [u₁, u₂]
    rw [real_inner_smul_left, real_inner_smul_right, hp, mul_zero, mul_zero]
  -- Explicit orthogonal equivalence Q : E 2 ≃ₗᵢ[ℝ] E 2 given by coordinates along orthonormal (u₁, u₂)
  have hu1_sq : u₁.ofLp 0 ^ 2 + u₁.ofLp 1 ^ 2 = 1 := by
    have := congrArg (fun r : ℝ => r ^ 2) hu₁
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hu2_sq : u₂.ofLp 0 ^ 2 + u₂.ofLp 1 ^ 2 = 1 := by
    have := congrArg (fun r : ℝ => r ^ 2) hu₂
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hu12_coord : u₁.ofLp 0 * u₂.ofLp 0 + u₁.ofLp 1 * u₂.ofLp 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hu₁₂
    simpa [mul_comm] using hu₁₂
  have hcol0 : u₁.ofLp 0 ^ 2 + u₂.ofLp 0 ^ 2 = 1 := by
    have hprod : u₁.ofLp 0 * u₂.ofLp 0 = -(u₁.ofLp 1 * u₂.ofLp 1) := eq_neg_of_add_eq_zero_left hu12_coord
    have hu20_eq : u₂.ofLp 0 ^ 2 = u₁.ofLp 1 ^ 2 := by
      calc u₂.ofLp 0 ^ 2 = u₂.ofLp 0 ^ 2 * (u₁.ofLp 0 ^ 2 + u₁.ofLp 1 ^ 2) := by rw [hu1_sq, mul_one]
        _ = (u₁.ofLp 0 * u₂.ofLp 0) ^ 2 + u₁.ofLp 1 ^ 2 * u₂.ofLp 0 ^ 2 := by ring
        _ = (-(u₁.ofLp 1 * u₂.ofLp 1)) ^ 2 + u₁.ofLp 1 ^ 2 * u₂.ofLp 0 ^ 2 := by rw [hprod]
        _ = u₁.ofLp 1 ^ 2 * (u₂.ofLp 0 ^ 2 + u₂.ofLp 1 ^ 2) := by ring
        _ = u₁.ofLp 1 ^ 2 := by rw [hu2_sq, mul_one]
    linarith only [hu1_sq, hu20_eq]
  have hcol1 : u₁.ofLp 1 ^ 2 + u₂.ofLp 1 ^ 2 = 1 := by linarith only [hu1_sq, hu2_sq, hcol0]
  have hcol01 : u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1 = 0 := by
    have hdet1 : (u₁.ofLp 0 * u₂.ofLp 1 - u₁.ofLp 1 * u₂.ofLp 0) ^ 2 = 1 := by
      calc (u₁.ofLp 0 * u₂.ofLp 1 - u₁.ofLp 1 * u₂.ofLp 0) ^ 2
          = (u₁.ofLp 0 ^ 2 + u₁.ofLp 1 ^ 2) * (u₂.ofLp 0 ^ 2 + u₂.ofLp 1 ^ 2) -
            (u₁.ofLp 0 * u₂.ofLp 0 + u₁.ofLp 1 * u₂.ofLp 1) ^ 2 := by ring
        _ = 1 := by rw [hu1_sq, hu2_sq, hu12_coord]; ring
    have hsq : (u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1) ^ 2 = 0 := by
      calc (u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1) ^ 2
          = (u₁.ofLp 0 ^ 2 + u₂.ofLp 0 ^ 2) * (u₁.ofLp 1 ^ 2 + u₂.ofLp 1 ^ 2) -
            (u₁.ofLp 0 * u₂.ofLp 1 - u₁.ofLp 1 * u₂.ofLp 0) ^ 2 := by ring
        _ = 0 := by rw [hcol0, hcol1, hdet1]; ring
    exact sq_eq_zero_iff.mp hsq
  let Q : E 2 ≃ₗᵢ[ℝ] E 2 :=
    { toLinearEquiv :=
        { toFun := fun x => WithLp.toLp 2 ![⟪u₁, x⟫_ℝ, ⟪u₂, x⟫_ℝ]
          invFun := fun y => y.ofLp 0 • u₁ + y.ofLp 1 • u₂
          map_add' := fun x₁ x₂ => by
            apply PiLp.ext; intro i; fin_cases i <;> simp [inner_add_right]
          map_smul' := fun c x => by
            apply PiLp.ext; intro i; fin_cases i <;> simp [real_inner_smul_right]
          left_inv := fun x => by
            apply PiLp.ext; intro i; fin_cases i
            · change ⟪u₁, x⟫_ℝ * u₁.ofLp 0 + ⟪u₂, x⟫_ℝ * u₂.ofLp 0 = x.ofLp 0
              rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [RCLike.inner_apply, conj_trivial]
              calc (x.ofLp 0 * u₁.ofLp 0 + x.ofLp 1 * u₁.ofLp 1) * u₁.ofLp 0 +
                    (x.ofLp 0 * u₂.ofLp 0 + x.ofLp 1 * u₂.ofLp 1) * u₂.ofLp 0
                  = x.ofLp 0 * (u₁.ofLp 0 ^ 2 + u₂.ofLp 0 ^ 2) +
                    x.ofLp 1 * (u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1) := by ring
                _ = x.ofLp 0 := by rw [hcol0, hcol01]; ring
            · change ⟪u₁, x⟫_ℝ * u₁.ofLp 1 + ⟪u₂, x⟫_ℝ * u₂.ofLp 1 = x.ofLp 1
              rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [RCLike.inner_apply, conj_trivial]
              calc (x.ofLp 0 * u₁.ofLp 0 + x.ofLp 1 * u₁.ofLp 1) * u₁.ofLp 1 +
                    (x.ofLp 0 * u₂.ofLp 0 + x.ofLp 1 * u₂.ofLp 1) * u₂.ofLp 1
                  = x.ofLp 0 * (u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1) +
                    x.ofLp 1 * (u₁.ofLp 1 ^ 2 + u₂.ofLp 1 ^ 2) := by ring
                _ = x.ofLp 1 := by rw [hcol1, hcol01]; ring
          right_inv := fun y => by
            apply PiLp.ext; intro i; fin_cases i
            · change ⟪u₁, y.ofLp 0 • u₁ + y.ofLp 1 • u₂⟫_ℝ = y.ofLp 0
              rw [inner_add_right, real_inner_smul_right u₁ u₁ (y.ofLp 0),
                real_inner_smul_right u₁ u₂ (y.ofLp 1),
                real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, hu₁₂, mul_zero, add_zero]
            · change ⟪u₂, y.ofLp 0 • u₁ + y.ofLp 1 • u₂⟫_ℝ = y.ofLp 1
              rw [inner_add_right, real_inner_smul_right u₂ u₁ (y.ofLp 0),
                real_inner_smul_right u₂ u₂ (y.ofLp 1),
                real_inner_comm u₁ u₂, hu₁₂, mul_zero, zero_add,
                real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one] }
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 ![⟪u₁, x⟫_ℝ, ⟪u₂, x⟫_ℝ]‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial]
          calc (x.ofLp 0 * u₁.ofLp 0 + x.ofLp 1 * u₁.ofLp 1) ^ 2 +
                (x.ofLp 0 * u₂.ofLp 0 + x.ofLp 1 * u₂.ofLp 1) ^ 2
              = x.ofLp 0 ^ 2 * (u₁.ofLp 0 ^ 2 + u₂.ofLp 0 ^ 2) +
                2 * x.ofLp 0 * x.ofLp 1 * (u₁.ofLp 0 * u₁.ofLp 1 + u₂.ofLp 0 * u₂.ofLp 1) +
                x.ofLp 1 ^ 2 * (u₁.ofLp 1 ^ 2 + u₂.ofLp 1 ^ 2) := by ring
            _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [hcol0, hcol1, hcol01]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hQ1 : Q e₁ = WithLp.toLp 2 ![Real.sqrt s, 0] := by
    apply PiLp.ext; intro i; fin_cases i
    · change ⟪u₁, e₁⟫_ℝ = Real.sqrt s
      dsimp only [u₁]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (Real.sqrt s)⁻¹ * s = Real.sqrt s
      rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hs_pos).ne', Real.mul_self_sqrt hs_pos.le]
    · change ⟪u₂, e₁⟫_ℝ = 0
      have : e₁ = Real.sqrt s • u₁ := by
        dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', one_smul]
      rw [this, real_inner_smul_right, real_inner_comm u₁ u₂, hu₁₂, mul_zero]
  have hQ2 : Q e₂ = WithLp.toLp 2 ![p' * Real.sqrt s, Real.sqrt t] := by
    have he₂_split : e₂ = (p' * Real.sqrt s) • u₁ + (Real.sqrt t) • u₂ := by
      dsimp only [u₁, u₂, e₂_perp]
      rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs_pos).ne', mul_one,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne', one_smul, add_sub_cancel]
    apply PiLp.ext; intro i; fin_cases i
    · change ⟪u₁, e₂⟫_ℝ = p' * Real.sqrt s
      rw [he₂_split, inner_add_right, real_inner_smul_right u₁ u₁ (p' * Real.sqrt s),
        real_inner_smul_right u₁ u₂ (Real.sqrt t),
        real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, hu₁₂, mul_zero, add_zero]
    · change ⟪u₂, e₂⟫_ℝ = Real.sqrt t
      rw [he₂_split, inner_add_right, real_inner_smul_right u₂ u₁ (p' * Real.sqrt s),
        real_inner_smul_right u₂ u₂ (Real.sqrt t),
        real_inner_comm u₁ u₂, hu₁₂, mul_zero, zero_add, real_inner_self_eq_norm_sq, hu₂, one_pow, mul_one]
  exact ⟨e₁, e₂, Q, s, p', hs_ge1, hs_le, hp'0, hp'1, hred, hQ1, hQ2, hlat_fwd, hlat_bwd⟩

/-! ### 3. Section 5 (`j = 2`) condition (2) helper and Theorem 1 -/

/-- Section 5 (`j = 2`) condition (2) bound: for a 2D lattice `b₂` of minimum `≥ 1` and
covolume `δ₂ ∈ [√3/2, 1.075)`, with `D₂² = 2 / (π δ₂)`, there exists `H₂` satisfying
`9 D₂² / 4 < 2 + σ² - H₂` and the three-point torus sum bound `≤ H₂`. -/
theorem j2_condition2_bound {b₂ : Fin 2 → E 2} (hb₂_ind : LinearIndependent ℝ b₂)
    (hb₂_min : ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖latShift b₂ m‖)
    {δ₂ D₂ : ℝ} (hδ₂_def : δ₂ = |(basisMat b₂).det|)
    (hδ₂_lo : Real.sqrt 3 / 2 ≤ δ₂) (hδ₂_hi : δ₂ < 1.075)
    (hD₂_sq : D₂ ^ 2 = 2 / (π * δ₂)) :
    ∃ H₂ : ℝ, 9 * D₂ ^ 2 / 4 < 2 + sigmaConst ^ 2 - H₂ ∧
      ∀ s₁ s₂ : E 2, ∃ m₁ m₂ m₃ : Fin 2 → ℤ,
        ‖s₁ - latShift b₂ m₁‖ ^ 2 + ‖s₂ - latShift b₂ m₂‖ ^ 2 + ‖s₁ - s₂ - latShift b₂ m₃‖ ^ 2 ≤ H₂ := by
  have hδ₂_pos : 0 < δ₂ := lt_of_lt_of_le (by positivity) hδ₂_lo
  obtain ⟨e₁, e₂, Q, s, p', hs1, hs2, hp'0, hp'1, hred, hQ1, hQ2, hlat_fwd, _⟩ :=
    reduced_basis_2d hb₂_ind hb₂_min
  rw [← hδ₂_def] at hs2 hred hQ2
  have hsig : sigmaConst ^ 2 = 3 / 4 := by
    unfold sigmaConst; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let t : ℝ := δ₂ ^ 2 / s
  have hs_pos : 0 < s := by linarith only [hs1]
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hsqs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  by_cases hδ_case : 0.93 ≤ δ₂
  · -- Case δ₂ ≥ 0.93: H₂ = (3 √3 / 4) δ₂
    refine ⟨(3 * Real.sqrt 3 / 4) * δ₂, ?_, ?_⟩
    · rw [hD₂_sq, hsig]
      have h1 := j2_cond2_high hδ_case hδ₂_hi.le
      have hrew : 9 * (2 / (π * δ₂)) / 4 = 9 / (2 * π * δ₂) := by
        field_simp [Real.pi_pos.ne', hδ₂_pos.ne']; ring
      linarith only [h1, hrew]
    · intro s₁ s₂
      have hH_le : t / 2 + 3 * s / 4 ≤ (3 * Real.sqrt 3 / 4) * δ₂ := by
        dsimp only [t]; rw [div_div, mul_comm s 2]
        exact j2_high_H_bound hδ_case hδ₂_hi.le hs1 hs2
      obtain ⟨k₁, k₂, k₃, hcirc⟩ := circle_three_points_sq_le hsqt ((Q s₁).ofLp 1) 0 ((Q s₂).ofLp 1)
      have hred1 : ∀ (z : E 2) (k_y : ℤ), ∃ m : Fin 2 → ℤ,
          ‖z - latShift b₂ m‖ ^ 2 ≤ s / 4 + ((Q z).ofLp 1 - (k_y : ℝ) * Real.sqrt t) ^ 2 := by
        intro z k_y
        let x_rem : ℝ := (Q z).ofLp 0 - (k_y : ℝ) * (p' * Real.sqrt s)
        let k_x : ℤ := ⌊x_rem / Real.sqrt s + 1 / 2⌋
        obtain ⟨m, hm⟩ := hlat_fwd ![k_x, k_y]
        refine ⟨m, ?_⟩
        rw [← hm, ← Q.norm_map, map_sub]
        have hQlat : Q (latShift ![e₁, e₂] ![k_x, k_y]) =
            (k_x : ℝ) • WithLp.toLp 2 ![Real.sqrt s, 0] +
            (k_y : ℝ) • WithLp.toLp 2 ![p' * Real.sqrt s, Real.sqrt t] := by
          simp only [latShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            map_add, map_smul, hQ1, hQ2]; rfl
        rw [hQlat, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
          Real.norm_eq_abs, sq_abs]
        have hfl1 : (k_x : ℝ) ≤ x_rem / Real.sqrt s + 1 / 2 := Int.floor_le _
        have hfl2 : x_rem / Real.sqrt s + 1 / 2 < (k_x : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : (k_x : ℝ) * Real.sqrt s ≤ x_rem + Real.sqrt s / 2 := by
          have := mul_le_mul_of_nonneg_right hfl1 hsqs.le
          rw [add_mul, div_mul_cancel₀ _ hsqs.ne'] at this; linarith only [this]
        have h2 : x_rem + Real.sqrt s / 2 < ((k_x : ℝ) + 1) * Real.sqrt s := by
          have := mul_lt_mul_of_pos_right hfl2 hsqs
          rw [add_mul, div_mul_cancel₀ _ hsqs.ne'] at this; linarith only [this]
        have hsq1 : ((Q z).ofLp 0 - ((k_x : ℝ) * Real.sqrt s + (k_y : ℝ) * (p' * Real.sqrt s))) ^ 2 ≤ s / 4 := by
          have hd : (Q z).ofLp 0 - ((k_x : ℝ) * Real.sqrt s + (k_y : ℝ) * (p' * Real.sqrt s)) =
              x_rem - (k_x : ℝ) * Real.sqrt s := by dsimp only [x_rem]; ring
          rw [hd]
          have hle : (x_rem - (k_x : ℝ) * Real.sqrt s) ^ 2 ≤ (Real.sqrt s / 2) ^ 2 := by
            nlinarith only [h1, h2]
          rw [div_pow, Real.sq_sqrt hs_pos.le] at hle
          linarith only [hle]
        linarith only [hsq1]
      obtain ⟨m₁, hm₁⟩ := hred1 s₁ k₁
      obtain ⟨m₂, hm₂⟩ := hred1 s₂ (-k₂)
      obtain ⟨m₃, hm₃⟩ := hred1 (s₁ - s₂) (-k₃)
      refine ⟨m₁, m₂, m₃, ?_⟩
      have hsqt2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have e1 : ((Q s₁).ofLp 1 - (k₁ : ℝ) * Real.sqrt t) ^ 2 = ((Q s₁).ofLp 1 - 0 - (k₁ : ℝ) * Real.sqrt t) ^ 2 := by ring
      have e2 : ((Q s₂).ofLp 1 - ((-k₂ : ℤ) : ℝ) * Real.sqrt t) ^ 2 = (0 - (Q s₂).ofLp 1 - (k₂ : ℝ) * Real.sqrt t) ^ 2 := by
        push_cast; ring
      have e3 : ((Q (s₁ - s₂)).ofLp 1 - ((-k₃ : ℤ) : ℝ) * Real.sqrt t) ^ 2 =
          ((Q s₂).ofLp 1 - (Q s₁).ofLp 1 - (k₃ : ℝ) * Real.sqrt t) ^ 2 := by
        rw [map_sub]; simp only [PiLp.sub_apply]; push_cast; ring
      linarith only [hm₁, hm₂, hm₃, hcirc, hsqt2, e1, e2, e3, hH_le]
  · -- Case δ₂ ≤ 0.93: H₂ = 3 * (0.506 δ₂ - 0.095) via covering radius in reduced basis!
    push Not at hδ_case
    refine ⟨3 * (0.506 * δ₂ - 0.095), ?_, ?_⟩
    · rw [hD₂_sq, hsig]
      have h1 := j2_cond2_low hδ₂_lo hδ_case.le
      have hrew : 9 * (2 / (π * δ₂)) / 4 = 9 / (2 * π * δ₂) := by
        field_simp [Real.pi_pos.ne', hδ₂_pos.ne']; ring
      linarith only [h1, hrew]
    · have hcov_red : ∀ z : E 2, ∃ m : Fin 2 → ℤ, ‖z - latShift b₂ m‖ ^ 2 ≤ 0.506 * δ₂ - 0.095 := by
        intro z
        obtain ⟨m', hm'⟩ := parallelogram_covering_radius hsqs ht_pos (p := p') (Q z)
        obtain ⟨m, hm⟩ := hlat_fwd m'
        refine ⟨m, ?_⟩
        rw [← hm, ← Q.norm_map, map_sub]
        have hQlat : Q (latShift ![e₁, e₂] m') =
            latShift ![WithLp.toLp 2 ![Real.sqrt s, 0], WithLp.toLp 2 ![p' * Real.sqrt s, Real.sqrt t]] m' := by
          simp only [latShift, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            map_add, map_smul, hQ1, hQ2]; rfl
        rw [hQlat]
        have hbd := j2_low_d_sq_bound hδ₂_lo hδ_case.le hs1 hs2 hp'0 hp'1 hred
        rw [Real.sq_sqrt hs_pos.le, parallelogram_circumradius_identity ht_pos.ne'] at hm'
        exact hm'.trans hbd.le
      intro s₁ s₂
      obtain ⟨m₁, hm₁⟩ := hcov_red s₁
      obtain ⟨m₂, hm₂⟩ := hcov_red s₂
      obtain ⟨m₃, hm₃⟩ := hcov_red (s₁ - s₂)
      exact ⟨m₁, m₂, m₃, by linarith only [hm₁, hm₂, hm₃]⟩

set_option maxHeartbeats 400000 in
/-- **Theorem 1 (`theorem1_exact_gap_rigidity`):**
Suppose `X` is a translation-bounded counting measure in `ℝ⁴` with `X̂ = (1/2) δ₀` on the open
unit ball `B₁(0)` and `AnnularSpaced X` (every two distinct points of `supp X̂ ∩ {1 ≤ ‖ξ‖ < 4/3}`
are at distance at least `√3/2`). Given the lines-projection companion input `Input309K_LinesProjection`,
`X` is a rigid image of `D₄`. -/
theorem theorem1_exact_gap_rigidity (hK : Input309K_LinesProjection)
    {X : Config} (hTB : X.TranslationBounded) (hGap : X.UnitGap) (hSp : AnnularSpaced X) :
    X.Rigid := by
  -- Step 0: Translate one site of X to 0
  obtain ⟨i₀⟩ := exists_site_of_unitGap hGap
  let X₀ := X.translate (-X.pos i₀)
  have hX₀_TB : X₀.TranslationBounded := hTB.translate (-X.pos i₀)
  have hX₀_Gap : Config.UnitGap X₀ := translate_unitGap (-X.pos i₀) hGap
  have hX₀_Sp : AnnularSpaced X₀ := translate_annularSpaced (-X.pos i₀) hSp
  have hX₀_0 : ∃ i : X₀.Site, X₀.pos i = 0 := ⟨i₀, by change X.pos i₀ + -X.pos i₀ = 0; abel⟩
  apply rigid_of_translate (t := -X.pos i₀)
  -- Step 1 (Section 4): Find first saturated frequency v₁ with 1 ≤ ‖v₁‖ < 1.14
  obtain ⟨v₁, _, hv₁_ge, hv₁_lt, hv₁_sat⟩ := first_saturated_frequency hX₀_TB hX₀_Gap hX₀_Sp
  let k : ℝ := ‖v₁‖
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hk_ge1 : 1 ≤ k := hv₁_ge
  have hk_lt : k < 1.14 := hv₁_lt
  let x : ℝ := k ^ 2
  have hx1 : 1 ≤ x := by dsimp only [x]; nlinarith
  have hx2 : x ≤ 1.30 := by dsimp only [x]; nlinarith
  have hsqx : Real.sqrt x = k := Real.sqrt_sq hk_pos.le
  -- Rotate X₀ by V₁ so V₁ v₁ = (k, 0, 0, 0)
  let e0_4 : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have he0_4 : ‖e0_4‖ = 1 := by
    have hsq : ‖e0_4‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0_4]
    nlinarith [norm_nonneg e0_4]
  let u₁_4 : E4 := k⁻¹ • v₁
  have hu₁_4 : ‖u₁_4‖ = 1 := by simp [u₁_4, norm_smul, k, inv_mul_cancel₀ hk_pos.ne']
  let V₁ : E4 ≃ₗᵢ[ℝ] E4 := unitToUnit u₁_4 e0_4 hu₁_4 he0_4
  let X₁ := rotateConfig X₀ V₁
  have hX₁_TB : X₁.TranslationBounded := rotateConfig_translationBounded V₁ hX₀_TB
  have hX₁_Gap : Config.UnitGap X₁ := rotateConfig_fourierGap V₁ hX₀_Gap
  have hX₁_Sp : AnnularSpaced X₁ := rotateConfig_annularSpaced V₁ hX₀_Sp
  have hX₁_0 : ∃ i : X₁.Site, X₁.pos i = 0 := by
    rcases hX₀_0 with ⟨i, hi⟩; exact ⟨i, by change V₁ (X₀.pos i) = 0; rw [hi, map_zero]⟩
  apply rigid_of_rotate (V := V₁)
  have hjk13 : 1 + 3 = 4 := rfl
  let b₁ : Fin 1 → E 1 := ![WithLp.toLp 2 ![k]]
  have hb₁_ind : LinearIndependent ℝ b₁ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrArg (fun z : E 1 => z 0) hg
    simp [b₁] at h0
    exact h0.resolve_right hk_pos.ne'
  have hb₁_join : joinJK hjk13 (b₁ 0, 0) = V₁ v₁ := by
    have hV1 : V₁ v₁ = k • e0_4 := by
      have : v₁ = k • u₁_4 := by dsimp only [u₁_4]; rw [smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
      rw [this, map_smul, unitToUnit_apply]
    rw [hV1]
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [joinJK_apply, b₁, e0_4, EuclideanSpace.single, Pi.single_apply]
  have hb₁_sat : ∀ r : Fin 1, X₁.Saturated (joinJK hjk13 (b₁ r, 0)) := fun r => by
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [hb₁_join, rotateConfig_saturated, V₁.symm_apply_apply]; exact hv₁_sat
  have hdet1 : |(basisMat b₁).det| = k := by
    simp [basisMat, b₁, abs_of_pos hk_pos]
  -- Step 2 (Section 5, j = 1): Fiber descent with D₃ = (3 / (π k))^(1/3), d₁ = k / 2, H₁ = x / 2
  let D₃ : ℝ := (3 / (π * k)) ^ (1 / 3 : ℝ)
  have hD₃_pos : 0 < D₃ := by dsimp only [D₃]; positivity
  have hD₃_sq : D₃ ^ 2 = (3 / (π * Real.sqrt x)) ^ (2 / 3 : ℝ) := by
    dsimp only [D₃]; rw [hsqx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hD₃_cube : D₃ ^ 3 = 3 / (π * k) := by
    dsimp only [D₃]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hvol1 : 1 / (2 * |(basisMat b₁).det|) ≤ volume.real (Metric.ball (0 : E 3) (D₃ / 2)) := by
    rw [hdet1, Measure.real, EuclideanSpace.volume_ball_fin_three,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity), div_pow, hD₃_cube]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    apply le_of_eq; field_simp [hpi, hk_pos.ne']; ring
  have hcov1 : ∀ s : E 1, ∃ m : Fin 1 → ℤ, ‖s - latShift b₁ m‖ ≤ k / 2 := by
    intro s
    let m0 : ℤ := ⌊s 0 / k + 1 / 2⌋
    refine ⟨![m0], ?_⟩
    have hfl1 : (m0 : ℝ) ≤ s 0 / k + 1 / 2 := Int.floor_le _
    have hfl2 : s 0 / k + 1 / 2 < (m0 : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |s 0 - (m0 : ℝ) * k| ≤ k / 2 := by
      rw [abs_le]
      have h1 : (m0 : ℝ) * k ≤ s 0 + k / 2 := by
        have := mul_le_mul_of_nonneg_right hfl1 hk_pos.le
        rw [add_mul, div_mul_cancel₀ _ hk_pos.ne'] at this; linarith
      have h2 : s 0 + k / 2 < ((m0 : ℝ) + 1) * k := by
        have := mul_lt_mul_of_pos_right hfl2 hk_pos
        rw [add_mul, div_mul_cancel₀ _ hk_pos.ne'] at this; linarith
      exact ⟨by linarith, by linarith⟩
    have hnorm : ‖s - latShift b₁ ![m0]‖ = |s 0 - (m0 : ℝ) * k| := by
      have hsq : ‖s - latShift b₁ ![m0]‖ ^ 2 = (s 0 - (m0 : ℝ) * k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [latShift, b₁, Real.norm_eq_abs]
      rw [← sq_abs (s 0 - (m0 : ℝ) * k)] at hsq
      nlinarith [norm_nonneg (s - latShift b₁ ![m0]), abs_nonneg (s 0 - (m0 : ℝ) * k)]
    rw [hnorm]; exact habs
  have hH1 : ∀ s₁ s₂ : E 1, ∃ m₁ m₂ m₃ : Fin 1 → ℤ,
      ‖s₁ - latShift b₁ m₁‖ ^ 2 + ‖s₂ - latShift b₁ m₂‖ ^ 2 + ‖s₁ - s₂ - latShift b₁ m₃‖ ^ 2 ≤ x / 2 := by
    intro s₁ s₂
    obtain ⟨a₁, a₂, a₃, hle⟩ := circle_three_points_sq_le hk_pos (s₁ 0) 0 (s₂ 0)
    refine ⟨![a₁], ![-a₂], ![-a₃], ?_⟩
    have hn : ∀ (z : E 1) (m : ℤ), ‖z - latShift b₁ ![m]‖ ^ 2 = (z 0 - (m : ℝ) * k) ^ 2 := fun z m => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [latShift, b₁, Real.norm_eq_abs]
    rw [hn, hn, hn]
    have e1 : (s₁ 0 - (a₁ : ℝ) * k) ^ 2 = (s₁ 0 - 0 - (a₁ : ℝ) * k) ^ 2 := by ring
    have e2 : (s₂ 0 - ((-a₂ : ℤ) : ℝ) * k) ^ 2 = (0 - s₂ 0 - (a₂ : ℝ) * k) ^ 2 := by push_cast; ring
    have e3 : ((s₁ - s₂) 0 - ((-a₃ : ℤ) : ℝ) * k) ^ 2 = (s₂ 0 - s₁ 0 - (a₃ : ℝ) * k) ^ 2 := by
      simp only [PiLp.sub_apply]; push_cast; ring
    dsimp only [x]; linarith
  have hd1_lt : k / 2 < sigmaConst := by
    unfold sigmaConst
    have : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcond1_1 : D₃ ^ 2 + 9 * (k / 2) ^ 2 / 4 < 16 / 9 := by
    rw [hD₃_sq]; have := j1_cond1_lt hx1 hx2; dsimp only [x] at this; linarith
  have hcond2_1 : 9 * D₃ ^ 2 / 4 < 2 + sigmaConst ^ 2 - x / 2 := by
    rw [hD₃_sq]
    have hsig : sigmaConst ^ 2 = 3 / 4 := by
      unfold sigmaConst; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := j1_cond2_lt hx1 hx2
    linarith
  obtain ⟨s₁_raw, w₁_raw, hs₁_le, hw₁_pos, hw₁_le, hsw₁_supp, hsw₁_sat⟩ :=
    fiber_descent_step_limit hjk13 (by norm_num) hX₁_TB hX₁_Gap hX₁_Sp hX₁_0 b₁ hb₁_ind hb₁_sat
      (by linarith) hd1_lt hcov1 hD₃_pos hcond1_1 hcond2_1 hH1 hvol1
  -- Possibly negate (s₁_raw, w₁_raw) so s₁ 0 ≥ 0
  let sgn1 : ℝ := if 0 ≤ s₁_raw 0 then 1 else -1
  let s₁ : E 1 := sgn1 • s₁_raw
  let w₁ : E 3 := sgn1 • w₁_raw
  have hsgn1_sq : sgn1 ^ 2 = 1 := by dsimp only [sgn1]; split_ifs <;> norm_num
  have hsgn1_abs : |sgn1| = 1 := by dsimp only [sgn1]; split_ifs <;> norm_num
  have hs₁_0_nn : 0 ≤ s₁.ofLp 0 := by
    change 0 ≤ sgn1 * s₁_raw.ofLp 0
    dsimp only [sgn1]; split_ifs with h <;> linarith
  have hs₁_0_le : s₁.ofLp 0 ≤ k / 2 := by
    have h1 : ‖s₁‖ ≤ k / 2 := by dsimp only [s₁]; rw [norm_smul, Real.norm_eq_abs, hsgn1_abs, one_mul]; exact hs₁_le
    have h2 : |s₁.ofLp 0| ≤ ‖s₁‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s₁ 0
    linarith [le_abs_self (s₁.ofLp 0)]
  have hw₁_norm : ‖w₁‖ = ‖w₁_raw‖ := by dsimp only [w₁]; rw [norm_smul, Real.norm_eq_abs, hsgn1_abs, one_mul]
  let p : ℝ := s₁.ofLp 0 / k
  have hp0 : 0 ≤ p := div_nonneg hs₁_0_nn hk_pos.le
  have hp1 : p ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith only [hs₁_0_le, hk_pos])
  let y : ℝ := ‖w₁‖ ^ 2
  have hy_pos : 0 < y := by dsimp only [y]; rw [hw₁_norm]; positivity
  have hy_le_D3 : y ≤ D₃ ^ 2 := by
    dsimp only [y]; rw [hw₁_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hw₁_le 2
  have hy_lt : y < 0.971 := by
    have h1 := j1_D3_sq_lt hx1; rw [← hD₃_sq] at h1; linarith only [hy_le_D3, h1]
  have hp2y_ge1 : 1 ≤ p ^ 2 * x + y := by
    have hnz : joinJK hjk13 (s₁_raw, w₁_raw) ≠ 0 := fun hz => by
      have h2 := congrArg (fun z => (splitJK hjk13 z).2) hz
      rw [splitJK_joinJK, show (splitJK hjk13 0).2 = 0 by apply PiLp.ext; intro r; rfl] at h2
      dsimp only at h2
      rw [h2, norm_zero] at hw₁_pos; linarith only [hw₁_pos]
    have hge1 : 1 ≤ ‖joinJK hjk13 (s₁_raw, w₁_raw)‖ := by
      by_contra hlt; push Not at hlt
      exact ConfigD.notMem_fourierSupport_of_gap hX₁_Gap hnz hlt hsw₁_supp
    have hsq := norm_sq_joinJK hjk13 s₁_raw w₁_raw
    have hs1_sq : ‖s₁_raw‖ ^ 2 = p ^ 2 * x := by
      have h1 : ‖s₁_raw‖ ^ 2 = s₁.ofLp 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        change |s₁_raw.ofLp 0| ^ 2 = (sgn1 * s₁_raw.ofLp 0) ^ 2
        rw [sq_abs, mul_pow, hsgn1_sq, one_mul]
      rw [h1]; dsimp only [p, x]; field_simp [hk_pos.ne']
    rw [hs1_sq, ← hw₁_norm] at hsq
    dsimp only [y]; nlinarith only [hge1, hsq]
  have hy_ge : 1 - x / 4 ≤ y := by
    have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith only [hp0, hp1]
    nlinarith only [hp2, hx1, hp2y_ge1]
  -- Rotate the E 3 part of X₁ so w₁ maps to (√y, 0, 0) while preserving coord 0!
  let e0_3 : E 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_3 : ‖e0_3‖ = 1 := by
    have hsq : ‖e0_3‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0_3]
    nlinarith [norm_nonneg e0_3]
  let uw₁ : E 3 := ‖w₁‖⁻¹ • w₁
  have huw₁ : ‖uw₁‖ = 1 := by
    have hne : ‖w₁‖ ≠ 0 := by rw [hw₁_norm]; exact hw₁_pos.ne'
    simp [uw₁, norm_smul, inv_mul_cancel₀ hne]
  let W₂ : E 3 ≃ₗᵢ[ℝ] E 3 := unitToUnit uw₁ e0_3 huw₁ he0_3
  let V₂ : E4 ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv :=
        { toFun := fun z => joinJK hjk13 ((splitJK hjk13 z).1, W₂ (splitJK hjk13 z).2)
          invFun := fun z => joinJK hjk13 ((splitJK hjk13 z).1, W₂.symm (splitJK hjk13 z).2)
          map_add' := fun a b => by
            have h1 : splitJK hjk13 (a + b) = ((splitJK hjk13 a).1 + (splitJK hjk13 b).1,
                (splitJK hjk13 a).2 + (splitJK hjk13 b).2) := by
              apply Prod.ext <;> (ext r; rfl)
            rw [h1, map_add, joinJK_add]
          map_smul' := fun c a => by
            have h1 : splitJK hjk13 (c • a) = (c • (splitJK hjk13 a).1, c • (splitJK hjk13 a).2) := by
              apply Prod.ext <;> (apply PiLp.ext; intro r; rfl)
            rw [h1, map_smul, joinJK_smul]; rfl
          left_inv := fun a => by dsimp only; rw [splitJK_joinJK, W₂.symm_apply_apply, joinJK_splitJK]
          right_inv := fun a => by dsimp only; rw [splitJK_joinJK, W₂.apply_symm_apply, joinJK_splitJK] }
      norm_map' := fun a => by
        have hsq : ‖joinJK hjk13 ((splitJK hjk13 a).1, W₂ (splitJK hjk13 a).2)‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [norm_sq_joinJK, W₂.norm_map, ← norm_sq_joinJK hjk13, joinJK_splitJK]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let X₂ := rotateConfig X₁ V₂
  have hX₂_TB : X₂.TranslationBounded := rotateConfig_translationBounded V₂ hX₁_TB
  have hX₂_Gap : Config.UnitGap X₂ := rotateConfig_fourierGap V₂ hX₁_Gap
  have hX₂_Sp : AnnularSpaced X₂ := rotateConfig_annularSpaced V₂ hX₁_Sp
  have hX₂_0 : ∃ i : X₂.Site, X₂.pos i = 0 := by
    rcases hX₁_0 with ⟨i, hi⟩; exact ⟨i, by change V₂ (X₁.pos i) = 0; rw [hi, map_zero]⟩
  apply rigid_of_rotate (V := V₂)
  -- Step 3 (Section 5, j = 2): Lattice generated by b₂ = ![(k, 0), (p k, √y)] in E 2!
  have hjk22 : 2 + 2 = 4 := rfl
  let b₂ : Fin 2 → E 2 := ![WithLp.toLp 2 ![k, 0], WithLp.toLp 2 ![p * k, Real.sqrt y]]
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hb₂_ind : LinearIndependent ℝ b₂ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun z : E 2 => z 0) hg
    have h1 := congrArg (fun z : E 2 => z 1) hg
    simp [b₂, Fin.sum_univ_two] at h0 h1
    have hg1 : g 1 = 0 := h1.resolve_right hsqy_pos.ne'
    rw [hg1, zero_mul, add_zero] at h0
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right hk_pos.ne'
    fin_cases i <;> assumption
  have hb₂_sat : ∀ r : Fin 2, X₂.Saturated (joinJK hjk22 (b₂ r, 0)) := by
    intro r
    fin_cases r
    · change X₂.Saturated (joinJK hjk22 (b₂ 0, 0))
      have hfix : joinJK hjk22 (b₂ 0, 0) = V₂ (joinJK hjk13 (b₁ 0, 0)) := by
        have hW0 : W₂ 0 = 0 := map_zero W₂
        change joinJK hjk22 (b₂ 0, 0) = joinJK hjk13 ((splitJK hjk13 (joinJK hjk13 (b₁ 0, 0))).1,
          W₂ (splitJK hjk13 (joinJK hjk13 (b₁ 0, 0))).2)
        rw [splitJK_joinJK, hW0]
        apply PiLp.ext; intro i; fin_cases i <;> simp [joinJK_apply, b₁, b₂]
      rw [hfix, rotateConfig_saturated, V₂.symm_apply_apply]
      exact hb₁_sat 0
    · change X₂.Saturated (joinJK hjk22 (b₂ 1, 0))
      have hW1 : W₂ w₁ = Real.sqrt y • e0_3 := by
        have hw1_eq : w₁ = Real.sqrt y • uw₁ := by
          dsimp only [uw₁, y]
          rw [Real.sqrt_sq (norm_nonneg w₁), smul_smul, mul_inv_cancel₀ (by rw [hw₁_norm]; exact hw₁_pos.ne'), one_smul]
        rw [hw1_eq, map_smul, unitToUnit_apply]
      have hmap : joinJK hjk22 (b₂ 1, 0) = V₂ (joinJK hjk13 (s₁, w₁)) := by
        change joinJK hjk22 (b₂ 1, 0) = joinJK hjk13 ((splitJK hjk13 (joinJK hjk13 (s₁, w₁))).1,
          W₂ (splitJK hjk13 (joinJK hjk13 (s₁, w₁))).2)
        rw [splitJK_joinJK, hW1]
        have hs10 : s₁.ofLp 0 = p * k := by dsimp only [p]; field_simp [hk_pos.ne']
        apply PiLp.ext; intro i; fin_cases i <;>
          simp [joinJK_apply, b₂, e0_3, EuclideanSpace.single, Pi.single_apply, hs10]
      rw [hmap, rotateConfig_saturated, V₂.symm_apply_apply]
      -- Saturation of joinJK (s₁, w₁) = sgn1 • joinJK (s₁_raw, w₁_raw) follows from hsw₁_sat!
      have heq_sgn : joinJK hjk13 (s₁, w₁) = sgn1 • joinJK hjk13 (s₁_raw, w₁_raw) :=
        joinJK_smul hjk13 sgn1 s₁_raw w₁_raw
      rw [heq_sgn]
      rcases hsw₁_sat with ⟨z, hz⟩
      dsimp only [sgn1]
      split_ifs
      · refine ⟨z, fun i => by rw [one_smul]; exact hz i⟩
      · refine ⟨star z, fun i => ?_⟩
        rw [neg_one_smul, inner_neg_left, Complex.ofReal_neg, mul_neg,
          show -(-2 * (Real.pi : ℂ) * Complex.I * (⟪joinJK hjk13 (s₁_raw, w₁_raw), X₁.pos i⟫_ℝ : ℂ)) =
            (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (⟪joinJK hjk13 (s₁_raw, w₁_raw), X₁.pos i⟫_ℝ : ℂ)) by
            simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring,
          Complex.exp_conj, ← Complex.star_def, hz i]
  let δ₂ : ℝ := |(basisMat b₂).det|
  have hδ₂_eq : δ₂ = Real.sqrt (x * y) := by
    have hd : (basisMat b₂).det = k * Real.sqrt y := by
      simp [basisMat, b₂, Matrix.det_fin_two]
    dsimp only [δ₂]
    rw [hd, abs_of_pos (mul_pos hk_pos hsqy_pos), Real.sqrt_mul (by positivity), hsqx]
  have hδ₂_lo : Real.sqrt 3 / 2 ≤ δ₂ := by
    rw [hδ₂_eq]
    have hxy : 3 / 4 ≤ x * y := by nlinarith
    have h1 : Real.sqrt (3 / 4) ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt hxy
    have h2 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hδ₂_hi : δ₂ < 1.075 := by
    rw [hδ₂_eq]; exact j2_delta_lt hx1 hx2 hy_pos.le (by rw [← hD₃_sq]; exact hy_le_D3)
  have hδ₂_pos : 0 < δ₂ := lt_of_lt_of_le (by positivity) hδ₂_lo
  -- Covering radius d₂ = √((y + p²x)(y + (1-p)²x)/(4y)) < √(δ₂/2 - 0.021)
  let d₂Sq : ℝ := (y + p ^ 2 * x) * (y + (1 - p) ^ 2 * x) / (4 * y)
  have hd₂Sq_pos : 0 < d₂Sq := by dsimp only [d₂Sq]; positivity
  let d₂ : ℝ := Real.sqrt d₂Sq
  have hd₂_pos : 0 < d₂ := Real.sqrt_pos.mpr hd₂Sq_pos
  have hd₂_sq_lt : d₂ ^ 2 < δ₂ / 2 - 0.021 := by
    rw [Real.sq_sqrt hd₂Sq_pos.le, hδ₂_eq]
    exact j2_covering_bound hx1 hx2 hy_ge hy_lt hp0 hp1 hp2y_ge1
  have hd₂_lt_sig : d₂ < sigmaConst := by
    have hsq : d₂ ^ 2 < sigmaConst ^ 2 := by
      have hsig : sigmaConst ^ 2 = 3 / 4 := by
        unfold sigmaConst; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith only [hd₂_sq_lt, hδ₂_hi, hsig]
    have hsig_pos : 0 < sigmaConst := by unfold sigmaConst; positivity
    nlinarith only [hsq, hd₂_pos, hsig_pos]
  have hcov₂ : ∀ s : E 2, ∃ m : Fin 2 → ℤ, ‖s - latShift b₂ m‖ ≤ d₂ := by
    intro s
    obtain ⟨m, hm⟩ := parallelogram_covering_radius hk_pos hy_pos s
    refine ⟨m, ?_⟩
    have hsq : ‖s - latShift b₂ m‖ ^ 2 ≤ d₂ ^ 2 := by
      rw [Real.sq_sqrt hd₂Sq_pos.le]; exact hm
    nlinarith only [hsq, norm_nonneg (s - latShift b₂ m), hd₂_pos]
  -- Critical diameter D₂ = √(2 / (π δ₂))
  let D₂ : ℝ := Real.sqrt (2 / (π * δ₂))
  have hD₂_pos : 0 < D₂ := Real.sqrt_pos.mpr (by positivity)
  have hD₂_sq : D₂ ^ 2 = 2 / (π * δ₂) := Real.sq_sqrt (by positivity)
  have hvol₂ : 1 / (2 * |(basisMat b₂).det|) ≤ volume.real (Metric.ball (0 : E 2) (D₂ / 2)) := by
    change 1 / (2 * δ₂) ≤ _
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), div_pow, hD₂_sq]
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    apply le_of_eq; field_simp [hpi, hδ₂_pos.ne']
  have hcond1_2 : D₂ ^ 2 + 9 * d₂ ^ 2 / 4 < 16 / 9 := by
    rw [hD₂_sq]
    have h1 := j2_cond1_lt hδ₂_lo hδ₂_hi.le
    linarith only [h1, hd₂_sq_lt]
  -- Minimum nonzero lattice vector of b₂ has norm ≥ 1 (from UnitGap of X₂!)
  have hb₂_min : ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖latShift b₂ m‖ := by
    intro m hm
    have hnz : latShift b₂ m ≠ 0 := by
      intro h0
      have hlin := Fintype.linearIndependent_iff.mp hb₂_ind (fun r => (m r : ℝ)) h0
      apply hm; ext r; exact Int.cast_eq_zero.mp (hlin r)
    have hnz4 : joinJK hjk22 (latShift b₂ m, 0) ≠ 0 := fun h0 => by
      have h1 := congrArg (fun z => (splitJK hjk22 z).1) h0
      rw [splitJK_joinJK, show (splitJK hjk22 0).1 = 0 by apply PiLp.ext; intro r; rfl] at h1
      exact hnz h1
    have hsupp : joinJK hjk22 (latShift b₂ m, 0) ∈ X₂.fourierSupport := by
      have h0_supp : (0 : E4) ∈ X₂.fourierSupport := by
        intro U hU h0U
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
        let δ₀ := min ρ 1
        have hδ₀_pos : 0 < δ₀ := lt_min hρ one_pos
        let g := bumpAt (0 : E4) (r₁ := δ₀ / 3) (r₂ := δ₀ / 2) (by linarith only [hδ₀_pos]) (by linarith only [hδ₀_pos])
        refine ⟨g, bumpAt_hasCompactSupport 0 _ _,
          (bumpAt_tsupport_subset 0 _ _).trans ((Metric.ball_subset_ball (by linarith [min_le_left ρ 1])).trans hball), ?_⟩
        rw [(hX₂_Gap g (bumpAt_hasCompactSupport 0 _ _)
          ((bumpAt_tsupport_subset 0 _ _).trans (Metric.ball_subset_ball (by linarith [min_le_right ρ 1])))).tsum_eq,
          bumpAt_eq_one 0 _ _ (by rw [dist_self]; linarith only [hδ₀_pos]), mul_one]
        norm_num
      have hlat_eq : joinJK hjk22 (latShift b₂ m, 0) =
          0 + ∑ r : Fin 2, (m r : ℝ) • joinJK hjk22 (b₂ r, 0) := by
        rw [zero_add]
        let ι : E 2 →ₗ[ℝ] E4 :=
          { toFun := fun s => joinJK hjk22 (s, 0)
            map_add' := fun s₁ s₂ => by rw [← joinJK_add, add_zero]
            map_smul' := fun c s => by simp [← joinJK_smul] }
        change ι (∑ r : Fin 2, (m r : ℝ) • b₂ r) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun r _ => map_smul ι (m r : ℝ) (b₂ r)
      rw [hlat_eq]
      exact (fourierSupport_add_of_int (lattice_comb_inner_int hX₂_0 hb₂_sat m) 0).mpr h0_supp
    have hge1 : 1 ≤ ‖joinJK hjk22 (latShift b₂ m, 0)‖ := by
      by_contra hlt; push Not at hlt
      exact ConfigD.notMem_fourierSupport_of_gap hX₂_Gap hnz4 hlt hsupp
    have hsq : ‖joinJK hjk22 (latShift b₂ m, 0)‖ ^ 2 = ‖latShift b₂ m‖ ^ 2 := by
      rw [norm_sq_joinJK, norm_zero, zero_pow two_ne_zero, add_zero]
    nlinarith only [hge1, hsq, norm_nonneg (joinJK hjk22 (latShift b₂ m, 0)), norm_nonneg (latShift b₂ m)]
  -- Reduced basis of Λ₂ for condition (2), splitting δ₂ ≥ 0.93 vs δ₂ ≤ 0.93
  obtain ⟨H₂, hcond2_2, hH₂⟩ := j2_condition2_bound hb₂_ind hb₂_min rfl hδ₂_lo hδ₂_hi hD₂_sq
  obtain ⟨s₂, w₂, _, hw₂_pos, hw₂_le, _, hsw₂_sat⟩ :=
    fiber_descent_step_limit hjk22 (by norm_num) hX₂_TB hX₂_Gap hX₂_Sp hX₂_0 b₂ hb₂_ind hb₂_sat
      hd₂_pos hd₂_lt_sig hcov₂ hD₂_pos hcond1_2 hcond2_2 hH₂ hvol₂
  -- Step 4: Three linearly independent saturated vectors v := ![joinJK(b₂ 0, 0), joinJK(b₂ 1, 0), joinJK(s₂, w₂)]
  -- have Gram determinant = δ₂² ‖w₂‖² ≤ δ₂² D₂² = 2 δ₂ / π < 1! Invoke Input309K_LinesProjection!
  let v : Fin 3 → E4 := ![joinJK hjk22 (b₂ 0, 0), joinJK hjk22 (b₂ 1, 0), joinJK hjk22 (s₂, w₂)]
  have hv_gram : Matrix.det (Matrix.of fun i j : Fin 3 => ⟪v i, v j⟫_ℝ) = δ₂ ^ 2 * ‖w₂‖ ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, inner_joinJK, inner_zero_left, inner_zero_right, add_zero,
      real_inner_self_eq_norm_sq, norm_sq_joinJK, norm_zero, zero_pow two_ne_zero]
    have h00 : ‖b₂ 0‖ ^ 2 = k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [b₂, Real.norm_eq_abs]
    have h11 : ‖b₂ 1‖ ^ 2 = p ^ 2 * k ^ 2 + y := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [b₂, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hy_pos.le]
    have h01 : ⟪b₂ 0, b₂ 1⟫_ℝ = p * k ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b₂]; ring
    have h10 : ⟪b₂ 1, b₂ 0⟫_ℝ = p * k ^ 2 := by rw [real_inner_comm, h01]
    have h02 : ⟪b₂ 0, s₂⟫_ℝ = k * s₂.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b₂]; ring
    have h20 : ⟪s₂, b₂ 0⟫_ℝ = k * s₂.ofLp 0 := by rw [real_inner_comm, h02]
    have h12 : ⟪b₂ 1, s₂⟫_ℝ = p * k * s₂.ofLp 0 + Real.sqrt y * s₂.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b₂]; ring
    have h21 : ⟪s₂, b₂ 1⟫_ℝ = p * k * s₂.ofLp 0 + Real.sqrt y * s₂.ofLp 1 := by rw [real_inner_comm, h12]
    have hs2_sq : ‖s₂‖ ^ 2 = s₂.ofLp 0 ^ 2 + s₂.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hδ₂_sq : δ₂ ^ 2 = k ^ 2 * y := by
      rw [hδ₂_eq, Real.sq_sqrt (by positivity)]
    rw [h00, h11, h01, h10, h02, h20, h12, h21, hs2_sq, hδ₂_sq]
    have hsqy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    calc
      k ^ 2 * (p ^ 2 * k ^ 2 + y) * (s₂.ofLp 0 ^ 2 + s₂.ofLp 1 ^ 2 + ‖w₂‖ ^ 2) -
        k ^ 2 * (p * k * s₂.ofLp 0 + √y * s₂.ofLp 1) * (p * k * s₂.ofLp 0 + √y * s₂.ofLp 1) -
        p * k ^ 2 * (p * k ^ 2) * (s₂.ofLp 0 ^ 2 + s₂.ofLp 1 ^ 2 + ‖w₂‖ ^ 2) +
        p * k ^ 2 * (p * k * s₂.ofLp 0 + √y * s₂.ofLp 1) * (k * s₂.ofLp 0) +
        k * s₂.ofLp 0 * (p * k ^ 2) * (p * k * s₂.ofLp 0 + √y * s₂.ofLp 1) -
        k * s₂.ofLp 0 * (p ^ 2 * k ^ 2 + y) * (k * s₂.ofLp 0)
        = k ^ 2 * y * ‖w₂‖ ^ 2 + k ^ 2 * s₂.ofLp 1 ^ 2 * (y - √y ^ 2) := by ring
      _ = k ^ 2 * y * ‖w₂‖ ^ 2 := by rw [hsqy2]; ring
  have hv_ind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 : g 2 • w₂ = 0 := by
      have hEq := congrArg (fun z => (splitJK hjk22 z).2) hg
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hEq
      have hsp : (splitJK hjk22 (g 0 • joinJK hjk22 (b₂ 0, 0) + g 1 • joinJK hjk22 (b₂ 1, 0) +
          g 2 • joinJK hjk22 (s₂, w₂))).2 = g 2 • w₂ := by
        apply PiLp.ext; intro r; fin_cases r <;> simp [splitJK, joinJK_apply]
      rw [hsp, show (splitJK hjk22 0).2 = 0 by apply PiLp.ext; intro r; rfl] at hEq
      exact hEq
    have hg2 : g 2 = 0 := (smul_eq_zero.mp h2).resolve_right (norm_pos_iff.mp hw₂_pos)
    have h01 : g 0 • b₂ 0 + g 1 • b₂ 1 = 0 := by
      have hEq := congrArg (fun z => (splitJK hjk22 z).1) hg
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hg2, zero_smul, add_zero] at hEq
      have hsp : (splitJK hjk22 (g 0 • joinJK hjk22 (b₂ 0, 0) + g 1 • joinJK hjk22 (b₂ 1, 0))).1 =
          g 0 • b₂ 0 + g 1 • b₂ 1 := by
        apply PiLp.ext; intro r; fin_cases r <;> simp [splitJK, joinJK_apply]
      rw [hsp, show (splitJK hjk22 0).1 = 0 by apply PiLp.ext; intro r; rfl] at hEq
      exact hEq
    have hlin := Fintype.linearIndependent_iff.mp hb₂_ind ![g 0, g 1] (by simpa [Fin.sum_univ_two] using h01)
    fin_cases i
    · exact hlin 0
    · exact hlin 1
    · exact hg2
  have hv_covol : Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 3 => ⟪v i, v j⟫_ℝ)) ≤ 1 := by
    rw [hv_gram]
    have hle : δ₂ ^ 2 * ‖w₂‖ ^ 2 ≤ 2 * δ₂ / π := by
      have h1 : ‖w₂‖ ^ 2 ≤ D₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₂_le 2
      have h2 : δ₂ ^ 2 * D₂ ^ 2 = 2 * δ₂ / π := by
        rw [hD₂_sq]; field_simp [Real.pi_pos.ne', hδ₂_pos.ne']
      nlinarith only [h1, h2, sq_nonneg δ₂]
    exact (Real.sqrt_le_sqrt hle).trans (j2_final_covol_lt_one hδ₂_hi.le).le
  have hv_proj : ProjectedToDualLattice X₂ v := by
    refine ⟨hv_ind, hv_covol, 0, fun i r => ?_⟩
    rw [sub_zero, real_inner_comm]
    fin_cases r
    · exact saturated_inner_int hX₂_0 (hb₂_sat 0) i
    · exact saturated_inner_int hX₂_0 (hb₂_sat 1) i
    · exact saturated_inner_int hX₂_0 hsw₂_sat i
  exact hK X₂ v hX₂_TB hX₂_Gap hv_proj

end AnnularFourierD4.Projections
