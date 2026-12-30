-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.BoxInterp
import CheckerboardWeights.Sec2Bump
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 1: Finite PSD Matrix Criterion (Theorem 1 + Example + Clique Obstruction)

Proves:
- `section1_accepted_example_proof` (unconditional)
- `section1_clique_obstruction_proof` (unconditional)
- `theorem1_proof` (conditional on the four typed companion inputs `AGInput`, `GInput`, `HInput`, `MInput`;
  all arguments of the paper itself including box interpolation `h ≤ 2/N`, uniform frequency mass bound on `B_{√2}`,
  uniform positive lower bound on `P(σ)` via `k → ∞` diagonalization, distributional support limit,
  and finite-family bad-cube discrepancy exhaustion are proved in full here).
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter FourierTransform SchwartzMap
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

/-! ## Part 1: Unconditional Accepted Example (`section1_accepted_example_proof`) -/

private lemma two_mul_inner_mem_int_of_mem_shellU {u v : E4} (hu : u ∈ shellU) (hv : v ∈ shellU) :
    ∃ k : ℤ, 2 * ⟪u, v⟫_ℝ = (k : ℝ) := by
  have hmem : ∀ w ∈ shellU, (∃ i s, w = signedAxisVec i s) ∨ (∃ ε, w = halfSignVec ε) := by
    intro w hw
    rw [shellU_eq_union, Finset.mem_union] at hw
    rcases hw with hw | hw
    · left
      rw [shellAxes, Finset.mem_image] at hw
      obtain ⟨⟨i, s⟩, _, rfl⟩ := hw
      exact ⟨i, s, rfl⟩
    · right
      rw [shellHalfSigns, Finset.mem_image] at hw
      obtain ⟨ε, _, rfl⟩ := hw
      exact ⟨ε, rfl⟩
  have hbs : ∀ b : Bool, ∃ z : ℤ, boolSign b = (z : ℝ) := by
    intro b; cases b
    · exact ⟨-1, by simp [boolSign]⟩
    · exact ⟨1, by simp [boolSign]⟩
  rcases hmem u hu with ⟨i, s, rfl⟩ | ⟨ε, rfl⟩
  · rcases hmem v hv with ⟨j, t, rfl⟩ | ⟨δ, rfl⟩
    · rw [inner_signedAxisVec]
      simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis, PiLp.toLp_apply]
      obtain ⟨z1, hz1⟩ := hbs s
      obtain ⟨z2, hz2⟩ := hbs t
      by_cases hij : j = i
      · subst hij
        refine ⟨2 * z1 * z2, ?_⟩
        simp [hz1, hz2]; ring
      · exact ⟨0, by simp [hij]⟩
    · rw [inner_halfSignVec]
      simp only [signedAxisVec, PiLp.smul_apply, smul_eq_mul, stdBasis, PiLp.toLp_apply]
      obtain ⟨z1, hz1⟩ := hbs s
      obtain ⟨z2, hz2⟩ := hbs (δ i)
      refine ⟨z1 * z2, ?_⟩
      have hsum : (∑ k : Fin 4, boolSign (δ k) * (boolSign s * if k = i then (1 : ℝ) else 0)) =
          boolSign s * boolSign (δ i) := by
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, hz1, hz2]
      push_cast; ring
  · rcases hmem v hv with ⟨j, t, rfl⟩ | ⟨δ, rfl⟩
    · rw [inner_signedAxisVec]
      simp only [halfSignVec, PiLp.toLp_apply]
      obtain ⟨z1, hz1⟩ := hbs (ε j)
      obtain ⟨z2, hz2⟩ := hbs t
      refine ⟨z1 * z2, ?_⟩
      rw [hz1, hz2]; push_cast; ring
    · rw [inner_halfSignVec]
      simp only [halfSignVec, PiLp.toLp_apply]
      have hterm : ∀ k : Fin 4, ∃ z : ℤ, boolSign (ε k) * boolSign (δ k) = (z : ℝ) ∧ Odd z := by
        intro k
        cases ε k <;> cases δ k
        · exact ⟨1, by simp [boolSign], ⟨0, by omega⟩⟩
        · exact ⟨-1, by simp [boolSign], ⟨-1, by omega⟩⟩
        · exact ⟨-1, by simp [boolSign], ⟨-1, by omega⟩⟩
        · exact ⟨1, by simp [boolSign], ⟨0, by omega⟩⟩
      choose z hz hodd using hterm
      have heven : Even (∑ k : Fin 4, z k) := by
        rw [Fin.sum_univ_four]
        rcases hodd 0 with ⟨a0, ha0⟩
        rcases hodd 1 with ⟨a1, ha1⟩
        rcases hodd 2 with ⟨a2, ha2⟩
        rcases hodd 3 with ⟨a3, ha3⟩
        exact ⟨a0 + a1 + a2 + a3 + 2, by omega⟩
      rcases heven with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hsum : (∑ k : Fin 4, boolSign (δ k) * (boolSign (ε k) / 2)) =
          ((∑ k : Fin 4, z k : ℤ) : ℝ) / 2 := by
        rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hz k]; ring
      rw [hsum, hm]
      push_cast; ring

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    have hst : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at this
    linarith
  rw [h1]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (t / 2)), sq_abs (t / 2), abs_nonneg (Real.sin (t / 2)),
      abs_nonneg (t / 2)]
  nlinarith

private lemma shellM_mem_shellU {u : E4} (hu : u ∈ shellU) : shellM u = -(1 / 3 : ℝ) := by
  rw [shellM_eq_neg_one_third_iff]
  refine ⟨mem_dualD4_of_mem_shellU hu, ?_⟩
  intro huD
  obtain ⟨z, hz, heven⟩ := huD
  have hnorm : ‖u‖ ^ 2 = 1 := by rw [norm_eq_one_of_mem_shellU hu]; norm_num
  rw [norm_sq_E4] at hnorm
  have hsum : ∑ i : Fin 4, (z i) ^ 2 = 1 := by
    have h1 : ((∑ i : Fin 4, (z i) ^ 2 : ℤ) : ℝ) = 1 := by
      rw [Int.cast_sum]
      simpa [hz] using hnorm
    exact_mod_cast h1
  have hpar : Even (∑ i : Fin 4, (z i) ^ 2) := by
    have hdiff : Even ((∑ i : Fin 4, (z i) ^ 2) - (∑ i : Fin 4, z i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.even_sum _ fun i _ => ?_
      rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
      · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
    rcases heven with ⟨a, ha⟩
    rcases hdiff with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  rw [hsum] at hpar
  rcases hpar with ⟨k, hk⟩
  omega

private lemma shellM_quad_upper_bound {u : E4} (hu : u ∈ shellU) (x : E4) :
    shellM x ≤ -(1 / 3 : ℝ) + 2 * Real.pi ^ 2 * dist x u ^ 2 := by
  have hsub : shellM x - shellM u ≤ 2 * Real.pi ^ 2 * ‖x - u‖ ^ 2 := by
    unfold shellM
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ v ∈ shellU,
        Real.cos (2 * Real.pi * ⟪x, v⟫_ℝ) - Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) ≤
          2 * Real.pi ^ 2 * ‖x - u‖ ^ 2 := by
      intro v hv
      have hdecomp : ⟪x, v⟫_ℝ = ⟪u, v⟫_ℝ + ⟪x - u, v⟫_ℝ := by
        rw [inner_sub_left]; ring
      rw [hdecomp, mul_add, Real.cos_add]
      obtain ⟨k, hk⟩ := two_mul_inner_mem_int_of_mem_shellU hu hv
      have hsin0 : Real.sin (2 * Real.pi * ⟪u, v⟫_ℝ) = 0 := by
        have harg : 2 * Real.pi * ⟪u, v⟫_ℝ = (k : ℝ) * Real.pi := by
          rw [← hk]; ring
        rw [harg]
        exact Real.sin_int_mul_pi k
      rw [hsin0, zero_mul, sub_zero]
      have hfactor : Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) * Real.cos (2 * Real.pi * ⟪x - u, v⟫_ℝ) -
          Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) =
          -Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) * (1 - Real.cos (2 * Real.pi * ⟪x - u, v⟫_ℝ)) := by
        ring
      rw [hfactor]
      have h1mc_nn : 0 ≤ 1 - Real.cos (2 * Real.pi * ⟪x - u, v⟫_ℝ) := by
        linarith [Real.cos_le_one (2 * Real.pi * ⟪x - u, v⟫_ℝ)]
      have hcos_le : -Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) ≤ 1 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪u, v⟫_ℝ)]
      have hcs : |⟪x - u, v⟫_ℝ| ≤ ‖x - u‖ := by
        calc |⟪x - u, v⟫_ℝ| ≤ ‖x - u‖ * ‖v‖ := abs_real_inner_le_norm (x - u) v
          _ = ‖x - u‖ := by rw [norm_eq_one_of_mem_shellU hv, mul_one]
      have hsq : (2 * Real.pi * ⟪x - u, v⟫_ℝ) ^ 2 ≤ 4 * Real.pi ^ 2 * ‖x - u‖ ^ 2 := by
        have hinner_sq : ⟪x - u, v⟫_ℝ ^ 2 ≤ ‖x - u‖ ^ 2 := by
          nlinarith [sq_abs (⟪x - u, v⟫_ℝ), abs_nonneg (⟪x - u, v⟫_ℝ), norm_nonneg (x - u)]
        nlinarith [sq_nonneg Real.pi]
      calc -Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ) * (1 - Real.cos (2 * Real.pi * ⟪x - u, v⟫_ℝ))
          ≤ 1 * (1 - Real.cos (2 * Real.pi * ⟪x - u, v⟫_ℝ)) :=
            mul_le_mul_of_nonneg_right hcos_le h1mc_nn
        _ ≤ (2 * Real.pi * ⟪x - u, v⟫_ℝ) ^ 2 / 2 := by
            rw [one_mul]; exact one_sub_cos_le_half_sq _
        _ ≤ 2 * Real.pi ^ 2 * ‖x - u‖ ^ 2 := by linarith
    calc (1 / 24 : ℝ) * ∑ v ∈ shellU,
            (Real.cos (2 * Real.pi * ⟪x, v⟫_ℝ) - Real.cos (2 * Real.pi * ⟪u, v⟫_ℝ))
        ≤ (1 / 24 : ℝ) * ∑ _v ∈ shellU, (2 * Real.pi ^ 2 * ‖x - u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 2 * Real.pi ^ 2 * ‖x - u‖ ^ 2 := by
          rw [Finset.sum_const, shellU_card, nsmul_eq_mul]; ring
  rw [shellM_mem_shellU hu, ← dist_eq_norm] at hsub
  linarith

theorem section1_accepted_example_proof (g : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ N₁ : ℕ, 10 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      let C : Finset E4 := (diffVN N).filter (fun d => ∃ u ∈ shellU, dist d (g u) ≤ 4 / (N : ℝ))
      Accepted N C ∧
      ∀ u ∈ shellU, ∀ x : E4, dist x (g u) ≤ 1 / (N : ℝ) → x ∈ E_C N C := by
  refine ⟨520, by omega, fun N hN => ?_⟩
  dsimp only
  set C : Finset E4 := (diffVN N).filter (fun d => ∃ u ∈ shellU, dist d (g u) ≤ 4 / (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNreal : (520 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · refine ⟨by omega, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro h0
      rw [Finset.mem_filter] at h0
      obtain ⟨_, u, hu, hdist⟩ := h0
      have h1 : dist (0 : E4) (g u) = 1 := by
        rw [dist_zero_left, g.norm_map, norm_eq_one_of_mem_shellU hu]
      rw [h1] at hdist
      have h4N : (4 : ℝ) / (N : ℝ) < 1 := by
        rw [div_lt_one hNpos]; linarith
      linarith
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hxdiff, u, hu, hdist⟩ := hx
      refine ⟨?_, -u, neg_mem_shellU hu, ?_⟩
      · rw [diffVN, Finset.mem_image] at hxdiff ⊢
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hxdiff
        rw [Finset.mem_product] at hpq
        exact ⟨(q, p), Finset.mem_product.mpr ⟨hpq.2, hpq.1⟩, by abel⟩
      · rw [map_neg, dist_neg_neg]
        exact hdist
    · let M : Matrix (gridVN N) (gridVN N) ℝ := fun p q => shellM (g.symm ((p : E4) - (q : E4)))
      refine ⟨M, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, ?_⟩
        · ext p q
          change M q p = M p q
          dsimp only [M]
          have hneg : g.symm ((q : E4) - (p : E4)) = -g.symm ((p : E4) - (q : E4)) := by
            rw [← map_neg, neg_sub]
          rw [hneg]
          unfold shellM
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [inner_neg_left, mul_neg, Real.cos_neg]
        · intro v
          have hquad : star v ⬝ᵥ M.mulVec v =
              (1 / 24 : ℝ) * ∑ u ∈ shellU,
                ((∑ p : gridVN N, v p * Real.cos (2 * Real.pi * ⟪g.symm (p : E4), u⟫_ℝ)) ^ 2 +
                 (∑ p : gridVN N, v p * Real.sin (2 * Real.pi * ⟪g.symm (p : E4), u⟫_ℝ)) ^ 2) := by
            simp only [dotProduct, Matrix.mulVec, star_trivial, M, shellM]
            calc ∑ p : gridVN N, v p * ∑ q : gridVN N,
                    ((1 / 24 : ℝ) * ∑ u ∈ shellU,
                      Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ)) * v q
                = (1 / 24 : ℝ) * ∑ u ∈ shellU,
                    ∑ p : gridVN N, ∑ q : gridVN N,
                      v p * v q * Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ) := by
                  have h1 : ∀ p : gridVN N,
                      v p * ∑ q : gridVN N,
                        ((1 / 24 : ℝ) * ∑ u ∈ shellU,
                          Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ)) * v q =
                      (1 / 24 : ℝ) * ∑ u ∈ shellU, ∑ q : gridVN N,
                        v p * v q * Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ) := by
                    intro p
                    rw [Finset.mul_sum]
                    have hq : ∀ q : gridVN N,
                        v p * (((1 / 24 : ℝ) * ∑ u ∈ shellU,
                          Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ)) * v q) =
                        ∑ u ∈ shellU, (1 / 24 : ℝ) * (v p * v q *
                          Real.cos (2 * Real.pi * ⟪g.symm ((p : E4) - (q : E4)), u⟫_ℝ)) := by
                      intro q
                      rw [← Finset.mul_sum, ← Finset.mul_sum]
                      ring
                    simp_rw [hq]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum]
                  simp_rw [h1]
                  rw [← Finset.mul_sum, Finset.sum_comm]
              _ = (1 / 24 : ℝ) * ∑ u ∈ shellU,
                    ((∑ p : gridVN N, v p * Real.cos (2 * Real.pi * ⟪g.symm (p : E4), u⟫_ℝ)) ^ 2 +
                     (∑ p : gridVN N, v p * Real.sin (2 * Real.pi * ⟪g.symm (p : E4), u⟫_ℝ)) ^ 2) := by
                  congr 1
                  refine Finset.sum_congr rfl fun u _ => ?_
                  simp only [sq, Finset.sum_mul_sum]
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [map_sub, inner_sub_left, mul_sub, Real.cos_sub]
                  ring
          rw [hquad]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by positivity)
      · intro p
        simp only [M, sub_self, map_zero, shellM, inner_zero_left, mul_zero, Real.cos_zero,
          Finset.sum_const, shellU_card, nsmul_eq_mul]
        norm_num
      · intro p q
        exact shellM_ge_neg_one_third _
      · intro p q hpq
        rw [Finset.mem_filter] at hpq
        obtain ⟨_, u, hu, hdist⟩ := hpq
        have hdist' : dist (g.symm ((p : E4) - (q : E4))) u ≤ 4 / (N : ℝ) := by
          have := g.symm.dist_map ((p : E4) - (q : E4)) (g u)
          simpa using this.le.trans hdist
        have hbound := shellM_quad_upper_bound hu (g.symm ((p : E4) - (q : E4)))
        have hsq : dist (g.symm ((p : E4) - (q : E4))) u ^ 2 ≤ (4 / (N : ℝ)) ^ 2 := by
          nlinarith [dist_nonneg (x := g.symm ((p : E4) - (q : E4))) (y := u)]
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have h32pi : 32 * Real.pi ^ 2 ≤ (N : ℝ) := by
          have : 32 * Real.pi ^ 2 < 32 * (4 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
          linarith
        have hterm : 2 * Real.pi ^ 2 * (4 / (N : ℝ)) ^ 2 ≤ 1 / (N : ℝ) := by
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
          nlinarith
        have h2 : 2 * Real.pi ^ 2 * dist (g.symm ((p : E4) - (q : E4))) u ^ 2 ≤ 1 / (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hterm
        linarith
  · intro u hu x hx y hy hyC
    have hygt : 4 / (N : ℝ) < dist y (g u) := by
      by_contra hle
      push Not at hle
      exact hyC (Finset.mem_filter.mpr ⟨hy, u, hu, hle⟩)
    have htri : dist y (g u) ≤ dist y x + dist x (g u) := dist_triangle y x (g u)
    rw [dist_comm y x] at htri
    have hsub : (4 : ℝ) / (N : ℝ) - 1 / (N : ℝ) = 3 / (N : ℝ) := by ring
    linarith

/-! ## Part 2: Unconditional Clique Obstruction (`section1_clique_obstruction_proof`) -/

private def tetVert : Fin 4 → E4
  | 0 => 0
  | 1 => stdBasis 0
  | 2 => halfSignVec (fun _ => true)
  | 3 => halfSignVec (fun _ => true) - stdBasis 1

private lemma tetVert_sub_mem_shellU {i j : Fin 4} (hij : i ≠ j) :
    tetVert i - tetVert j ∈ shellU := by
  have hmem_axis : ∀ k s, signedAxisVec k s ∈ shellU := fun k s => by
    rw [shellU_eq_union, Finset.mem_union]
    left
    exact Finset.mem_image.mpr ⟨(k, s), Finset.mem_univ _, rfl⟩
  have hmem_half : ∀ ε, halfSignVec ε ∈ shellU := fun ε => by
    rw [shellU_eq_union, Finset.mem_union]
    right
    exact Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩
  have h10 : tetVert 1 - tetVert 0 ∈ shellU := by
    have : tetVert 1 - tetVert 0 = signedAxisVec 0 true := by
      ext k; fin_cases k <;> simp [tetVert, signedAxisVec, boolSign, stdBasis]
    rw [this]; exact hmem_axis 0 true
  have h20 : tetVert 2 - tetVert 0 ∈ shellU := by
    have : tetVert 2 - tetVert 0 = halfSignVec (fun _ => true) := by simp [tetVert]
    rw [this]; exact hmem_half _
  have h30 : tetVert 3 - tetVert 0 ∈ shellU := by
    have : tetVert 3 - tetVert 0 = halfSignVec ![true, false, true, true] := by
      ext k; fin_cases k <;> norm_num [tetVert, halfSignVec, boolSign, stdBasis]
    rw [this]; exact hmem_half _
  have h21 : tetVert 2 - tetVert 1 ∈ shellU := by
    have : tetVert 2 - tetVert 1 = halfSignVec ![false, true, true, true] := by
      ext k; fin_cases k <;> norm_num [tetVert, halfSignVec, boolSign, stdBasis]
    rw [this]; exact hmem_half _
  have h31 : tetVert 3 - tetVert 1 ∈ shellU := by
    have : tetVert 3 - tetVert 1 = halfSignVec ![false, false, true, true] := by
      ext k; fin_cases k <;> norm_num [tetVert, halfSignVec, boolSign, stdBasis]
    rw [this]; exact hmem_half _
  have h32 : tetVert 3 - tetVert 2 ∈ shellU := by
    have : tetVert 3 - tetVert 2 = signedAxisVec 1 false := by
      ext k; fin_cases k <;> norm_num [tetVert, signedAxisVec, boolSign, stdBasis]
    rw [this]; exact hmem_axis 1 false
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h10 | exact h20 | exact h30 | exact h21 | exact h31 | exact h32
    | (rw [← neg_sub]; exact neg_mem_shellU h10)
    | (rw [← neg_sub]; exact neg_mem_shellU h20)
    | (rw [← neg_sub]; exact neg_mem_shellU h30)
    | (rw [← neg_sub]; exact neg_mem_shellU h21)
    | (rw [← neg_sub]; exact neg_mem_shellU h31)
    | (rw [← neg_sub]; exact neg_mem_shellU h32)

private lemma four_clique_gram_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {u : ι → (ι → ℝ)}
    (hu : ∀ p q : ι, M p q = ∑ α : ι, u p α * u q α)
    (hdiag : ∀ p : ι, M p p = 1)
    (q : Fin 4 → ι) (hoff : ∀ i j : Fin 4, i ≠ j → M (q i) (q j) = -(1 / 3 : ℝ)) :
    ∀ α : ι, u (q 0) α + u (q 1) α + u (q 2) α + u (q 3) α = 0 := by
  have hsum_sq : ∑ α : ι, (u (q 0) α + u (q 1) α + u (q 2) α + u (q 3) α) ^ 2 = 0 := by
    have hexp : ∑ α : ι, (u (q 0) α + u (q 1) α + u (q 2) α + u (q 3) α) ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, M (q i) (q j) := by
      have h1 : ∀ α : ι, (u (q 0) α + u (q 1) α + u (q 2) α + u (q 3) α) ^ 2 =
          ∑ i : Fin 4, ∑ j : Fin 4, u (q i) α * u (q j) α := by
        intro α
        simp only [Fin.sum_univ_four]
        ring
      simp_rw [h1, hu]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hexp]
    simp only [Fin.sum_univ_four, hdiag, hoff 0 1 (by decide), hoff 0 2 (by decide),
      hoff 0 3 (by decide), hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 1 3 (by decide),
      hoff 2 0 (by decide), hoff 2 1 (by decide), hoff 2 3 (by decide),
      hoff 3 0 (by decide), hoff 3 1 (by decide), hoff 3 2 (by decide)]
    norm_num
  intro α
  have hle := Finset.single_le_sum (f := fun β : ι =>
    (u (q 0) β + u (q 1) β + u (q 2) β + u (q 3) β) ^ 2)
    (fun β _ => sq_nonneg _) (Finset.mem_univ α)
  rw [hsum_sq] at hle
  have hsq0 : (u (q 0) α + u (q 1) α + u (q 2) α + u (q 3) α) ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq0

theorem section1_clique_obstruction_proof (ε : ℝ) (hε : 0 < ε) :
    let A : Set E4 := {x : E4 | ∃ u ∈ shellU, dist x u < ε}
    ∃ B : Finset E4, ¬ ∃ M : Matrix B B ℝ,
      M.PosSemidef ∧ (∀ p : B, M p p = 1) ∧
      (∀ p q : B, -(1 / 3 : ℝ) ≤ M p q) ∧
      (∀ p q : B, (p : E4) - (q : E4) ∈ A → M p q = -(1 / 3 : ℝ)) := by
  dsimp only
  set A : Set E4 := {x : E4 | ∃ u ∈ shellU, dist x u < ε}
  let m : ℕ := Nat.floor (1 / ε) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_lt : 1 / (m : ℝ) < ε := by
    have h1 : 1 / ε < (m : ℝ) := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one (1 / ε)
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  let δ : E4 := (1 / (m : ℝ)) • stdBasis 0
  have hδ_norm : ‖δ‖ < ε := by
    rw [norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg (by positivity)]
    exact hm_lt
  let B : Finset E4 :=
    (Finset.range (m + 1)).biUnion fun k =>
      (Finset.univ : Finset (Fin 4)).image fun i => tetVert i + (k : ℝ) • δ
  have hmemB : ∀ (i : Fin 4) (k : ℕ), k ≤ m → tetVert i + (k : ℝ) • δ ∈ B := by
    intro i k hk
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨B, ?_⟩
  rintro ⟨M, hM_psd, hM_diag, _, hM_A⟩
  obtain ⟨u, hu⟩ := posSemidef_gram_vectors hM_psd
  have hshellA : ∀ w ∈ shellU, w ∈ A := fun w hw => ⟨w, hw, by simpa using hε⟩
  have hstep : ∀ k : ℕ, (hk : k < m) →
      ∀ α : B, u ⟨tetVert 0 + ((k + 1 : ℕ) : ℝ) • δ, hmemB 0 (k + 1) (Nat.succ_le_of_lt hk)⟩ α =
        u ⟨tetVert 0 + (k : ℝ) • δ, hmemB 0 k (le_of_lt hk)⟩ α := by
    intro k hk
    let q : Fin 4 → B := fun i => ⟨tetVert i + (k : ℝ) • δ, hmemB i k (le_of_lt hk)⟩
    let q' : Fin 4 → B := fun i =>
      if i = 0 then ⟨tetVert 0 + ((k + 1 : ℕ) : ℝ) • δ, hmemB 0 (k + 1) (Nat.succ_le_of_lt hk)⟩ else q i
    have hq_off : ∀ i j : Fin 4, i ≠ j → M (q i) (q j) = -(1 / 3 : ℝ) := by
      intro i j hij
      apply hM_A
      have hdiff : ((q i : E4) - (q j : E4)) = tetVert i - tetVert j := by
        simp [q]
      rw [hdiff]
      exact hshellA _ (tetVert_sub_mem_shellU hij)
    have hq'_off : ∀ i j : Fin 4, i ≠ j → M (q' i) (q' j) = -(1 / 3 : ℝ) := by
      intro i j hij
      apply hM_A
      by_cases hi : i = 0
      · subst hi
        have hj : j ≠ 0 := hij.symm
        have hdiff : ((q' 0 : E4) - (q' j : E4)) = (tetVert 0 - tetVert j) + δ := by
          simp only [q', q, ↓reduceIte, hj]
          push_cast
          rw [add_smul, one_smul]
          abel
        rw [hdiff]
        refine ⟨tetVert 0 - tetVert j, tetVert_sub_mem_shellU hij, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hδ_norm
      · by_cases hj : j = 0
        · subst hj
          have hdiff : ((q' i : E4) - (q' 0 : E4)) = (tetVert i - tetVert 0) - δ := by
            simp only [q', q, ↓reduceIte, hi]
            push_cast
            rw [add_smul, one_smul]
            abel
          rw [hdiff]
          refine ⟨tetVert i - tetVert 0, tetVert_sub_mem_shellU hij, ?_⟩
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hδ_norm
        · have hdiff : ((q' i : E4) - (q' j : E4)) = tetVert i - tetVert j := by
            simp [q', q, hi, hj]
          rw [hdiff]
          exact hshellA _ (tetVert_sub_mem_shellU hij)
    have hsum1 := four_clique_gram_sum_zero hu hM_diag q hq_off
    have hsum2 := four_clique_gram_sum_zero hu hM_diag q' hq'_off
    intro α
    have h1 := hsum1 α
    have h2 := hsum2 α
    simp only [q', ↓reduceIte, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at h2
    linarith
  have hind : ∀ k : ℕ, (hk : k ≤ m) →
      ∀ α : B, u ⟨tetVert 0 + (k : ℝ) • δ, hmemB 0 k hk⟩ α =
        u ⟨tetVert 0 + ((0 : ℕ) : ℝ) • δ, hmemB 0 0 (Nat.zero_le m)⟩ α := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk α
      rw [hstep k (Nat.lt_of_succ_le hk) α, ih (Nat.le_of_succ_le hk) α]
  let p0 : B := ⟨tetVert 0 + ((0 : ℕ) : ℝ) • δ, hmemB 0 0 (Nat.zero_le m)⟩
  let pm : B := ⟨tetVert 0 + (m : ℝ) • δ, hmemB 0 m le_rfl⟩
  have hM_eq_one : M pm p0 = 1 := by
    rw [hu pm p0]
    have hsame : ∑ α : B, u pm α * u p0 α = ∑ α : B, u p0 α * u p0 α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hind m le_rfl α]
    rw [hsame, ← hu p0 p0, hM_diag p0]
  have hM_eq_neg : M pm p0 = -(1 / 3 : ℝ) := by
    apply hM_A
    have hdiff : ((pm : E4) - (p0 : E4)) = stdBasis 0 := by
      have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
      simp [pm, p0, tetVert, δ, smul_smul, hmul]
    rw [hdiff]
    have h0U : stdBasis 0 ∈ shellU := by
      have : stdBasis 0 = signedAxisVec 0 true := by simp [signedAxisVec, boolSign]
      rw [this, shellU_eq_union, Finset.mem_union]
      left
      exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩
    exact hshellA _ h0U
  linarith

/-! ## Part 3A: Box Interpolation Bound (`0 ≤ h(ξ) ≤ 2/N` on `E_C N C ∩ {‖ξ‖ ≤ √2}`) -/

private lemma prod_one_sub_ge (a : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i : Fin 4, a i ≤ ∏ i : Fin 4, (1 - a i) := by
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  have h00 := h0 0; have h01 := h0 1; have h02 := h0 2; have h03 := h0 3
  have h10 := h1 0; have h11 := h1 1; have h12 := h1 2; have h13 := h1 3
  have p01 : 1 - a 0 - a 1 ≤ (1 - a 0) * (1 - a 1) := by nlinarith
  have p01_nn : 0 ≤ (1 - a 0) * (1 - a 1) := by nlinarith
  have p01_le : (1 - a 0) * (1 - a 1) ≤ 1 := by nlinarith
  have p012 : 1 - a 0 - a 1 - a 2 ≤ (1 - a 0) * (1 - a 1) * (1 - a 2) := by nlinarith
  have p012_le : (1 - a 0) * (1 - a 1) * (1 - a 2) ≤ 1 := by nlinarith
  nlinarith

private lemma tent_sum_eq_one_of_mem_Icc (M : ℕ) (u : ℝ)
    (hlo : -((M : ℤ) : ℝ) ≤ u) (hhi : u ≤ ((M : ℤ) : ℝ)) :
    ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), max (0 : ℝ) (1 - |(b : ℝ) - u|) = 1 := by
  by_cases htop : u = ((M : ℤ) : ℝ)
  · subst htop
    rw [Finset.sum_eq_single (M : ℤ)]
    · simp
    · intro b _ hb
      have hge1 : (1 : ℝ) ≤ |(b : ℝ) - ((M : ℤ) : ℝ)| := by
        have habs : (1 : ℤ) ≤ |b - (M : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hb)
        have hcast : ((1 : ℤ) : ℝ) ≤ ((|b - (M : ℤ)| : ℤ) : ℝ) := by exact_mod_cast habs
        simpa [Int.cast_abs] using hcast
      exact max_eq_left (by linarith)
    · intro hM; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hM
  · have hlt : u < ((M : ℤ) : ℝ) := lt_of_le_of_ne hhi htop
    set m : ℤ := ⌊u⌋
    have hm_le : (m : ℝ) ≤ u := Int.floor_le u
    have hu_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
    have hm_lo : -(M : ℤ) ≤ m := Int.le_floor.mpr (by simpa using hlo)
    have hm1_hi : m + 1 ≤ (M : ℤ) := by
      have : m < (M : ℤ) := Int.floor_lt.mpr (by simpa using hlt)
      omega
    have hm_mem : m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨hm_lo, by omega⟩
    have hm1_mem : m + 1 ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hm1_hi⟩
    have hne : m ≠ m + 1 := by omega
    have hzero : ∀ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), b ∉ ({m, m + 1} : Finset ℤ) →
        max (0 : ℝ) (1 - |(b : ℝ) - u|) = 0 := by
      intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      have hge : (1 : ℝ) ≤ |(b : ℝ) - u| := by
        rcases lt_or_gt_of_ne hb.1 with hblt | hbgt
        · have hb_le : b ≤ m - 1 := by omega
          have : (b : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hb_le
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hb_ge : m + 2 ≤ b := by omega
          have : (m : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hb_ge
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact max_eq_left (by linarith)
    rw [← Finset.sum_subset (Finset.insert_subset hm_mem (Finset.singleton_subset_iff.mpr hm1_mem)) hzero]
    rw [Finset.sum_pair hne]
    have h1 : max (0 : ℝ) (1 - |(m : ℝ) - u|) = 1 - (u - (m : ℝ)) := by
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    have h2 : max (0 : ℝ) (1 - |((m + 1 : ℤ) : ℝ) - u|) = u - (m : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    rw [h1, h2]; ring

private lemma overlap_1d_lower_bound (N : ℕ) (hN : 10 ≤ N) (t : ℝ) (ht : |t| ≤ 2 * (N : ℝ)) :
    1 - (|t| + 1) / ((2 * N ^ 2 + 1 : ℕ) : ℝ) ≤
      (((2 * N ^ 2 + 1 : ℕ) : ℝ)⁻¹) *
        ∑ a ∈ Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2),
          ∑ b ∈ Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2),
            max (0 : ℝ) (1 - |t - (a : ℝ) + (b : ℝ)|) := by
  set M : ℕ := N ^ 2
  set I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hIcard : I.card = 2 * N ^ 2 + 1 := by
    simp only [I, M, Int.card_Icc]
    omega
  set d : ℤ := ⌈|t|⌉
  have hd_nn : 0 ≤ d := Int.ceil_nonneg (abs_nonneg t)
  have hd_le_real : (d : ℝ) < |t| + 1 := Int.ceil_lt_add_one |t|
  have hd_le_M : d ≤ 2 * (M : ℤ) := by
    have h1 : |t| ≤ ((2 * (M : ℤ) : ℤ) : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have : 2 * (N : ℝ) ≤ 2 * ((N : ℝ) ^ 2) := by nlinarith
      push_cast [M]
      linarith
    exact Int.ceil_le.mpr h1
  let good : Finset ℤ :=
    if 0 ≤ t then Finset.Icc (-(M : ℤ) + d) (M : ℤ)
    else Finset.Icc (-(M : ℤ)) ((M : ℤ) - d)
  have hgood_sub : good ⊆ I := by
    intro a ha
    dsimp only [good] at ha
    split_ifs at ha with ht0
    · rw [Finset.mem_Icc] at ha ⊢; omega
    · rw [Finset.mem_Icc] at ha ⊢; omega
  have hgood_card : (good.card : ℝ) = ((2 * N ^ 2 + 1 : ℕ) : ℝ) - (d : ℝ) := by
    dsimp only [good]
    split_ifs with ht0
    · rw [Int.card_Icc]
      have h1 : ((M : ℤ) + 1 - (-(M : ℤ) + d)).toNat =
          (2 * (M : ℤ) + 1 - d).toNat := by congr 1; omega
      rw [h1]
      have hnn : 0 ≤ 2 * (M : ℤ) + 1 - d := by omega
      have hcast : (((2 * (M : ℤ) + 1 - d).toNat : ℤ) : ℝ) = ((2 * (M : ℤ) + 1 - d : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      simp only [Int.cast_natCast] at hcast
      rw [hcast]
      push_cast [M]; ring
    · rw [Int.card_Icc]
      have h1 : ((M : ℤ) - d + 1 - -(M : ℤ)).toNat =
          (2 * (M : ℤ) + 1 - d).toNat := by congr 1; omega
      rw [h1]
      have hnn : 0 ≤ 2 * (M : ℤ) + 1 - d := by omega
      have hcast : (((2 * (M : ℤ) + 1 - d).toNat : ℤ) : ℝ) = ((2 * (M : ℤ) + 1 - d : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      simp only [Int.cast_natCast] at hcast
      rw [hcast]
      push_cast [M]; ring
  have hgood_one : ∀ a ∈ good,
      ∑ b ∈ I, max (0 : ℝ) (1 - |t - (a : ℝ) + (b : ℝ)|) = 1 := by
    intro a ha
    have hre : ∀ b : ℤ, |t - (a : ℝ) + (b : ℝ)| = |(b : ℝ) - ((a : ℝ) - t)| := by
      intro b; congr 1; ring
    simp_rw [hre]
    apply tent_sum_eq_one_of_mem_Icc M ((a : ℝ) - t)
    · dsimp only [good] at ha
      split_ifs at ha with ht0
      · rw [Finset.mem_Icc] at ha
        have ha1 : (-(M : ℤ) + d : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
        have hdt : t ≤ (d : ℝ) := by
          rw [← abs_of_nonneg ht0]; exact Int.le_ceil |t|
        linarith
      · rw [Finset.mem_Icc] at ha
        have ha1 : (-(M : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
        linarith
    · dsimp only [good] at ha
      split_ifs at ha with ht0
      · rw [Finset.mem_Icc] at ha
        have ha2 : (a : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast ha.2
        linarith
      · rw [Finset.mem_Icc] at ha
        have ha2 : (a : ℝ) ≤ ((M : ℤ) - d : ℝ) := by exact_mod_cast ha.2
        have hdt : -t ≤ (d : ℝ) := by
          rw [← abs_of_neg (not_le.mp ht0)]; exact Int.le_ceil |t|
        linarith
  have hsum_ge : (good.card : ℝ) ≤
      ∑ a ∈ I, ∑ b ∈ I, max (0 : ℝ) (1 - |t - (a : ℝ) + (b : ℝ)|) := by
    calc (good.card : ℝ) = ∑ _a ∈ good, (1 : ℝ) := by simp
      _ = ∑ a ∈ good, ∑ b ∈ I, max (0 : ℝ) (1 - |t - (a : ℝ) + (b : ℝ)|) :=
          Finset.sum_congr rfl fun a ha => (hgood_one a ha).symm
      _ ≤ ∑ a ∈ I, ∑ b ∈ I, max (0 : ℝ) (1 - |t - (a : ℝ) + (b : ℝ)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood_sub fun a _ _ =>
            Finset.sum_nonneg fun b _ => le_max_left _ _
  have hKpos : (0 : ℝ) < ((2 * N ^ 2 + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hKpos.le)
  rw [hgood_card] at hmul
  have hlhs : 1 - (|t| + 1) / ((2 * N ^ 2 + 1 : ℕ) : ℝ) ≤
      (((2 * N ^ 2 + 1 : ℕ) : ℝ)⁻¹) * (((2 * N ^ 2 + 1 : ℕ) : ℝ) - (d : ℝ)) := by
    rw [mul_sub, inv_mul_cancel₀ hKpos.ne', inv_mul_eq_div]
    have := div_le_div_of_nonneg_right hd_le_real.le hKpos.le
    linarith
  simpa [I, M] using hlhs.trans hmul

private lemma box_interp_accepted_bound {N : ℕ} {C : Finset E4} (hAcc : Accepted N C) :
    ∃ h : E4 → ℝ, Admissible h ∧
      ∀ ξ ∈ E_C N C, ‖ξ‖ ≤ √2 → h ξ ≤ 2 / (N : ℝ) := by
  obtain ⟨hN10, _, _, _, M, hM_psd, hM_diag, hM_lb, hM_C⟩ := hAcc
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let I : Finset ℤ := Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2)
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => I
  let embed : (Fin 4 → ℤ) → E4 := fun z => WithLp.toLp 2 (fun i => (z i : ℝ) / (N : ℝ))
  have hembed_inj : Function.Injective embed := by
    intro z₁ z₂ h
    ext i
    have hi := congrArg (fun v : E4 => v i) h
    simp only [embed, PiLp.toLp_apply] at hi
    have hcast : (z₁ i : ℝ) = (z₂ i : ℝ) := (div_left_inj₀ hNpos.ne').mp hi
    exact_mod_cast hcast
  have hgrid_eq : gridVN N = box.image embed := rfl
  have hcard_pos : 0 < (gridVN N).card := by
    rw [hgrid_eq, Finset.card_image_of_injective _ hembed_inj]
    have h0 : (fun _ : Fin 4 => (0 : ℤ)) ∈ box := by
      refine Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    exact Finset.card_pos.mpr ⟨_, h0⟩
  have hsep : ∀ p q : gridVN N, p ≠ q →
      ∃ i : Fin 4, (1 : ℝ) ≤ |(N : ℝ) * ((p : E4) i - (q : E4) i)| := by
    intro p q hpq
    have hp : (p : E4) ∈ box.image embed := p.property
    have hq : (q : E4) ∈ box.image embed := q.property
    rw [Finset.mem_image] at hp hq
    obtain ⟨zp, _, hzp⟩ := hp
    obtain ⟨zq, _, hzq⟩ := hq
    have hne : zp ≠ zq := by
      intro heq; apply hpq; apply Subtype.ext; rw [← hzp, ← hzq, heq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, ?_⟩
    have hmul : (N : ℝ) * ((p : E4) i - (q : E4) i) = ((zp i - zq i : ℤ) : ℝ) := by
      rw [← hzp, ← hzq]
      simp only [embed, PiLp.toLp_apply]
      push_cast; field_simp
    rw [hmul]
    have habs : (1 : ℤ) ≤ |zp i - zq i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|zp i - zq i| : ℤ) : ℝ) := by exact_mod_cast habs
    simpa [Int.cast_abs] using hcast
  let w : gridVN N → ℝ := fun _ => 1 / Real.sqrt ((gridVN N).card : ℝ)
  have hw_nn : ∀ p : gridVN N, 0 ≤ w p := fun _ => by positivity
  have hw_norm : ∑ p : gridVN N, (w p) ^ 2 = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hc : ((gridVN N).card : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨_, _, hadm⟩ :=
    box_interp_admissible N hN1 (Subtype.val : gridVN N → E4) hsep w hw_nn hw_norm M
      hM_psd hM_diag hM_lb
  refine ⟨_, hadm, ?_⟩
  intro ξ hξE hξnorm
  set m : ℝ := ∑ p : gridVN N, ∑ q : gridVN N,
    w p * w q * M p q * hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4)))
  set S : ℝ := ((gridVN N).card : ℝ)⁻¹ *
    ∑ p ∈ gridVN N, ∑ q ∈ gridVN N, hatKernel ((N : ℝ) • (ξ - p + q))
  have hm_le : m ≤ (-(1 / 3 : ℝ) + 1 / (N : ℝ)) * S := by
    have hwprod : ∀ p q : gridVN N, w p * w q = ((gridVN N).card : ℝ)⁻¹ := by
      intro p q
      simp only [w, one_div, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hhat_nn : ∀ v : E4, 0 ≤ hatKernel v := fun v =>
      Finset.prod_nonneg fun _ _ => le_max_left _ _
    have h1 : m ≤ ∑ p : gridVN N, ∑ q : gridVN N,
        ((gridVN N).card : ℝ)⁻¹ * (-(1 / 3 : ℝ) + 1 / (N : ℝ)) *
          hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      rw [hwprod p q]
      by_cases hhat : hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) = 0
      · rw [hhat]; simp
      · have hhat_pos : 0 < hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) :=
          lt_of_le_of_ne (hhat_nn _) (Ne.symm hhat)
        have hcoord : ∀ i : Fin 4, |(N : ℝ) * (ξ i - ((p : E4) - (q : E4)) i)| < 1 := by
          intro i
          by_contra hge
          push Not at hge
          have h0 : max (0 : ℝ) (1 - |((N : ℝ) • (ξ - (p : E4) + (q : E4))) i|) = 0 := by
            have heq : ((N : ℝ) • (ξ - (p : E4) + (q : E4))) i =
                (N : ℝ) * (ξ i - ((p : E4) - (q : E4)) i) := by
              simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
            rw [heq]
            exact max_eq_left (by linarith)
          have hprod0 : hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) h0
          exact hhat hprod0
        have hdist_lt : dist ξ ((p : E4) - (q : E4)) < 3 / (N : ℝ) := by
          rw [dist_eq_norm]
          have hsq : ‖ξ - ((p : E4) - (q : E4))‖ ^ 2 < (2 / (N : ℝ)) ^ 2 := by
            rw [norm_sq_E4]
            have hterm : ∀ i : Fin 4, (ξ i - ((p : E4) - (q : E4)) i) ^ 2 < (1 / (N : ℝ)) ^ 2 := by
              intro i
              have hi := hcoord i
              rw [abs_mul, abs_of_pos hNpos] at hi
              have hlt : |ξ i - ((p : E4) - (q : E4)) i| < 1 / (N : ℝ) := by
                rw [lt_div_iff₀ hNpos]; linarith
              have : (ξ i - ((p : E4) - (q : E4)) i) ^ 2 =
                  |ξ i - ((p : E4) - (q : E4)) i| ^ 2 := (sq_abs _).symm
              rw [this]
              nlinarith [abs_nonneg (ξ i - ((p : E4) - (q : E4)) i)]
            calc ∑ i : Fin 4, (ξ i - ((p : E4) - (q : E4)) i) ^ 2
                < ∑ _i : Fin 4, (1 / (N : ℝ)) ^ 2 :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
              _ = (2 / (N : ℝ)) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          have hlt2 : ‖ξ - ((p : E4) - (q : E4))‖ < 2 / (N : ℝ) := by
            have hpos2 : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
            nlinarith [norm_nonneg (ξ - ((p : E4) - (q : E4)))]
          have : 2 / (N : ℝ) < 3 / (N : ℝ) := div_lt_div_of_pos_right (by norm_num) hNpos
          linarith
        have hmemC : (p : E4) - (q : E4) ∈ C := by
          by_contra hnotC
          have hdiff : (p : E4) - (q : E4) ∈ diffVN N :=
            Finset.mem_image.mpr ⟨((p : E4), (q : E4)), Finset.mem_product.mpr ⟨p.2, q.2⟩, rfl⟩
          linarith [hξE _ hdiff hnotC]
        have hMp := hM_C p q hmemC
        have hfac_nn : 0 ≤ ((gridVN N).card : ℝ)⁻¹ *
            hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) := by positivity
        nlinarith
    have h2 : ∑ p : gridVN N, ∑ q : gridVN N,
        ((gridVN N).card : ℝ)⁻¹ * (-(1 / 3 : ℝ) + 1 / (N : ℝ)) *
          hatKernel ((N : ℝ) • (ξ - (p : E4) + (q : E4))) =
        (-(1 / 3 : ℝ) + 1 / (N : ℝ)) * S := by
      simp only [S, Finset.mul_sum]
      rw [← Finset.sum_coe_sort (gridVN N)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_coe_sort (gridVN N)]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    linarith
  -- Factor `S` into a 4-fold product of 1D sums
  have hS_ge : 1 - 2 / (N : ℝ) ≤ S := by
    have hcard_eq : (gridVN N).card = (2 * N ^ 2 + 1) ^ 4 := by
      rw [hgrid_eq, Finset.card_image_of_injective _ hembed_inj]
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp only [I, Int.card_Icc]
      have h1 : (N : ℤ) ^ 2 + 1 - -(N : ℤ) ^ 2 = ((2 * N ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]
    have hS_prod : S = ∏ i : Fin 4,
        ((((2 * N ^ 2 + 1 : ℕ) : ℝ)⁻¹) *
          ∑ a ∈ I, ∑ b ∈ I, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a : ℝ) + (b : ℝ)|)) := by
      have hreidx : ∑ p ∈ gridVN N, ∑ q ∈ gridVN N, hatKernel ((N : ℝ) • (ξ - p + q)) =
          ∑ a ∈ box, ∑ b ∈ box,
            ∏ i : Fin 4, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a i : ℝ) + (b i : ℝ)|) := by
        rw [hgrid_eq, Finset.sum_image (fun x _ y _ h => hembed_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun x _ y _ h => hembed_inj h)]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold hatKernel
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 3
        simp only [embed, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply,
          smul_eq_mul]
        field_simp
      have hfactor_sum :
          ∑ a ∈ box, ∑ b ∈ box,
            ∏ i : Fin 4, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a i : ℝ) + (b i : ℝ)|) =
          ∏ i : Fin 4, ∑ a ∈ I, ∑ b ∈ I,
            max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a : ℝ) + (b : ℝ)|) := by
        have hstep1 : ∀ a : Fin 4 → ℤ,
            ∑ b ∈ box, ∏ i : Fin 4, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a i : ℝ) + (b i : ℝ)|) =
            ∏ i : Fin 4, ∑ b ∈ I, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a i : ℝ) + (b : ℝ)|) := by
          intro a
          exact (Finset.prod_univ_sum (fun _ => I)
            (fun i b => max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a i : ℝ) + (b : ℝ)|))).symm
        simp_rw [hstep1]
        exact (Finset.prod_univ_sum (fun _ => I)
          (fun i a => ∑ b ∈ I, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a : ℝ) + (b : ℝ)|))).symm
      dsimp only [S]
      rw [hcard_eq, Nat.cast_pow, hreidx, hfactor_sum, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [hS_prod]
    let err : Fin 4 → ℝ := fun i => (|(N : ℝ) * ξ i| + 1) / ((2 * N ^ 2 + 1 : ℕ) : ℝ)
    have hξ_coord : ∀ i : Fin 4, |(N : ℝ) * ξ i| ≤ 2 * (N : ℝ) := by
      intro i
      rw [abs_mul, abs_of_pos hNpos]
      have hi : |ξ i| ≤ √2 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le ξ i).trans hξnorm
      have hsq2 : √2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      nlinarith
    have herr_nn : ∀ i, 0 ≤ err i := fun i => by positivity
    have herr_le1 : ∀ i, err i ≤ 1 := by
      intro i
      dsimp only [err]
      rw [div_le_one (by positivity)]
      have hN10r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      have hi := hξ_coord i
      push_cast
      nlinarith
    have hfac_ge : ∀ i : Fin 4, 1 - err i ≤
        (((2 * N ^ 2 + 1 : ℕ) : ℝ)⁻¹) *
          ∑ a ∈ I, ∑ b ∈ I, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a : ℝ) + (b : ℝ)|) := fun i =>
      overlap_1d_lower_bound N hN10 ((N : ℝ) * ξ i) (hξ_coord i)
    have hprod_ge : ∏ i : Fin 4, (1 - err i) ≤
        ∏ i : Fin 4, ((((2 * N ^ 2 + 1 : ℕ) : ℝ)⁻¹) *
          ∑ a ∈ I, ∑ b ∈ I, max (0 : ℝ) (1 - |(N : ℝ) * ξ i - (a : ℝ) + (b : ℝ)|)) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have f0 := hfac_ge 0; have f1 := hfac_ge 1; have f2 := hfac_ge 2; have f3 := hfac_ge 3
      have e0 : 0 ≤ 1 - err 0 := by linarith [herr_le1 0]
      have e1 : 0 ≤ 1 - err 1 := by linarith [herr_le1 1]
      have e2 : 0 ≤ 1 - err 2 := by linarith [herr_le1 2]
      have e3 : 0 ≤ 1 - err 3 := by linarith [herr_le1 3]
      have p01 := mul_le_mul f0 f1 e1 (by linarith)
      have p01_nn : 0 ≤ (1 - err 0) * (1 - err 1) := mul_nonneg e0 e1
      have p012 := mul_le_mul p01 f2 e2 (p01_nn.trans p01)
      have p012_nn : 0 ≤ (1 - err 0) * (1 - err 1) * (1 - err 2) := mul_nonneg p01_nn e2
      exact mul_le_mul p012 f3 e3 (p012_nn.trans p012)
    have hsum_err : ∑ i : Fin 4, err i ≤ 2 / (N : ℝ) := by
      have hcs : (∑ i : Fin 4, |ξ i|) ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
        rw [norm_sq_E4]
        simp only [Fin.sum_univ_four]
        nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), sq_abs (ξ 2), sq_abs (ξ 3),
          sq_nonneg (|ξ 0| - |ξ 1|), sq_nonneg (|ξ 0| - |ξ 2|), sq_nonneg (|ξ 0| - |ξ 3|),
          sq_nonneg (|ξ 1| - |ξ 2|), sq_nonneg (|ξ 1| - |ξ 3|), sq_nonneg (|ξ 2| - |ξ 3|)]
      have hsum_abs : ∑ i : Fin 4, |ξ i| ≤ 3 := by
        have hnorm2 : ‖ξ‖ ^ 2 ≤ 2 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
          nlinarith [norm_nonneg ξ]
        have hnn : 0 ≤ ∑ i : Fin 4, |ξ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        nlinarith
      have hnum : ∑ i : Fin 4, (|(N : ℝ) * ξ i| + 1) ≤ 3 * (N : ℝ) + 4 := by
        rw [Finset.sum_add_distrib]
        simp only [abs_mul, abs_of_pos hNpos, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        norm_num
        nlinarith
      dsimp only [err]
      rw [← Finset.sum_div]
      calc (∑ i : Fin 4, (|(N : ℝ) * ξ i| + 1)) / ((2 * N ^ 2 + 1 : ℕ) : ℝ)
          ≤ (3 * (N : ℝ) + 4) / ((2 * N ^ 2 + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 2 / (N : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hNpos]
            have hN10r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
            push_cast
            nlinarith
    linarith [prod_one_sub_ge err herr_nn herr_le1, hprod_ge]
  have hneg : -(1 / 3 : ℝ) + 1 / (N : ℝ) ≤ 0 := by
    have hN10r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
    have : 1 / (N : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hN10r
    linarith
  have hm_le2 : m ≤ (-(1 / 3 : ℝ) + 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) :=
    hm_le.trans (mul_le_mul_of_nonpos_left hS_ge hneg)
  have hNsq : 0 ≤ 2 / (N : ℝ) ^ 2 := by positivity
  have hexp : (-(1 / 3 : ℝ) + 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) =
      -(1 / 3 : ℝ) + 5 / (3 * (N : ℝ)) - 2 / (N : ℝ) ^ 2 := by ring
  change (1 + 3 * m) / 4 ≤ 2 / (N : ℝ)
  have h53 : 5 / (3 * (N : ℝ)) = (5 / 3 : ℝ) * (1 / (N : ℝ)) := by ring
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  have h1Npos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  linarith

/-! ## Part 3B: Lattice-Ball Summability, Uniform Frequency Mass Bound, and Dual Integrability -/

private def halfLat (z : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (z i : ℝ) / 2)

private lemma mem_ball_halfLat (x : E4) :
    ∃ z : Fin 4 → ℤ, x ∈ Metric.ball (halfLat z) 1 := by
  refine ⟨fun i => ⌊2 * x i⌋, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - halfLat (fun i => ⌊2 * x i⌋)‖ ^ 2 < 1 := by
    rw [norm_sq_E4]
    have hcoord : ∀ i : Fin 4, (x i - (⌊2 * x i⌋ : ℝ) / 2) ^ 2 < 1 / 4 := by
      intro i
      have h1 : (⌊2 * x i⌋ : ℝ) ≤ 2 * x i := Int.floor_le _
      have h2 : 2 * x i < (⌊2 * x i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      nlinarith
    calc ∑ i : Fin 4, ((x - halfLat (fun i => ⌊2 * x i⌋)) i) ^ 2
        = ∑ i : Fin 4, (x i - (⌊2 * x i⌋ : ℝ) / 2) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by simp [halfLat]
      _ < ∑ _i : Fin 4, (1 / 4 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
      _ = 1 := by norm_num
  nlinarith [norm_nonneg (x - halfLat (fun i => ⌊2 * x i⌋))]

private lemma summable_inv_one_add_halfLat_pow_eight :
    Summable (fun z : Fin 4 → ℤ => ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
  have h1d : Summable (fun k : ℤ => ((1 + |(k : ℝ)| / 2) ^ 2)⁻¹) := by
    have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ) / 2) ^ 2)⁻¹) := by
      have hp : Summable (fun n : ℕ => (4 : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹) := by
        have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num)
        have h' : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
          have := (summable_nat_add_iff 1).mpr h
          simpa [one_div, Nat.cast_add, Nat.cast_one] using this
        exact h'.mul_left 4
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hp
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (1 + (n : ℝ) / 2) ^ 2 := by ring_nf; linarith
      nlinarith
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine hnat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have h2d : Summable (fun p : ℤ × ℤ =>
      ((1 + |(p.1 : ℝ)| / 2) ^ 2)⁻¹ * ((1 + |(p.2 : ℝ)| / 2) ^ 2)⁻¹) :=
    Summable.mul_of_nonneg h1d h1d (fun _ => by positivity) (fun _ => by positivity)
  have h4d_prod : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (((1 + |(p.1.1 : ℝ)| / 2) ^ 2)⁻¹ * ((1 + |(p.1.2 : ℝ)| / 2) ^ 2)⁻¹) *
      (((1 + |(p.2.1 : ℝ)| / 2) ^ 2)⁻¹ * ((1 + |(p.2.2 : ℝ)| / 2) ^ 2)⁻¹)) :=
    Summable.mul_of_nonneg h2d h2d (fun _ => by positivity) (fun _ => by positivity)
  let e4 : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun z => ((z 0, z 1), (z 2, z 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
  have h4d : Summable (fun z : Fin 4 → ℤ => ∏ i : Fin 4, ((1 + |(z i : ℝ)| / 2) ^ 2)⁻¹) := by
    have hcomp := h4d_prod.comp_injective e4.injective
    refine hcomp.congr fun z => ?_
    change (((1 + |(z 0 : ℝ)| / 2) ^ 2)⁻¹ * ((1 + |(z 1 : ℝ)| / 2) ^ 2)⁻¹) *
        (((1 + |(z 2 : ℝ)| / 2) ^ 2)⁻¹ * ((1 + |(z 3 : ℝ)| / 2) ^ 2)⁻¹) =
      ∏ i : Fin 4, ((1 + |(z i : ℝ)| / 2) ^ 2)⁻¹
    rw [Fin.prod_univ_four]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) h4d
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  have hcoord : ∀ i : Fin 4, (1 + |(z i : ℝ)| / 2) ^ 2 ≤ (1 + ‖halfLat z‖) ^ 2 := by
    intro i
    have hi : |(z i : ℝ)| / 2 ≤ ‖halfLat z‖ := by
      have h1 := PiLp.norm_apply_le (halfLat z) i
      simpa [halfLat, Real.norm_eq_abs, abs_div] using h1
    nlinarith [abs_nonneg (z i : ℝ), norm_nonneg (halfLat z)]
  calc ∏ i : Fin 4, (1 + |(z i : ℝ)| / 2) ^ 2
      ≤ ∏ _i : Fin 4, (1 + ‖halfLat z‖) ^ 2 := by
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        have c0 := hcoord 0; have c1 := hcoord 1; have c2 := hcoord 2; have c3 := hcoord 3
        have n0 : 0 ≤ (1 + |(z 0 : ℝ)| / 2) ^ 2 := by positivity
        have n1 : 0 ≤ (1 + |(z 1 : ℝ)| / 2) ^ 2 := by positivity
        have n2 : 0 ≤ (1 + |(z 2 : ℝ)| / 2) ^ 2 := by positivity
        have n3 : 0 ≤ (1 + |(z 3 : ℝ)| / 2) ^ 2 := by positivity
        have m0 : 0 ≤ (1 + ‖halfLat z‖) ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul c0 c1 n1 m0) c2 n2 (mul_nonneg m0 m0))
          c3 n3 (mul_nonneg (mul_nonneg m0 m0) m0)
    _ = (1 + ‖halfLat z‖) ^ 8 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma physicalBound_lintegral_inv_pow_eight {σ : Measure E4} {M_loc : ℝ}
    (hM : 0 ≤ M_loc) (hσ : ∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal M_loc) :
    ∫⁻ x : E4, ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ ≤
      ENNReal.ofReal (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
  have hcover : (Set.univ : Set E4) = ⋃ z : Fin 4 → ℤ, Metric.ball (halfLat z) 1 := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact mem_ball_halfLat x
  calc ∫⁻ x : E4, ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ
      = ∫⁻ x in (⋃ z : Fin 4 → ℤ, Metric.ball (halfLat z) 1),
          ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ := by
        rw [← hcover, Measure.restrict_univ]
    _ ≤ ∑' z : Fin 4 → ℤ, ∫⁻ x in Metric.ball (halfLat z) 1,
          ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' z : Fin 4 → ℤ,
          ENNReal.ofReal (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹) * ENNReal.ofReal M_loc := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        calc ∫⁻ x in Metric.ball (halfLat z) 1, ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ
            ≤ ∫⁻ _x in Metric.ball (halfLat z) 1,
                ENNReal.ofReal (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹) ∂σ := by
              refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
              apply ENNReal.ofReal_le_ofReal
              rw [Metric.mem_ball, dist_eq_norm] at hx
              have htri : 1 + ‖halfLat z‖ ≤ 2 * (1 + ‖x‖) := by
                have h1 : ‖halfLat z‖ ≤ ‖x‖ + ‖x - halfLat z‖ := by
                  have h := norm_sub_le x (x - halfLat z)
                  simpa using h
                linarith [norm_nonneg x]
              have hpow : (1 + ‖halfLat z‖) ^ 8 ≤ 256 * (1 + ‖x‖) ^ 8 := by
                calc (1 + ‖halfLat z‖) ^ 8 ≤ (2 * (1 + ‖x‖)) ^ 8 :=
                      pow_le_pow_left₀ (by positivity) htri 8
                  _ = 256 * (1 + ‖x‖) ^ 8 := by ring
              rw [inv_le_iff_one_le_mul₀ (by positivity)]
              have h1 := mul_le_mul_of_nonneg_right hpow
                (inv_nonneg.mpr (pow_nonneg (by positivity : 0 ≤ 1 + ‖halfLat z‖) 8))
              have h2 : (1 + ‖halfLat z‖) ^ 8 * ((1 + ‖halfLat z‖) ^ 8)⁻¹ = 1 := by field_simp
              linarith
          _ = ENNReal.ofReal (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹) *
                σ (Metric.ball (halfLat z) 1) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹) * ENNReal.ofReal M_loc :=
              mul_le_mul_of_nonneg_left (hσ (halfLat z)) zero_le
    _ = ENNReal.ofReal (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
        have hterm : ∀ z : Fin 4 → ℤ,
            ENNReal.ofReal (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹) * ENNReal.ofReal M_loc =
            ENNReal.ofReal (256 * M_loc * ((1 + ‖halfLat z‖) ^ 8)⁻¹) := fun z => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity)
          (summable_inv_one_add_halfLat_pow_eight.mul_left (256 * M_loc)), tsum_mul_left]

private lemma integrable_of_decay_eight {E : Type*} [NormedAddCommGroup E]
    {σ : Measure E4} {M_loc C : ℝ} (hM : 0 ≤ M_loc) (hC : 0 ≤ C)
    (hσ : ∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal M_loc)
    {f : E4 → E} (hcont : Continuous f)
    (hdecay : ∀ x : E4, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ 8)⁻¹) :
    Integrable f σ ∧
      ∫ x : E4, ‖f x‖ ∂σ ≤
        C * (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
  have hen : ∀ x : E4, ‖f x‖ₑ = ENNReal.ofReal ‖f x‖ := fun x => by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]; rfl
  have hlin : ∫⁻ x : E4, ‖f x‖ₑ ∂σ ≤
      ENNReal.ofReal (C * (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
    calc ∫⁻ x : E4, ‖f x‖ₑ ∂σ
        ≤ ∫⁻ x : E4, ENNReal.ofReal (C * ((1 + ‖x‖) ^ 8)⁻¹) ∂σ := by
          refine lintegral_mono fun x => ?_
          rw [hen x]
          exact ENNReal.ofReal_le_ofReal (hdecay x)
      _ = ENNReal.ofReal C * ∫⁻ x : E4, ENNReal.ofReal (((1 + ‖x‖) ^ 8)⁻¹) ∂σ := by
          simp_rw [ENNReal.ofReal_mul hC]
          rw [lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal C *
            ENNReal.ofReal (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) :=
          mul_le_mul_of_nonneg_left (physicalBound_lintegral_inv_pow_eight hM hσ) zero_le
      _ = ENNReal.ofReal (C * (256 * M_loc * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
          rw [← ENNReal.ofReal_mul hC]
  have hint : Integrable f σ := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.toReal_ofReal (show 0 ≤ C * (256 * M_loc *
      ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) from
    mul_nonneg hC (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)))]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    hcont.norm.aestronglyMeasurable]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  have hfun : (fun x : E4 => ENNReal.ofReal ‖f x‖) = fun x : E4 => ‖f x‖ₑ :=
    funext fun x => (hen x).symm
  rw [hfun]
  exact hlin

private lemma schwartz_decay_eight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E4, F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ 8)⁻¹ := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C8, hC8⟩ := f.decay' 8 0
  refine ⟨256 * (max C0 0 + max C8 0), by positivity, fun x => ?_⟩
  have hf0 : ‖f x‖ ≤ max C0 0 := by
    have := hC0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hf8 : ‖x‖ ^ 8 * ‖f x‖ ≤ max C8 0 := by
    have := hC8 x
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have h18 : (1 + ‖x‖) ^ 8 ≤ 256 * (1 + ‖x‖ ^ 8) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ 8 ≤ (1 + 1 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ = 256 := by norm_num
        _ ≤ 256 * (1 + ‖x‖ ^ 8) := by nlinarith [pow_nonneg (norm_nonneg x) 8]
    · push_neg at hx
      calc (1 + ‖x‖) ^ 8 ≤ (2 * ‖x‖) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ = 256 * ‖x‖ ^ 8 := by ring
        _ ≤ 256 * (1 + ‖x‖ ^ 8) := by linarith
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖f x‖ * (1 + ‖x‖) ^ 8
      ≤ ‖f x‖ * (256 * (1 + ‖x‖ ^ 8)) := mul_le_mul_of_nonneg_left h18 (norm_nonneg _)
    _ = 256 * (‖f x‖ + ‖x‖ ^ 8 * ‖f x‖) := by ring
    _ ≤ 256 * (max C0 0 + max C8 0) := by linarith

private lemma uniform_freq_mass_bound {M_loc : ℝ} (hM : 0 < M_loc) :
    ∃ M_freq : ℝ, 0 < M_freq ∧
      ∀ σ η : Measure E4, Pair σ η →
        (∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal M_loc) →
        η.real (Metric.ball (0 : E4) √2) ≤ M_freq := by
  let b : ContDiffBump (0 : E4) := ⟨√2, 2, by positivity, by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  let φfun : E4 → ℂ := fun ξ => ((b ξ : ℝ) : ℂ)
  have hφ_supp : HasCompactSupport φfun := by
    refine b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φfun :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(E4, ℂ) := hφ_supp.toSchwartzMap hφ_smooth
  obtain ⟨C, hC_nn, hC_dec⟩ := schwartz_decay_eight (𝓕 φ : 𝓢(E4, ℂ))
  let S_lat : ℝ := ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹
  refine ⟨2 * (C * (256 * M_loc * S_lat)) + 1, by
    have hS_nn : 0 ≤ S_lat := tsum_nonneg fun _ => by positivity
    positivity, ?_⟩
  intro σ η hpair hσ
  obtain ⟨_, hint_η, htrans⟩ := hpair.transform φ
  have hre : (1 / 2 : ℝ) * ∫ ξ : E4, b ξ ∂η = (∫ x : E4, (𝓕 φ : 𝓢(E4, ℂ)) x ∂σ).re := by
    have h1 := congrArg Complex.re htrans
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im, zero_div, zero_mul, sub_zero] at h1
    have h2 : (∫ ξ : E4, φ ξ ∂η).re = ∫ ξ : E4, b ξ ∂η := by
      have hre_int := Complex.reCLM.integral_comp_comm hint_η
      simpa [φ, φfun, HasCompactSupport.toSchwartzMap_toFun] using hre_int.symm
    rw [h2] at h1
    linarith
  have hball_le : η.real (Metric.ball (0 : E4) √2) ≤ ∫ ξ : E4, b ξ ∂η := by
    have hint_b : Integrable (fun ξ : E4 => (b ξ : ℝ)) η := by
      have := Complex.reCLM.integrable_comp hint_η
      simpa [φ, φfun, HasCompactSupport.toSchwartzMap_toFun] using this
    calc η.real (Metric.ball (0 : E4) √2)
        = ∫ ξ in Metric.ball (0 : E4) √2, (1 : ℝ) ∂η := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ξ in Metric.ball (0 : E4) √2, b ξ ∂η := by
          refine setIntegral_mono_on ?_ hint_b.integrableOn measurableSet_ball fun ξ hξ => ?_
          · have hfin : η (Metric.ball (0 : E4) √2) < ∞ := by
              have hle_b : ∀ ξ ∈ Metric.ball (0 : E4) √2, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (b ξ) := by
                intro ξ hξ
                rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)]
                simp
              have hlin_b : ∫⁻ ξ, ENNReal.ofReal (b ξ) ∂η < ∞ := by
                have h2 : ∫⁻ ξ, ‖(b ξ : ℝ)‖ₑ ∂η < ∞ := hint_b.2
                have hfun : (fun ξ : E4 => ENNReal.ofReal (b ξ)) = fun ξ : E4 => ‖(b ξ : ℝ)‖ₑ :=
                  funext fun ξ => (Real.eNorm_eq_ofReal (b.nonneg)).symm
                rwa [hfun]
              calc η (Metric.ball (0 : E4) √2)
                  = ∫⁻ _ξ in Metric.ball (0 : E4) √2, (1 : ℝ≥0∞) ∂η := by
                    rw [setLIntegral_const, one_mul]
                _ ≤ ∫⁻ ξ in Metric.ball (0 : E4) √2, ENNReal.ofReal (b ξ) ∂η :=
                    setLIntegral_mono' measurableSet_ball hle_b
                _ ≤ ∫⁻ ξ, ENNReal.ofReal (b ξ) ∂η := setLIntegral_le_lintegral _ _
                _ < ∞ := hlin_b
            exact integrableOn_const hfin.ne
          · rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ)]
      _ ≤ ∫ ξ : E4, b ξ ∂η :=
          setIntegral_le_integral hint_b (ae_of_all _ fun ξ => b.nonneg)
  have hint_norm := integrable_of_decay_eight hM.le hC_nn hσ (𝓕 φ : 𝓢(E4, ℂ)).continuous hC_dec
  have hre_le : (∫ x : E4, (𝓕 φ : 𝓢(E4, ℂ)) x ∂σ).re ≤
      C * (256 * M_loc * S_lat) := by
    calc (∫ x : E4, (𝓕 φ : 𝓢(E4, ℂ)) x ∂σ).re
        ≤ ‖∫ x : E4, (𝓕 φ : 𝓢(E4, ℂ)) x ∂σ‖ := Complex.re_le_norm _
      _ ≤ ∫ x : E4, ‖(𝓕 φ : 𝓢(E4, ℂ)) x‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ C * (256 * M_loc * S_lat) := hint_norm.2
  linarith

private lemma magic_dual_continuous_and_decay {g : Profiles} (hg : Magic g) :
    Continuous (fun x : E4 => g.dual (‖x‖ ^ 2)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, ‖g.dual (‖x‖ ^ 2)‖ ≤ C * ((1 + ‖x‖) ^ 8)⁻¹ := by
  obtain ⟨f8, _, hf8_dual⟩ := hg.schwartz
  let emb : E4 →ₗᵢ[ℝ] E8 :=
    { toLinearMap :=
        { toFun := fun x => WithLp.toLp 2 (fun i : Fin 8 =>
            if h : i.val < 4 then x ⟨i.val, h⟩ else 0)
          map_add' := fun x y => by
            ext i; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> simp
          map_smul' := fun r x => by
            ext i; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp }
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (fun i : Fin 8 =>
            if h : i.val < 4 then x ⟨i.val, h⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight,
            Fin.sum_univ_four]
          norm_num
        change ‖WithLp.toLp 2 (fun i : Fin 8 =>
          if h : i.val < 4 then x ⟨i.val, h⟩ else 0)‖ = ‖x‖
        nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun i : Fin 8 =>
          if h : i.val < 4 then x ⟨i.val, h⟩ else 0))] }
  have hval : ∀ x : E4, g.dual (‖x‖ ^ 2) = ((𝓕 f8 : 𝓢(E8, ℂ)) (emb x)).re := by
    intro x
    have := hf8_dual (emb x)
    rw [emb.norm_map] at this
    exact (congrArg Complex.re this).symm
  have hcont : Continuous (fun x : E4 => g.dual (‖x‖ ^ 2)) := by
    simp_rw [hval]
    exact Complex.continuous_re.comp ((𝓕 f8 : 𝓢(E8, ℂ)).continuous.comp emb.continuous)
  obtain ⟨C0, hC0⟩ := (𝓕 f8 : 𝓢(E8, ℂ)).decay' 0 0
  obtain ⟨C8, hC8⟩ := (𝓕 f8 : 𝓢(E8, ℂ)).decay' 8 0
  refine ⟨hcont, 256 * (max C0 0 + max C8 0), by positivity, fun x => ?_⟩
  have hle_re : ‖g.dual (‖x‖ ^ 2)‖ ≤ ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ := by
    rw [hval x, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hf0 : ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ ≤ max C0 0 := by
    have := hC0 (emb x)
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hf8 : ‖x‖ ^ 8 * ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ ≤ max C8 0 := by
    have := hC8 (emb x)
    simp only [norm_iteratedFDeriv_zero, emb.norm_map] at this
    exact this.trans (le_max_left _ _)
  have h18 : (1 + ‖x‖) ^ 8 ≤ 256 * (1 + ‖x‖ ^ 8) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ 8 ≤ (1 + 1 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ = 256 := by norm_num
        _ ≤ 256 * (1 + ‖x‖ ^ 8) := by nlinarith [pow_nonneg (norm_nonneg x) 8]
    · push_neg at hx
      calc (1 + ‖x‖) ^ 8 ≤ (2 * ‖x‖) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        _ = 256 * ‖x‖ ^ 8 := by ring
        _ ≤ 256 * (1 + ‖x‖ ^ 8) := by linarith
  refine hle_re.trans ?_
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ * (1 + ‖x‖) ^ 8
      ≤ ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ * (256 * (1 + ‖x‖ ^ 8)) :=
        mul_le_mul_of_nonneg_left h18 (norm_nonneg _)
    _ = 256 * (‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖ + ‖x‖ ^ 8 * ‖(𝓕 f8 : 𝓢(E8, ℂ)) (emb x)‖) := by ring
    _ ≤ 256 * (max C0 0 + max C8 0) := by linarith

/-! ## Part 3C: Window Pair Cost Averaging, Uniform Penalty Positivity, and Theorem 1 Part 1 -/

private lemma rigid_iff_translate (X : Config) (t : E4) :
    (X.translate t).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, hg⟩
    refine ⟨g.trans (IsometryEquiv.addRight (-t)), e, fun i => ?_⟩
    have hi : X.pos i + t = g (e i : E4) := hg i
    change X.pos i = g (e i : E4) + -t
    rw [← hi, add_neg_cancel_right]
  · rintro ⟨g, e, hg⟩
    refine ⟨g.trans (IsometryEquiv.addRight t), e, fun i => ?_⟩
    change X.pos i + t = g (e i : E4) + t
    rw [hg i]

private lemma translate_unitGap {X : Config} (hX : X.UnitGap) (t : E4) :
    (X.translate t).UnitGap := by
  intro f hcs hsupp
  let ft_fun : E4 → ℂ := fun ξ => Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) * f ξ
  have hft_supp : HasCompactSupport ft_fun := hcs.mul_left
  have hft_smooth : ContDiff ℝ (⊤ : ℕ∞) ft_fun := by
    have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 =>
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ))) := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => (⟪t, ξ⟫_ℝ : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (innerSL ℝ t).contDiff
      exact Complex.contDiff_exp.comp (contDiff_const.mul hlin)
    exact hexp.mul (f.smooth ⊤)
  let ft : 𝓢(E4, ℂ) := hft_supp.toSchwartzMap hft_smooth
  have hft_tsupp : tsupport (⇑ft) ⊆ Metric.ball (0 : E4) 1 := by
    refine (tsupport_mul_subset_right (f := fun ξ =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ))) (g := ⇑f)).trans hsupp
  have hft0 : ft 0 = f 0 := by
    simp [ft, ft_fun, HasCompactSupport.toSchwartzMap_toFun]
  have hft_fourier : ∀ x : E4, (𝓕 ft : 𝓢(E4, ℂ)) x = (𝓕 f : 𝓢(E4, ℂ)) (x + t) := by
    intro x
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [ft, ft_fun, HasCompactSupport.toSchwartzMap_toFun, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, inner_add_right]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    rw [real_inner_comm t ξ]
    ring
  have hsum := hX ft hft_supp hft_tsupp
  rw [hft0] at hsum
  simpa [Config.translate, hft_fourier] using hsum

private lemma window_pair_cost_exists {g : Profiles} (hg : Magic g)
    {X : Config} (hHD : X.HalfDensity) {σ η : Measure E4} (hlim : ExactGapPairLimit X σ η)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∃ c : E4, windowPairCost g X c k ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) k) * penalty g σ + ε := by
  obtain ⟨R, hR_top, hVague⟩ := hlim.realization
  obtain ⟨hdual_cont, C_d, hCd_nn, hCd_dec⟩ := magic_dual_continuous_and_decay hg
  obtain ⟨M_loc, hσ_bd⟩ := hlim.pair.bd
  have hM_nn : 0 ≤ max M_loc 0 := le_max_right _ _
  have hσ_bd' : ∀ y : E4, σ (Metric.ball y 1) ≤ ENNReal.ofReal (max M_loc 0) := fun y =>
    (hσ_bd y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hint_dual : Integrable (fun x : E4 => g.dual (‖x‖ ^ 2)) σ :=
    (integrable_of_decay_eight hM_nn hCd_nn hσ_bd' hdual_cont hCd_dec).1
  let χ : ContDiffBump (0 : E4) := ⟨2 * k, 2 * k + 1, by positivity, by linarith⟩
  let f : E4 → ℝ := fun x => χ x * g.dual (‖x‖ ^ 2)
  have hf_cont : Continuous f := χ.continuous.mul hdual_cont
  have hf_supp : HasCompactSupport f := χ.hasCompactSupport.mul_right
  have hf_le_dual : ∀ x : E4, f x ≤ g.dual (‖x‖ ^ 2) := fun x => by
    dsimp [f]
    have hnn := hg.dual_sign (‖x‖ ^ 2) (sq_nonneg _)
    nlinarith [χ.le_one (x := x)]
  have hf_int_le : ∫ x : E4, f x ∂σ ≤ ∫ x : E4, g.dual (‖x‖ ^ 2) ∂σ := by
    haveI := hlim.localMass
    have hint_f : Integrable f σ := hf_cont.integrable_of_hasCompactSupport hf_supp
    exact integral_mono hint_f hint_dual hf_le_dual
  have hvol_ball : ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball (0 : E4) r) = r ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
    intro r hr
    have h1 := Measure.addHaar_ball (μ := volume) (x := (0 : E4)) hr.le
    rw [Measure.real, h1, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : E4) 1) := by
    rw [Measure.real]
    have hpos : 0 < volume (Metric.ball (0 : E4) 1) := Metric.measure_ball_pos volume 0 one_pos
    have hlt : volume (Metric.ball (0 : E4) 1) < ∞ := measure_ball_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  -- Limit of the upper bound sequence as m → ∞
  have hlim_dens : Tendsto (fun m : ℕ =>
      ((X.window (R m)).card : ℝ) / volume.real (Metric.ball (0 : E4) (R m))) atTop (𝓝 (1 / 2)) :=
    hHD.comp hR_top
  have hlim_ratio : Tendsto (fun m : ℕ =>
      volume.real (Metric.ball (0 : E4) (R m)) / volume.real (Metric.ball (0 : E4) (R m - k)))
      atTop (𝓝 1) := by
    have hev : ∀ᶠ m in atTop,
        volume.real (Metric.ball (0 : E4) (R m)) / volume.real (Metric.ball (0 : E4) (R m - k)) =
        (1 - k / R m)⁻¹ ^ 4 := by
      filter_upwards [hR_top.eventually_gt_atTop k] with m hm
      have hRm : 0 < R m := lt_trans hk hm
      have hRmk : 0 < R m - k := sub_pos.mpr hm
      rw [hvol_ball (R m) hRm, hvol_ball (R m - k) hRmk]
      have hsub : R m - k = R m * (1 - k / R m) := by field_simp
      rw [hsub, mul_pow]
      have hne1 : volume.real (Metric.ball (0 : E4) 1) ≠ 0 := hvol1_pos.ne'
      have hne2 : R m ^ 4 ≠ 0 := pow_ne_zero 4 hRm.ne'
      field_simp
    refine Tendsto.congr' (hev.mono fun m hm => hm.symm) ?_
    have hdiv : Tendsto (fun m : ℕ => k / R m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hR_top
    have h1 : Tendsto (fun m : ℕ => (1 - k / R m)⁻¹ ^ 4) atTop (𝓝 ((1 - 0)⁻¹ ^ 4)) :=
      ((tendsto_const_nhds.sub hdiv).inv₀ (by norm_num)).pow 4
    simpa using h1
  have hlim_vague : Tendsto (fun m : ℕ => (∫ x, f x ∂framePairs X (R m)) - 1)
      atTop (𝓝 ((∫ x, f x ∂σ) - 1)) :=
    (hVague f hf_cont hf_supp).sub tendsto_const_nhds
  have hlim_prod : Tendsto (fun m : ℕ =>
      volume.real (Metric.ball (0 : E4) k) *
      (((X.window (R m)).card : ℝ) / volume.real (Metric.ball (0 : E4) (R m))) *
      (volume.real (Metric.ball (0 : E4) (R m)) / volume.real (Metric.ball (0 : E4) (R m - k))) *
      ((∫ x, f x ∂framePairs X (R m)) - 1))
      atTop (𝓝 (volume.real (Metric.ball (0 : E4) k) * (1 / 2) * 1 * ((∫ x, f x ∂σ) - 1))) := by
    exact (((tendsto_const_nhds.mul hlim_dens).mul hlim_ratio).mul hlim_vague)
  have htarget_lt :
      volume.real (Metric.ball (0 : E4) k) * (1 / 2) * 1 * ((∫ x, f x ∂σ) - 1) <
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) k) * penalty g σ + ε := by
    have hvk_nn : 0 ≤ volume.real (Metric.ball (0 : E4) k) := ENNReal.toReal_nonneg
    dsimp [penalty]
    nlinarith
  have hev_all : ∀ᶠ m in atTop,
      k < R m ∧
      (1 / 4 : ℝ) < ((X.window (R m)).card : ℝ) / volume.real (Metric.ball (0 : E4) (R m)) ∧
      volume.real (Metric.ball (0 : E4) k) *
        (((X.window (R m)).card : ℝ) / volume.real (Metric.ball (0 : E4) (R m))) *
        (volume.real (Metric.ball (0 : E4) (R m)) / volume.real (Metric.ball (0 : E4) (R m - k))) *
        ((∫ x, f x ∂framePairs X (R m)) - 1) <
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) k) * penalty g σ + ε := by
    filter_upwards [hR_top.eventually_gt_atTop k,
      hlim_dens.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
      hlim_prod.eventually (Iio_mem_nhds htarget_lt)] with m h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨m, hRm_gt, hcard_dens, hbound_m⟩ := hev_all.exists
  have hRm_pos : 0 < R m := lt_trans hk hRm_gt
  have hRmk_pos : 0 < R m - k := sub_pos.mpr hRm_gt
  have hvol_Bm_pos : 0 < volume.real (Metric.ball (0 : E4) (R m - k)) := by
    rw [hvol_ball (R m - k) hRmk_pos]; positivity
  have hvol_Rm_pos : 0 < volume.real (Metric.ball (0 : E4) (R m)) := by
    rw [hvol_ball (R m) hRm_pos]; positivity
  have hcard_pos : 0 < (X.window (R m)).card := by
    have : (0 : ℝ) < ((X.window (R m)).card : ℝ) := by
      have := (lt_div_iff₀ hvol_Rm_pos).mp (lt_trans (show (0 : ℝ) < 1 / 4 by norm_num) hcard_dens)
      linarith
    exact_mod_cast this
  -- Compare `∫ c in B(0, R m - k), windowPairCost g X c k` with the framePairs integral
  set Bm : Set E4 := Metric.ball (0 : E4) (R m - k)
  let pairInd (i j : X.Site) (c : E4) : ℝ :=
    (Metric.ball (X.pos i) k ∩ Metric.ball (X.pos j) k).indicator
      (fun _ => g.dual (dist (X.pos i) (X.pos j) ^ 2)) c
  have hcost_eq_on : ∀ c ∈ Bm,
      windowPairCost g X c k =
      ∑ i ∈ X.window (R m), ∑ j ∈ (X.window (R m)).erase i, pairInd i j c := by
    intro c hc
    have hmem_win : ∀ (Y : Config) (r : ℝ) (i : Y.Site), i ∈ Y.window r ↔ ‖Y.pos i‖ < r :=
      fun Y r i => Set.Finite.mem_toFinset (Y.finite r)
    have hsub : (X.translate (-c)).window k ⊆ X.window (R m) := by
      intro i hi
      have hi' : ‖X.pos i + -c‖ < k := (hmem_win (X.translate (-c)) k i).mp hi
      refine (hmem_win X (R m) i).mpr ?_
      rw [Metric.mem_ball, dist_zero_right] at hc
      calc ‖X.pos i‖ = ‖(X.pos i + -c) + c‖ := by abel_nf
        _ ≤ ‖X.pos i + -c‖ + ‖c‖ := norm_add_le _ _
        _ < k + (R m - k) := add_lt_add hi' hc
        _ = R m := by ring
    unfold windowPairCost
    have hmem_iff : ∀ i : X.Site, i ∈ (X.translate (-c)).window k ↔ c ∈ Metric.ball (X.pos i) k := by
      intro i
      refine (hmem_win (X.translate (-c)) k i).trans ?_
      change ‖X.pos i + -c‖ < k ↔ dist c (X.pos i) < k
      rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg]
    calc ∑ i ∈ (X.translate (-c)).window k, ∑ j ∈ ((X.translate (-c)).window k).erase i,
            g.dual (dist (X.pos i) (X.pos j) ^ 2)
        = ∑ i ∈ (X.translate (-c)).window k, ∑ j ∈ ((X.translate (-c)).window k).erase i,
            pairInd i j c := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_of_mem_erase hj
          simp [pairInd, (hmem_iff i).mp hi, (hmem_iff j).mp hj']
      _ = ∑ i ∈ (X.translate (-c)).window k, ∑ j ∈ (X.window (R m)).erase i, pairInd i j c := by
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_subset (Finset.erase_subset_erase i hsub) fun j hj hjnot => ?_
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj_notw : j ∉ (X.translate (-c)).window k := fun h =>
            hjnot (Finset.mem_erase.mpr ⟨hj_ne, h⟩)
          have hnotball : c ∉ Metric.ball (X.pos j) k := mt (hmem_iff j).mpr hj_notw
          simp [pairInd, hnotball]
      _ = ∑ i ∈ X.window (R m), ∑ j ∈ (X.window (R m)).erase i, pairInd i j c := by
          refine Finset.sum_subset hsub fun i _ hinot => ?_
          have hnotball : c ∉ Metric.ball (X.pos i) k := mt (hmem_iff i).mpr hinot
          exact Finset.sum_eq_zero fun j _ => by simp [pairInd, hnotball]
  have hint_pair : ∀ i j : X.Site, IntegrableOn (pairInd i j) Bm volume := by
    intro i j
    refine (integrableOn_const measure_ball_lt_top.ne).indicator
      (measurableSet_ball.inter measurableSet_ball)
  have hint_fsum : ∀ {α : Type} (s : Finset α) (F : α → E4 → ℝ),
      (∀ a ∈ s, IntegrableOn (F a) Bm volume) →
      IntegrableOn (fun c => ∑ a ∈ s, F a c) Bm volume := by
    intro α s F hF
    induction s using Finset.cons_induction with
    | empty => simpa using integrableOn_zero
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hF a (Finset.mem_cons_self _ _)).add
        (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))
  have hint_sum_eq : ∀ {α : Type} (s : Finset α) (F : α → E4 → ℝ),
      (∀ a ∈ s, IntegrableOn (F a) Bm volume) →
      ∫ c in Bm, (∑ a ∈ s, F a c) = ∑ a ∈ s, ∫ c in Bm, F a c := by
    intro α s F hF
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      have h1 : IntegrableOn (fun c => ∑ b ∈ s', F b c) Bm volume :=
        hint_fsum s' F fun b hb => hF b (Finset.mem_cons_of_mem hb)
      rw [integral_add (hF a (Finset.mem_cons_self _ _)) h1,
        ih fun b hb => hF b (Finset.mem_cons_of_mem hb)]
  have hint_cost : IntegrableOn (fun c => windowPairCost g X c k) Bm volume := by
    have hsum_int : IntegrableOn
        (fun c => ∑ i ∈ X.window (R m), ∑ j ∈ (X.window (R m)).erase i, pairInd i j c)
        Bm volume :=
      hint_fsum _ _ fun i _ => hint_fsum _ _ fun j _ => hint_pair i j
    exact hsum_int.congr_fun (fun c hc => (hcost_eq_on c hc).symm) measurableSet_ball
  have hint_le : ∫ c in Bm, windowPairCost g X c k ≤
      volume.real (Metric.ball (0 : E4) k) *
        (((X.window (R m)).card : ℝ) * ((∫ x, f x ∂framePairs X (R m)) - 1)) := by
    rw [setIntegral_congr_fun measurableSet_ball hcost_eq_on]
    rw [hint_sum_eq _ _ fun i _ => hint_fsum _ _ fun j _ => hint_pair i j]
    have hsum_int :
        ∑ i ∈ X.window (R m), ∫ c in Bm, ∑ j ∈ (X.window (R m)).erase i, pairInd i j c ≤
        volume.real (Metric.ball (0 : E4) k) *
          ∑ i ∈ X.window (R m), ∑ j ∈ (X.window (R m)).erase i, f (X.pos j - X.pos i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hint_sum_eq _ _ fun j _ => hint_pair i j, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hind_int : ∫ c in Bm, pairInd i j c =
          volume.real (Bm ∩ (Metric.ball (X.pos i) k ∩ Metric.ball (X.pos j) k)) *
            g.dual (dist (X.pos i) (X.pos j) ^ 2) := by
        simp only [pairInd]
        rw [setIntegral_indicator (measurableSet_ball.inter measurableSet_ball),
          setIntegral_const, smul_eq_mul, Set.inter_comm]
      rw [hind_int]
      by_cases hne : (Bm ∩ (Metric.ball (X.pos i) k ∩ Metric.ball (X.pos j) k)).Nonempty
      · obtain ⟨c, _, hci, hcj⟩ := hne
        have hdist_lt : dist (X.pos i) (X.pos j) < 2 * k := by
          rw [Metric.mem_ball] at hci hcj
          calc dist (X.pos i) (X.pos j) ≤ dist (X.pos i) c + dist c (X.pos j) :=
                dist_triangle _ _ _
            _ = dist c (X.pos i) + dist c (X.pos j) := by rw [dist_comm (X.pos i) c]
            _ < k + k := add_lt_add hci hcj
            _ = 2 * k := by ring
        have hfeq : f (X.pos j - X.pos i) = g.dual (dist (X.pos i) (X.pos j) ^ 2) := by
          dsimp [f]
          have hmem : X.pos j - X.pos i ∈ Metric.closedBall (0 : E4) (2 * k) := by
            rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
            exact hdist_lt.le
          rw [χ.one_of_mem_closedBall hmem, one_mul, ← dist_eq_norm, dist_comm]
        rw [hfeq]
        refine mul_le_mul_of_nonneg_right ?_ (hg.dual_sign _ (sq_nonneg _))
        have hsub : Bm ∩ (Metric.ball (X.pos i) k ∩ Metric.ball (X.pos j) k) ⊆
            Metric.ball (X.pos i) k := fun x hx => hx.2.1
        have hmono := measureReal_mono hsub (measure_ball_lt_top (μ := volume) (x := X.pos i) (r := k)).ne
        have htrans_vol : volume.real (Metric.ball (X.pos i) k) =
            volume.real (Metric.ball (0 : E4) k) := by
          simp only [Measure.real, Measure.addHaar_ball_center]
        linarith
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp only [measureReal_empty, zero_mul]
        have hf_nn : 0 ≤ f (X.pos j - X.pos i) :=
          mul_nonneg χ.nonneg (hg.dual_sign _ (sq_nonneg _))
        exact mul_nonneg ENNReal.toReal_nonneg hf_nn
    -- Evaluate `∫ x, f x ∂framePairs X (R m)`
    have hfp_eval : ((X.window (R m)).card : ℝ) * ((∫ x, f x ∂framePairs X (R m)) - 1) =
        ∑ i ∈ X.window (R m), ∑ j ∈ (X.window (R m)).erase i, f (X.pos j - X.pos i) := by
      have hint_m : ∀ (s : Finset X.Site) (μf : X.Site → Measure E4),
          (∀ a ∈ s, Integrable f (μf a)) → Integrable f (∑ a ∈ s, μf a) := by
        intro s μf hμ
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          rw [Finset.sum_cons]
          exact (hμ a (Finset.mem_cons_self _ _)).add_measure
            (ih fun b hb => hμ b (Finset.mem_cons_of_mem hb))
      have hint_sum_m : ∀ (s : Finset X.Site) (μf : X.Site → Measure E4),
          (∀ a ∈ s, Integrable f (μf a)) →
          ∫ x, f x ∂(∑ a ∈ s, μf a) = ∑ a ∈ s, ∫ x, f x ∂(μf a) := by
        intro s μf hμ
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons,
            integral_add_measure (hμ a (Finset.mem_cons_self _ _))
              (hint_m s' μf fun b hb => hμ b (Finset.mem_cons_of_mem hb)),
            ih fun b hb => hμ b (Finset.mem_cons_of_mem hb)]
      have hfp_int : ∫ x, f x ∂framePairs X (R m) =
          ((X.window (R m)).card : ℝ)⁻¹ *
            ∑ i ∈ X.window (R m), ∑ j ∈ X.window (R m), f (X.pos j - X.pos i) := by
        unfold framePairs
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
        congr 1
        rw [hint_sum_m _ _ fun i _ => hint_m _ _ fun j _ => integrable_dirac (by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hint_sum_m _ _ fun j _ => integrable_dirac (by simp)]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_dirac' _ _ (hf_cont.stronglyMeasurable)
      rw [hfp_int, mul_sub, mul_one]
      have hcne : ((X.window (R m)).card : ℝ) ≠ 0 := by positivity
      rw [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      have hdiag : ∀ i ∈ X.window (R m),
          ∑ j ∈ X.window (R m), f (X.pos j - X.pos i) =
            f 0 + ∑ j ∈ (X.window (R m)).erase i, f (X.pos j - X.pos i) := fun i hi =>
        (Finset.add_sum_erase _ _ hi).symm.trans (by simp)
      rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
      have hf0 : f 0 = 1 := by
        dsimp [f]
        rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
          norm_zero, zero_pow (by norm_num), hg.norm.2, mul_one]
      simp [hf0]
    rw [hfp_eval]
    exact hsum_int
  -- If every c ∈ Bm had windowPairCost > RHS, integrating over Bm gives a contradiction
  by_contra hcontra
  push_neg at hcontra
  set RHS : ℝ := (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) k) * penalty g σ + ε
  have hge_int : volume.real Bm * RHS ≤ ∫ c in Bm, windowPairCost g X c k := by
    calc volume.real Bm * RHS = ∫ _c in Bm, RHS := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ c in Bm, windowPairCost g X c k :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_cost
            measurableSet_ball fun c _ => (hcontra c).le
  have hlt_int : ∫ c in Bm, windowPairCost g X c k < volume.real Bm * RHS := by
    have heq : volume.real (Metric.ball (0 : E4) k) *
        (((X.window (R m)).card : ℝ) * ((∫ x, f x ∂framePairs X (R m)) - 1)) =
        volume.real Bm *
        (volume.real (Metric.ball (0 : E4) k) *
          (((X.window (R m)).card : ℝ) / volume.real (Metric.ball (0 : E4) (R m))) *
          (volume.real (Metric.ball (0 : E4) (R m)) / volume.real Bm) *
          ((∫ x, f x ∂framePairs X (R m)) - 1)) := by
      have hne1 : volume.real Bm ≠ 0 := hvol_Bm_pos.ne'
      have hne2 : volume.real (Metric.ball (0 : E4) (R m)) ≠ 0 := hvol_Rm_pos.ne'
      field_simp
    calc ∫ c in Bm, windowPairCost g X c k
        ≤ volume.real (Metric.ball (0 : E4) k) *
            (((X.window (R m)).card : ℝ) * ((∫ x, f x ∂framePairs X (R m)) - 1)) := hint_le
      _ = volume.real Bm * _ := heq
      _ < volume.real Bm * RHS := mul_lt_mul_of_pos_left hbound_m hvol_Bm_pos
  linarith

private lemma uniform_penalty_pos {g : Profiles} {θ : ℝ}
    (hAG : AGInputFor g θ) (hH : HInput) :
    ∃ P₀ : ℝ, 0 < P₀ ∧
      ∀ X : Config, X.TranslationBounded → X.UnitGap → ¬ X.Rigid →
        ∀ σ η : Measure E4, ExactGapPairLimit X σ η → P₀ ≤ penalty g σ := by
  by_contra hcontra
  push_neg at hcontra
  obtain ⟨M₀, M_loc, _, hlim_all⟩ := hAG.unit_gap_pair_limit
  obtain ⟨r₀, hr₀, ε₀, hε₀, hone_ball⟩ := hH.one_ball
  -- For each k : ℕ, choose non-rigid X_k with small penalty, then shift c_k with windowPairCost < 1/(k+1)
  have hchoose : ∀ k : ℕ, ∃ Y : Config,
      (∀ t : E4, ((Y.translate t).window 1).card ≤ M₀) ∧
      Y.UnitGap ∧ ¬ Y.Rigid ∧
      windowPairCost g Y 0 ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    let Rk : ℝ := (k : ℝ) + 1
    have hRk_pos : 0 < Rk := by positivity
    let vk : ℝ := volume.real (Metric.ball (0 : E4) Rk)
    have hvk_nn : 0 ≤ vk := ENNReal.toReal_nonneg
    let pk : ℝ := 1 / (2 * Rk * (1 + vk))
    have hpk_pos : 0 < pk := by positivity
    obtain ⟨X, hX_tb, hX_ug, hX_nr, σ, η, hX_lim, hX_pen⟩ := hcontra pk hpk_pos
    obtain ⟨hX_hd, hX_M0, _⟩ := hlim_all X hX_tb hX_ug
    obtain ⟨c, hc⟩ := window_pair_cost_exists hAG.magic hX_hd hX_lim hRk_pos
      (show (0 : ℝ) < 1 / (2 * Rk) by positivity)
    refine ⟨X.translate (-c), ?_, translate_unitGap hX_ug (-c), ?_, ?_⟩
    · intro t
      have htr : (X.translate (-c)).translate t = X.translate (-c + t) := by
        cases X; simp [Config.translate, add_assoc]
      rw [htr]
      exact hX_M0 (-c + t)
    · rwa [rigid_iff_translate]
    · have hcost_eq : windowPairCost g (X.translate (-c)) 0 Rk = windowPairCost g X c Rk := by
        unfold windowPairCost
        have hw : ((X.translate (-c)).translate (-0)).window Rk = (X.translate (-c)).window Rk := by
          ext i; simp [Config.window, Config.translate]
        rw [hw]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Config.translate, dist_eq_norm]
      rw [hcost_eq]
      have hterm : (1 / 2 : ℝ) * vk * penalty g σ ≤ 1 / (2 * Rk) := by
        have h1 : (1 / 2 : ℝ) * vk * penalty g σ ≤ (1 / 2 : ℝ) * vk * pk := by
          exact mul_le_mul_of_nonneg_left hX_pen.le (by positivity)
        have h2 : (1 / 2 : ℝ) * vk * pk ≤ 1 / (2 * Rk) := by
          dsimp [pk]
          have hdiv : vk / (1 + vk) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          calc (1 / 2 : ℝ) * vk * (1 / (2 * Rk * (1 + vk)))
              = (1 / (4 * Rk)) * (vk / (1 + vk)) := by field_simp; ring
            _ ≤ (1 / (4 * Rk)) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ ≤ 1 / (2 * Rk) := by
                rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
        linarith
      have : 1 / (2 * Rk) + 1 / (2 * Rk) = 1 / Rk := by field_simp; ring
      linarith
  choose Y hY_M0 hY_ug hY_nr hY_cost using hchoose
  obtain ⟨φ, Z, hφ_mono, hZ_tb, hZ_ug, hZ_shell, hZ_reg⟩ :=
    hAG.unit_gap_compactness M₀ Y hY_M0 hY_ug
  have hcost_tendsto : ∀ R : ℝ, 0 < R →
      Tendsto (fun m : ℕ => windowPairCost g (Y (φ m)) 0 R) atTop (𝓝 0) := by
    intro R hR
    have hlim_rhs : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
    refine squeeze_zero' (Filter.Eventually.of_forall fun m => ?_) ?_ hlim_rhs
    · unfold windowPairCost
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        hAG.magic.dual_sign _ (sq_nonneg _)
    · filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop (Nat.ceil R)] with m hm
      have hR_le : R ≤ (φ m : ℝ) + 1 := by
        have : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
        have hcast : (Nat.ceil R : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm
        linarith
      have hmono_cost : windowPairCost g (Y (φ m)) 0 R ≤
          windowPairCost g (Y (φ m)) 0 ((φ m : ℝ) + 1) := by
        unfold windowPairCost
        have hsub : ((Y (φ m)).translate (-0)).window R ⊆
            ((Y (φ m)).translate (-0)).window ((φ m : ℝ) + 1) := by
          intro i hi
          simp only [Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi ⊢
          exact lt_of_lt_of_le hi hR_le
        refine (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub)
            fun j _ _ => hAG.magic.dual_sign _ (sq_nonneg _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          Finset.sum_nonneg fun j _ => hAG.magic.dual_sign _ (sq_nonneg _)
      exact hmono_cost.trans (hY_cost (φ m))
  have hZ_rigid : Z.Rigid :=
    hAG.even_distance_rigidity Z hZ_tb hZ_ug (hZ_shell hcost_tendsto)
  obtain ⟨m, hm_reg⟩ := hZ_reg hZ_rigid r₀ ε₀ hr₀ hε₀
  have hYm_rigid : (Y (φ m)).Rigid :=
    hone_ball (Y (φ m)) ⟨M₀, hY_M0 (φ m)⟩ (hY_ug (φ m)) ⟨0, hm_reg⟩
  exact hY_nr (φ m) hYm_rigid

private lemma theorem1_part1 {g : Profiles} {θ : ℝ}
    (hAG : AGInputFor g θ) (hH : HInput) :
    ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid := by
  obtain ⟨P₀, hP₀, hpen_lb⟩ := uniform_penalty_pos hAG hH
  obtain ⟨M₀, M_loc, hM_loc, hlim_all⟩ := hAG.unit_gap_pair_limit
  obtain ⟨M_freq, hM_freq, hfreq_bd⟩ := uniform_freq_mass_bound hM_loc
  have hFJ_cont : Continuous (fun t : ℝ => |agF g t - agJ g t|) :=
    (hAG.F_cont.sub hAG.J_cont).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hFJ_cont.continuousOn
  set C_FJ : ℝ := max (|agF g t_max - agJ g t_max|) 1
  have hCFJ_pos : 0 < C_FJ := by positivity
  have hCFJ_ge : ∀ t ∈ Set.Icc (1 : ℝ) 2, |agF g t - agJ g t| ≤ C_FJ := fun t ht =>
    (ht_max ht).trans (le_max_left _ _)
  let N₀ : ℕ := max 10 (Nat.floor (2 * C_FJ * M_freq / P₀) + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN X hX_tb hX_ug ⟨C, hAcc, hspec_sub⟩ => ?_⟩
  by_contra hnr
  obtain ⟨_, _, σ, η, hlim, hσ_bd⟩ := hlim_all X hX_tb hX_ug
  have hP_le : P₀ ≤ penalty g σ := hpen_lb X hX_tb hX_ug hnr σ η hlim
  obtain ⟨h, hh_adm, hh_bd⟩ := box_interp_accepted_bound hAcc
  have hlift : penalty g σ ≤ ∫ x, agMix g h x ∂away η := hAG.lift σ η hlim.pair h hh_adm
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 10 ≤ N := le_trans (le_max_left _ _) hN
    positivity
  have hRHS_lt : (2 / (N : ℝ)) * C_FJ * M_freq < P₀ := by
    have h1 : 2 * C_FJ * M_freq / P₀ < (N₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2 * C_FJ * M_freq / P₀)
      have hle : ((Nat.floor (2 * C_FJ * M_freq / P₀) + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
        exact_mod_cast le_max_right 10 _
      push_cast at hle
      linarith
    have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 : 2 * C_FJ * M_freq / P₀ < (N : ℝ) := lt_of_lt_of_le h1 hN0_le
    rw [div_lt_iff₀ hP₀] at h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hNpos]
    linarith
  have hint_le : ∫ x, agMix g h x ∂away η ≤ (2 / (N : ℝ)) * C_FJ * M_freq := by
    by_cases hint : Integrable (agMix g h) (away η)
    · let bound : E4 → ℝ := (Metric.ball (0 : E4) √2).indicator (fun _ => (2 / (N : ℝ)) * C_FJ)
      have hfin_ball : (away η) (Metric.ball (0 : E4) √2) < ∞ := by
        haveI := hlim.localFreq
        calc (away η) (Metric.ball (0 : E4) √2)
            ≤ η (Metric.ball (0 : E4) √2) := Measure.restrict_apply_le _ _
          _ ≤ η (Metric.closedBall (0 : E4) √2) :=
              measure_mono Metric.ball_subset_closedBall
          _ < ∞ := (isCompact_closedBall (0 : E4) √2).measure_lt_top
      have hint_bd : Integrable bound (away η) :=
        (integrableOn_const hfin_ball.ne).integrable_indicator measurableSet_ball
      have hae : ∀ᵐ x ∂away η, agMix g h x ≤ bound x := by
        -- away η is supported on ({0})ᶜ ∩ (Metric.ball 0 1 \ {0})ᶜ ∩ spectrum X
        have hzero : ∀ᵐ x ∂away η, x ≠ 0 := by
          rw [away, ae_restrict_iff' (measurableSet_singleton 0).compl]
          exact ae_of_all _ fun x hx => hx
        have hgap : ∀ᵐ x ∂away η, x ∉ Metric.ball (0 : E4) 1 \ {0} := by
          rw [ae_iff]; push Not
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans hlim.gap.le) zero_le
        have hsupp : ∀ᵐ x ∂away η, x ∈ spectrum X := by
          rw [ae_iff]
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans hlim.supp.le) zero_le
        filter_upwards [hzero, hgap, hsupp] with x hx0 hxgap hxspec
        have hnorm_ge1 : 1 ≤ ‖x‖ := by
          by_contra hlt
          push_neg at hlt
          exact hxgap ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt, hx0⟩
        by_cases hlt2 : ‖x‖ < √2
        · have hx_ua : x ∈ unitAnnulus := ⟨hnorm_ge1, hlt2⟩
          have hx_E : x ∈ E_C N C := hspec_sub ⟨hxspec, hx_ua⟩
          have hx_ball : x ∈ Metric.ball (0 : E4) √2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt2
          have hnorm_sq : ‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 2 := by
            refine ⟨by nlinarith, ?_⟩
            have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
            nlinarith [norm_nonneg x]
          have hJ_le : agJ g (‖x‖ ^ 2) ≤ 0 := hAG.J_nonpos_ge_one _ hnorm_sq.1
          have hh_nn : 0 ≤ h x := hh_adm.1 x
          have hh_le : h x ≤ 2 / (N : ℝ) := hh_bd x hx_E hlt2.le
          have hdiff : agF g (‖x‖ ^ 2) - agJ g (‖x‖ ^ 2) ≤ C_FJ :=
            (le_abs_self _).trans (hCFJ_ge _ hnorm_sq)
          have hmix : agMix g h x = h x * (agF g (‖x‖ ^ 2) - agJ g (‖x‖ ^ 2)) + agJ g (‖x‖ ^ 2) := by
            unfold agMix; ring
          simp only [bound, Set.indicator_of_mem hx_ball]
          rw [hmix]
          calc h x * (agF g (‖x‖ ^ 2) - agJ g (‖x‖ ^ 2)) + agJ g (‖x‖ ^ 2)
              ≤ h x * C_FJ + 0 := add_le_add (mul_le_mul_of_nonneg_left hdiff hh_nn) hJ_le
            _ ≤ (2 / (N : ℝ)) * C_FJ := by rw [add_zero]; exact mul_le_mul_of_nonneg_right hh_le hCFJ_pos.le
        · push_neg at hlt2
          have hx_not : x ∉ Metric.ball (0 : E4) √2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt2
          simp only [bound, Set.indicator_of_notMem hx_not]
          have hsq2 : 2 ≤ ‖x‖ ^ 2 := by
            have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          have hF : agF g (‖x‖ ^ 2) ≤ 0 := hAG.F_nonpos_ge_two _ hsq2
          have hJ : agJ g (‖x‖ ^ 2) ≤ 0 := hAG.J_nonpos_ge_one _ (by linarith)
          have hh0 : 0 ≤ h x := hh_adm.1 x
          have hh1 : 0 ≤ 1 - h x := by linarith [admissible_le_one hh_adm x]
          unfold agMix
          nlinarith
      calc ∫ x, agMix g h x ∂away η
          ≤ ∫ x, bound x ∂away η := integral_mono_ae hint hint_bd hae
        _ = (away η).real (Metric.ball (0 : E4) √2) * ((2 / (N : ℝ)) * C_FJ) := by
            simp only [bound, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
        _ ≤ η.real (Metric.ball (0 : E4) √2) * ((2 / (N : ℝ)) * C_FJ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            haveI := hlim.localFreq
            have hlt : η (Metric.ball (0 : E4) √2) < ∞ :=
              lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
                (isCompact_closedBall (0 : E4) √2).measure_lt_top
            exact ENNReal.toReal_mono hlt.ne (Measure.restrict_apply_le _ _)
        _ ≤ M_freq * ((2 / (N : ℝ)) * C_FJ) :=
            mul_le_mul_of_nonneg_right (hfreq_bd σ η hlim.pair hσ_bd) (by positivity)
        _ = (2 / (N : ℝ)) * C_FJ * M_freq := by ring
    · rw [integral_undef hint]
      positivity
  linarith

/-! ## Part 3D: Smooth Partition of Unity off `spectrum` and Theorem 1 Part 2 -/

private lemma hasSum_zero_of_disjoint_spectrum (Y : Config) (f : 𝓢(E4, ℂ))
    (hcs : HasCompactSupport (⇑f)) (hdisj : Disjoint (tsupport (⇑f)) (spectrum Y)) :
    HasSum (fun i : Y.Site => (𝓕 f : 𝓢(E4, ℂ)) (Y.pos i)) 0 := by
  have hcov : ∀ x ∈ tsupport (⇑f),
      ∃ r : ℝ, 0 < r ∧ ∀ g : 𝓢(E4, ℂ), HasCompactSupport (⇑g) →
        tsupport (⇑g) ⊆ Metric.closedBall x (2 * r) →
        HasSum (fun i : Y.Site => (𝓕 g : 𝓢(E4, ℂ)) (Y.pos i)) 0 := by
    intro x hx
    have hx_not : x ∉ spectrum Y := Set.disjoint_left.mp hdisj hx
    simp only [spectrum, Set.mem_setOf_eq, not_not] at hx_not
    obtain ⟨U, hU_open, hxU, hU_zero⟩ := hx_not
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    refine ⟨ρ / 3, by positivity, fun g hg_cs hg_supp => hU_zero g hg_cs ?_⟩
    refine hg_supp.trans ?_
    refine (Metric.closedBall_subset_ball (by linarith : 2 * (ρ / 3) < ρ)).trans hball
  choose r hr_pos hr_zero using fun x : tsupport (⇑f) => hcov x.1 x.2
  have hcomp : IsCompact (tsupport (⇑f)) := hcs
  have hopen_cov : tsupport (⇑f) ⊆ ⋃ x : tsupport (⇑f), Metric.ball x.1 (r x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
    (fun x : tsupport (⇑f) => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hopen_cov
  by_cases hs_empty : s = ∅
  · subst hs_empty
    have hf0 : f = 0 := by
      ext x
      have hx : x ∉ tsupport (⇑f) := by
        intro hx; have := hs_cov hx; simp at this
      exact image_eq_zero_of_notMem_tsupport hx
    subst hf0
    simp [hasSum_zero]
  let bump (x : tsupport (⇑f)) : ContDiffBump x.1 :=
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let S : E4 → ℝ := fun y => ∑ x ∈ s, bump x y
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S :=
    ContDiff.sum fun x _ => (bump x).contDiff
  let V : Set E4 := ⋃ x ∈ s, Metric.ball x.1 (r x)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hS_pos_on_V : ∀ y ∈ V, 0 < S y := by
    intro y hy
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp hy
    have h1 : (1 : ℝ) = bump x y :=
      ((bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)).symm
    have hle := Finset.single_le_sum (f := fun z => (bump z y : ℝ))
      (fun z _ => (bump z).nonneg) hxs
    linarith
  let pieceFun (x : tsupport (⇑f)) (y : E4) : ℂ :=
    if y ∈ V then (((bump x y / S y : ℝ) : ℂ)) * f y else 0
  have hpiece_eq_on_V : ∀ x ∈ s, ∀ y ∈ V,
      pieceFun x y = (((bump x y / S y : ℝ) : ℂ)) * f y := fun x _ y hy => if_pos hy
  have hpiece_zero_off_K : ∀ x ∈ s, ∀ y ∈ (tsupport (⇑f))ᶜ, pieceFun x y = 0 := by
    intro x _ y hy
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    dsimp [pieceFun]
    split_ifs <;> simp [hfy]
  have hpiece_smooth : ∀ x ∈ s, ContDiff ℝ (⊤ : ℕ∞) (pieceFun x) := by
    intro x hxs
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyV : y ∈ V
    · have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (((bump x z / S z : ℝ) : ℂ)) * f z) y := by
        have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => bump x z / S z) y :=
          (bump x).contDiff.contDiffAt.div hS_smooth.contDiffAt (hS_pos_on_V y hyV).ne'
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y hdiv).mul (f.smooth ⊤).contDiffAt
      exact hcd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV_open.mem_nhds hyV) (hpiece_eq_on_V x hxs))
    · have hyK : y ∈ (tsupport (⇑f))ᶜ := fun h => hyV (hs_cov h)
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E4 => (0 : ℂ)) y := contDiffAt_const
      exact hcd.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hyK)
          (hpiece_zero_off_K x hxs))
  have hpiece_tsupp : ∀ x ∈ s, tsupport (pieceFun x) ⊆ Metric.closedBall x.1 (2 * r x) := by
    intro x hxs
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hb0 : bump x y = 0 := by
      have hnot_ts : y ∉ tsupport (⇑(bump x)) := by
        rwa [(bump x).tsupport_eq]
      exact image_eq_zero_of_notMem_tsupport hnot_ts
    apply hy
    dsimp [pieceFun]
    split_ifs <;> simp [hb0]
  have hpiece_cs : ∀ x ∈ s, HasCompactSupport (pieceFun x) := fun x hxs =>
    (isCompact_closedBall x.1 (2 * r x)).of_isClosed_subset (isClosed_tsupport _)
      (hpiece_tsupp x hxs)
  let piece (x : tsupport (⇑f)) : 𝓢(E4, ℂ) :=
    if hxs : x ∈ s then (hpiece_cs x hxs).toSchwartzMap (hpiece_smooth x hxs) else 0
  have hf_eq_sum : f = ∑ x ∈ s, piece x := by
    ext y
    rw [SchwartzMap.sum_apply]
    by_cases hyK : y ∈ tsupport (⇑f)
    · have hyV : y ∈ V := hs_cov hyK
      have hS_ne : S y ≠ 0 := (hS_pos_on_V y hyV).ne'
      have hsum : ∑ x ∈ s, piece x y = ∑ x ∈ s, (((bump x y / S y : ℝ) : ℂ)) * f y := by
        refine Finset.sum_congr rfl fun x hxs => ?_
        simp [piece, hxs, HasCompactSupport.toSchwartzMap_toFun, pieceFun, hyV]
      rw [hsum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]
      simp [S, div_self hS_ne]
    · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hyK
      rw [hfy]
      symm
      refine Finset.sum_eq_zero fun x hxs => ?_
      simp [piece, hxs, HasCompactSupport.toSchwartzMap_toFun, hpiece_zero_off_K x hxs y hyK]
  have hpiece_zero : ∀ x ∈ s, HasSum (fun i : Y.Site => (𝓕 (piece x) : 𝓢(E4, ℂ)) (Y.pos i)) 0 := by
    intro x hxs
    have hEq : ⇑(piece x) = pieceFun x := by
      ext y; simp [piece, hxs, HasCompactSupport.toSchwartzMap_toFun]
    exact hr_zero x (piece x) (hEq ▸ hpiece_cs x hxs) (hEq ▸ hpiece_tsupp x hxs)
  have hsum_zero : HasSum (fun i : Y.Site => ∑ x ∈ s, (𝓕 (piece x) : 𝓢(E4, ℂ)) (Y.pos i)) 0 := by
    simpa using hasSum_sum fun x hxs => hpiece_zero x hxs
  have hfourier_sum : ∀ y : E4,
      (𝓕 f : 𝓢(E4, ℂ)) y = ∑ x ∈ s, (𝓕 (piece x) : 𝓢(E4, ℂ)) y := by
    intro y
    have hF : (𝓕 f : 𝓢(E4, ℂ)) = ∑ x ∈ s, (𝓕 (piece x) : 𝓢(E4, ℂ)) := by
      conv_lhs => rw [hf_eq_sum]
      change (SchwartzMap.fourierTransformCLM ℂ) (∑ x ∈ s, piece x) =
        ∑ x ∈ s, (SchwartzMap.fourierTransformCLM ℂ) (piece x)
      exact map_sum _ _ _
    rw [hF, SchwartzMap.sum_apply]
  simpa only [hfourier_sum] using hsum_zero

private lemma isClosed_E_C (N : ℕ) (C : Finset E4) : IsClosed (E_C N C) := by
  have heq : E_C N C = ⋂ y ∈ (diffVN N).filter (fun y => y ∉ C),
      {x : E4 | 3 / (N : ℝ) ≤ dist x y} := by
    ext x
    simp [E_C, Finset.mem_filter]
  rw [heq]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

private lemma theorem1_part2 {N₀ : ℕ}
    (hpart1 : ∀ N : ℕ, N₀ ≤ N →
      ∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid)
    (hM : MInput) {N : ℕ} (hN : N₀ ≤ N) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
      ∀ Y X : Config, Y.TranslationBounded → Y.HalfDensity →
        (∃ C : Finset E4, Accepted N C ∧ spectrum Y ∩ annulus β ⊆ E_C N C) →
        Config.Displaced Y X δ₀ →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  by_contra hcontra
  push_neg at hcontra
  have hseq : ∀ j : ℕ, ∃ Y X : Config, ∃ C : Finset E4, ∃ a : ℝ,
      Y.TranslationBounded ∧ Y.HalfDensity ∧ Accepted N C ∧
      spectrum Y ∩ annulus β ⊆ E_C N C ∧
      Config.Displaced Y X (1 / ((j : ℝ) + 1)) ∧
      0 < a ∧ a ≤ 1 / ((j : ℝ) + 1) ∧ ¬ Comparison X a := by
    intro j
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨Y, X, htb, hhd, ⟨C, hAcc, hspec⟩, hdisp, a, ha0, hale, hnc⟩ := hcontra _ _ hj hj
    exact ⟨Y, X, C, a, htb, hhd, hAcc, hspec, hdisp, ha0, hale, hnc⟩
  choose Y X C a hY_tb hY_hd hC_acc hY_spec hdisp ha_pos ha_le hnc using hseq
  -- Pigeonhole on C j ∈ (diffVN N).powerset
  have hC_mem : ∀ j : ℕ, C j ∈ (diffVN N).powerset := fun j =>
    Finset.mem_powerset.mpr (hC_acc j).2.1
  let fC : ℕ → (diffVN N).powerset := fun j => ⟨C j, hC_mem j⟩
  obtain ⟨⟨C₀, _⟩, hinf⟩ := Finite.exists_infinite_fiber fC
  have hψ_ex : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, C (ψ j) = C₀ := by
    have hset : (fC ⁻¹' {⟨C₀, ‹_›⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    let ψ : ℕ → ℕ := Nat.rec (hset.nonempty.some) fun _ prev => (hset.exists_gt prev).choose
    have hψ_mem : ∀ j, ψ j ∈ fC ⁻¹' {⟨C₀, ‹_›⟩} := by
      intro j; induction j with
      | zero => exact hset.nonempty.some_mem
      | succ j _ => exact (hset.exists_gt (ψ j)).choose_spec.1
    have hψ_step : ∀ j, ψ j < ψ (j + 1) := fun j => (hset.exists_gt (ψ j)).choose_spec.2
    exact ⟨ψ, strictMono_nat_of_lt_succ hψ_step, fun j => congrArg Subtype.val (hψ_mem j)⟩
  obtain ⟨ψ, hψ_mono, hψ_C⟩ := hψ_ex
  have hC₀_acc : Accepted N C₀ := by
    have := hC_acc (ψ 0); rwa [hψ_C 0] at this
  have hδ_lim : Tendsto (fun j : ℕ => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have ha_lim : Tendsto (fun j : ℕ => a (ψ j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (ha_pos (ψ j)).le) (fun j => ha_le (ψ j)) hδ_lim
  obtain ⟨φ, t, Z, _, hZ_tb, hZ_ug, hZ_nr, hZ_conv⟩ :=
    hM.schwartz_limit (fun j => Y (ψ j)) (fun j => X (ψ j))
      (fun j => 1 / ((ψ j : ℝ) + 1)) (fun j => a (ψ j))
      (fun j => hY_tb (ψ j)) (fun j => hY_hd (ψ j))
      (fun j => hdisp (ψ j)) hδ_lim
      (fun j => ha_pos (ψ j)) ha_lim
      (fun j => hnc (ψ j))
  have hZ_spec : spectrum Z ∩ unitAnnulus ⊆ E_C N C₀ := by
    intro ξ ⟨hξ_spec, hξ_ua⟩
    by_contra hξ_notE
    let W : Set E4 := annulus β \ E_C N C₀
    have hW_open : IsOpen W := by
      have hann : IsOpen (annulus β) :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      exact hann.sdiff (isClosed_E_C N C₀)
    have hξW : ξ ∈ W := ⟨⟨lt_of_lt_of_le hβ1 hξ_ua.1, hξ_ua.2⟩, hξ_notE⟩
    apply hξ_spec
    refine ⟨W, hW_open, hξW, fun f hcs hsupp => ?_⟩
    obtain ⟨_, hZ_summ, hlim_f⟩ := hZ_conv f hcs
    have hzero_j : ∀ j : ℕ,
        (∑' i : (Y (ψ (φ j))).Site,
          (𝓕 f : 𝓢(E4, ℂ)) (((Y (ψ (φ j))).translate (t j)).pos i)) = 0 := by
      intro j
      -- Phase-shift `f` by `t j` to reduce to `Y (ψ (φ j))`
      let ft_fun : E4 → ℂ := fun ζ =>
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t j, ζ⟫_ℝ : ℂ)) * f ζ
      have hft_cs : HasCompactSupport ft_fun := hcs.mul_left
      have hft_sm : ContDiff ℝ (⊤ : ℕ∞) ft_fun :=
        (Complex.contDiff_exp.comp (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (innerSL ℝ (t j)).contDiff))).mul (f.smooth ⊤)
      let ft : 𝓢(E4, ℂ) := hft_cs.toSchwartzMap hft_sm
      have hft_tsupp : tsupport (⇑ft) ⊆ W :=
        (tsupport_mul_subset_right (g := ⇑f)).trans hsupp
      have hdisj : Disjoint (tsupport (⇑ft)) (spectrum (Y (ψ (φ j)))) := by
        rw [Set.disjoint_left]
        intro ζ hζ hζs
        have hζW := hft_tsupp hζ
        have hsub := hY_spec (ψ (φ j))
        rw [hψ_C (φ j)] at hsub
        exact hζW.2 (hsub ⟨hζs, hζW.1⟩)
      have hhs := hasSum_zero_of_disjoint_spectrum (Y (ψ (φ j))) ft hft_cs hdisj
      have hfourier_eq : ∀ x : E4, (𝓕 ft : 𝓢(E4, ℂ)) x = (𝓕 f : 𝓢(E4, ℂ)) (x + t j) := by
        intro x
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
        simp only [ft, ft_fun, HasCompactSupport.toSchwartzMap_toFun, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply, inner_add_right]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; rw [real_inner_comm (t j) ζ]; ring
      have hhs' : HasSum (fun i : (Y (ψ (φ j))).Site =>
          (𝓕 f : 𝓢(E4, ℂ)) (((Y (ψ (φ j))).translate (t j)).pos i)) 0 := by
        simpa [Config.translate, hfourier_eq] using hhs
      exact hhs'.tsum_eq
    simp_rw [hzero_j] at hlim_f
    have htsum0 : (∑' i : Z.Site, (𝓕 f : 𝓢(E4, ℂ)) (Z.pos i)) = 0 :=
      tendsto_nhds_unique hlim_f tendsto_const_nhds
    rw [← htsum0]
    exact hZ_summ.hasSum
  exact hZ_nr (hpart1 N hN Z hZ_tb hZ_ug ⟨C₀, hC₀_acc, hZ_spec⟩)

/-! ## Part 3E: Countable Schwartz Test Family, Bad-Cube Exhaustion, and Theorem 1 Part 3 -/

private lemma fourierInv_neg_eq_fourier (g : 𝓢(E4, ℂ)) (x : E4) :
    (𝓕⁻ g : 𝓢(E4, ℂ)) (-x) = (𝓕 g : 𝓢(E4, ℂ)) x := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  simp only [Real.fourier_eq, Real.fourierInv_eq, inner_neg_right]

private lemma integral_fourierInv_eq_zero (g : 𝓢(E4, ℂ)) :
    ∫ y : E4, (𝓕⁻ g : 𝓢(E4, ℂ)) y = g 0 := by
  have h := congrFun (congrArg DFunLike.coe
    (fourier_fourierInv_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ)) g)) 0
  rw [SchwartzMap.fourier_coe] at h
  simpa [Real.fourier_eq] using h

private lemma config_summable_of_decay_eight {Z : Config} (hZ : Z.TranslationBounded)
    {f : E4 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ x : E4, ‖f x‖ ≤ C * ((1 + ‖x‖) ^ 8)⁻¹) :
    Summable (fun i : Z.Site => f (Z.pos i)) ∧
    ‖∑' i : Z.Site, f (Z.pos i)‖ ≤
      C * (256 * ((Classical.choose hZ : ℕ) : ℝ) *
        ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
  set NZ : ℕ := Classical.choose hZ
  have hNZ : ∀ t : E4, ((Z.translate t).window 1).card ≤ NZ := Classical.choose_spec hZ
  let cell (z : Fin 4 → ℤ) : Finset Z.Site := (Z.translate (-halfLat z)).window 1
  have hcell_card : ∀ z, (cell z).card ≤ NZ := fun z => hNZ (-halfLat z)
  have hsite_in : ∀ i : Z.Site, ∃ z : Fin 4 → ℤ, i ∈ cell z := by
    intro i
    obtain ⟨z, hz⟩ := mem_ball_halfLat (Z.pos i)
    refine ⟨z, ?_⟩
    simp only [cell, Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Config.translate]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simpa [sub_eq_add_neg] using hz
  have hcell_bound : ∀ z : Fin 4 → ℤ,
      ∑ i ∈ cell z, ‖f (Z.pos i)‖ ≤
      C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
    intro z
    calc ∑ i ∈ cell z, ‖f (Z.pos i)‖
        ≤ ∑ _i ∈ cell z, (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [cell, Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
            Config.translate] at hi
          have htri : 1 + ‖halfLat z‖ ≤ 2 * (1 + ‖Z.pos i‖) := by
            have h1 : ‖halfLat z‖ ≤ ‖Z.pos i‖ + ‖Z.pos i + -halfLat z‖ := by
              have := norm_sub_le (Z.pos i) (Z.pos i + -halfLat z)
              simpa [sub_eq_add_neg] using this
            linarith [norm_nonneg (Z.pos i)]
          have hpow : (1 + ‖halfLat z‖) ^ 8 ≤ 256 * (1 + ‖Z.pos i‖) ^ 8 := by
            calc (1 + ‖halfLat z‖) ^ 8 ≤ (2 * (1 + ‖Z.pos i‖)) ^ 8 :=
                  pow_le_pow_left₀ (by positivity) htri 8
              _ = 256 * (1 + ‖Z.pos i‖) ^ 8 := by ring
          have hinv : ((1 + ‖Z.pos i‖) ^ 8)⁻¹ ≤ 256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            have h1 := mul_le_mul_of_nonneg_right hpow
              (inv_nonneg.mpr (pow_nonneg (by positivity : 0 ≤ 1 + ‖halfLat z‖) 8))
            have h2 : (1 + ‖halfLat z‖) ^ 8 * ((1 + ‖halfLat z‖) ^ 8)⁻¹ = 1 := by field_simp
            linarith
          exact (hdec (Z.pos i)).trans (mul_le_mul_of_nonneg_left hinv hC)
      _ = ((cell z).card : ℝ) * (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (NZ : ℝ) * (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcell_card z) (by positivity)
      _ = C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by ring
  -- Bound finite partial sums of `‖f (Z.pos i)‖`
  have hfin_bound : ∀ s : Finset Z.Site,
      ∑ i ∈ s, ‖f (Z.pos i)‖ ≤
      C * (256 * (NZ : ℝ) * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
    intro s
    let zOf : Z.Site → (Fin 4 → ℤ) := fun i => Classical.choose (hsite_in i)
    let zs : Finset (Fin 4 → ℤ) := s.image zOf
    have hs_sub : s ⊆ zs.biUnion cell := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨zOf i, Finset.mem_image_of_mem zOf hi, Classical.choose_spec (hsite_in i)⟩
    calc ∑ i ∈ s, ‖f (Z.pos i)‖
        ≤ ∑ i ∈ zs.biUnion cell, ‖f (Z.pos i)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ z ∈ zs, ∑ i ∈ cell z, ‖f (Z.pos i)‖ := by
          clear hs_sub
          induction zs using Finset.induction_on with
          | empty => simp
          | insert a s' ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hun : ∑ i ∈ cell a ∪ s'.biUnion cell, ‖f (Z.pos i)‖ ≤
                ∑ i ∈ cell a, ‖f (Z.pos i)‖ + ∑ i ∈ s'.biUnion cell, ‖f (Z.pos i)‖ := by
              have h := Finset.sum_union_inter (s₁ := cell a) (s₂ := s'.biUnion cell)
                (f := fun i => ‖f (Z.pos i)‖)
              linarith [Finset.sum_nonneg (s := cell a ∩ s'.biUnion cell)
                (f := fun i => ‖f (Z.pos i)‖) fun _ _ => norm_nonneg _]
            linarith
      _ ≤ ∑ z ∈ zs, (C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) :=
          Finset.sum_le_sum fun z _ => hcell_bound z
      _ ≤ ∑' z : Fin 4 → ℤ, (C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) :=
          Summable.sum_le_tsum zs (fun _ _ => by positivity)
            (summable_inv_one_add_halfLat_pow_eight.mul_left (256 * (NZ : ℝ)) |>.mul_left C)
      _ = C * (256 * (NZ : ℝ) * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by
          simp_rw [tsum_mul_left]
  have hsumm_norm : Summable (fun i : Z.Site => ‖f (Z.pos i)‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  have hsumm : Summable (fun i : Z.Site => f (Z.pos i)) := hsumm_norm.of_norm
  refine ⟨hsumm, ?_⟩
  calc ‖∑' i : Z.Site, f (Z.pos i)‖
      ≤ ∑' i : Z.Site, ‖f (Z.pos i)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ C * (256 * (NZ : ℝ) * ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹) :=
        hsumm_norm.tsum_le_of_sum_le hfin_bound

private lemma tsum_fourier_continuous' {Z : Config} (hZ : Z.TranslationBounded) :
    Continuous (fun g : 𝓢(E4, ℂ) => (∑' i : Z.Site, (𝓕 g : 𝓢(E4, ℂ)) (Z.pos i)) - (1 / 2 : ℂ) * g 0) := by
  let S_lat : ℝ := ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹
  let M_Z : ℝ := 256 * (256 * ((Classical.choose hZ : ℕ) : ℝ) * S_lat)
  let L : 𝓢(E4, ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun g => (∑' i : Z.Site, (𝓕 g : 𝓢(E4, ℂ)) (Z.pos i)) - (1 / 2 : ℂ) * g 0
      map_add' := fun g₁ g₂ => by
        obtain ⟨C1, hC1, hd1⟩ := schwartz_decay_eight (𝓕 g₁ : 𝓢(E4, ℂ))
        obtain ⟨C2, hC2, hd2⟩ := schwartz_decay_eight (𝓕 g₂ : 𝓢(E4, ℂ))
        have hs1 := (config_summable_of_decay_eight hZ hC1 hd1).1
        have hs2 := (config_summable_of_decay_eight hZ hC2 hd2).1
        have hadd : (𝓕 (g₁ + g₂) : 𝓢(E4, ℂ)) = (𝓕 g₁ : 𝓢(E4, ℂ)) + (𝓕 g₂ : 𝓢(E4, ℂ)) :=
          map_add (SchwartzMap.fourierTransformCLM ℂ) g₁ g₂
        simp only [hadd, SchwartzMap.add_apply]
        rw [hs1.tsum_add hs2]
        ring
      map_smul' := fun r g => by
        have hsm : (𝓕 (r • g) : 𝓢(E4, ℂ)) = r • (𝓕 g : 𝓢(E4, ℂ)) :=
          map_smul (SchwartzMap.fourierTransformCLM ℝ) r g
        simp only [hsm, SchwartzMap.smul_apply, RingHom.id_apply, Complex.real_smul]
        rw [tsum_mul_left]
        ring }
  have hbound : ∀ g : 𝓢(E4, ℂ), ‖L g‖ ≤
      M_Z * (SchwartzMap.seminorm ℝ 0 0 (𝓕 g : 𝓢(E4, ℂ)) +
        SchwartzMap.seminorm ℝ 8 0 (𝓕 g : 𝓢(E4, ℂ))) +
      (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ 0 0 g := by
    intro g
    set s0 := SchwartzMap.seminorm ℝ 0 0 (𝓕 g : 𝓢(E4, ℂ))
    set s8 := SchwartzMap.seminorm ℝ 8 0 (𝓕 g : 𝓢(E4, ℂ))
    have hdec : ∀ x : E4, ‖(𝓕 g : 𝓢(E4, ℂ)) x‖ ≤
        (256 * (s0 + s8)) * ((1 + ‖x‖) ^ 8)⁻¹ := by
      intro x
      have hf0 : ‖(𝓕 g : 𝓢(E4, ℂ)) x‖ ≤ s0 := by
        simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 (𝓕 g : 𝓢(E4, ℂ)) x
      have hf8 : ‖x‖ ^ 8 * ‖(𝓕 g : 𝓢(E4, ℂ)) x‖ ≤ s8 := by
        simpa [norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 8 0 (𝓕 g : 𝓢(E4, ℂ)) x
      have h18 : (1 + ‖x‖) ^ 8 ≤ 256 * (1 + ‖x‖ ^ 8) := by
        by_cases hx : ‖x‖ ≤ 1
        · calc (1 + ‖x‖) ^ 8 ≤ (1 + 1 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
            _ = 256 := by norm_num
            _ ≤ 256 * (1 + ‖x‖ ^ 8) := by nlinarith [pow_nonneg (norm_nonneg x) 8]
        · push_neg at hx
          calc (1 + ‖x‖) ^ 8 ≤ (2 * ‖x‖) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
            _ = 256 * ‖x‖ ^ 8 := by ring
            _ ≤ 256 * (1 + ‖x‖ ^ 8) := by linarith
      rw [le_mul_inv_iff₀ (by positivity)]
      calc ‖(𝓕 g : 𝓢(E4, ℂ)) x‖ * (1 + ‖x‖) ^ 8
          ≤ ‖(𝓕 g : 𝓢(E4, ℂ)) x‖ * (256 * (1 + ‖x‖ ^ 8)) :=
            mul_le_mul_of_nonneg_left h18 (norm_nonneg _)
        _ = 256 * (‖(𝓕 g : 𝓢(E4, ℂ)) x‖ + ‖x‖ ^ 8 * ‖(𝓕 g : 𝓢(E4, ℂ)) x‖) := by ring
        _ ≤ 256 * (s0 + s8) := by linarith
    have hs_nn : 0 ≤ 256 * (s0 + s8) :=
      mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    have htsum := (config_summable_of_decay_eight hZ hs_nn hdec).2
    have hg0 : ‖(1 / 2 : ℂ) * g 0‖ ≤ (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ 0 0 g := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 g 0
    have hL : ‖L g‖ ≤ ‖∑' i : Z.Site, (𝓕 g : 𝓢(E4, ℂ)) (Z.pos i)‖ + ‖(1 / 2 : ℂ) * g 0‖ :=
      norm_sub_le _ _
    have hMZ : 256 * (s0 + s8) * (256 * ((Classical.choose hZ : ℕ) : ℝ) * S_lat) =
        M_Z * (s0 + s8) := by dsimp [M_Z]; ring
    linarith
  have hcont_rhs : Continuous (fun g : 𝓢(E4, ℂ) =>
      M_Z * (SchwartzMap.seminorm ℝ 0 0 (𝓕 g : 𝓢(E4, ℂ)) +
        SchwartzMap.seminorm ℝ 8 0 (𝓕 g : 𝓢(E4, ℂ))) +
      (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ 0 0 g) := by
    have hws := schwartz_withSeminorms ℝ E4 ℂ
    have h0 : Continuous (SchwartzMap.seminorm ℝ 0 0 : 𝓢(E4, ℂ) → ℝ) :=
      hws.continuous_seminorm (0, 0)
    have h8 : Continuous (SchwartzMap.seminorm ℝ 8 0 : 𝓢(E4, ℂ) → ℝ) :=
      hws.continuous_seminorm (8, 0)
    have hF : Continuous (fun g : 𝓢(E4, ℂ) => (𝓕 g : 𝓢(E4, ℂ))) :=
      (SchwartzMap.fourierTransformCLM ℂ).continuous
    exact (continuous_const.mul ((h0.comp hF).add (h8.comp hF))).add (continuous_const.mul h0)
  have hcont0 : ContinuousAt L 0 := by
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun g => norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun g : 𝓢(E4, ℂ) =>
        M_Z * (SchwartzMap.seminorm ℝ 0 0 (𝓕 g : 𝓢(E4, ℂ)) +
          SchwartzMap.seminorm ℝ 8 0 (𝓕 g : 𝓢(E4, ℂ))) +
        (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ 0 0 g) (𝓝 0) (𝓝 0) := by
      have := (hcont_rhs.continuousAt (x := 0)).tendsto
      simpa [map_zero] using this
    exact h0
  exact continuous_of_continuousAt_zero L hcont0

/-! ### Countable dense family of compactly supported Schwartz functions in an open set `U` -/

private def ratVec (q : Fin 4 → ℚ) : E4 :=
  WithLp.toLp 2 (fun i => (q i : ℝ))

private def ratComplex (c : ℚ × ℚ) : ℂ :=
  ⟨(c.1 : ℝ), (c.2 : ℝ)⟩

private def ratGaussAtom (R : ℕ) (q : Fin 4 → ℚ) (c : ℚ × ℚ) (ξ : E4) : ℂ :=
  ratComplex c * ((gaussDensity ((R : ℝ) + 1) (ξ - ratVec q) : ℝ) : ℂ)

private lemma contDiff_gaussDensity (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaussDensity R) := by
  unfold gaussDensity
  refine contDiff_const.mul ?_
  refine Real.contDiff_exp.comp ?_
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma hasDerivAt_iteratedFDeriv_apply {F : E4 → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (m : ℕ) (x : E4) (v : Fin (m + 1) → E4) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m F (x + t • v 0) (Fin.tail v))
      (iteratedFDeriv ℝ (m + 1) F x v) 0 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ m F) := hF.iteratedFDeriv_right (by simp)
  have hdiff : HasFDerivAt (iteratedFDeriv ℝ m F) (fderiv ℝ (iteratedFDeriv ℝ m F) x) (x + (0 : ℝ) • v 0) := by
    simpa using (hcd.differentiable (by simp) x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • v 0) (v 0) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (v 0)
    simpa using h.const_add x
  have hcomp := hdiff.comp_hasDerivAt (0 : ℝ) hline
  have happ : HasDerivAt (fun t : ℝ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ (Fin.tail v))
      (iteratedFDeriv ℝ m F (x + t • v 0)))
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ (Fin.tail v))
        (fderiv ℝ (iteratedFDeriv ℝ m F) x (v 0))) 0 :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ (Fin.tail v)).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have heq_d : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ (Fin.tail v))
      (fderiv ℝ (iteratedFDeriv ℝ m F) x (v 0)) = iteratedFDeriv ℝ (m + 1) F x v := by
    rw [iteratedFDeriv_succ_apply_left]; rfl
  rw [← heq_d]
  exact happ

private lemma iteratedFDeriv_conv_gauss (g : 𝓢(E4, ℂ)) (hcs : HasCompactSupport (⇑g))
    (R : ℝ) (hR : 0 < R) :
    ∀ m : ℕ, ∀ (ξ : E4) (v : Fin m → E4),
      iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y)) ξ v =
      ∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ - y) v := by
  intro m
  induction m with
  | zero =>
    intro ξ v
    simp only [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro ξ v
    obtain ⟨Cm1, hCm1⟩ := g.decay' 0 (m + 1)
    obtain ⟨Cm2, hCm2⟩ := g.decay' 0 (m + 2)
    have hM1 : ∀ z : E4, ‖iteratedFDeriv ℝ (m + 1) (⇑g) z‖ ≤ max Cm1 0 := fun z => by
      have h := hCm1 z; simp only [pow_zero, one_mul] at h; exact h.trans (le_max_left _ _)
    have hM2 : ∀ z : E4, ‖iteratedFDeriv ℝ (m + 2) (⇑g) z‖ ≤ max Cm2 0 := fun z => by
      have h := hCm2 z; simp only [pow_zero, one_mul] at h; exact h.trans (le_max_left _ _)
    have hprod_nn : ∀ w : Fin m → E4, 0 ≤ ∏ i : Fin m, ‖w i‖ := fun _ =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hprod_cons : ∀ (u : E4) (w : Fin m → E4),
        ∏ i : Fin (m + 1), ‖(Fin.cons (α := fun _ => E4) u w) i‖ = ‖u‖ * ∏ i : Fin m, ‖w i‖ := fun u w => by
      rw [Fin.prod_univ_succ]; simp
    let gm1_cd := (g.smooth ⊤).iteratedFDeriv_right (i := m + 1) (m := (⊤ : ℕ∞)) (by simp)
    have hint_cons : ∀ (u : E4) (w : Fin m → E4),
        Integrable (fun y : E4 => (gaussDensity R y : ℝ) •
          iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)) volume := fun u w => by
      refine ((gaussDensity_integrable hR).mul_const (max Cm1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖))).mono' ?_
        (ae_of_all _ fun y => ?_)
      · exact ((gaussDensity_continuous R).smul
          (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E4) ℂ (Fin.cons u w)).continuous.comp
            (gm1_cd.continuous.comp (continuous_const.sub continuous_id))))).aestronglyMeasurable
      · rw [norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg R y)]
        refine mul_le_mul_of_nonneg_left ?_ (gaussDensity_nonneg R y)
        calc ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)‖
            ≤ ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)‖ * ∏ i : Fin (m + 1), ‖(Fin.cons (α := fun _ => E4) u w) i‖ :=
              ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)) (Fin.cons u w)
          _ = ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)‖ * (‖u‖ * ∏ i : Fin m, ‖w i‖) := by rw [hprod_cons]
          _ ≤ max Cm1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖) :=
              mul_le_mul_of_nonneg_right (hM1 _) (mul_nonneg (norm_nonneg u) (hprod_nn w))
    let Lu_bd (u : E4) : ∀ w : Fin m → E4,
        ‖∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)‖ ≤
          max Cm1 0 * ‖u‖ * ∏ i : Fin m, ‖w i‖ := fun w => by
      calc ‖∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)‖
          ≤ ∫ y : E4, ‖(gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : E4, gaussDensity R y * (max Cm1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖)) := by
            refine integral_mono (hint_cons u w).norm ((gaussDensity_integrable hR).mul_const _) fun y => ?_
            rw [norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg R y)]
            refine mul_le_mul_of_nonneg_left ?_ (gaussDensity_nonneg R y)
            calc ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)‖
                ≤ ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)‖ * ∏ i : Fin (m + 1), ‖(Fin.cons (α := fun _ => E4) u w) i‖ :=
                  ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)) (Fin.cons u w)
              _ = ‖iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y)‖ * (‖u‖ * ∏ i : Fin m, ‖w i‖) := by rw [hprod_cons]
              _ ≤ max Cm1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖) :=
                  mul_le_mul_of_nonneg_right (hM1 _) (mul_nonneg (norm_nonneg u) (hprod_nn w))
        _ = max Cm1 0 * ‖u‖ * ∏ i : Fin m, ‖w i‖ := by
            rw [integral_mul_const, gaussDensity_integral hR, one_mul]; ring
    let Lu (u : E4) : E4 [×m]→L[ℝ] ℂ :=
      MultilinearMap.mkContinuous
        { toFun := fun w => ∫ y : E4, (gaussDensity R y : ℝ) •
            iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)
          map_update_add' := fun w i a b => by
            have h1 : ∀ y : E4, (gaussDensity R y : ℝ) •
                iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u (Function.update w i (a + b))) =
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u (Function.update w i a)) +
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u (Function.update w i b)) := fun y => by
              have hcu : ∀ z : E4, Fin.cons (α := fun _ => E4) u (Function.update w i z) =
                  Function.update (Fin.cons (α := fun _ => E4) u w) i.succ z := fun z => by
                ext k; cases k using Fin.cases with
                | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
                | succ j => by_cases hj : j = i <;> simp [hj]
              rw [hcu (a + b), hcu a, hcu b, ContinuousMultilinearMap.map_update_add, smul_add]
            simp_rw [h1]
            exact integral_add (hint_cons u _) (hint_cons u _)
          map_update_smul' := fun w i c a => by
            have h1 : ∀ y : E4, (gaussDensity R y : ℝ) •
                iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u (Function.update w i (c • a))) =
                c • ((gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u (Function.update w i a))) := fun y => by
              have hcu : ∀ z : E4, Fin.cons (α := fun _ => E4) u (Function.update w i z) =
                  Function.update (Fin.cons (α := fun _ => E4) u w) i.succ z := fun z => by
                ext k; cases k using Fin.cases with
                | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
                | succ j => by_cases hj : j = i <;> simp [hj]
              rw [hcu (c • a), hcu a, ContinuousMultilinearMap.map_update_smul, smul_comm]
            simp_rw [h1]
            exact integral_smul c _ }
        (max Cm1 0 * ‖u‖)
        (Lu_bd u)
    let L : E4 →L[ℝ] (E4 [×m]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := Lu
          map_add' := fun u₁ u₂ => by
            ext w
            change (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons (u₁ + u₂) w)) =
              (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u₁ w)) +
              (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u₂ w))
            have h1 : ∀ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons (u₁ + u₂) w) =
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u₁ w) +
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u₂ w) := fun y => by
              have hcons : Fin.cons (α := fun _ => E4) (u₁ + u₂) w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 (u₁ + u₂) := by
                ext k; cases k using Fin.cases <;> simp
              have h1' : Fin.cons (α := fun _ => E4) u₁ w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 u₁ := by
                ext k; cases k using Fin.cases <;> simp
              have h2' : Fin.cons (α := fun _ => E4) u₂ w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 u₂ := by
                ext k; cases k using Fin.cases <;> simp
              rw [hcons, ContinuousMultilinearMap.map_update_add, ← h1', ← h2', smul_add]
            simp_rw [h1]
            exact integral_add (hint_cons u₁ w) (hint_cons u₂ w)
          map_smul' := fun c u => by
            ext w
            change (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons (c • u) w)) =
              c • ∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)
            have h1 : ∀ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons (c • u) w) =
                c • ((gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons u w)) := fun y => by
              have hcons : Fin.cons (α := fun _ => E4) (c • u) w =
                  Function.update (Fin.cons (α := fun _ => E4) u w) 0 (c • u) := by
                ext k; cases k using Fin.cases <;> simp
              have h1' : Fin.cons (α := fun _ => E4) u w =
                  Function.update (Fin.cons (α := fun _ => E4) u w) 0 u := by
                ext k; cases k using Fin.cases <;> simp
              rw [hcons, ContinuousMultilinearMap.map_update_smul, ← h1', smul_comm]
            simp_rw [h1]
            exact integral_smul c _ }
        (max Cm1 0)
        (fun u => MultilinearMap.mkContinuous_norm_le _ (by positivity) (Lu_bd u))
    have hpt_tay : ∀ (z h : E4) (w : Fin m → E4),
        ‖iteratedFDeriv ℝ m (⇑g) (z + h) w - iteratedFDeriv ℝ m (⇑g) z w -
          iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w)‖ ≤
          max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
      intro z h w
      let φ (t : ℝ) : ℂ := iteratedFDeriv ℝ m (⇑g) (z + t • h) w -
        t • iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
          (iteratedFDeriv ℝ (m + 1) (⇑g) (z + t • h) (Fin.cons h w) -
            iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m (⇑g) (z + s • h) w)
            (iteratedFDeriv ℝ (m + 1) (⇑g) (z + t • h) (Fin.cons h w)) t := by
          have hd := hasDerivAt_iteratedFDeriv_apply (g.smooth ⊤) m (z + t • h) (Fin.cons (α := fun _ => E4) h w)
          have hsh : (fun s : ℝ => iteratedFDeriv ℝ m (⇑g) (z + s • h) w) =
              (fun s : ℝ => iteratedFDeriv ℝ m (⇑g) ((z + t • h) + (s - t) • (Fin.cons (α := fun _ => E4) h w) 0)
                (Fin.tail (Fin.cons (α := fun _ => E4) h w))) := by
            ext s; simp only [Fin.cons_zero, Fin.tail_cons]; congr 2; module
          rw [hsh]
          have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (h := fun s : ℝ => s - t) t
            (by simpa [sub_self] using hd) hsub
          simpa [Function.comp_def] using hcomp
        have h2 : HasDerivAt (fun s : ℝ => s • iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w))
            (iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w)) t := by
          simpa using (hasDerivAt_id t).smul_const (iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w))
        exact h1.sub h2
      have hφ_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ (m + 1) (⇑g) (z + t • h) (Fin.cons h w) -
            iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w)‖ ≤
          max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
        intro t ht
        let ψ (s : ℝ) : ℂ := iteratedFDeriv ℝ (m + 1) (⇑g) (z + s • (t • h)) (Fin.cons h w)
        have hψ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt ψ (iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w)))
              (Set.Icc 0 1) s := fun s _ => by
          have hd := hasDerivAt_iteratedFDeriv_apply (g.smooth ⊤) (m + 1) (z + s • (t • h))
            (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w))
          have hsh : ψ = fun u : ℝ => iteratedFDeriv ℝ (m + 1) (⇑g)
              ((z + s • (t • h)) + (u - s) • (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) 0)
              (Fin.tail (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w))) := by
            ext u; simp only [ψ, Fin.cons_zero, Fin.tail_cons]; congr 2; module
          rw [hsh]
          have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (h := fun u : ℝ => u - s) s
            (by simpa [sub_self] using hd) hsub
          simpa [Function.comp_def] using hcomp.hasDerivWithinAt
        have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w))‖ ≤
            max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := fun s _ => by
          have hprod2 : ∏ i : Fin (m + 2), ‖(Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) i‖ =
              t * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖) := by
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            simp [norm_smul, Real.norm_of_nonneg ht.1]
          calc ‖iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w))‖
              ≤ ‖iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h))‖ *
                  ∏ i : Fin (m + 2), ‖(Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) i‖ :=
                ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h)))
                  (Fin.cons (t • h) (Fin.cons h w))
            _ = ‖iteratedFDeriv ℝ (m + 2) (⇑g) (z + s • (t • h))‖ *
                  (t * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖)) := by rw [hprod2]
            _ ≤ max Cm2 0 * (1 * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖)) := by
                have hnn : 0 ≤ ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖) :=
                  mul_nonneg (norm_nonneg h) (mul_nonneg (norm_nonneg h) (hprod_nn w))
                refine mul_le_mul (hM2 _) (by nlinarith [ht.2]) (mul_nonneg (mul_nonneg ht.1 (norm_nonneg h)) (mul_nonneg (norm_nonneg h) (hprod_nn w))) (le_max_right _ _)
            _ = max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by ring
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_d hψ_bd (convex_Icc 0 1)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simpa [ψ] using hmv
      have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hφ_deriv t).hasDerivWithinAt) hφ_lip (convex_Icc 0 1)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have heq : φ 1 - φ 0 = iteratedFDeriv ℝ m (⇑g) (z + h) w - iteratedFDeriv ℝ m (⇑g) z w -
          iteratedFDeriv ℝ (m + 1) (⇑g) z (Fin.cons h w) := by
        simp only [φ, one_smul, zero_smul, add_zero, sub_zero]; abel
      simpa [heq] using hmv2
    have hhasF : HasFDerivAt
        (iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y))) L ξ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : E4) (show 0 < c / (max Cm2 0 + 1) by positivity)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hnorm_le : ‖iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y)) (ξ + h) -
          iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y)) ξ - L h‖ ≤
          max Cm2 0 * ‖h‖ ^ 2 := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
        simp only [ContinuousMultilinearMap.sub_apply, ih]
        change ‖(∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ + h - y) w) -
          (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ - y) w) -
          (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons h w))‖ ≤ _
        obtain ⟨Cm, hCm⟩ := g.decay' 0 m
        have hint_m : ∀ z : E4, Integrable (fun y : E4 => (gaussDensity R y : ℝ) •
            iteratedFDeriv ℝ m (⇑g) (z - y) w) volume := fun z => by
          refine ((gaussDensity_integrable hR).mul_const (max Cm 0 * ∏ i : Fin m, ‖w i‖)).mono' ?_
            (ae_of_all _ fun y => ?_)
          · exact ((gaussDensity_continuous R).smul
              ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ w).continuous.comp
                (((g.smooth ⊤).continuous_iteratedFDeriv (by simp)).comp
                  (continuous_const.sub continuous_id)))).aestronglyMeasurable
          · rw [norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg R y)]
            refine mul_le_mul_of_nonneg_left ?_ (gaussDensity_nonneg R y)
            calc ‖iteratedFDeriv ℝ m (⇑g) (z - y) w‖
                ≤ ‖iteratedFDeriv ℝ m (⇑g) (z - y)‖ * ∏ i : Fin m, ‖w i‖ :=
                  ContinuousMultilinearMap.le_opNorm _ _
              _ ≤ max Cm 0 * ∏ i : Fin m, ‖w i‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (hprod_nn w)
                  have h1 := hCm (z - y); simp only [pow_zero, one_mul] at h1
                  exact h1.trans (le_max_left _ _)
        have hsub_int : Integrable (fun y : E4 =>
            (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ + h - y) w -
            (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ - y) w) volume :=
          (hint_m (ξ + h)).sub (hint_m ξ)
        rw [← integral_sub (hint_m (ξ + h)) (hint_m ξ),
          ← integral_sub hsub_int (hint_cons h w)]
        calc ‖∫ y : E4, ((gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ + h - y) w -
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ m (⇑g) (ξ - y) w -
                (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons h w))‖
            ≤ ∫ y : E4, ‖(gaussDensity R y : ℝ) • (iteratedFDeriv ℝ m (⇑g) ((ξ - y) + h) w -
                iteratedFDeriv ℝ m (⇑g) (ξ - y) w -
                iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons h w))‖ := by
              refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
              dsimp only
              rw [smul_sub, smul_sub, show (ξ - y) + h = ξ + h - y by abel]
          _ ≤ ∫ y : E4, gaussDensity R y * (max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖) := by
              refine integral_mono ?_ ((gaussDensity_integrable hR).mul_const _) fun y => ?_
              · refine (((hint_m (ξ + h)).sub (hint_m ξ)).sub (hint_cons h w)).norm.congr (ae_of_all _ fun y => ?_)
                dsimp only [Pi.sub_apply]
                rw [smul_sub, smul_sub, show (ξ - y) + h = ξ + h - y by abel]
              · rw [norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg R y)]
                exact mul_le_mul_of_nonneg_left (hpt_tay (ξ - y) h w) (gaussDensity_nonneg R y)
          _ = max Cm2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
              rw [integral_mul_const, gaussDensity_integral hR, one_mul]
      calc ‖iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y)) (ξ + h) -
              iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity R y : ℝ) • g (z - y)) ξ - L h‖
          ≤ max Cm2 0 * ‖h‖ ^ 2 := hnorm_le
        _ ≤ c * ‖h‖ := by
            have h1 : max Cm2 0 * ‖h‖ ≤ c := by
              have hlt : ‖h‖ * (max Cm2 0 + 1) < c := (lt_div_iff₀ (by positivity)).mp hh
              nlinarith [norm_nonneg h, le_max_right Cm2 0]
            have hsq : max Cm2 0 * ‖h‖ ^ 2 = (max Cm2 0 * ‖h‖) * ‖h‖ := by ring
            rw [hsq]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    rw [iteratedFDeriv_succ_apply_left, hhasF.fderiv]
    change (∫ y : E4, (gaussDensity R y : ℝ) • iteratedFDeriv ℝ (m + 1) (⇑g) (ξ - y) (Fin.cons (v 0) (Fin.tail v))) = _
    simp only [Fin.cons_self_tail]

private lemma iteratedFDeriv_conv_gauss_alt (g : 𝓢(E4, ℂ)) (hcs : HasCompactSupport (⇑g))
    (R : ℝ) (hR : 0 < R) (B : Set E4) (hB_meas : MeasurableSet B) (hB_comp : IsCompact B)
    (hB_supp : tsupport (⇑g) ⊆ B) :
    ∀ m : ℕ, ∀ (ξ : E4) (v : Fin m → E4),
      iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * ((gaussDensity R (z - y) : ℝ) : ℂ)) ξ v =
      ∫ y in B, g y * iteratedFDeriv ℝ m (fun z : E4 => ((gaussDensity R (z - y) : ℝ) : ℂ)) ξ v := by
  let G : E4 → ℂ := fun w => ((gaussDensity R w : ℝ) : ℂ)
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    Complex.ofRealCLM.contDiff.comp (contDiff_gaussDensity R)
  intro m
  induction m with
  | zero =>
    intro ξ v
    simp only [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro ξ v
    have heq_sub : ∀ (k : ℕ) (z y : E4),
        iteratedFDeriv ℝ k (fun w => G (w - y)) z = iteratedFDeriv ℝ k G (z - y) := fun k z y =>
      iteratedFDeriv_comp_sub k y z
    have hK_comp : IsCompact (Metric.closedBall ξ 1 ×ˢ B) :=
      (isCompact_closedBall ξ 1).prod hB_comp
    obtain ⟨Mg, hMg⟩ := hB_comp.exists_bound_of_continuousOn g.continuous.continuousOn
    have hG_d1 : Continuous (iteratedFDeriv ℝ (m + 1) G) :=
      hG_smooth.continuous_iteratedFDeriv (by simp)
    have hG_d2 : Continuous (iteratedFDeriv ℝ (m + 2) G) :=
      hG_smooth.continuous_iteratedFDeriv (by simp)
    obtain ⟨Md1, hMd1⟩ := hK_comp.exists_bound_of_continuousOn
      (hG_d1.comp (continuous_fst.sub continuous_snd)).continuousOn
    obtain ⟨Md2, hMd2⟩ := hK_comp.exists_bound_of_continuousOn
      (hG_d2.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hprod_nn : ∀ w : Fin m → E4, 0 ≤ ∏ i : Fin m, ‖w i‖ := fun _ =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hprod_cons : ∀ (u : E4) (w : Fin m → E4),
        ∏ i : Fin (m + 1), ‖(Fin.cons (α := fun _ => E4) u w) i‖ = ‖u‖ * ∏ i : Fin m, ‖w i‖ := fun u w => by
      rw [Fin.prod_univ_succ]; simp
    have hint_cons : ∀ (u : E4) (w : Fin m → E4),
        IntegrableOn (fun y : E4 => g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)) B volume := fun u w =>
      (g.continuous.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E4) ℂ (Fin.cons u w)).continuous.comp
        (hG_d1.comp (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact hB_comp
    let C1 : ℝ := volume.real B * (max Mg 0 * max Md1 0)
    let C2 : ℝ := volume.real B * (max Mg 0 * max Md2 0)
    let Lu_bd (u : E4) : ∀ w : Fin m → E4,
        ‖∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)‖ ≤
          C1 * ‖u‖ * ∏ i : Fin m, ‖w i‖ := fun w => by
      calc ‖∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)‖
          ≤ ∫ y in B, ‖g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y in B, (max Mg 0 * max Md1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖)) := by
            refine setIntegral_mono_on (hint_cons u w).norm
              (integrableOn_const hB_comp.measure_lt_top.ne) hB_meas fun y hy => ?_
            rw [norm_mul]
            have hg_le : ‖g y‖ ≤ max Mg 0 := (hMg y hy).trans (le_max_left _ _)
            have hd_le : ‖iteratedFDeriv ℝ (m + 1) G (ξ - y)‖ ≤ max Md1 0 :=
              (hMd1 (ξ, y) ⟨Metric.mem_closedBall_self zero_le_one, hy⟩).trans (le_max_left _ _)
            have hop : ‖iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)‖ ≤
                max Md1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖) := by
              calc _ ≤ ‖iteratedFDeriv ℝ (m + 1) G (ξ - y)‖ * ∏ i : Fin (m + 1), ‖(Fin.cons (α := fun _ => E4) u w) i‖ :=
                    ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 1) G (ξ - y)) (Fin.cons u w)
                _ = ‖iteratedFDeriv ℝ (m + 1) G (ξ - y)‖ * (‖u‖ * ∏ i : Fin m, ‖w i‖) := by rw [hprod_cons]
                _ ≤ max Md1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖) :=
                    mul_le_mul_of_nonneg_right hd_le (mul_nonneg (norm_nonneg u) (hprod_nn w))
            calc ‖g y‖ * ‖iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)‖
                ≤ max Mg 0 * (max Md1 0 * (‖u‖ * ∏ i : Fin m, ‖w i‖)) :=
                  mul_le_mul hg_le hop (norm_nonneg _) (le_max_right _ _)
              _ = _ := by ring
        _ = C1 * ‖u‖ * ∏ i : Fin m, ‖w i‖ := by
            rw [setIntegral_const, smul_eq_mul]; dsimp [C1]; ring
    let Lu (u : E4) : E4 [×m]→L[ℝ] ℂ :=
      MultilinearMap.mkContinuous
        { toFun := fun w => ∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)
          map_update_add' := fun w i a b => by
            have h1 : ∀ y : E4, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u (Function.update w i (a + b))) =
                g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u (Function.update w i a)) +
                g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u (Function.update w i b)) := fun y => by
              have hcu : ∀ z : E4, Fin.cons (α := fun _ => E4) u (Function.update w i z) =
                  Function.update (Fin.cons (α := fun _ => E4) u w) i.succ z := fun z => by
                ext k; cases k using Fin.cases with
                | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
                | succ j => by_cases hj : j = i <;> simp [hj]
              rw [hcu (a + b), hcu a, hcu b, ContinuousMultilinearMap.map_update_add, mul_add]
            simp_rw [h1]
            exact integral_add (hint_cons u _) (hint_cons u _)
          map_update_smul' := fun w i c a => by
            have h1 : ∀ y : E4, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u (Function.update w i (c • a))) =
                c • (g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u (Function.update w i a))) := fun y => by
              have hcu : ∀ z : E4, Fin.cons (α := fun _ => E4) u (Function.update w i z) =
                  Function.update (Fin.cons (α := fun _ => E4) u w) i.succ z := fun z => by
                ext k; cases k using Fin.cases with
                | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
                | succ j => by_cases hj : j = i <;> simp [hj]
              rw [hcu (c • a), hcu a, ContinuousMultilinearMap.map_update_smul, mul_smul_comm]
            simp_rw [h1]
            exact integral_smul c _ }
        (C1 * ‖u‖)
        (Lu_bd u)
    let L : E4 →L[ℝ] (E4 [×m]→L[ℝ] ℂ) :=
      LinearMap.mkContinuous
        { toFun := Lu
          map_add' := fun u₁ u₂ => by
            ext w
            change (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons (u₁ + u₂) w)) =
              (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u₁ w)) +
              (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u₂ w))
            have h1 : ∀ y : E4, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons (u₁ + u₂) w) =
                g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u₁ w) +
                g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u₂ w) := fun y => by
              have hcons : Fin.cons (α := fun _ => E4) (u₁ + u₂) w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 (u₁ + u₂) := by
                ext k; cases k using Fin.cases <;> simp
              have h1' : Fin.cons (α := fun _ => E4) u₁ w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 u₁ := by
                ext k; cases k using Fin.cases <;> simp
              have h2' : Fin.cons (α := fun _ => E4) u₂ w =
                  Function.update (Fin.cons (α := fun _ => E4) u₁ w) 0 u₂ := by
                ext k; cases k using Fin.cases <;> simp
              rw [hcons, ContinuousMultilinearMap.map_update_add, ← h1', ← h2', mul_add]
            simp_rw [h1]
            exact integral_add (hint_cons u₁ w) (hint_cons u₂ w)
          map_smul' := fun c u => by
            ext w
            change (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons (c • u) w)) =
              c • ∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)
            have h1 : ∀ y : E4, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons (c • u) w) =
                c • (g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons u w)) := fun y => by
              have hcons : Fin.cons (α := fun _ => E4) (c • u) w =
                  Function.update (Fin.cons (α := fun _ => E4) u w) 0 (c • u) := by
                ext k; cases k using Fin.cases <;> simp
              have h1' : Fin.cons (α := fun _ => E4) u w =
                  Function.update (Fin.cons (α := fun _ => E4) u w) 0 u := by
                ext k; cases k using Fin.cases <;> simp
              rw [hcons, ContinuousMultilinearMap.map_update_smul, ← h1', mul_smul_comm]
            simp_rw [h1]
            exact integral_smul c _ }
        C1
        (fun u => MultilinearMap.mkContinuous_norm_le _
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (norm_nonneg u)) (Lu_bd u))
    have hpt_tay : ∀ (y : E4), y ∈ B → ∀ (h : E4), ‖h‖ ≤ 1 → ∀ (w : Fin m → E4),
        ‖iteratedFDeriv ℝ m G ((ξ - y) + h) w - iteratedFDeriv ℝ m G (ξ - y) w -
          iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w)‖ ≤
          max Md2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
      intro y hy h hh1 w
      let φ (t : ℝ) : ℂ := iteratedFDeriv ℝ m G ((ξ - y) + t • h) w -
        t • iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
          (iteratedFDeriv ℝ (m + 1) G ((ξ - y) + t • h) (Fin.cons h w) -
            iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m G ((ξ - y) + s • h) w)
            (iteratedFDeriv ℝ (m + 1) G ((ξ - y) + t • h) (Fin.cons h w)) t := by
          have hd := hasDerivAt_iteratedFDeriv_apply hG_smooth m ((ξ - y) + t • h) (Fin.cons (α := fun _ => E4) h w)
          have hsh : (fun s : ℝ => iteratedFDeriv ℝ m G ((ξ - y) + s • h) w) =
              (fun s : ℝ => iteratedFDeriv ℝ m G (((ξ - y) + t • h) + (s - t) • (Fin.cons (α := fun _ => E4) h w) 0)
                (Fin.tail (Fin.cons (α := fun _ => E4) h w))) := by
            ext s; simp only [Fin.cons_zero, Fin.tail_cons]; congr 2; module
          rw [hsh]
          have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (h := fun s : ℝ => s - t) t
            (by simpa [sub_self] using hd) hsub
          simpa [Function.comp_def] using hcomp
        have h2 : HasDerivAt (fun s : ℝ => s • iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w))
            (iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w)) t := by
          simpa using (hasDerivAt_id t).smul_const (iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w))
        exact h1.sub h2
      have hφ_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ (m + 1) G ((ξ - y) + t • h) (Fin.cons h w) -
            iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w)‖ ≤
          max Md2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
        intro t ht
        let ψ (s : ℝ) : ℂ := iteratedFDeriv ℝ (m + 1) G ((ξ - y) + s • (t • h)) (Fin.cons h w)
        have hψ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt ψ (iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w)))
              (Set.Icc 0 1) s := fun s _ => by
          have hd := hasDerivAt_iteratedFDeriv_apply hG_smooth (m + 1) ((ξ - y) + s • (t • h))
            (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w))
          have hsh : ψ = fun u : ℝ => iteratedFDeriv ℝ (m + 1) G
              (((ξ - y) + s • (t • h)) + (u - s) • (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) 0)
              (Fin.tail (Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w))) := by
            ext u; simp only [ψ, Fin.cons_zero, Fin.tail_cons]; congr 2; module
          rw [hsh]
          have hsub : HasDerivAt (fun u : ℝ => u - s) 1 s := (hasDerivAt_id s).sub_const s
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (h := fun u : ℝ => u - s) s
            (by simpa [sub_self] using hd) hsub
          simpa [Function.comp_def] using hcomp.hasDerivWithinAt
        have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w))‖ ≤
            max Md2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := fun s hs => by
          have hmem : ξ + s • (t • h) ∈ Metric.closedBall ξ 1 := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
              Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
            have h1 : t * ‖h‖ ≤ 1 := by
              calc t * ‖h‖ ≤ 1 * 1 := mul_le_mul ht.2 hh1 (norm_nonneg h) zero_le_one
                _ = 1 := one_mul 1
            calc s * (t * ‖h‖) ≤ 1 * 1 := mul_le_mul hs.2 h1 (mul_nonneg ht.1 (norm_nonneg h)) zero_le_one
              _ = 1 := one_mul 1
          have hd2 : ‖iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h))‖ ≤ max Md2 0 := by
            have h1 : ‖iteratedFDeriv ℝ (m + 2) G ((ξ + s • (t • h)) - y)‖ ≤ max Md2 0 :=
              (hMd2 (ξ + s • (t • h), y) ⟨hmem, hy⟩).trans (le_max_left Md2 0)
            rwa [show (ξ + s • (t • h)) - y = (ξ - y) + s • (t • h) by abel] at h1
          have hprod2 : ∏ i : Fin (m + 2), ‖(Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) i‖ =
              t * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖) := by
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            simp [norm_smul, Real.norm_of_nonneg ht.1]
          calc ‖iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h)) (Fin.cons (t • h) (Fin.cons h w))‖
              ≤ ‖iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h))‖ *
                  ∏ i : Fin (m + 2), ‖(Fin.cons (α := fun _ => E4) (t • h) (Fin.cons (α := fun _ => E4) h w)) i‖ :=
                ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h)))
                  (Fin.cons (t • h) (Fin.cons h w))
            _ = ‖iteratedFDeriv ℝ (m + 2) G ((ξ - y) + s • (t • h))‖ *
                  (t * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖)) := by rw [hprod2]
            _ ≤ max Md2 0 * (1 * ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖)) := by
                have hnn : 0 ≤ ‖h‖ * (‖h‖ * ∏ i : Fin m, ‖w i‖) :=
                  mul_nonneg (norm_nonneg h) (mul_nonneg (norm_nonneg h) (hprod_nn w))
                refine mul_le_mul hd2 (by nlinarith [ht.2]) (mul_nonneg (mul_nonneg ht.1 (norm_nonneg h)) (mul_nonneg (norm_nonneg h) (hprod_nn w))) (le_max_right _ _)
            _ = max Md2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by ring
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_d hψ_bd (convex_Icc 0 1)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simpa [ψ] using hmv
      have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hφ_deriv t).hasDerivWithinAt) hφ_lip (convex_Icc 0 1)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have heq : φ 1 - φ 0 = iteratedFDeriv ℝ m G ((ξ - y) + h) w - iteratedFDeriv ℝ m G (ξ - y) w -
          iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w) := by
        simp only [φ, one_smul, zero_smul, add_zero, sub_zero]; abel
      simpa [heq] using hmv2
    have hhasF : HasFDerivAt
        (iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y))) L ξ := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hC2_nn : 0 ≤ C2 := mul_nonneg ENNReal.toReal_nonneg (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : E4) (show 0 < min 1 (c / (C2 + 1)) by positivity)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hh1 : ‖h‖ ≤ 1 := (hh.le).trans (min_le_left _ _)
      have hnorm_le : ‖iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) (ξ + h) -
          iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) ξ - L h‖ ≤
          C2 * ‖h‖ ^ 2 := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
        simp only [ContinuousMultilinearMap.sub_apply]
        have hih1 : iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) (ξ + h) w =
            ∫ y in B, g y * iteratedFDeriv ℝ m (fun z => G (z - y)) (ξ + h) w := ih (ξ + h) w
        have hih2 : iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) ξ w =
            ∫ y in B, g y * iteratedFDeriv ℝ m (fun z => G (z - y)) ξ w := ih ξ w
        rw [hih1, hih2]
        change ‖(∫ y in B, g y * iteratedFDeriv ℝ m (fun z => G (z - y)) (ξ + h) w) -
          (∫ y in B, g y * iteratedFDeriv ℝ m (fun z => G (z - y)) ξ w) -
          (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w))‖ ≤ _
        have hrew_sub : ∀ z : E4, (fun y : E4 => g y * iteratedFDeriv ℝ m (fun u => G (u - y)) z w) =
            fun y : E4 => g y * iteratedFDeriv ℝ m G (z - y) w := fun z => by
          ext y; rw [heq_sub]
        rw [hrew_sub (ξ + h), hrew_sub ξ]
        have hint_m : ∀ z : E4, IntegrableOn (fun y : E4 => g y * iteratedFDeriv ℝ m G (z - y) w) B volume :=
          fun z => (g.continuous.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ w).continuous.comp
            ((hG_smooth.continuous_iteratedFDeriv (by simp)).comp
              (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact hB_comp
        have hsub_int : IntegrableOn (fun y : E4 =>
            g y * iteratedFDeriv ℝ m G (ξ + h - y) w -
            g y * iteratedFDeriv ℝ m G (ξ - y) w) B volume :=
          (hint_m (ξ + h)).sub (hint_m ξ)
        rw [← integral_sub (hint_m (ξ + h)) (hint_m ξ),
          ← integral_sub hsub_int (hint_cons h w)]
        calc ‖∫ y in B, (g y * iteratedFDeriv ℝ m G (ξ + h - y) w -
                g y * iteratedFDeriv ℝ m G (ξ - y) w -
                g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w))‖
            ≤ ∫ y in B, ‖g y * (iteratedFDeriv ℝ m G ((ξ - y) + h) w -
                iteratedFDeriv ℝ m G (ξ - y) w -
                iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons h w))‖ := by
              refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
              dsimp only
              rw [mul_sub, mul_sub, show (ξ - y) + h = ξ + h - y by abel]
          _ ≤ ∫ _y in B, (max Mg 0 * (max Md2 0 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖)) := by
              refine setIntegral_mono_on ?_ (integrableOn_const hB_comp.measure_lt_top.ne) hB_meas fun y hy => ?_
              · refine (((hint_m (ξ + h)).sub (hint_m ξ)).sub (hint_cons h w)).norm.congr (ae_of_all _ fun y => ?_)
                dsimp only [Pi.sub_apply]
                rw [mul_sub, mul_sub, show (ξ - y) + h = ξ + h - y by abel]
              · rw [norm_mul]
                exact mul_le_mul ((hMg y hy).trans (le_max_left _ _)) (hpt_tay y hy h hh1 w)
                  (norm_nonneg _) (le_max_right _ _)
          _ = C2 * ‖h‖ ^ 2 * ∏ i : Fin m, ‖w i‖ := by
              rw [setIntegral_const, smul_eq_mul]; dsimp [C2]; ring
      calc ‖iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) (ξ + h) -
              iteratedFDeriv ℝ m (fun z : E4 => ∫ y in B, g y * G (z - y)) ξ - L h‖
          ≤ C2 * ‖h‖ ^ 2 := hnorm_le
        _ ≤ c * ‖h‖ := by
            have hlt : ‖h‖ < c / (C2 + 1) := lt_of_lt_of_le hh (min_le_right _ _)
            have h1 : C2 * ‖h‖ ≤ c := by
              have h2 : ‖h‖ * (C2 + 1) < c := (lt_div_iff₀ (by positivity)).mp hlt
              nlinarith [norm_nonneg h]
            have hsq : C2 * ‖h‖ ^ 2 = (C2 * ‖h‖) * ‖h‖ := by ring
            rw [hsq]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    rw [iteratedFDeriv_succ_apply_left, hhasF.fderiv]
    change (∫ y in B, g y * iteratedFDeriv ℝ (m + 1) G (ξ - y) (Fin.cons (v 0) (Fin.tail v))) = _
    simp only [Fin.cons_self_tail]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [heq_sub]

set_option maxHeartbeats 800000 in
private lemma exists_countable_dense_schwartz_subset (U : Set E4) (hU : IsOpen U) :
    ∃ G : ℕ → 𝓢(E4, ℂ),
      (∀ n, HasCompactSupport (⇑(G n)) ∧ tsupport (⇑(G n)) ⊆ U) ∧
      ∀ (Z : Config), Z.TranslationBounded →
        (∀ n, HasSum (fun i : Z.Site => (𝓕 (G n) : 𝓢(E4, ℂ)) (Z.pos i)) ((1 / 2 : ℂ) * G n 0)) →
        ∀ g : 𝓢(E4, ℂ), HasCompactSupport (⇑g) → tsupport (⇑g) ⊆ U →
          HasSum (fun i : Z.Site => (𝓕 g : 𝓢(E4, ℂ)) (Z.pos i)) ((1 / 2 : ℂ) * g 0) := by
  -- Countable index of rational bumps with closedBall q (2*r) ⊆ U
  let RatBall := {qr : (Fin 4 → ℚ) × ℚ // 0 < (qr.2 : ℝ) ∧
    Metric.closedBall (ratVec qr.1) (2 * (qr.2 : ℝ)) ⊆ U}
  haveI : Countable RatBall := Subtype.countable
  let bumpOf (b : RatBall) : ContDiffBump (ratVec b.1.1) :=
    ⟨(b.1.2 : ℝ), 2 * (b.1.2 : ℝ), b.2.1, by linarith [b.2.1]⟩
  -- Finite lists of RatBalls produce smooth cutoffs χ = 1 - ∏ (1 - b_j) supported in U
  let chiOf (bs : List RatBall) (ξ : E4) : ℝ :=
    1 - (bs.map fun b => 1 - bumpOf b ξ).prod
  have hchi_smooth : ∀ bs : List RatBall, ContDiff ℝ (⊤ : ℕ∞) (chiOf bs) := by
    intro bs
    refine contDiff_const.sub ?_
    induction bs with
    | nil => simpa using contDiff_const
    | cons b tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (contDiff_const.sub (bumpOf b).contDiff).mul ih
  have hchi_tsupp : ∀ bs : List RatBall, tsupport (chiOf bs) ⊆ U := by
    intro bs
    have hK : IsCompact (⋃ b ∈ bs, Metric.closedBall (ratVec b.1.1) (2 * (b.1.2 : ℝ))) :=
      bs.finite_toSet.isCompact_biUnion fun b _ => isCompact_closedBall _ _
    have hsub : tsupport (chiOf bs) ⊆
        ⋃ b ∈ bs, Metric.closedBall (ratVec b.1.1) (2 * (b.1.2 : ℝ)) := by
      refine closure_minimal ?_ hK.isClosed
      intro ξ hξ
      rw [Function.mem_support] at hξ
      by_contra hnot
      apply hξ
      have hall : ∀ b ∈ bs, bumpOf b ξ = 0 := by
        intro b hb
        have hnb : ξ ∉ Metric.closedBall (ratVec b.1.1) (2 * (b.1.2 : ℝ)) := fun h =>
          hnot (Set.mem_iUnion₂.mpr ⟨b, hb, h⟩)
        have hnt : ξ ∉ tsupport (⇑(bumpOf b)) := by
          simpa [(bumpOf b).tsupport_eq] using hnb
        exact image_eq_zero_of_notMem_tsupport hnt
      have hprod1 : (bs.map fun b => 1 - bumpOf b ξ).prod = 1 := by
        refine List.prod_eq_one fun r hr => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        simp [hall b hb]
      simp [chiOf, hprod1]
    exact hsub.trans (Set.iUnion₂_subset fun b _ => b.2.2)
  have hchi_cs : ∀ bs : List RatBall, HasCompactSupport (chiOf bs) := by
    intro bs
    have hK : IsCompact (⋃ b ∈ bs, Metric.closedBall (ratVec b.1.1) (2 * (b.1.2 : ℝ))) :=
      bs.finite_toSet.isCompact_biUnion fun b _ => isCompact_closedBall _ _
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ hK.isClosed
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    apply hξ
    have hall : ∀ b ∈ bs, bumpOf b ξ = 0 := by
      intro b hb
      have hnb : ξ ∉ Metric.closedBall (ratVec b.1.1) (2 * (b.1.2 : ℝ)) := fun h =>
        hnot (Set.mem_iUnion₂.mpr ⟨b, hb, h⟩)
      have hnt : ξ ∉ tsupport (⇑(bumpOf b)) := by
        simpa [(bumpOf b).tsupport_eq] using hnb
      exact image_eq_zero_of_notMem_tsupport hnt
    have hprod1 : (bs.map fun b => 1 - bumpOf b ξ).prod = 1 := by
      refine List.prod_eq_one fun r hr => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      simp [hall b hb]
    simp [chiOf, hprod1]
  -- Countable index for `(bs, R, list of (q, c))`
  let Idx := List RatBall × ℕ × List ((Fin 4 → ℚ) × (ℚ × ℚ))
  haveI : Countable Idx := inferInstance
  let atomFun (idx : Idx) (ξ : E4) : ℂ :=
    ((chiOf idx.1 ξ : ℝ) : ℂ) *
      (idx.2.2.map fun qc => ratGaussAtom idx.2.1 qc.1 qc.2 ξ).sum
  have hatom_cs : ∀ idx : Idx, HasCompactSupport (atomFun idx) := fun idx =>
    ((hchi_cs idx.1).comp_left Complex.ofReal_zero).mul_right
  have hatom_tsupp : ∀ idx : Idx, tsupport (atomFun idx) ⊆ U := fun idx =>
    (tsupport_mul_subset_left (f := fun ξ => ((chiOf idx.1 ξ : ℝ) : ℂ))).trans
      ((tsupport_comp_subset Complex.ofReal_zero (chiOf idx.1)).trans (hchi_tsupp idx.1))
  have hatom_smooth : ∀ idx : Idx, ContDiff ℝ (⊤ : ℕ∞) (atomFun idx) := by
    intro idx
    refine (Complex.ofRealCLM.contDiff.comp (hchi_smooth idx.1)).mul ?_
    induction idx.2.2 with
    | nil => simpa using contDiff_const
    | cons qc tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_gaussDensity ((idx.2.1 : ℝ) + 1)).comp
          (contDiff_id.sub contDiff_const)))).add ih
  let atom (idx : Idx) : 𝓢(E4, ℂ) := (hatom_cs idx).toSchwartzMap (hatom_smooth idx)
  have hNonempty : Nonempty Idx := ⟨([], 0, [])⟩
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat Idx
  refine ⟨fun n => atom (enum n), fun n => ?_, ?_⟩
  · have heq : ⇑(atom (enum n)) = atomFun (enum n) := by
      ext ξ; simp [atom, HasCompactSupport.toSchwartzMap_toFun]
    exact ⟨heq ▸ hatom_cs (enum n), heq ▸ hatom_tsupp (enum n)⟩
  · intro Z hZ hGn g hg_cs hg_supp
    -- Show `L g = 0` by showing `g` is in the closure of `{atom idx}` in `𝓢(E4, ℂ)`!
    let L : 𝓢(E4, ℂ) → ℂ := fun h =>
      (∑' i : Z.Site, (𝓕 h : 𝓢(E4, ℂ)) (Z.pos i)) - (1 / 2 : ℂ) * h 0
    have hL_cont : Continuous L := tsum_fourier_continuous' hZ
    have hL_atom : ∀ idx : Idx, L (atom idx) = 0 := by
      intro idx
      obtain ⟨n, rfl⟩ := henum_surj idx
      have hhs := hGn n
      dsimp [L]
      rw [hhs.tsum_eq, sub_self]
    have hLg0 : L g = 0 := by
      -- Prove `∀ V ∈ 𝓝 g, ∃ idx, atom idx ∈ V` using `schwartz_withSeminorms`!
      have hg_clos : g ∈ closure (Set.range atom) := by
        rw [mem_closure_iff_nhds]
        intro V hV
        obtain ⟨s, ε, hε, hballV⟩ := ((schwartz_withSeminorms ℝ E4 ℂ).mem_nhds_iff g V).mp hV
        -- First pick finite list `bs : List RatBall` with `chiOf bs = 1` on `tsupport g`
        have hrat_cov : ∀ x ∈ tsupport (⇑g), ∃ b : RatBall,
            x ∈ Metric.ball (ratVec b.1.1) (b.1.2 : ℝ) := by
          intro x hx
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x (hg_supp hx)
          obtain ⟨r, hr0, hr_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ρ / 4 by positivity)
          have hq_ex : ∀ i : Fin 4, ∃ q : ℚ, |x i - (q : ℝ)| < (r : ℝ) / 4 := by
            intro i
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (show x i - (r : ℝ) / 4 < x i + (r : ℝ) / 4 by linarith)
            refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          choose q hq using hq_ex
          have hdist : dist x (ratVec q) < (r : ℝ) := by
            rw [dist_eq_norm]
            have hsq : ‖x - ratVec q‖ ^ 2 < (r : ℝ) ^ 2 := by
              rw [norm_sq_E4]
              have ht : ∀ i : Fin 4, (x i - (q i : ℝ)) ^ 2 < ((r : ℝ) / 4) ^ 2 := fun i => by
                rw [← sq_abs]
                nlinarith [hq i, abs_nonneg (x i - (q i : ℝ))]
              calc ∑ i : Fin 4, ((x - ratVec q) i) ^ 2
                  = ∑ i : Fin 4, (x i - (q i : ℝ)) ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ => by simp [ratVec]
                _ < ∑ _i : Fin 4, ((r : ℝ) / 4) ^ 2 :=
                    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ht i
                _ = (r : ℝ) ^ 2 / 4 := by norm_num; ring
                _ < (r : ℝ) ^ 2 := by nlinarith
            nlinarith [norm_nonneg (x - ratVec q)]
          have hsubU : Metric.closedBall (ratVec q) (2 * (r : ℝ)) ⊆ U := by
            intro y hy
            apply hball
            rw [Metric.mem_ball]
            rw [Metric.mem_closedBall] at hy
            calc dist y x ≤ dist y (ratVec q) + dist (ratVec q) x := dist_triangle _ _ _
              _ = dist y (ratVec q) + dist x (ratVec q) := by rw [dist_comm (ratVec q) x]
              _ < 2 * (r : ℝ) + (r : ℝ) := by linarith
              _ < ρ := by linarith
          exact ⟨⟨(q, r), hr0, hsubU⟩, hdist⟩
        choose b_of hb_of using fun x : tsupport (⇑g) => hrat_cov x.1 x.2
        obtain ⟨sB, hsB⟩ := hg_cs.elim_finite_subcover
          (fun x : tsupport (⇑g) => Metric.ball (ratVec (b_of x).1.1) ((b_of x).1.2 : ℝ))
          (fun _ => Metric.isOpen_ball)
          (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hb_of ⟨x, hx⟩⟩)
        let bs : List RatBall := (sB.image b_of).toList
        have hchi_one : ∀ ξ ∈ tsupport (⇑g), chiOf bs ξ = 1 := by
          intro ξ hξ
          obtain ⟨x, hx_sB, hξ_ball⟩ := Set.mem_iUnion₂.mp (hsB hξ)
          have hb_mem : b_of x ∈ bs := Finset.mem_toList.mpr (Finset.mem_image_of_mem b_of hx_sB)
          have hb1 : bumpOf (b_of x) ξ = 1 :=
            (bumpOf (b_of x)).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ_ball)
          have h0_mem : (0 : ℝ) ∈ bs.map (fun b => 1 - bumpOf b ξ) :=
            List.mem_map.mpr ⟨b_of x, hb_mem, by linarith⟩
          simp [chiOf, List.prod_eq_zero h0_mem]
        have hchi_g : ∀ ξ : E4, ((chiOf bs ξ : ℝ) : ℂ) * g ξ = g ξ := by
          intro ξ
          by_cases hξ : ξ ∈ tsupport (⇑g)
          · simp [hchi_one ξ hξ]
          · simp [image_eq_zero_of_notMem_tsupport hξ]
        -- Compact box `Box` containing `tsupport (chiOf bs)` and `tsupport g`
        obtain ⟨Mbox, hMbox_pos, hMbox⟩ : ∃ Mbox : ℕ, 0 < Mbox ∧
            tsupport (chiOf bs) ∪ tsupport (⇑g) ⊆
              {x : E4 | ∀ i : Fin 4, -(Mbox : ℝ) ≤ x i ∧ x i ≤ (Mbox : ℝ)} := by
          have hcomp : IsCompact (tsupport (chiOf bs) ∪ tsupport (⇑g)) := (hchi_cs bs).union hg_cs
          obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_closedBall (0 : E4)
          refine ⟨Nat.ceil (max R0 0) + 1, Nat.succ_pos _, fun ξ hξ i => ?_⟩
          have hnorm : ‖ξ‖ ≤ R0 := by
            have := hR0 hξ; rwa [Metric.mem_closedBall, dist_zero_right] at this
          have hcoord : |ξ i| ≤ R0 := by
            rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le ξ i).trans hnorm
          have hle : R0 ≤ (Nat.ceil (max R0 0) + 1 : ℕ) := by
            push_cast
            have := Nat.le_ceil (max R0 0)
            linarith [le_max_left R0 0]
          exact abs_le.mp (hcoord.trans hle)
        let Box : Set E4 := {x : E4 | ∀ i : Fin 4, -(Mbox : ℝ) ≤ x i ∧ x i ≤ (Mbox : ℝ)}
        have hBox_comp : IsCompact Box := by
          have hcl : IsClosed Box := by
            have heq : Box = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Icc (-(Mbox : ℝ)) (Mbox : ℝ) := by
              ext x; simp [Box]
            rw [heq]
            exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
          have hbd : Bornology.IsBounded Box := by
            rw [Metric.isBounded_iff_subset_closedBall (0 : E4)]
            refine ⟨2 * (Mbox : ℝ), fun x hx => ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖x‖ ^ 2 ≤ (2 * (Mbox : ℝ)) ^ 2 := by
              rw [norm_sq_E4]
              calc ∑ i : Fin 4, (x i) ^ 2 ≤ ∑ _i : Fin 4, (Mbox : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    have hi := abs_le.mpr (hx i)
                    nlinarith [sq_abs (x i), abs_nonneg (x i)]
                _ = (2 * (Mbox : ℝ)) ^ 2 := by simp; ring
            nlinarith [norm_nonneg x]
          exact Metric.isCompact_of_isClosed_isBounded hcl hbd
        have hBox_meas : MeasurableSet Box := hBox_comp.isClosed.measurableSet
        let K_max : ℕ := s.sup Prod.fst
        let M_max : ℕ := s.sup Prod.snd
        -- Uniform bound on `iteratedFDeriv ℝ m (chiOf bs)` on `Box` for `m ≤ M_max`
        have hchi_bd : ∃ Cχ : ℝ, 1 ≤ Cχ ∧ ∀ m ≤ M_max, ∀ ξ ∈ Box,
            ‖iteratedFDeriv ℝ m (fun z : E4 => ((chiOf bs z : ℝ) : ℂ)) ξ‖ ≤ Cχ := by
          have h1 : ∀ m : Fin (M_max + 1), ∃ C : ℝ, ∀ ξ ∈ Box,
              ‖iteratedFDeriv ℝ m.1 (fun z : E4 => ((chiOf bs z : ℝ) : ℂ)) ξ‖ ≤ C := fun m =>
            hBox_comp.exists_bound_of_continuousOn
              ((Complex.ofRealCLM.contDiff.comp (hchi_smooth bs)).continuous_iteratedFDeriv
                (by simp)).continuousOn
          choose C_of hC_of using h1
          refine ⟨max 1 (∑ m : Fin (M_max + 1), max (C_of m) 0), le_max_left _ _, fun m hm ξ hξ => ?_⟩
          have hle := hC_of ⟨m, Nat.lt_succ_of_le hm⟩ ξ hξ
          have hsum := Finset.single_le_sum (f := fun j : Fin (M_max + 1) => max (C_of j) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
          linarith [le_max_left (C_of ⟨m, Nat.lt_succ_of_le hm⟩) 0, le_max_right 1 (∑ j, max (C_of j) 0)]
        obtain ⟨Cχ, hCχ1, hCχ⟩ := hchi_bd
        let R_box : ℝ := 2 * (Mbox : ℝ) + 1
        let C_mult : ℝ := R_box ^ K_max * (2 ^ M_max * Cχ)
        have hCmult_pos : 0 < C_mult := by positivity
        set δ : ℝ := ε / (2 * C_mult)
        have hδ_pos : 0 < δ := by positivity
        -- Step 1: Choose integer `R : ℕ` so Gaussian mollification `g_R` satisfies `‖D^m (g - g_R)‖ < δ / 2` on `Box` for `m ≤ M_max`
        have hex_R : ∃ R : ℕ, ∀ m ≤ M_max, ∀ ξ ∈ Box,
            ‖iteratedFDeriv ℝ m (⇑g) ξ -
              iteratedFDeriv ℝ m (fun z : E4 => ∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • g (z - y)) ξ‖ <
              δ / 2 := by
          have h1m : ∀ m : Fin (M_max + 1), ∃ R_m : ℕ, ∀ R ≥ R_m, ∀ ξ ∈ Box,
              ∀ w : Fin m.1 → E4,
              ‖iteratedFDeriv ℝ m.1 (⇑g) ξ w -
                ∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • iteratedFDeriv ℝ m.1 (⇑g) (ξ - y) w‖ ≤
                (δ / 3) * ∏ i : Fin m.1, ‖w i‖ := by
            intro m
            let F := iteratedFDeriv ℝ m.1 (⇑g)
            have hF_cont : Continuous F := (g.smooth ⊤).continuous_iteratedFDeriv (by simp)
            have hF_supp : tsupport F ⊆ tsupport (⇑g) := tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (n := m.1)
            have hF_cs : HasCompactSupport F := hg_cs.of_isClosed_subset (isClosed_tsupport _) hF_supp
            have hF_uc : UniformContinuous F := hF_cs.uniformContinuous_of_continuous hF_cont
            obtain ⟨M_F, hMF⟩ := g.decay' 0 m.1
            have hMF_bd : ∀ z : E4, ‖F z‖ ≤ max M_F 0 := fun z => by
              have h := hMF z; simp only [pow_zero, one_mul] at h; exact h.trans (le_max_left _ _)
            obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hF_uc (δ / 6) (by positivity)
            have htail : ∃ R_m : ℕ, ∀ R ≥ R_m,
                ∫ y in (Metric.ball (0 : E4) η)ᶜ, gaussDensity ((R : ℝ) + 1) y ≤
                  δ / (12 * (max M_F 0 + 1)) := by
              have hlim_exp : Tendsto (fun R : ℕ =>
                  (16 : ℝ) * Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2)) atTop (𝓝 0) := by
                have h1 : Tendsto (fun R : ℕ => -(((R : ℝ) + 1) / 2) * η ^ 2) atTop atBot := by
                  have hlin : Tendsto (fun R : ℕ => ((R : ℝ) + 1) * (η ^ 2 / 2)) atTop atTop :=
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by positivity)
                  have hneg : Tendsto (fun R : ℕ => -(((R : ℝ) + 1) * (η ^ 2 / 2))) atTop atBot :=
                    tendsto_neg_atTop_atBot.comp hlin
                  exact hneg.congr fun R => by ring
                simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 16
              obtain ⟨R_m, hRm⟩ := (Metric.tendsto_atTop.mp hlim_exp _
                (show (0 : ℝ) < δ / (12 * (max M_F 0 + 1)) by positivity))
              refine ⟨R_m, fun R hR => ?_⟩
              have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
              have hhalf : (0 : ℝ) < ((R : ℝ) + 1) / 2 := by positivity
              have hpt : ∀ y ∈ (Metric.ball (0 : E4) η)ᶜ,
                  gaussDensity ((R : ℝ) + 1) y ≤
                  (16 * Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2)) *
                    gaussDensity (((R : ℝ) + 1) / 2) y := by
                intro y hy
                simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hy
                have hsq : η ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
                unfold gaussDensity
                have hpi3 : (1 : ℝ) / 2 ≤ 3 * Real.pi / 4 * ((R : ℝ) + 1) := by
                  have hpi30 : (3 : ℝ) < Real.pi := Real.pi_gt_three
                  have hRge1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
                  nlinarith
                have hexp : Real.exp (-Real.pi * ((R : ℝ) + 1) ^ 2 * ‖y‖ ^ 2) =
                    Real.exp (-Real.pi * (((R : ℝ) + 1) / 2) ^ 2 * ‖y‖ ^ 2) *
                    Real.exp (-(3 * Real.pi / 4) * ((R : ℝ) + 1) ^ 2 * ‖y‖ ^ 2) := by
                  rw [← Real.exp_add]; congr 1; ring
                have hexp_le : Real.exp (-(3 * Real.pi / 4) * ((R : ℝ) + 1) ^ 2 * ‖y‖ ^ 2) ≤
                    Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hRnn : 0 ≤ (R : ℝ) + 1 := by positivity
                  have h1a : ((R : ℝ) + 1) / 2 ≤ (3 * Real.pi / 4) * ((R : ℝ) + 1) ^ 2 := by
                    have := mul_le_mul_of_nonneg_right hpi3 hRnn
                    linarith
                  nlinarith [sq_nonneg η, sq_nonneg ‖y‖]
                have hpref : ((R : ℝ) + 1) ^ 4 = 16 * (((R : ℝ) + 1) / 2) ^ 4 := by ring
                rw [hexp, hpref]
                have hnn : 0 ≤ (((R : ℝ) + 1) / 2) ^ 4 *
                    Real.exp (-Real.pi * (((R : ℝ) + 1) / 2) ^ 2 * ‖y‖ ^ 2) := by positivity
                nlinarith [Real.exp_pos (-(((R : ℝ) + 1) / 2) * η ^ 2)]
              calc ∫ y in (Metric.ball (0 : E4) η)ᶜ, gaussDensity ((R : ℝ) + 1) y
                  ≤ ∫ y in (Metric.ball (0 : E4) η)ᶜ,
                      (16 * Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2)) *
                        gaussDensity (((R : ℝ) + 1) / 2) y :=
                    setIntegral_mono_on (gaussDensity_integrable hR1).integrableOn
                      ((gaussDensity_integrable hhalf).const_mul _).integrableOn
                      measurableSet_ball.compl hpt
                _ ≤ ∫ y : E4, (16 * Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2)) *
                      gaussDensity (((R : ℝ) + 1) / 2) y :=
                    setIntegral_le_integral ((gaussDensity_integrable hhalf).const_mul _)
                      (ae_of_all _ fun y => mul_nonneg (by positivity) (gaussDensity_nonneg _ y))
                _ = 16 * Real.exp (-(((R : ℝ) + 1) / 2) * η ^ 2) := by
                    rw [integral_const_mul, gaussDensity_integral hhalf, mul_one]
                _ ≤ δ / (12 * (max M_F 0 + 1)) := by
                    have h := hRm R hR
                    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
                    exact h.le
            obtain ⟨R_m, hRm⟩ := htail
            refine ⟨R_m, fun R hR ξ _ w => ?_⟩
            have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
            have hprod_nn : 0 ≤ ∏ i : Fin m.1, ‖w i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
            have hF_eq : F ξ w = ∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w := by
              rw [integral_smul_const, gaussDensity_integral hR1, one_smul]
            have hint1 : Integrable (fun y : E4 => (gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w) volume :=
              (gaussDensity_integrable hR1).smul_const _
            have hint2 : Integrable (fun y : E4 => (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w) volume := by
              refine ((gaussDensity_integrable hR1).mul_const (max M_F 0 * ∏ i : Fin m.1, ‖w i‖)).mono'
                ((gaussDensity_continuous _).aestronglyMeasurable.smul
                  (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m.1 => E4) ℂ w).continuous.comp
                    (hF_cont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable)
                (ae_of_all _ fun y => ?_)
              rw [norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg _ y)]
              exact mul_le_mul_of_nonneg_left
                ((ContinuousMultilinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (hMF_bd _) hprod_nn))
                (gaussDensity_nonneg _ y)
            change ‖F ξ w - ∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w‖ ≤ _
            rw [hF_eq, ← integral_sub hint1 hint2]
            have hrew : ∀ y : E4,
                ‖(gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w -
                  (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w‖ =
                gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖ := fun y => by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gaussDensity_nonneg _ y)]
            have hsplit : ∫ y : E4, ‖(gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w -
                (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w‖ =
              (∫ y in Metric.ball (0 : E4) η,
                gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖) +
              (∫ y in (Metric.ball (0 : E4) η)ᶜ,
                gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖) := by
              simp_rw [hrew]
              have hint_all : Integrable (fun y : E4 =>
                  gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖) volume :=
                (hint1.sub hint2).norm.congr (ae_of_all _ hrew)
              exact (integral_add_compl measurableSet_ball hint_all).symm
            have hpart1 : ∫ y in Metric.ball (0 : E4) η,
                gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖ ≤ (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := by
              calc ∫ y in Metric.ball (0 : E4) η,
                    gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖
                  ≤ ∫ y in Metric.ball (0 : E4) η, gaussDensity ((R : ℝ) + 1) y * ((δ / 6) * ∏ i : Fin m.1, ‖w i‖) := by
                    refine setIntegral_mono_on ?_ ((gaussDensity_integrable hR1).mul_const _).integrableOn
                      measurableSet_ball fun y hy => ?_
                    · exact ((hint1.sub hint2).norm.congr (ae_of_all _ hrew)).integrableOn
                    · refine mul_le_mul_of_nonneg_left ?_ (gaussDensity_nonneg _ y)
                      have hdy : dist ξ (ξ - y) < η := by
                        rw [Metric.mem_ball, dist_zero_right] at hy
                        simpa [dist_eq_norm] using hy
                      have hdiff : ‖F ξ - F (ξ - y)‖ ≤ δ / 6 := (dist_eq_norm (F ξ) (F (ξ - y)) ▸ hη hdy).le
                      calc ‖F ξ w - F (ξ - y) w‖ = ‖(F ξ - F (ξ - y)) w‖ := rfl
                        _ ≤ ‖F ξ - F (ξ - y)‖ * ∏ i : Fin m.1, ‖w i‖ := ContinuousMultilinearMap.le_opNorm (F ξ - F (ξ - y)) w
                        _ ≤ (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := mul_le_mul_of_nonneg_right hdiff hprod_nn
                _ ≤ ∫ y : E4, gaussDensity ((R : ℝ) + 1) y * ((δ / 6) * ∏ i : Fin m.1, ‖w i‖) :=
                    setIntegral_le_integral ((gaussDensity_integrable hR1).mul_const _)
                      (ae_of_all _ fun y => mul_nonneg (gaussDensity_nonneg _ y) (by positivity))
                _ = (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := by rw [integral_mul_const, gaussDensity_integral hR1, one_mul]
            have hpart2 : ∫ y in (Metric.ball (0 : E4) η)ᶜ,
                gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖ ≤
                (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := by
              calc ∫ y in (Metric.ball (0 : E4) η)ᶜ,
                    gaussDensity ((R : ℝ) + 1) y * ‖F ξ w - F (ξ - y) w‖
                  ≤ ∫ y in (Metric.ball (0 : E4) η)ᶜ,
                      gaussDensity ((R : ℝ) + 1) y * (2 * max M_F 0 * ∏ i : Fin m.1, ‖w i‖) := by
                    refine setIntegral_mono_on ?_ ((gaussDensity_integrable hR1).mul_const _).integrableOn
                      measurableSet_ball.compl fun y _ => ?_
                    · exact ((hint1.sub hint2).norm.congr (ae_of_all _ hrew)).integrableOn
                    · refine mul_le_mul_of_nonneg_left ?_ (gaussDensity_nonneg _ y)
                      have h1 : ‖F ξ - F (ξ - y)‖ ≤ 2 * max M_F 0 := by
                        calc ‖F ξ - F (ξ - y)‖ ≤ ‖F ξ‖ + ‖F (ξ - y)‖ := norm_sub_le _ _
                          _ ≤ max M_F 0 + max M_F 0 := add_le_add (hMF_bd _) (hMF_bd _)
                          _ = 2 * max M_F 0 := by ring
                      calc ‖F ξ w - F (ξ - y) w‖ = ‖(F ξ - F (ξ - y)) w‖ := rfl
                        _ ≤ ‖F ξ - F (ξ - y)‖ * ∏ i : Fin m.1, ‖w i‖ := ContinuousMultilinearMap.le_opNorm (F ξ - F (ξ - y)) w
                        _ ≤ 2 * max M_F 0 * ∏ i : Fin m.1, ‖w i‖ := mul_le_mul_of_nonneg_right h1 hprod_nn
                _ = (2 * max M_F 0 * ∏ i : Fin m.1, ‖w i‖) *
                      ∫ y in (Metric.ball (0 : E4) η)ᶜ, gaussDensity ((R : ℝ) + 1) y := by
                    rw [integral_mul_const, mul_comm]
                _ ≤ (2 * max M_F 0 * ∏ i : Fin m.1, ‖w i‖) * (δ / (12 * (max M_F 0 + 1))) :=
                    mul_le_mul_of_nonneg_left (hRm R hR) (by positivity)
                _ ≤ (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := by
                    have hM_nn : 0 ≤ max M_F 0 := le_max_right _ _
                    have hlt1 : max M_F 0 / (max M_F 0 + 1) ≤ 1 := by
                      rw [div_le_one (by linarith)]; linarith
                    have hrew2 : (2 * max M_F 0 * ∏ i : Fin m.1, ‖w i‖) * (δ / (12 * (max M_F 0 + 1))) =
                        ((δ / 6) * ∏ i : Fin m.1, ‖w i‖) * (max M_F 0 / (max M_F 0 + 1)) := by
                      have hne : max M_F 0 + 1 ≠ 0 := by linarith
                      field_simp [hne]; ring
                    rw [hrew2]
                    nlinarith [mul_nonneg (show 0 ≤ δ / 6 by positivity) hprod_nn]
            calc ‖∫ y : E4, ((gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w -
                    (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w)‖
                ≤ ∫ y : E4, ‖(gaussDensity ((R : ℝ) + 1) y : ℝ) • F ξ w -
                    (gaussDensity ((R : ℝ) + 1) y : ℝ) • F (ξ - y) w‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ (δ / 6) * ∏ i : Fin m.1, ‖w i‖ + (δ / 6) * ∏ i : Fin m.1, ‖w i‖ := by linarith
              _ = (δ / 3) * ∏ i : Fin m.1, ‖w i‖ := by ring
          choose R_of hR_of using h1m
          let R : ℕ := Finset.univ.sup R_of
          refine ⟨R, fun m hm ξ hξ => ?_⟩
          refine lt_of_le_of_lt (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_)
            (by linarith : δ / 3 < δ / 2)
          simp only [ContinuousMultilinearMap.sub_apply]
          rw [iteratedFDeriv_conv_gauss g hg_cs ((R : ℝ) + 1) (by positivity) m ξ w]
          exact hR_of ⟨m, Nat.lt_succ_of_le hm⟩ R (Finset.le_sup (f := R_of) (Finset.mem_univ _)) ξ hξ w
        obtain ⟨R, hR_approx⟩ := hex_R
        have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
        -- Rewrite `g_R(z)` as `∫ y in Box, g y * gaussDensity (R+1) (z - y)` by change of variables
        have hgR_eq : ∀ z : E4,
            (∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • g (z - y)) =
            ∫ y in Box, g y * ((gaussDensity ((R : ℝ) + 1) (z - y) : ℝ) : ℂ) := by
          intro z
          have hsub_cov : (∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • g (z - y)) =
              ∫ y : E4, g y * ((gaussDensity ((R : ℝ) + 1) (z - y) : ℝ) : ℂ) := by
            have h1 := MeasureTheory.integral_sub_left_eq_self
              (fun y : E4 => g y * ((gaussDensity ((R : ℝ) + 1) (z - y) : ℝ) : ℂ)) volume z
            rw [← h1]
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            simp only [sub_sub_cancel, Complex.real_smul]
            ring
          rw [hsub_cov]
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have hy_not : y ∉ tsupport (⇑g) := fun h => hy (hMbox (Or.inr h))
          simp [image_eq_zero_of_notMem_tsupport hy_not]
        -- Step 2: Riemann sum approximation of `∫ y in Box, g y • D^m G (ξ - y)` uniformly on `Box` for `m ≤ M_max`
        let G : E4 → ℂ := fun w => ((gaussDensity ((R : ℝ) + 1) w : ℝ) : ℂ)
        have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
          Complex.ofRealCLM.contDiff.comp (contDiff_gaussDensity ((R : ℝ) + 1))
        -- For each `m ≤ M_max`, `(ξ, y) ↦ g y • D^m G (ξ - y)` is uniformly continuous on `Box × Box`
        have hex_L : ∃ L : ℕ, 0 < L ∧ ∀ m ≤ M_max, ∀ ξ ∈ Box, ∀ y₁ ∈ Box, ∀ y₂ ∈ Box,
            (∀ i : Fin 4, |y₁ i - y₂ i| ≤ 1 / (L : ℝ)) →
            ‖g y₁ • iteratedFDeriv ℝ m G (ξ - y₁) - g y₂ • iteratedFDeriv ℝ m G (ξ - y₂)‖ ≤
              δ / (4 * (2 * (Mbox : ℝ)) ^ 4) := by
          have h1m : ∀ m : Fin (M_max + 1), ∃ L_m : ℕ, 0 < L_m ∧
              ∀ ξ ∈ Box, ∀ y₁ ∈ Box, ∀ y₂ ∈ Box,
                (∀ i : Fin 4, |y₁ i - y₂ i| ≤ 1 / (L_m : ℝ)) →
                ‖g y₁ • iteratedFDeriv ℝ m.1 G (ξ - y₁) - g y₂ • iteratedFDeriv ℝ m.1 G (ξ - y₂)‖ ≤
                  δ / (4 * (2 * (Mbox : ℝ)) ^ 4) := by
            intro m
            let H : E4 × E4 → ContinuousMultilinearMap ℝ (fun _ : Fin m.1 => E4) ℂ :=
              fun p => g p.2 • iteratedFDeriv ℝ m.1 G (p.1 - p.2)
            have hH_cont : Continuous H :=
              (g.continuous.comp continuous_snd).smul
                ((hG_smooth.continuous_iteratedFDeriv (by simp)).comp
                  (continuous_fst.sub continuous_snd))
            have hH_uc : UniformContinuousOn H (Box ×ˢ Box) :=
              (hBox_comp.prod hBox_comp).uniformContinuousOn_of_continuous hH_cont.continuousOn
            have hε' : 0 < δ / (4 * (2 * (Mbox : ℝ)) ^ 4) := by positivity
            obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hH_uc _ hε'
            let L_m : ℕ := Nat.floor (4 / η) + 1
            refine ⟨L_m, Nat.succ_pos _, fun ξ hξ y₁ hy₁ y₂ hy₂ hdiff => ?_⟩
            have hdist : dist (ξ, y₁) (ξ, y₂) < η := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
              have hsq : ‖y₁ - y₂‖ ^ 2 ≤ 4 * (1 / (L_m : ℝ)) ^ 2 := by
                rw [norm_sq_E4]
                calc ∑ i : Fin 4, ((y₁ - y₂) i) ^ 2
                    ≤ ∑ _i : Fin 4, (1 / (L_m : ℝ)) ^ 2 := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      have hi := hdiff i
                      simp only [PiLp.sub_apply]
                      rw [← sq_abs]
                      nlinarith [abs_nonneg (y₁ i - y₂ i)]
                  _ = 4 * (1 / (L_m : ℝ)) ^ 2 := by simp
              have hnorm_le : ‖y₁ - y₂‖ ≤ 2 / (L_m : ℝ) := by
                have hLm : (0 : ℝ) < (L_m : ℝ) := by positivity
                have h2pos : 0 ≤ 2 / (L_m : ℝ) := by positivity
                have hsq2 : (2 / (L_m : ℝ)) ^ 2 = 4 * (1 / (L_m : ℝ)) ^ 2 := by ring
                nlinarith [norm_nonneg (y₁ - y₂)]
              have h2Lm : 2 / (L_m : ℝ) < η := by
                have hLm : (0 : ℝ) < (L_m : ℝ) := by positivity
                have hfl : 4 / η < (L_m : ℝ) := by
                  dsimp [L_m]; push_cast; exact Nat.lt_floor_add_one _
                rw [div_lt_iff₀ hLm]
                rw [div_lt_iff₀ hη_pos] at hfl
                linarith
              linarith
            simpa [H, dist_eq_norm] using (hη (ξ, y₁) ⟨hξ, hy₁⟩ (ξ, y₂) ⟨hξ, hy₂⟩ hdist).le
          choose L_of hL_pos hL_of using h1m
          let L : ℕ := max 1 (Finset.univ.sup L_of)
          refine ⟨L, by positivity, fun m hm ξ hξ y₁ hy₁ y₂ hy₂ hdiff => ?_⟩
          have hLge : L_of ⟨m, Nat.lt_succ_of_le hm⟩ ≤ L :=
            (Finset.le_sup (f := L_of) (Finset.mem_univ _)).trans (le_max_right _ _)
          refine hL_of ⟨m, Nat.lt_succ_of_le hm⟩ ξ hξ y₁ hy₁ y₂ hy₂ fun i => ?_
          have hinv : 1 / (L : ℝ) ≤ 1 / (L_of ⟨m, Nat.lt_succ_of_le hm⟩ : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast hL_pos _) (by exact_mod_cast hLge)
          exact (hdiff i).trans hinv
        obtain ⟨L, hL_pos, hL_uc⟩ := hex_L
        -- Partition `Box = [-Mbox, Mbox]⁴` into `(2 * Mbox * L)⁴` subcubes of side `1 / L`
        let Nsub : ℕ := 2 * Mbox * L
        have hNsub_pos : 0 < Nsub := by positivity
        let cellIdx := Fin 4 → Fin Nsub
        let cellPt (k : cellIdx) : Fin 4 → ℚ := fun i =>
          -(Mbox : ℚ) + ((k i).val : ℚ) / (L : ℚ)
        let cellSet (k : cellIdx) : Set E4 :=
          {y : E4 | ∀ i : Fin 4, -(Mbox : ℝ) + ((k i).val : ℝ) / (L : ℝ) ≤ y i ∧
            y i < -(Mbox : ℝ) + (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ)}
        have hcell_meas : ∀ k : cellIdx, MeasurableSet (cellSet k) := fun k => by
          have heq : cellSet k = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹'
              Set.Ico (-(Mbox : ℝ) + ((k i).val : ℝ) / (L : ℝ))
                (-(Mbox : ℝ) + (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ)) := by
            ext y; simp [cellSet]
          rw [heq]
          exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
        have hcell_sub : ∀ k : cellIdx, cellSet k ⊆ Box := by
          intro k y hy i
          have hi := hy i
          have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
          have hk1 : ((k i).val + 1 : ℕ) ≤ 2 * Mbox * L := (k i).isLt
          have hk1r : (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ 2 * (Mbox : ℝ) := by
            rw [div_le_iff₀ hLposr]
            have h1 : (((k i).val + 1 : ℕ) : ℝ) ≤ 2 * (Mbox : ℝ) * (L : ℝ) := by exact_mod_cast hk1
            exact h1
          refine ⟨by linarith [div_nonneg (Nat.cast_nonneg (k i).val) hLposr.le, hi.1], by linarith [hi.2]⟩
        have hpt_mem : ∀ k : cellIdx, ratVec (cellPt k) ∈ Box := by
          intro k i
          simp only [ratVec, cellPt, PiLp.toLp_apply, Rat.cast_add, Rat.cast_neg, Rat.cast_natCast,
            Rat.cast_div]
          have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
          have hk : ((k i).val : ℝ) / (L : ℝ) ≤ 2 * (Mbox : ℝ) := by
            rw [div_le_iff₀ hLposr]
            have : ((k i).val : ℝ) ≤ ((2 * Mbox * L : ℕ) : ℝ) := by
              exact_mod_cast (k i).isLt.le
            push_cast at this; linarith
          exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (k i).val) hLposr.le], by linarith⟩
        have hcell_vol : ∀ k : cellIdx, volume.real (cellSet k) = (1 / (L : ℝ)) ^ 4 := by
          intro k
          have hvol_pi : volume (cellSet k) =
              ∏ i : Fin 4, volume (Set.Ico (-(Mbox : ℝ) + ((k i).val : ℝ) / (L : ℝ))
                (-(Mbox : ℝ) + (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ))) := by
            have hmp := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
              (s := cellSet k) (hcell_meas k).nullMeasurableSet
            rw [← hmp]
            have hpre : (WithLp.toLp 2 : (Fin 4 → ℝ) → E4) ⁻¹' cellSet k =
                Set.pi Set.univ fun i : Fin 4 =>
                  Set.Ico (-(Mbox : ℝ) + ((k i).val : ℝ) / (L : ℝ))
                    (-(Mbox : ℝ) + (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              ext y; simp [cellSet]
            rw [hpre, MeasureTheory.volume_pi_pi]
          rw [Measure.real, hvol_pi, ENNReal.toReal_prod]
          have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
          calc ∏ i : Fin 4, (volume (Set.Ico (-(Mbox : ℝ) + ((k i).val : ℝ) / (L : ℝ))
                (-(Mbox : ℝ) + (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ)))).toReal
              = ∏ _i : Fin 4, (1 / (L : ℝ)) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [Real.volume_Ico, ENNReal.toReal_ofReal]
                · push_cast; field_simp; ring
                · push_cast; rw [sub_nonneg]; field_simp; linarith
            _ = (1 / (L : ℝ)) ^ 4 := by simp
        have hcell_disj : Pairwise (fun k₁ k₂ => Disjoint (cellSet k₁) (cellSet k₂)) := by
          intro k₁ k₂ hne
          rw [Function.ne_iff] at hne
          obtain ⟨i, hi⟩ := hne
          rw [Set.disjoint_left]
          intro y hy₁ hy₂
          have h1 := hy₁ i
          have h2 := hy₂ i
          have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
          · have hle : ((k₁ i).val + 1 : ℕ) ≤ (k₂ i).val := hlt
            have hler : (((k₁ i).val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ ((k₂ i).val : ℝ) / (L : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle) hLposr.le
            linarith [h1.2, h2.1]
          · have hle : ((k₂ i).val + 1 : ℕ) ≤ (k₁ i).val := hgt
            have hler : (((k₂ i).val + 1 : ℕ) : ℝ) / (L : ℝ) ≤ ((k₁ i).val : ℝ) / (L : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle) hLposr.le
            linarith [h2.2, h1.1]
        have hbox_ae_eq : (⋃ k : cellIdx, cellSet k) =ᵐ[volume] Box := by
          have hsub : (⋃ k : cellIdx, cellSet k) ⊆ Box := Set.iUnion_subset hcell_sub
          let OpenBox : Set E4 := {y : E4 | ∀ i : Fin 4, -(Mbox : ℝ) ≤ y i ∧ y i < (Mbox : ℝ)}
          have hOpen_meas : MeasurableSet OpenBox := by
            have heq : OpenBox = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Ico (-(Mbox : ℝ)) (Mbox : ℝ) := by
              ext y; simp [OpenBox]
            rw [heq]
            exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
          have hopen_sub : OpenBox ⊆ ⋃ k : cellIdx, cellSet k := by
            intro y hy
            have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
            have hk_lt : ∀ i : Fin 4, Nat.floor ((y i + (Mbox : ℝ)) * (L : ℝ)) < Nsub := by
              intro i
              have hi := hy i
              have hlt : (y i + (Mbox : ℝ)) * (L : ℝ) < (Nsub : ℝ) := by
                have : y i + (Mbox : ℝ) < 2 * (Mbox : ℝ) := by linarith [hi.2]
                dsimp [Nsub]; push_cast; nlinarith
              exact (Nat.floor_lt (by nlinarith [hi.1])).mpr hlt
            refine Set.mem_iUnion.mpr ⟨fun i => ⟨Nat.floor ((y i + (Mbox : ℝ)) * (L : ℝ)), hk_lt i⟩,
              fun i => ?_⟩
            have hi := hy i
            have hnn : 0 ≤ (y i + (Mbox : ℝ)) * (L : ℝ) := by nlinarith [hi.1]
            have hfl1 := Nat.floor_le hnn
            have hfl2 := Nat.lt_floor_add_one ((y i + (Mbox : ℝ)) * (L : ℝ))
            constructor
            · have : (Nat.floor ((y i + (Mbox : ℝ)) * (L : ℝ)) : ℝ) / (L : ℝ) ≤ y i + (Mbox : ℝ) :=
                (div_le_iff₀ hLposr).mpr hfl1
              linarith
            · have : y i + (Mbox : ℝ) < (((Nat.floor ((y i + (Mbox : ℝ)) * (L : ℝ)) + 1 : ℕ) : ℝ)) / (L : ℝ) := by
                rw [lt_div_iff₀ hLposr]; push_cast; linarith
              linarith
          have hvol_eq : volume OpenBox = volume Box := by
            have hmp1 := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
              (s := OpenBox) hOpen_meas.nullMeasurableSet
            have hmp2 := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
              (s := Box) hBox_meas.nullMeasurableSet
            rw [← hmp1, ← hmp2]
            have hpre1 : (WithLp.toLp 2 : (Fin 4 → ℝ) → E4) ⁻¹' OpenBox =
                Set.pi Set.univ fun _ : Fin 4 => Set.Ico (-(Mbox : ℝ)) (Mbox : ℝ) := by
              ext y; simp [OpenBox]
            have hpre2 : (WithLp.toLp 2 : (Fin 4 → ℝ) → E4) ⁻¹' Box =
                Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-(Mbox : ℝ)) (Mbox : ℝ) := by
              ext y
              simp only [Set.mem_preimage, Set.mem_setOf_eq, Box, Set.mem_pi, Set.mem_univ,
                Set.mem_Icc, true_implies]
            rw [hpre1, hpre2, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi]
            refine Finset.prod_congr rfl fun _ _ => by rw [Real.volume_Ico, Real.volume_Icc]
          have hdiff0 : volume (Box \ ⋃ k : cellIdx, cellSet k) = 0 := by
            have hsub2 : Box \ ⋃ k : cellIdx, cellSet k ⊆ Box \ OpenBox :=
              Set.diff_subset_diff_right hopen_sub
            have hIco_sub : OpenBox ⊆ Box := fun y hy i => ⟨(hy i).1, (hy i).2.le⟩
            have hzero : volume (Box \ OpenBox) = 0 := by
              rw [measure_diff hIco_sub hOpen_meas.nullMeasurableSet
                (ne_of_lt (lt_of_le_of_lt (measure_mono hIco_sub) hBox_comp.measure_lt_top)),
                hvol_eq, tsub_self]
            exact measure_mono_null hsub2 hzero
          exact MeasureTheory.ae_eq_set.mpr
            ⟨by simp [Set.diff_eq_empty.mpr hsub], hdiff0⟩
        -- Uniform bound on `‖iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))‖` over `ξ ∈ Box`, `k`, `m ≤ M_max`
        have hG_bd : ∃ CG : ℝ, 1 ≤ CG ∧ ∀ m ≤ M_max, ∀ ξ ∈ Box, ∀ k : cellIdx,
            ‖iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))‖ ≤ CG := by
          have h1 : ∀ m : Fin (M_max + 1), ∃ C : ℝ, ∀ p ∈ Box ×ˢ Box,
              ‖iteratedFDeriv ℝ m.1 G (p.1 - p.2)‖ ≤ C := fun m =>
            (hBox_comp.prod hBox_comp).exists_bound_of_continuousOn
              ((hG_smooth.continuous_iteratedFDeriv (by simp)).comp
                (continuous_fst.sub continuous_snd)).continuousOn
          choose CG_of hCG_of using h1
          refine ⟨max 1 (∑ m : Fin (M_max + 1), max (CG_of m) 0), le_max_left _ _, fun m hm ξ hξ k => ?_⟩
          have hle := hCG_of ⟨m, Nat.lt_succ_of_le hm⟩ (ξ, ratVec (cellPt k)) ⟨hξ, hpt_mem k⟩
          have hsum := Finset.single_le_sum (f := fun j : Fin (M_max + 1) => max (CG_of j) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
          linarith [le_max_left (CG_of ⟨m, Nat.lt_succ_of_le hm⟩) 0, le_max_right 1 (∑ j, max (CG_of j) 0)]
        obtain ⟨CG, hCG1, hCG⟩ := hG_bd
        -- Round `(1 / L)^4 * g (ratVec (cellPt k))` to a rational complex `c_k`
        let rad : ℝ := δ / (8 * ((Fintype.card cellIdx : ℝ) + 1) * CG)
        have hrad_pos : 0 < rad := by positivity
        have hex_c : ∀ k : cellIdx, ∃ c : ℚ × ℚ,
            ‖((1 / (L : ℝ)) ^ 4 : ℂ) * g (ratVec (cellPt k)) - ratComplex c‖ < rad := by
          intro k
          set z : ℂ := ((1 / (L : ℝ)) ^ 4 : ℂ) * g (ratVec (cellPt k))
          obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z.re - rad / 2 < z.re + rad / 2 by linarith)
          obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z.im - rad / 2 < z.im + rad / 2 by linarith)
          refine ⟨(q1, q2), ?_⟩
          have hre : |z.re - (q1 : ℝ)| < rad / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have him : |z.im - (q2 : ℝ)| < rad / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          calc ‖z - ratComplex (q1, q2)‖
              ≤ |(z - ratComplex (q1, q2)).re| + |(z - ratComplex (q1, q2)).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = |z.re - (q1 : ℝ)| + |z.im - (q2 : ℝ)| := by simp [ratComplex]
            _ < rad / 2 + rad / 2 := add_lt_add hre him
            _ = rad := by ring
        choose c_of hc_of using hex_c
        let qcList : List ((Fin 4 → ℚ) × (ℚ × ℚ)) :=
          (Finset.univ : Finset cellIdx).toList.map fun k => (cellPt k, c_of k)
        let idx : Idx := (bs, R, qcList)
        -- Define `A(ξ) := ∑ k : cellIdx, ratComplex (c_of k) * G (ξ - ratVec (cellPt k))`
        let A : E4 → ℂ := fun ξ => ∑ k : cellIdx, ratComplex (c_of k) * G (ξ - ratVec (cellPt k))
        have hA_eq : ∀ ξ : E4,
            (qcList.map fun qc => ratGaussAtom R qc.1 qc.2 ξ).sum = A ξ := by
          intro ξ
          dsimp [qcList, A, ratGaussAtom, G]
          rw [List.map_map]
          have hval : (Finset.univ : Finset cellIdx).val = ↑(Finset.univ : Finset cellIdx).toList :=
            (Finset.coe_toList _).symm
          simp only [Finset.sum, hval, Multiset.map_coe, Multiset.sum_coe]
          rfl
        have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A :=
          ContDiff.sum fun k _ => contDiff_const.mul (hG_smooth.comp (contDiff_id.sub contDiff_const))
        have hA_deriv : ∀ m : ℕ, ∀ ξ : E4,
            iteratedFDeriv ℝ m A ξ =
            ∑ k : cellIdx, ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) := by
          intro m ξ
          have hsum_gen : ∀ s : Finset cellIdx,
              iteratedFDeriv ℝ m (fun z : E4 => ∑ k ∈ s, ratComplex (c_of k) * G (z - ratVec (cellPt k))) ξ =
              ∑ k ∈ s, ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              cases m with
              | zero => ext v; simp
              | succ n => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) (0 : ℂ)) ξ
            | insert a s' ha ih =>
              have hfun : (fun z : E4 => ∑ k ∈ insert a s', ratComplex (c_of k) * G (z - ratVec (cellPt k))) =
                  (fun z : E4 => ratComplex (c_of a) * G (z - ratVec (cellPt a))) +
                  (fun z : E4 => ∑ k ∈ s', ratComplex (c_of k) * G (z - ratVec (cellPt k))) := by
                ext z; simp [Finset.sum_insert ha]
              have hca : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => ratComplex (c_of a) * G (z - ratVec (cellPt a))) :=
                contDiff_const.mul (hG_smooth.comp (contDiff_id.sub contDiff_const))
              have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => ∑ k ∈ s', ratComplex (c_of k) * G (z - ratVec (cellPt k))) :=
                ContDiff.sum fun k _ => contDiff_const.mul (hG_smooth.comp (contDiff_id.sub contDiff_const))
              rw [hfun, iteratedFDeriv_add_apply (hca.contDiffAt.of_le (by simp)) (hcs.contDiffAt.of_le (by simp)),
                Finset.sum_insert ha, ih]
              congr 1
              change iteratedFDeriv ℝ m (ratComplex (c_of a) • fun z : E4 => G (z - ratVec (cellPt a))) ξ = _
              have hca_g : ContDiffAt ℝ m (fun z : E4 => G (z - ratVec (cellPt a))) ξ :=
                (hG_smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)
              rw [iteratedFDeriv_const_smul_apply hca_g, iteratedFDeriv_comp_sub]
          exact hsum_gen Finset.univ
        -- Show `∀ m ≤ M_max, ∀ ξ ∈ Box, ‖D^m (g - A) ξ‖ < δ`
        have hdiff_box : ∀ m ≤ M_max, ∀ ξ ∈ Box,
            ‖iteratedFDeriv ℝ m (fun z => g z - A z) ξ‖ < δ := by
          intro m hm ξ hξ
          change ‖iteratedFDeriv ℝ m (⇑g - A) ξ‖ < δ
          rw [iteratedFDeriv_sub_apply ((g.smooth ⊤).contDiffAt.of_le (by simp))
            (hA_smooth.contDiffAt.of_le (by simp))]
          let gR : E4 → ℂ := fun z => ∫ y : E4, (gaussDensity ((R : ℝ) + 1) y : ℝ) • g (z - y)
          have h1 : ‖iteratedFDeriv ℝ m (⇑g) ξ - iteratedFDeriv ℝ m gR ξ‖ < δ / 2 :=
            hR_approx m hm ξ hξ
          have hgR_fn : gR = fun z : E4 => ∫ y in Box, g y * G (z - y) := funext hgR_eq
          have hDgR : ∀ w : Fin m → E4, iteratedFDeriv ℝ m gR ξ w =
              ∑ k : cellIdx, ∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w := by
            intro w
            rw [hgR_fn, iteratedFDeriv_conv_gauss_alt g hg_cs ((R : ℝ) + 1) hR1_pos Box hBox_meas hBox_comp
              (fun y hy => hMbox (Or.inr hy)) m ξ w]
            have hcongr : (∫ y in Box, g y * iteratedFDeriv ℝ m (fun z => G (z - y)) ξ w) =
                ∫ y in Box, g y * iteratedFDeriv ℝ m G (ξ - y) w := by
              refine integral_congr_ae (ae_of_all _ fun y => ?_)
              dsimp only
              rw [iteratedFDeriv_comp_sub]
            rw [hcongr, ← setIntegral_congr_set hbox_ae_eq]
            have hint_k : ∀ k ∈ (Finset.univ : Finset cellIdx),
                IntegrableOn (fun y : E4 => g y * iteratedFDeriv ℝ m G (ξ - y) w) (cellSet k) volume := by
              intro k _
              exact ((g.continuous.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ w).continuous.comp
                ((hG_smooth.continuous_iteratedFDeriv (by simp)).comp
                  (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact hBox_comp).mono_set
                (hcell_sub k)
            have hbi : (⋃ k : cellIdx, cellSet k) = ⋃ k ∈ (Finset.univ : Finset cellIdx), cellSet k := by
              simp
            rw [hbi]
            exact integral_biUnion_finset Finset.univ (fun k _ => hcell_meas k)
              (fun k₁ _ k₂ _ hne => hcell_disj hne) hint_k
          -- Compare `iteratedFDeriv ℝ m gR ξ` with `iteratedFDeriv ℝ m A ξ` via `opNorm_le_bound`!
          have h2 : ‖iteratedFDeriv ℝ m gR ξ - iteratedFDeriv ℝ m A ξ‖ ≤ 3 * δ / 8 := by
            refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
            have hprod_nn : 0 ≤ ∏ i : Fin m, ‖w i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
            simp only [ContinuousMultilinearMap.sub_apply]
            rw [hDgR w, hA_deriv m ξ, ContinuousMultilinearMap.sum_apply, ← Finset.sum_sub_distrib]
            let mid (k : cellIdx) : ℂ :=
              (((1 / (L : ℝ)) ^ 4 : ℂ) * g (ratVec (cellPt k))) *
                iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w
            have hsplit_sum :
                (∑ k : cellIdx, ((∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) -
                  (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w)) =
                (∑ k : cellIdx, ((∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k)) +
                (∑ k : cellIdx, (mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hsplit_sum]
            have hpartA : ‖∑ k : cellIdx,
                ((∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k)‖ ≤
                (δ / 4) * ∏ i : Fin m, ‖w i‖ := by
              refine (norm_sum_le _ _).trans ?_
              have hterm : ∀ k : cellIdx,
                  ‖(∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k‖ ≤
                    (1 / (L : ℝ)) ^ 4 * (δ / (4 * (2 * (Mbox : ℝ)) ^ 4)) * ∏ i : Fin m, ‖w i‖ := by
                intro k
                have hmid_int : mid k = ∫ _y in cellSet k,
                    g (ratVec (cellPt k)) * iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w := by
                  rw [setIntegral_const, hcell_vol k, Complex.real_smul]
                  dsimp [mid]; push_cast; ring
                have hfin_k : volume (cellSet k) < ∞ :=
                  lt_of_le_of_lt (measure_mono (hcell_sub k)) hBox_comp.measure_lt_top
                have hint1 : IntegrableOn (fun y : E4 => g y * iteratedFDeriv ℝ m G (ξ - y) w) (cellSet k) volume :=
                  ((g.continuous.mul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E4) ℂ w).continuous.comp
                    ((hG_smooth.continuous_iteratedFDeriv (by simp)).comp
                      (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact hBox_comp).mono_set
                    (hcell_sub k)
                have hint2 : IntegrableOn (fun _y : E4 =>
                    g (ratVec (cellPt k)) * iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w) (cellSet k) volume :=
                  integrableOn_const hfin_k.ne
                rw [hmid_int, ← integral_sub hint1 hint2]
                calc ‖∫ y in cellSet k, (g y * iteratedFDeriv ℝ m G (ξ - y) w -
                        g (ratVec (cellPt k)) * iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w)‖
                    ≤ ∫ y in cellSet k, ‖g y * iteratedFDeriv ℝ m G (ξ - y) w -
                        g (ratVec (cellPt k)) * iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w‖ :=
                      norm_integral_le_integral_norm _
                  _ ≤ ∫ _y in cellSet k, ((δ / (4 * (2 * (Mbox : ℝ)) ^ 4)) * ∏ i : Fin m, ‖w i‖) := by
                      refine setIntegral_mono_on (hint1.sub hint2).norm
                        (integrableOn_const hfin_k.ne) (hcell_meas k) fun y hy => ?_
                      have huc := hL_uc m hm ξ hξ y (hcell_sub k hy) (ratVec (cellPt k)) (hpt_mem k) fun i => by
                        have hi := hy i
                        simp only [ratVec, cellPt, PiLp.toLp_apply, Rat.cast_add, Rat.cast_neg,
                          Rat.cast_natCast, Rat.cast_div]
                        rw [abs_of_nonneg (by linarith [hi.1])]
                        have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
                        have hstep : (((k i).val + 1 : ℕ) : ℝ) / (L : ℝ) - ((k i).val : ℝ) / (L : ℝ) =
                            1 / (L : ℝ) := by push_cast; field_simp; ring
                        linarith [hi.2]
                      have heq : g y * iteratedFDeriv ℝ m G (ξ - y) w -
                          g (ratVec (cellPt k)) * iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w =
                          (g y • iteratedFDeriv ℝ m G (ξ - y) -
                            g (ratVec (cellPt k)) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w := rfl
                      rw [heq]
                      exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right huc hprod_nn)
                  _ = (1 / (L : ℝ)) ^ 4 * (δ / (4 * (2 * (Mbox : ℝ)) ^ 4)) * ∏ i : Fin m, ‖w i‖ := by
                      rw [setIntegral_const, smul_eq_mul, hcell_vol k]; ring
              calc ∑ k : cellIdx, ‖(∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k‖
                  ≤ ∑ _k : cellIdx, ((1 / (L : ℝ)) ^ 4 * (δ / (4 * (2 * (Mbox : ℝ)) ^ 4)) * ∏ i : Fin m, ‖w i‖) :=
                    Finset.sum_le_sum fun k _ => hterm k
                _ = (Fintype.card cellIdx : ℝ) * ((1 / (L : ℝ)) ^ 4 * (δ / (4 * (2 * (Mbox : ℝ)) ^ 4)) * ∏ i : Fin m, ‖w i‖) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                _ = (δ / 4) * ∏ i : Fin m, ‖w i‖ := by
                    have hcard : (Fintype.card cellIdx : ℝ) = (2 * (Mbox : ℝ) * (L : ℝ)) ^ 4 := by
                      simp only [cellIdx, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
                        Fintype.card_fin, Nsub]
                      push_cast; ring
                    rw [hcard]
                    have hLposr : (0 : ℝ) < (L : ℝ) := by positivity
                    have hMposr : (0 : ℝ) < (Mbox : ℝ) := by positivity
                    field_simp
            have hpartB : ‖∑ k : cellIdx,
                (mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w)‖ ≤
                (δ / 8) * ∏ i : Fin m, ‖w i‖ := by
              refine (norm_sum_le _ _).trans ?_
              have hterm : ∀ k : cellIdx,
                  ‖mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w‖ ≤
                    rad * CG * ∏ i : Fin m, ‖w i‖ := by
                intro k
                have heq : mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w =
                    (((1 / (L : ℝ)) ^ 4 : ℂ) * g (ratVec (cellPt k)) - ratComplex (c_of k)) *
                      iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w := by
                  dsimp [mid]; simp [sub_mul]
                rw [heq, norm_mul]
                have hop : ‖iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k)) w‖ ≤ CG * ∏ i : Fin m, ‖w i‖ :=
                  (ContinuousMultilinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (hCG m hm ξ hξ k) hprod_nn)
                calc _ ≤ rad * (CG * ∏ i : Fin m, ‖w i‖) :=
                      mul_le_mul (hc_of k).le hop (norm_nonneg _) hrad_pos.le
                  _ = rad * CG * ∏ i : Fin m, ‖w i‖ := by ring
              calc ∑ k : cellIdx,
                    ‖mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w‖
                  ≤ ∑ _k : cellIdx, (rad * CG * ∏ i : Fin m, ‖w i‖) := Finset.sum_le_sum fun k _ => hterm k
                _ = (Fintype.card cellIdx : ℝ) * (rad * CG * ∏ i : Fin m, ‖w i‖) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                _ ≤ (δ / 8) * ∏ i : Fin m, ‖w i‖ := by
                    dsimp [rad]
                    have hlt1 : (Fintype.card cellIdx : ℝ) / ((Fintype.card cellIdx : ℝ) + 1) ≤ 1 := by
                      rw [div_le_one (by positivity)]; linarith
                    have hCG_ne : CG ≠ 0 := by linarith
                    have hrew : (Fintype.card cellIdx : ℝ) *
                        (δ / (8 * ((Fintype.card cellIdx : ℝ) + 1) * CG) * CG * ∏ i : Fin m, ‖w i‖) =
                        ((δ / 8) * ∏ i : Fin m, ‖w i‖) * ((Fintype.card cellIdx : ℝ) / ((Fintype.card cellIdx : ℝ) + 1)) := by
                      field_simp
                    rw [hrew]
                    nlinarith [mul_nonneg (show 0 ≤ δ / 8 by positivity) hprod_nn]
            calc ‖(∑ k : cellIdx, ((∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k)) +
                    (∑ k : cellIdx, (mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w))‖
                ≤ ‖∑ k : cellIdx, ((∫ y in cellSet k, g y * iteratedFDeriv ℝ m G (ξ - y) w) - mid k)‖ +
                  ‖∑ k : cellIdx, (mid k - (ratComplex (c_of k) • iteratedFDeriv ℝ m G (ξ - ratVec (cellPt k))) w)‖ :=
                  norm_add_le _ _
              _ ≤ (δ / 4) * ∏ i : Fin m, ‖w i‖ + (δ / 8) * ∏ i : Fin m, ‖w i‖ := add_le_add hpartA hpartB
              _ = (3 * δ / 8) * ∏ i : Fin m, ‖w i‖ := by ring
          calc ‖iteratedFDeriv ℝ m (⇑g) ξ - iteratedFDeriv ℝ m A ξ‖
              = ‖(iteratedFDeriv ℝ m (⇑g) ξ - iteratedFDeriv ℝ m gR ξ) +
                  (iteratedFDeriv ℝ m gR ξ - iteratedFDeriv ℝ m A ξ)‖ := by abel_nf
            _ ≤ ‖iteratedFDeriv ℝ m (⇑g) ξ - iteratedFDeriv ℝ m gR ξ‖ +
                ‖iteratedFDeriv ℝ m gR ξ - iteratedFDeriv ℝ m A ξ‖ := norm_add_le _ _
            _ < δ / 2 + 3 * δ / 8 := add_lt_add_of_lt_of_le h1 h2
            _ < δ := by linarith
        -- Now verify `atom idx ∈ V ∩ Set.range atom`!
        refine ⟨atom idx, hballV ?_, ⟨idx, rfl⟩⟩
        rw [Seminorm.mem_ball, map_sub_rev]
        refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (by positivity : 0 ≤ C_mult * δ) fun km hkm => ?_) ?_
        swap
        · have hCδ : C_mult * δ = ε / 2 := by dsimp [δ]; field_simp
          linarith
        have hk_le : km.1 ≤ K_max := Finset.le_sup (f := Prod.fst) hkm
        have hm_le : km.2 ≤ M_max := Finset.le_sup (f := Prod.snd) hkm
        have hsem_le : SchwartzMap.seminorm ℝ km.1 km.2 (g - atom idx) ≤ C_mult * δ := by
          refine SchwartzMap.seminorm_le_bound ℝ km.1 km.2 (g - atom idx) (by positivity) fun ξ => ?_
          have hfn_eq : ⇑(g - atom idx) = fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z) := by
            ext z
            simp only [SchwartzMap.sub_apply, atom, HasCompactSupport.toSchwartzMap_toFun,
              atomFun, hA_eq, idx]
            rw [mul_sub, hchi_g z]
          rw [hfn_eq]
          by_cases hξB : ξ ∈ Box
          · have hnorm_le : ‖ξ‖ ≤ R_box := by
              have hsq : ‖ξ‖ ^ 2 ≤ (2 * (Mbox : ℝ)) ^ 2 := by
                rw [norm_sq_E4]
                calc ∑ i : Fin 4, (ξ i) ^ 2 ≤ ∑ _i : Fin 4, (Mbox : ℝ) ^ 2 := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      have hi := abs_le.mpr (hξB i)
                      nlinarith [sq_abs (ξ i), abs_nonneg (ξ i)]
                  _ = (2 * (Mbox : ℝ)) ^ 2 := by simp; ring
              have h2M : ‖ξ‖ ≤ 2 * (Mbox : ℝ) := by nlinarith [norm_nonneg ξ]
              dsimp [R_box]; linarith
            have hpow_le : ‖ξ‖ ^ km.1 ≤ R_box ^ K_max := by
              have hR1 : 1 ≤ R_box := by dsimp [R_box]; linarith
              calc ‖ξ‖ ^ km.1 ≤ R_box ^ km.1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le _
                _ ≤ R_box ^ K_max := pow_le_pow_right₀ hR1 hk_le
            have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
              (f := fun z : E4 => ((chiOf bs z : ℝ) : ℂ)) (g := fun z : E4 => g z - A z)
              (Complex.ofRealCLM.contDiff.comp (hchi_smooth bs))
              ((g.smooth ⊤).sub hA_smooth) ξ (n := km.2) (by exact_mod_cast (le_top : (km.2 : ℕ∞) ≤ ⊤))
            have hderiv_le : ‖iteratedFDeriv ℝ km.2
                (fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z)) ξ‖ ≤
                2 ^ M_max * Cχ * δ := by
              calc ‖iteratedFDeriv ℝ km.2
                      (fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z)) ξ‖
                  ≤ ∑ i ∈ Finset.range (km.2 + 1),
                      (km.2.choose i : ℝ) *
                        ‖iteratedFDeriv ℝ i (fun z => ((chiOf bs z : ℝ) : ℂ)) ξ‖ *
                        ‖iteratedFDeriv ℝ (km.2 - i) (fun z => g z - A z) ξ‖ := hleib
                _ ≤ ∑ i ∈ Finset.range (km.2 + 1), (km.2.choose i : ℝ) * Cχ * δ := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hi_le : i ≤ km.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                    have h1 := hCχ i (hi_le.trans hm_le) ξ hξB
                    have h2 := (hdiff_box (km.2 - i) ((Nat.sub_le km.2 i).trans hm_le) ξ hξB).le
                    have hnn : 0 ≤ (km.2.choose i : ℝ) := Nat.cast_nonneg _
                    have hnn1 : 0 ≤ ‖iteratedFDeriv ℝ i (fun z => ((chiOf bs z : ℝ) : ℂ)) ξ‖ :=
                      norm_nonneg _
                    have hnn2 : 0 ≤ ‖iteratedFDeriv ℝ (km.2 - i) (fun z => g z - A z) ξ‖ :=
                      norm_nonneg _
                    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) h2 hnn2
                      (mul_nonneg hnn (by linarith))
                _ = (∑ i ∈ Finset.range (km.2 + 1), (km.2.choose i : ℝ)) * (Cχ * δ) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
                _ = (2 : ℝ) ^ km.2 * (Cχ * δ) := by
                    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
                _ ≤ (2 : ℝ) ^ M_max * Cχ * δ := by
                    have h2le : (2 : ℝ) ^ km.2 ≤ (2 : ℝ) ^ M_max :=
                      pow_le_pow_right₀ (by norm_num) hm_le
                    have hmul := mul_le_mul_of_nonneg_right h2le
                      (mul_nonneg (by linarith : (0 : ℝ) ≤ Cχ) hδ_pos.le)
                    rw [mul_assoc ((2 : ℝ) ^ M_max)]
                    exact hmul
            calc ‖ξ‖ ^ km.1 * ‖iteratedFDeriv ℝ km.2
                    (fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z)) ξ‖
                ≤ R_box ^ K_max * (2 ^ M_max * Cχ * δ) :=
                  mul_le_mul hpow_le hderiv_le (norm_nonneg _) (by positivity)
              _ = C_mult * δ := by dsimp [C_mult]; ring
          · -- Outside `Box`, `chiOf bs` vanishes on an open neighborhood of `ξ`, so all derivatives are 0
            have hnot_ts : ξ ∉ tsupport (chiOf bs) := fun h => hξB (hMbox (Or.inl h))
            have hzero_nhds : (fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z)) =ᶠ[𝓝 ξ] 0 := by
              filter_upwards [(isClosed_tsupport (chiOf bs)).isOpen_compl.mem_nhds hnot_ts] with z hz
              simp [image_eq_zero_of_notMem_tsupport hz]
            have hderiv0 : iteratedFDeriv ℝ km.2
                (fun z : E4 => ((chiOf bs z : ℝ) : ℂ) * (g z - A z)) ξ = 0 := by
              rw [(hzero_nhds.iteratedFDeriv ℝ km.2).self_of_nhds]
              cases hkm2 : km.2 with
              | zero => ext v; simp
              | succ n => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n) (0 : ℂ)) ξ
            rw [hderiv0, norm_zero, mul_zero]
            positivity
        exact hsem_le
      have hclosed : IsClosed (L ⁻¹' {0}) := isClosed_singleton.preimage hL_cont
      have hrange_sub : Set.range atom ⊆ L ⁻¹' {0} := by
        rintro _ ⟨idx, rfl⟩
        exact hL_atom idx
      exact closure_minimal hrange_sub hclosed hg_clos
    -- Now conclude `HasSum (fun i => (𝓕 g) (Z.pos i)) ((1/2) * g 0)`
    obtain ⟨C, hC, hdec⟩ := schwartz_decay_eight (𝓕 g : 𝓢(E4, ℂ))
    have hsumm := (config_summable_of_decay_eight hZ hC hdec).1
    have htsum : (∑' i : Z.Site, (𝓕 g : 𝓢(E4, ℂ)) (Z.pos i)) = (1 / 2 : ℂ) * g 0 :=
      sub_eq_zero.mp hLg0
    rw [← htsum]
    exact hsumm.hasSum

/-! ### Measurability and integrability of `defect` and `discrepancy` on a periodic presentation -/

private lemma presentation_translationBounded {X : Config} (P : Presentation X) :
    X.TranslationBounded := by
  let b : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
  let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (b.equivFun.symm).toContinuousLinearEquiv
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ v : E4, ‖eL.symm v‖ ≤ C * ‖v‖ := by
    refine ⟨max ‖(eL.symm : E4 →L[ℝ] (Fin 4 → ℝ))‖ 1, by positivity, fun v => ?_⟩
    exact ((eL.symm : E4 →L[ℝ] (Fin 4 → ℝ)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  let M : ℕ := Nat.ceil C + 1
  refine ⟨P.size * (2 * M + 1) ^ 4, fun t => ?_⟩
  -- For each fixed motif index `i : Fin P.size`, any `n : Fin 4 → ℤ` with `‖motif i + shift n + t‖ < 1`
  -- lies in a box of integer side `2*M + 1` around `⌊eL.symm (-(motif i + t))⌋`!
  let center (i : Fin P.size) : Fin 4 → ℤ := fun k => ⌊eL.symm (-(P.motif i + t)) k⌋
  let box (i : Fin P.size) : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun k : Fin 4 => Finset.Icc (center i k - (M : ℤ)) (center i k + (M : ℤ))
  let S : Finset X.Site :=
    Finset.univ.biUnion fun i : Fin P.size => (box i).image fun n => P.label (i, n)
  have hsub : (X.translate t).window 1 ⊆ S := by
    intro s hs
    have hs' : ‖X.pos s + t‖ < 1 := (Set.Finite.mem_toFinset ((X.translate t).finite 1)).mp hs
    obtain ⟨⟨i, n⟩, rfl⟩ := P.label.surjective s
    rw [P.sites i n] at hs'
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨n, ?_, rfl⟩⟩
    refine Fintype.mem_piFinset.mpr fun k => ?_
    have hshift : eL.symm (latticeShift P.basis n) = fun k => (n k : ℝ) := by
      have h1 : eL (fun k => (n k : ℝ)) = latticeShift P.basis n := by
        simp [eL, b, latticeShift, Module.Basis.equivFun_symm_apply]
      rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
    have hdiff_eq : eL.symm (P.motif i + latticeShift P.basis n + t) k =
        (n k : ℝ) - eL.symm (-(P.motif i + t)) k := by
      have h1 : P.motif i + latticeShift P.basis n + t =
          latticeShift P.basis n - (-(P.motif i + t)) := by abel
      rw [h1, map_sub, Pi.sub_apply, hshift]
    have hnorm_k : |(n k : ℝ) - eL.symm (-(P.motif i + t)) k| ≤ C := by
      rw [← hdiff_eq, ← Real.norm_eq_abs]
      calc ‖eL.symm (P.motif i + latticeShift P.basis n + t) k‖
          ≤ ‖eL.symm (P.motif i + latticeShift P.basis n + t)‖ := norm_le_pi_norm _ k
        _ ≤ C * ‖P.motif i + latticeShift P.basis n + t‖ := hC _
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hs'.le hC_pos.le
        _ = C := mul_one _
    have hfl1 : (center i k : ℝ) ≤ eL.symm (-(P.motif i + t)) k := Int.floor_le _
    have hfl2 : eL.symm (-(P.motif i + t)) k < (center i k : ℝ) + 1 := Int.lt_floor_add_one _
    have hCM : C + 1 ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Nat.le_ceil C]
    have hlow : ((center i k - (M : ℤ) : ℤ) : ℝ) ≤ (n k : ℝ) := by
      push_cast; linarith [(abs_le.mp hnorm_k).1]
    have hhi : (n k : ℝ) ≤ ((center i k + (M : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hnorm_k).2]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhi⟩
  calc ((X.translate t).window 1).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin P.size, ((box i).image fun n => P.label (i, n)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin P.size, (box i).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = P.size * (2 * M + 1) ^ 4 := by
        have hbc : ∀ i : Fin P.size, (box i).card = (2 * M + 1) ^ 4 := by
          intro i
          simp only [box, Fintype.card_piFinset]
          have hc : ∀ k : Fin 4, (Finset.Icc (center i k - (M : ℤ)) (center i k + (M : ℤ))).card = 2 * M + 1 := by
            intro k; rw [Int.card_Icc]; omega
          simp [hc]
        simp [hbc]

private lemma latticeFundDomain_volume_pos_and_bounded {X : Config} (P : Presentation X) :
    0 < volume.real (latticeFundDomain P.basis) ∧
    volume (latticeFundDomain P.basis) < ∞ ∧
    Bornology.IsBounded (latticeFundDomain P.basis) := by
  let b : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
  let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (b.equivFun.symm).toContinuousLinearEquiv
  let cube : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ : Fin 4 => Set.Ico (0 : ℝ) 1
  have himg : latticeFundDomain P.basis = eL '' cube := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, fun i _ => ht i, ?_⟩
      simp [eL, b, Module.Basis.equivFun_symm_apply]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, fun i => ht i (Set.mem_univ i), ?_⟩
      simp [eL, b, Module.Basis.equivFun_symm_apply]
  have hbd_cube : Bornology.IsBounded cube := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ)]
    refine ⟨1, fun t ht => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hi := ht i (Set.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2.le
  have hbd : Bornology.IsBounded (latticeFundDomain P.basis) := by
    rw [himg]
    exact eL.toContinuousLinearMap.lipschitz.isBounded_image hbd_cube
  have hlt_top : volume (latticeFundDomain P.basis) < ∞ := hbd.measure_lt_top
  -- `latticeFundDomain P.basis` contains an open ball around `eL (fun _ => 1/2)`
  have hopen_sub : eL '' (Set.pi Set.univ fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1) ⊆
      latticeFundDomain P.basis := by
    rw [himg]
    exact Set.image_mono fun t ht i _ => Set.Ioo_subset_Ico_self (ht i (Set.mem_univ i))
  have hopen : IsOpen (eL '' (Set.pi Set.univ fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1)) :=
    eL.toHomeomorph.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
  have hne : (eL '' (Set.pi Set.univ fun _ : Fin 4 => Set.Ioo (0 : ℝ) 1)).Nonempty :=
    ⟨eL (fun _ => 1 / 2), ⟨fun _ => 1 / 2, fun _ _ => by norm_num, rfl⟩⟩
  have hpos : 0 < volume (latticeFundDomain P.basis) :=
    lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hopen_sub)
  exact ⟨ENNReal.toReal_pos hpos.ne' hlt_top.ne, hlt_top, hbd⟩

private lemma isOpen_good_translate' (X : Config) (θ : ℝ) :
    IsOpen {t : E4 | (X.translate t).Good θ} := by
  rw [Metric.isOpen_iff]
  intro t₀ ht₀
  obtain ⟨g, A, B, e, hA, hB, hdist⟩ := ht₀
  have hinfDist_bound : ∀ y : E4, Metric.infDist y originCube ≤ 21 → ‖y‖ < 25 := by
    intro y hy
    have hne : originCube.Nonempty := ⟨0, fun _ => by norm_num⟩
    obtain ⟨q, hq, hqd⟩ := (Metric.infDist_lt_iff hne).mp
      (lt_of_le_of_lt hy (by norm_num : (21 : ℝ) < 22))
    have hqnorm : ‖q‖ ≤ 2 := by
      have hsq : ‖q‖ ^ 2 ≤ 4 := by
        rw [norm_sq_E4]
        calc ∑ k : Fin 4, (q k) ^ 2 ≤ ∑ _k : Fin 4, (1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun k _ => by have hk := hq k; nlinarith
          _ = 4 := by norm_num
      nlinarith [norm_nonneg q]
    calc ‖y‖ = dist y 0 := (dist_zero_right _).symm
      _ ≤ dist y q + dist q 0 := dist_triangle _ _ _
      _ < 22 + 2 := by rw [dist_zero_right]; linarith
      _ < 25 := by norm_num
  have hfin_X21 : {i : X.Site | Metric.infDist (X.pos i + t₀) originCube ≤ 21}.Finite := by
    refine (X.finite (25 + ‖t₀‖)).subset fun i hi => ?_
    have h1 := hinfDist_bound _ hi
    change ‖X.pos i‖ < 25 + ‖t₀‖
    calc ‖X.pos i‖ = ‖(X.pos i + t₀) - t₀‖ := by abel_nf
      _ ≤ ‖X.pos i + t₀‖ + ‖t₀‖ := norm_sub_le _ _
      _ < 25 + ‖t₀‖ := by linarith
  have hfin_B20 : {v : D4 | Metric.infDist (g (v : E4)) originCube ≤ 20}.Finite := by
    refine (checkerboard.finite (25 + ‖g 0‖)).subset fun (v : D4) hv => ?_
    have h1 := hinfDist_bound _ (hv.trans (by norm_num))
    change ‖(v : E4)‖ < 25 + ‖g 0‖
    have hiso : ‖(v : E4)‖ = dist (g (v : E4)) (g 0) := by
      rw [g.dist_eq, dist_zero_right]
    rw [hiso, dist_eq_norm]
    calc ‖g (v : E4) - g 0‖ ≤ ‖g (v : E4)‖ + ‖g 0‖ := norm_sub_le _ _
      _ < 25 + ‖g 0‖ := by linarith
  let S_X : Finset X.Site := hfin_X21.toFinset
  let S_B : Finset D4 := hfin_B20.toFinset
  -- Finite subset `A₁ ⊆ A` containing all `i` with `infDist ≤ 20` and all `e.symm v` for `v ∈ S_B`
  let A₀ : Set X.Site := {i : X.Site | Metric.infDist (X.pos i + t₀) originCube ≤ 20}
  have hA₀_fin : A₀.Finite := hfin_X21.subset fun i (hi : Metric.infDist (X.pos i + t₀) originCube ≤ 20) =>
    hi.trans (by norm_num)
  let B₀ : Set D4 := {v : D4 | Metric.infDist (g (v : E4)) originCube ≤ 20}
  let A₁ : Set X.Site := A₀ ∪ (fun v : B => (e.symm v).val) '' {v : B | v.val ∈ B₀}
  have hA₁_sub : A₁ ⊆ A := by
    rintro i (hi | ⟨v, _, rfl⟩)
    · exact hA i hi
    · exact (e.symm v).2
  have hA₁_fin : A₁.Finite := by
    refine hA₀_fin.union (Set.Finite.image _ ?_)
    exact hfin_B20.preimage Subtype.val_injective.injOn
  -- Gap `δ₁ > 0`: for every `i ∈ S_X` with `infDist > 20`, `infDist - 20 ≥ δ₁`
  let S_out : Finset X.Site := S_X.filter fun i => 20 < Metric.infDist (X.pos i + t₀) originCube
  have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ i : X.Site, 20 < Metric.infDist (X.pos i + t₀) originCube →
        20 + δ₁ ≤ Metric.infDist (X.pos i + t₀) originCube := by
    by_cases hne : S_out.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := S_out.exists_min_image
        (fun i => Metric.infDist (X.pos i + t₀) originCube) hne
      have hgt : 20 < Metric.infDist (X.pos i₀ + t₀) originCube := (Finset.mem_filter.mp hi₀).2
      refine ⟨min 1 (Metric.infDist (X.pos i₀ + t₀) originCube - 20),
        lt_min one_pos (sub_pos.mpr hgt), min_le_left _ _, fun i hi => ?_⟩
      by_cases hi21 : Metric.infDist (X.pos i + t₀) originCube ≤ 21
      · have himem : i ∈ S_out :=
          Finset.mem_filter.mpr ⟨hfin_X21.mem_toFinset.mpr hi21, hi⟩
        have := hmin i himem
        linarith [min_le_right 1 (Metric.infDist (X.pos i₀ + t₀) originCube - 20)]
      · push_neg at hi21
        linarith [min_le_left 1 (Metric.infDist (X.pos i₀ + t₀) originCube - 20)]
    · refine ⟨1, one_pos, le_rfl, fun i hi => ?_⟩
      by_contra hlt
      push Not at hlt
      have himem : i ∈ S_out :=
        Finset.mem_filter.mpr ⟨hfin_X21.mem_toFinset.mpr (show Metric.infDist (X.pos i + t₀) originCube ≤ 21 by linarith), hi⟩
      exact hne ⟨i, himem⟩
  obtain ⟨δ₁, hδ₁_pos, _, hδ₁⟩ := hδ₁_ex
  -- Gap `δ₂ > 0`: for every `i ∈ A₁`, `dist (X.pos i + t₀) (g (e ⟨i, _⟩)) + δ₂ ≤ θ`
  have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ i : X.Site, (hi : i ∈ A₁) →
        dist (X.pos i + t₀) (g (e ⟨i, hA₁_sub hi⟩).val.val) + δ₂ ≤ θ := by
    let FA₁ : Finset X.Site := hA₁_fin.toFinset
    by_cases hne : FA₁.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := FA₁.exists_min_image
        (fun i => if hi : i ∈ A₁ then θ - dist (X.pos i + t₀) (g (e ⟨i, hA₁_sub hi⟩).val.val) else 1)
        hne
      have hi₀A : i₀ ∈ A₁ := hA₁_fin.mem_toFinset.mp hi₀
      have hpos : 0 < θ - dist (X.pos i₀ + t₀) (g (e ⟨i₀, hA₁_sub hi₀A⟩).val.val) :=
        sub_pos.mpr (hdist ⟨i₀, hA₁_sub hi₀A⟩)
      refine ⟨θ - dist (X.pos i₀ + t₀) (g (e ⟨i₀, hA₁_sub hi₀A⟩).val.val), hpos, fun i hi => ?_⟩
      have hle := hmin i (hA₁_fin.mem_toFinset.mpr hi)
      simp only [hi₀A, hi, ↓reduceDIte] at hle
      linarith
    · refine ⟨1, one_pos, fun i hi => absurd ⟨i, hA₁_fin.mem_toFinset.mpr hi⟩ hne⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hδ₂_ex
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht => ?_⟩
  rw [Metric.mem_ball] at ht
  let B₁ : Set D4 := (fun a : A => (e a).val) '' {a : A | a.val ∈ A₁}
  let e₁ : A₁ ≃ B₁ :=
    { toFun := fun i => ⟨(e ⟨i.1, hA₁_sub i.2⟩).1, ⟨⟨i.1, hA₁_sub i.2⟩, i.2, rfl⟩⟩
      invFun := fun v => ⟨(e.symm ⟨v.1, by
        obtain ⟨a, _, hv⟩ := v.2; rw [← hv]; exact (e a).2⟩).1, by
        obtain ⟨a, ha, hv⟩ := v.2
        have heq : (⟨v.1, by rw [← hv]; exact (e a).2⟩ : B) = e a := Subtype.ext hv.symm
        rw [heq, Equiv.symm_apply_apply]
        exact ha⟩
      left_inv := fun i => by
        apply Subtype.ext
        simp
      right_inv := fun v => by
        apply Subtype.ext
        simp }
  refine ⟨g, A₁, B₁, e₁, ?_, ?_, ?_⟩
  · intro i hi
    left
    by_contra hgt
    have hgt' : 20 < Metric.infDist (X.pos i + t₀) originCube := lt_of_not_ge hgt
    have hgap := hδ₁ i hgt'
    have hlip : Metric.infDist (X.pos i + t₀) originCube ≤
        Metric.infDist (X.pos i + t) originCube + dist (X.pos i + t₀) (X.pos i + t) :=
      Metric.infDist_le_infDist_add_dist
    have hd : dist (X.pos i + t₀) (X.pos i + t) = dist t t₀ := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev]
      congr 1; abel
    rw [hd] at hlip
    change Metric.infDist (X.pos i + t) originCube ≤ 20 at hi
    linarith [min_le_left δ₁ δ₂]
  · intro v hv
    have hvB : v ∈ B := hB v hv
    refine ⟨e.symm ⟨v, hvB⟩, Or.inr ⟨⟨v, hvB⟩, hv, rfl⟩, ?_⟩
    simp
  · intro i
    change dist (X.pos i.val + t) (g (e₁ i).val.val) < θ
    have htri : dist (X.pos i.val + t) (g (e₁ i).val.val) ≤
        dist (X.pos i.val + t) (X.pos i.val + t₀) +
        dist (X.pos i.val + t₀) (g (e ⟨i.val, hA₁_sub i.2⟩).val.val) :=
      dist_triangle _ _ _
    have hd : dist (X.pos i.val + t) (X.pos i.val + t₀) = dist t t₀ := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rw [hd] at htri
    have hlt := lt_of_lt_of_le ht (min_le_right δ₁ δ₂)
    have h2 := hδ₂ i.val i.2
    linarith

private lemma integrableOn_defect_presentation {X : Config} (P : Presentation X) (θ : ℝ) :
    IntegrableOn (fun t : E4 => (X.translate t).defect θ) (latticeFundDomain P.basis) volume := by
  have htb := presentation_translationBounded P
  obtain ⟨N_bd, hN_bd⟩ := htb
  obtain ⟨_, hvol_lt, hdom_bd⟩ := latticeFundDomain_volume_pos_and_bounded P
  obtain ⟨R, hR⟩ := hdom_bd.subset_closedBall (0 : E4)
  -- On `latticeFundDomain P.basis`, only finitely many sites of `X` can ever land in `originCube`
  have hfin_sites : {i : X.Site | ∃ t ∈ latticeFundDomain P.basis, X.pos i + t ∈ originCube}.Finite := by
    refine (X.finite (max R 0 + 3)).subset fun i ⟨t, ht, hmem⟩ => ?_
    change ‖X.pos i‖ < max R 0 + 3
    have htnorm : ‖t‖ ≤ max R 0 := by
      have := hR ht; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hqnorm : ‖X.pos i + t‖ ≤ 2 := by
      have hsq : ‖X.pos i + t‖ ^ 2 ≤ 4 := by
        rw [norm_sq_E4]
        calc ∑ k : Fin 4, ((X.pos i + t) k) ^ 2 ≤ ∑ _k : Fin 4, (1 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun k _ => by have hk := hmem k; nlinarith
          _ = 4 := by norm_num
      nlinarith [norm_nonneg (X.pos i + t)]
    calc ‖X.pos i‖ = ‖(X.pos i + t) - t‖ := by abel_nf
      _ ≤ ‖X.pos i + t‖ + ‖t‖ := norm_sub_le _ _
      _ < max R 0 + 3 := by linarith
  let S : Finset X.Site := hfin_sites.toFinset
  have hpop_eq : ∀ t ∈ latticeFundDomain P.basis,
      ((X.translate t).population : ℝ) =
      ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t) := by
    intro t ht
    have hset : {i : X.Site | X.pos i + t ∈ originCube} =
        ((S.filter fun i => X.pos i + t ∈ originCube) : Set X.Site) := by
      ext i
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, S,
        Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨⟨t, ht, h⟩, h⟩, fun h => h.2⟩
    unfold Config.population
    simp only [Config.translate]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : X.pos i + t ∈ originCube <;> simp [h]
  have hmeas_oc : MeasurableSet originCube := by
    have heq : originCube = ⋂ i : Fin 4, (EuclideanSpace.proj i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext x; simp [originCube]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hpop_meas : Measurable (fun t : E4 =>
      ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t)) := by
    refine Finset.measurable_sum S fun i _ => ?_
    exact (measurable_const.indicator hmeas_oc).comp (measurable_const.add measurable_id)
  have hgood_meas : MeasurableSet {t : E4 | (X.translate t).Good θ} :=
    (isOpen_good_translate' X θ).measurableSet
  let defFun (t : E4) : ℝ :=
    if (X.translate t).Good θ then 0
    else 1 + (∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t)) ^ 2
  have hdef_meas : Measurable defFun :=
    Measurable.ite hgood_meas measurable_const (measurable_const.add (hpop_meas.pow_const 2))
  have hdef_bd : ∀ t : E4, ‖defFun t‖ ≤ 1 + (S.card : ℝ) ^ 2 := by
    intro t
    dsimp [defFun]
    split_ifs
    · simp; positivity
    · rw [abs_of_nonneg (by positivity)]
      have hle : ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t) ≤ (S.card : ℝ) := by
        calc ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t)
            ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              by_cases h : X.pos i + t ∈ originCube <;> simp [h]
          _ = (S.card : ℝ) := by simp
      have hnn : 0 ≤ ∑ i ∈ S, originCube.indicator (fun _ => (1 : ℝ)) (X.pos i + t) :=
        Finset.sum_nonneg fun i _ => by by_cases h : X.pos i + t ∈ originCube <;> simp [h]
      nlinarith
  have hint_defFun : IntegrableOn defFun (latticeFundDomain P.basis) volume := by
    refine (integrableOn_const (C := 1 + (S.card : ℝ) ^ 2) hvol_lt.ne).mono'
      hdef_meas.aestronglyMeasurable (ae_of_all _ hdef_bd)
  refine hint_defFun.congr_fun (fun t ht => ?_) ?_
  · dsimp [defFun, Config.defect]
    rw [hpop_eq t ht]
  · -- `latticeFundDomain P.basis` is measurable (image of measurable cube under linear equiv)
    let b : Module.Basis (Fin 4) ℝ E4 :=
      basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
    let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (b.equivFun.symm).toContinuousLinearEquiv
    have heq : latticeFundDomain P.basis =
        eL.symm ⁻¹' (Set.pi Set.univ fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : eL t = ∑ i : Fin 4, t i • P.basis i := by
          simp [eL, b, Module.Basis.equivFun_symm_apply]
        rw [← h1, Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact fun i _ => ht i
      · intro hx
        refine ⟨eL.symm x, fun i => hx i (Set.mem_univ i), ?_⟩
        have h1 : eL (eL.symm x) = ∑ i : Fin 4, (eL.symm x i) • P.basis i := by
          simp [eL, b, Module.Basis.equivFun_symm_apply]
        rw [← h1, ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage eL.symm.continuous.measurable

private lemma integrableOn_discrepancy_presentation {X : Config} (P : Presentation X)
    (f : 𝓢(E4, ℂ)) :
    IntegrableOn (fun t : E4 => discrepancy f (X.translate t)) (latticeFundDomain P.basis) volume := by
  have htb := presentation_translationBounded P
  obtain ⟨_, hvol_lt, _⟩ := latticeFundDomain_volume_pos_and_bounded P
  obtain ⟨C, hC_nn, hC_dec⟩ := schwartz_decay_eight f
  -- First show `(t, x) ↦ ∑' i, f (x - (X.pos i + t))` is continuous and uniformly bounded
  let NZ : ℕ := Classical.choose htb
  have hNZ : ∀ t : E4, ((X.translate t).window 1).card ≤ NZ := Classical.choose_spec htb
  let S_lat : ℝ := ∑' z : Fin 4 → ℤ, ((1 + ‖halfLat z‖) ^ 8)⁻¹
  let B_sum : ℝ := C * (256 * (NZ : ℝ) * S_lat)
  have hsum_bd : ∀ t x : E4, ‖∑' i : X.Site, f (x - (X.pos i + t))‖ ≤ B_sum := by
    intro t x
    let Y : Config := X.translate (t - x)
    have hY_tb : Y.TranslationBounded := ⟨NZ, fun s => by
      have htr : Y.translate s = X.translate ((t - x) + s) := by
        cases X; simp [Y, Config.translate, add_assoc]
      rw [htr]; exact hNZ _⟩
    have hdec' : ∀ w : E4, ‖f (-w)‖ ≤ C * ((1 + ‖w‖) ^ 8)⁻¹ := fun w => by
      simpa [norm_neg] using hC_dec (-w)
    have h1 := (config_summable_of_decay_eight hY_tb hC_nn hdec').2
    -- Note `Classical.choose hY_tb` may differ from `NZ`; bound directly via `hNZ`!
    -- Even simpler: use `Y := X.translate (t - x)` directly with `hNZ` by repeating the 5-line cell bound!
    have hcell : ∀ s : Finset X.Site, ∑ i ∈ s, ‖f (x - (X.pos i + t))‖ ≤ B_sum := by
      intro s
      let cell (z : Fin 4 → ℤ) : Finset X.Site := (X.translate (t - x - halfLat z)).window 1
      have hsite_in : ∀ i : X.Site, ∃ z : Fin 4 → ℤ, i ∈ cell z := by
        intro i
        obtain ⟨z, hz⟩ := mem_ball_halfLat (X.pos i + t - x)
        refine ⟨z, ?_⟩
        simp only [cell, Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Config.translate]
        rw [Metric.mem_ball, dist_eq_norm] at hz
        convert hz using 2; abel
      let zOf : X.Site → (Fin 4 → ℤ) := fun i => Classical.choose (hsite_in i)
      let zs : Finset (Fin 4 → ℤ) := s.image zOf
      have hs_sub : s ⊆ zs.biUnion cell := fun i hi =>
        Finset.mem_biUnion.mpr ⟨zOf i, Finset.mem_image_of_mem zOf hi, Classical.choose_spec (hsite_in i)⟩
      calc ∑ i ∈ s, ‖f (x - (X.pos i + t))‖
          ≤ ∑ i ∈ zs.biUnion cell, ‖f (x - (X.pos i + t))‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => norm_nonneg _
        _ ≤ ∑ z ∈ zs, ∑ i ∈ cell z, ‖f (x - (X.pos i + t))‖ := by
            clear hs_sub
            induction zs using Finset.induction_on with
            | empty => simp
            | insert a s' ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hun : ∑ i ∈ cell a ∪ s'.biUnion cell, ‖f (x - (X.pos i + t))‖ ≤
                  ∑ i ∈ cell a, ‖f (x - (X.pos i + t))‖ +
                  ∑ i ∈ s'.biUnion cell, ‖f (x - (X.pos i + t))‖ := by
                have h := Finset.sum_union_inter (s₁ := cell a) (s₂ := s'.biUnion cell)
                  (f := fun i => ‖f (x - (X.pos i + t))‖)
                have hnn := Finset.sum_nonneg (s := cell a ∩ s'.biUnion cell)
                  (f := fun i => ‖f (x - (X.pos i + t))‖) fun _ _ => norm_nonneg _
                linarith
              linarith
        _ ≤ ∑ z ∈ zs, (C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            calc ∑ i ∈ cell z, ‖f (x - (X.pos i + t))‖
                ≤ ∑ _i ∈ cell z, (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  simp only [cell, Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
                    Config.translate] at hi
                  have htri : 1 + ‖halfLat z‖ ≤ 2 * (1 + ‖x - (X.pos i + t)‖) := by
                    have h1 : ‖halfLat z‖ ≤ ‖X.pos i + t - x‖ + ‖X.pos i + (t - x - halfLat z)‖ := by
                      have := norm_sub_le (X.pos i + t - x) (X.pos i + (t - x - halfLat z))
                      have hsub : (X.pos i + t - x) - (X.pos i + (t - x - halfLat z)) = halfLat z := by abel
                      rw [hsub] at this; exact this
                    have hrev : ‖X.pos i + t - x‖ = ‖x - (X.pos i + t)‖ := by
                      rw [← norm_neg]; congr 1; abel
                    linarith [norm_nonneg (x - (X.pos i + t))]
                  have hpow : (1 + ‖halfLat z‖) ^ 8 ≤ 256 * (1 + ‖x - (X.pos i + t)‖) ^ 8 := by
                    calc (1 + ‖halfLat z‖) ^ 8 ≤ (2 * (1 + ‖x - (X.pos i + t)‖)) ^ 8 :=
                          pow_le_pow_left₀ (by positivity) htri 8
                      _ = 256 * (1 + ‖x - (X.pos i + t)‖) ^ 8 := by ring
                  have hinv : ((1 + ‖x - (X.pos i + t)‖) ^ 8)⁻¹ ≤
                      256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹ := by
                    rw [inv_le_iff_one_le_mul₀ (by positivity)]
                    have h1 := mul_le_mul_of_nonneg_right hpow
                      (inv_nonneg.mpr (pow_nonneg (by positivity : 0 ≤ 1 + ‖halfLat z‖) 8))
                    have h2 : (1 + ‖halfLat z‖) ^ 8 * ((1 + ‖halfLat z‖) ^ 8)⁻¹ = 1 := by field_simp
                    linarith
                  exact (hC_dec _).trans (mul_le_mul_of_nonneg_left hinv hC_nn)
              _ = ((cell z).card : ℝ) * (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (NZ : ℝ) * (C * (256 * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hNZ _) (by positivity)
              _ = C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹) := by ring
        _ ≤ ∑' z : Fin 4 → ℤ, (C * (256 * (NZ : ℝ) * ((1 + ‖halfLat z‖) ^ 8)⁻¹)) :=
            Summable.sum_le_tsum zs (fun _ _ => by positivity)
              (summable_inv_one_add_halfLat_pow_eight.mul_left (256 * (NZ : ℝ)) |>.mul_left C)
        _ = B_sum := by dsimp [B_sum, S_lat]; simp_rw [tsum_mul_left]
    have hsumm : Summable (fun i : X.Site => ‖f (x - (X.pos i + t))‖) :=
      summable_of_sum_le (fun _ => norm_nonneg _) hcell
    exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_of_sum_le hcell)
  -- Continuity of `(t, x) ↦ ∑' i, f (x - (X.pos i + t))` via Weierstrass M-test on any bounded ball `K`
  have hsum_cont : Continuous (fun p : E4 × E4 => ∑' i : X.Site, f (p.2 - (X.pos i + p.1))) := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, x₀⟩
    let K : Set (E4 × E4) := Metric.closedBall t₀ 1 ×ˢ Metric.closedBall x₀ 1
    have hK_nhds : K ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds (Metric.closedBall_mem_nhds t₀ one_pos) (Metric.closedBall_mem_nhds x₀ one_pos)
    have hM_bound : ∀ i : X.Site, ∀ p ∈ K,
        ‖f (p.2 - (X.pos i + p.1))‖ ≤
          C * 3 ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹ := by
      intro i ⟨t, x⟩ ⟨ht, hx⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at ht hx
      have htri : 1 + ‖x₀ - (X.pos i + t₀)‖ ≤ 3 * (1 + ‖x - (X.pos i + t)‖) := by
        have h1 : ‖x₀ - (X.pos i + t₀)‖ ≤ ‖x - (X.pos i + t)‖ + ‖x₀ - x‖ + ‖t - t₀‖ := by
          have h2 : x₀ - (X.pos i + t₀) = (x - (X.pos i + t)) + (x₀ - x) + (t - t₀) := by abel
          rw [h2]
          exact (norm_add_le _ _).trans (by linarith [norm_add_le (x - (X.pos i + t)) (x₀ - x)])
        rw [norm_sub_rev x₀ x] at h1
        linarith [norm_nonneg (x - (X.pos i + t))]
      have hpow : (1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8 ≤ 3 ^ 8 * (1 + ‖x - (X.pos i + t)‖) ^ 8 := by
        calc (1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8 ≤ (3 * (1 + ‖x - (X.pos i + t)‖)) ^ 8 :=
              pow_le_pow_left₀ (by positivity) htri 8
          _ = 3 ^ 8 * (1 + ‖x - (X.pos i + t)‖) ^ 8 := by ring
      have hinv : ((1 + ‖x - (X.pos i + t)‖) ^ 8)⁻¹ ≤ 3 ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hpow
          (inv_nonneg.mpr (pow_nonneg (by positivity : 0 ≤ 1 + ‖x₀ - (X.pos i + t₀)‖) 8))
        have h2 : (1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹ = 1 := by field_simp
        linarith
      calc ‖f (x - (X.pos i + t))‖ ≤ C * ((1 + ‖x - (X.pos i + t)‖) ^ 8)⁻¹ := hC_dec _
        _ ≤ C * (3 ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹) := mul_le_mul_of_nonneg_left hinv hC_nn
        _ = C * 3 ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹ := by ring
    have hM_summ : Summable (fun i : X.Site =>
        C * 3 ^ 8 * ((1 + ‖x₀ - (X.pos i + t₀)‖) ^ 8)⁻¹) := by
      let Y : Config := X.translate (t₀ - x₀)
      have hY_tb : Y.TranslationBounded := ⟨NZ, fun s => by
        have htr : Y.translate s = X.translate ((t₀ - x₀) + s) := by
          cases X; simp [Y, Config.translate, add_assoc]
        rw [htr]; exact hNZ _⟩
      have hs := (config_summable_of_decay_eight hY_tb (C := C * 3 ^ 8) (by positivity)
        (f := fun w : E4 => ((C * 3 ^ 8 * ((1 + ‖w‖) ^ 8)⁻¹ : ℝ) : ℂ))
        (fun w => by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])).1
      have hnorm_s := hs.norm
      refine hnorm_s.congr fun i => ?_
      have heq : ‖Y.pos i‖ = ‖x₀ - (X.pos i + t₀)‖ := by
        simp only [Y, Config.translate]
        rw [← norm_neg]; congr 1; abel
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), heq]
    have hcont_on : ContinuousOn (fun p : E4 × E4 => ∑' i : X.Site, f (p.2 - (X.pos i + p.1))) K :=
      continuousOn_tsum (fun i => (f.continuous.comp (continuous_snd.sub (continuous_const.add continuous_fst))).continuousOn)
        hM_summ hM_bound
    exact hcont_on.continuousAt hK_nhds
  -- Hence `t ↦ discrepancy f (X.translate t)` is continuous and bounded on `E4`!
  have hweight_int : Integrable (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) volume := by
    have hbd_vol : ∀ y : E4, volume (Metric.ball y 1) ≤ ENNReal.ofReal (volume.real (Metric.ball (0 : E4) 1)) := by
      intro y
      rw [Measure.addHaar_ball_center, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have h := (integrable_of_decay_eight ENNReal.toReal_nonneg zero_le_one hbd_vol
      (f := fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8)
      (((continuous_const.add continuous_norm).inv₀ fun x => by
        change 1 + ‖x‖ ≠ 0; linarith [norm_nonneg x]).pow 8)
      (fun x => by
        rw [Real.norm_of_nonneg (by positivity), one_mul, inv_pow])).1
    exact h
  let M_disc : ℝ := (B_sum + ‖(1 / 2 : ℂ) * ∫ y : E4, f y‖) ^ 2
  have hdisc_cont : Continuous (fun t : E4 => discrepancy f (X.translate t)) := by
    refine continuous_of_dominated
      (bound := fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8 * M_disc) ?_ ?_ (hweight_int.mul_const M_disc) ?_
    · intro t
      refine ((continuous_const.add continuous_norm).inv₀ (fun x => by
        change 1 + ‖x‖ ≠ 0; linarith [norm_nonneg x]) |>.pow 8 |>.mul ?_).aestronglyMeasurable
      exact (((hsum_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm.pow 2)
    · intro t
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ≤
          B_sum + ‖(1 / 2 : ℂ) * ∫ y : E4, f y‖ := by
        linarith [norm_sub_le (∑' i : X.Site, f (x - (X.pos i + t))) ((1 / 2 : ℂ) * ∫ y : E4, f y), hsum_bd t x]
      have hBnn : 0 ≤ B_sum := by
        dsimp [B_sum, S_lat]
        exact mul_nonneg hC_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
      change ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ^ 2 ≤ M_disc
      dsimp [M_disc]
      nlinarith [norm_nonneg ((∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y)]
    · refine ae_of_all _ fun x => ?_
      exact continuous_const.mul
        (((hsum_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2)
  have hdisc_bd : ∀ t : E4, ‖discrepancy f (X.translate t)‖ ≤
      (∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8) * M_disc := by
    intro t
    have hnn : 0 ≤ discrepancy f (X.translate t) :=
      integral_nonneg fun _ => by positivity
    rw [Real.norm_of_nonneg hnn]
    calc discrepancy f (X.translate t)
        ≤ ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 * M_disc := by
          refine integral_mono ?_ (hweight_int.mul_const M_disc) fun x => ?_
          · refine (hweight_int.mul_const M_disc).mono'
              (((continuous_const.add continuous_norm).inv₀ (fun x => by
                change 1 + ‖x‖ ≠ 0; linarith [norm_nonneg x]) |>.pow 8 |>.mul
                (((hsum_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm.pow 2)).aestronglyMeasurable)
              (ae_of_all _ fun x => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ≤
                B_sum + ‖(1 / 2 : ℂ) * ∫ y : E4, f y‖ := by
              linarith [norm_sub_le (∑' i : X.Site, f (x - (X.pos i + t))) ((1 / 2 : ℂ) * ∫ y : E4, f y), hsum_bd t x]
            have hBnn : 0 ≤ B_sum := by
              dsimp [B_sum, S_lat]
              exact mul_nonneg hC_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
            change ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ^ 2 ≤ M_disc
            dsimp [M_disc]
            nlinarith [norm_nonneg ((∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y)]
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ≤
                B_sum + ‖(1 / 2 : ℂ) * ∫ y : E4, f y‖ := by
              linarith [norm_sub_le (∑' i : X.Site, f (x - (X.pos i + t))) ((1 / 2 : ℂ) * ∫ y : E4, f y), hsum_bd t x]
            have hBnn : 0 ≤ B_sum := by
              dsimp [B_sum, S_lat]
              exact mul_nonneg hC_nn (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
            change ‖(∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y‖ ^ 2 ≤ M_disc
            dsimp [M_disc]
            nlinarith [norm_nonneg ((∑' i : X.Site, f (x - (X.pos i + t))) - (1 / 2 : ℂ) * ∫ y : E4, f y)]
      _ = (∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8) * M_disc := integral_mul_const _ _
  exact (integrableOn_const hvol_lt.ne).mono' hdisc_cont.aestronglyMeasurable
    (ae_of_all _ hdisc_bd)

private lemma bad_cube_bound_for_C {g : Profiles} {θ : ℝ} {N₀ : ℕ}
    (hAG : AGInputFor g θ)
    (hpart1 : ∀ N : ℕ, N₀ ≤ N →
      ∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid)
    {N : ℕ} (hN : N₀ ≤ N) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {C : Finset E4} (hAcc : Accepted N C) :
    ∃ (r_C : ℝ) (K_C : Set E4) (C'_C : ℝ),
      0 < r_C ∧ r_C < 1 ∧ IsCompact K_C ∧ K_C ⊆ annulus β \ E_C N C ∧ 0 < C'_C ∧
      ∀ (X : Config) (P : Presentation X), X.HalfDensity →
        P.badMass θ ≤
          C'_C * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
            (diffraction P).real K_C) := by
  obtain ⟨ψ₀, C₂, hC₂_pos, hψ₀_cs, hψ₀_supp, hψ₀_pop, hparseval, hcompact⟩ := hAG.discrepancy_tools
  let W : Set E4 := annulus β \ E_C N C
  have hW_open : IsOpen W :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).sdiff (isClosed_E_C N C)
  obtain ⟨G1, hG1_supp, hG1_dense⟩ :=
    exists_countable_dense_schwartz_subset (Metric.ball (0 : E4) 1) Metric.isOpen_ball
  obtain ⟨GW, hGW_supp, hGW_dense⟩ :=
    exists_countable_dense_schwartz_subset W hW_open
  let f : ℕ → 𝓢(E4, ℂ) := fun n =>
    if n = 0 then ψ₀
    else if n % 2 = 1 then (𝓕⁻ (G1 (n / 2)) : 𝓢(E4, ℂ))
    else (𝓕⁻ (GW (n / 2 - 1)) : 𝓢(E4, ℂ))
  have hf_cs : ∀ n : ℕ, HasCompactSupport (⇑(𝓕 (f n) : 𝓢(E4, ℂ))) := by
    intro n
    dsimp [f]
    split_ifs with h0 h1
    · exact hψ₀_cs
    · rw [fourier_fourierInv_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ))]
      exact (hG1_supp (n / 2)).1
    · rw [fourier_fourierInv_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ))]
      exact (hGW_supp (n / 2 - 1)).1
  -- Claim: ∃ m : ℕ, C_bad > 0, ∀ X, X.TranslationBounded → X.defect θ ≤ C_bad * ∑ k ≤ m, discrepancy (f k) X
  have hex_finite : ∃ (m : ℕ) (C_bad : ℝ), 0 < C_bad ∧
      ∀ X : Config, X.TranslationBounded →
        X.defect θ ≤ C_bad * ∑ k ∈ Finset.range (m + 1), discrepancy (f k) X := by
    by_contra hcontra
    push_neg at hcontra
    have hseq : ∀ j : ℕ, ∃ X : Config, X.TranslationBounded ∧
        ((j : ℝ) + 1) * ∑ k ∈ Finset.range (j + 1), discrepancy (f k) X < X.defect θ :=
      fun j => hcontra j ((j : ℝ) + 1) (by positivity)
    choose X hX_tb hX_lt using hseq
    have hX_notgood : ∀ j : ℕ, ¬ (X j).Good θ := by
      intro j hg
      have hdef0 : (X j).defect θ = 0 := if_pos hg
      have hnn : 0 ≤ ((j : ℝ) + 1) * ∑ k ∈ Finset.range (j + 1), discrepancy (f k) (X j) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
          integral_nonneg fun _ => by positivity)
      linarith [hX_lt j]
    have hdef_eq : ∀ j : ℕ, (X j).defect θ = 1 + ((X j).population : ℝ) ^ 2 := fun j =>
      if_neg (hX_notgood j)
    -- Bound `discrepancy ψ₀ (X j)` for large `j`:
    -- `(j + 1) * discrepancy ψ₀ (X j) < 1 + pop² ≤ C₂ * (1 + discrepancy ψ₀ (X j))`
    have hψ₀_le : ∀ j : ℕ, ((j : ℝ) + 1) * discrepancy ψ₀ (X j) <
        C₂ * (1 + discrepancy ψ₀ (X j)) := by
      intro j
      have h0mem : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
      have hsingle : discrepancy ψ₀ (X j) ≤ ∑ k ∈ Finset.range (j + 1), discrepancy (f k) (X j) := by
        have h := Finset.single_le_sum (f := fun k => discrepancy (f k) (X j))
          (fun k _ => integral_nonneg fun _ => by positivity) h0mem
        simpa [f] using h
      have h1 := hX_lt j
      rw [hdef_eq j] at h1
      have h2 := hψ₀_pop (X j) (hX_tb j)
      have h3 : ((j : ℝ) + 1) * discrepancy ψ₀ (X j) ≤
          ((j : ℝ) + 1) * ∑ k ∈ Finset.range (j + 1), discrepancy (f k) (X j) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
      linarith
    -- Tail index `J₀ := Nat.ceil (2 * C₂)` where `(j + 1) - C₂ ≥ (j + 1) / 2`
    let J₀ : ℕ := Nat.ceil (2 * C₂) + 1
    have hψ₀_tail : ∀ j : ℕ, discrepancy ψ₀ (X (j + J₀)) ≤ 2 * C₂ / ((j + J₀ : ℕ) + 1 : ℝ) := by
      intro j
      set n : ℕ := j + J₀
      have hn_ge : 2 * C₂ ≤ (n : ℝ) + 1 := by
        have h1 : 2 * C₂ ≤ (J₀ : ℝ) := by
          dsimp [J₀]; push_cast; linarith [Nat.le_ceil (2 * C₂)]
        have h2 : (J₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left J₀ j
        linarith
      have hlt := hψ₀_le n
      have hhalf : ((n : ℝ) + 1) / 2 * discrepancy ψ₀ (X n) ≤ C₂ := by
        have hnn : 0 ≤ discrepancy ψ₀ (X n) := integral_nonneg fun _ => by positivity
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hψ₀_lim : Tendsto (fun j : ℕ => discrepancy ψ₀ (X (j + J₀))) atTop (𝓝 0) :=
      squeeze_zero (fun j => integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)) hψ₀_tail
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat J₀)).atTop_add tendsto_const_nhds))
    have hpop_bd : ∃ M : ℕ, ∀ j : ℕ, (X (j + J₀)).population ≤ M := by
      refine ⟨Nat.ceil (C₂ * (1 + 2 * C₂)), fun j => ?_⟩
      have h1 := hψ₀_pop (X (j + J₀)) (hX_tb (j + J₀))
      have h2 : discrepancy ψ₀ (X (j + J₀)) ≤ 2 * C₂ := by
        have h := hψ₀_tail j
        have hge1 : (1 : ℝ) ≤ ((j + J₀ : ℕ) + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j + J₀)]
        have hdiv : 2 * C₂ / ((j + J₀ : ℕ) + 1 : ℝ) ≤ 2 * C₂ :=
          div_le_self (by positivity) hge1
        linarith
      have hpop_le_sq : ((X (j + J₀)).population : ℝ) ≤ 1 + ((X (j + J₀)).population : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (X (j + J₀)).population]
      have hle : ((X (j + J₀)).population : ℝ) ≤ C₂ * (1 + 2 * C₂) := by nlinarith
      exact Nat.le_ceil _ |>.trans' (by exact_mod_cast hle) |> fun _ =>
        Nat.le_of_lt_succ (by
          have : ((X (j + J₀)).population : ℝ) < (Nat.ceil (C₂ * (1 + 2 * C₂)) + 1 : ℝ) := by
            linarith [Nat.le_ceil (C₂ * (1 + 2 * C₂))]
          exact_mod_cast this)
    obtain ⟨M, hM_pop⟩ := hpop_bd
    obtain ⟨φ, Z, hφ_mono, hZ_tb, hZ_nr, hZ_disc⟩ :=
      hcompact (fun j => X (j + J₀)) M (fun j => hX_tb (j + J₀))
        (fun j => hX_notgood (j + J₀)) hM_pop hψ₀_lim
    -- For EVERY `k : ℕ`, `discrepancy (f k) (X (φ m + J₀)) → 0`
    have hfk_lim : ∀ k : ℕ, Tendsto (fun m : ℕ => discrepancy (f k) (X (φ m + J₀))) atTop (𝓝 0) := by
      intro k
      have hlim_rhs : Tendsto (fun m : ℕ => (1 + (M : ℝ) ^ 2) / (((φ m + J₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat J₀).comp hφ_mono.tendsto_atTop)).atTop_add tendsto_const_nhds)
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun m => integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)) ?_
        hlim_rhs
      filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop k] with m hm
      have hk_mem : k ∈ Finset.range (φ m + J₀ + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun r => discrepancy (f r) (X (φ m + J₀)))
        (fun r _ => integral_nonneg fun _ => by positivity) hk_mem
      have hlt := hX_lt (φ m + J₀)
      rw [hdef_eq (φ m + J₀)] at hlt
      have hpop : ((X (φ m + J₀)).population : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pop (φ m)
      have hdef_le : 1 + ((X (φ m + J₀)).population : ℝ) ^ 2 ≤ 1 + (M : ℝ) ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      have hmul : ((φ m + J₀ : ℕ) + 1 : ℝ) * discrepancy (f k) (X (φ m + J₀)) ≤
          ((φ m + J₀ : ℕ) + 1 : ℝ) * ∑ r ∈ Finset.range (φ m + J₀ + 1), discrepancy (f r) (X (φ m + J₀)) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
      linarith
    -- Deduce `Z.UnitGap` from `G1`
    have hZ_ug : Z.UnitGap := by
      refine hG1_dense Z hZ_tb fun n => ?_
      have hhs := hZ_disc (f (2 * n + 1)) (hf_cs (2 * n + 1)) (hfk_lim (2 * n + 1))
      have hf_eq : f (2 * n + 1) = (𝓕⁻ (G1 n) : 𝓢(E4, ℂ)) := by
        have hne0 : 2 * n + 1 ≠ 0 := by omega
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp [f, hne0, hmod, hdiv]
      rw [hf_eq] at hhs
      simpa [fourierInv_neg_eq_fourier, integral_fourierInv_eq_zero] using hhs
    -- Deduce `spectrum Z ∩ unitAnnulus ⊆ E_C N C` from `GW`
    have hZ_spec : spectrum Z ∩ unitAnnulus ⊆ E_C N C := by
      intro ξ ⟨hξ_spec, hξ_ua⟩
      by_contra hξ_notE
      have hξW : ξ ∈ W := ⟨⟨lt_of_lt_of_le hβ1 hξ_ua.1, hξ_ua.2⟩, hξ_notE⟩
      apply hξ_spec
      refine ⟨W, hW_open, hξW, fun h hh_cs hh_supp => ?_⟩
      have hhs := hGW_dense Z hZ_tb (fun n => ?_) h hh_cs hh_supp
      · have hh0 : h 0 = 0 := by
          have h0not : (0 : E4) ∉ tsupport (⇑h) := fun h0 => by
            have h0W := hh_supp h0
            have hnorm0 : β < ‖(0 : E4)‖ := h0W.1.1
            simp at hnorm0
            linarith
          exact image_eq_zero_of_notMem_tsupport h0not
        simpa [hh0] using hhs
      · have hhs_n := hZ_disc (f (2 * n + 2)) (hf_cs (2 * n + 2)) (hfk_lim (2 * n + 2))
        have hf_eq : f (2 * n + 2) = (𝓕⁻ (GW n) : 𝓢(E4, ℂ)) := by
          have hne0 : 2 * n + 2 ≠ 0 := by omega
          have hmod : (2 * n + 2) % 2 ≠ 1 := by omega
          have hdiv : (2 * n + 2) / 2 - 1 = n := by omega
          simp [f, hne0, hmod, hdiv]
        rw [hf_eq] at hhs_n
        simpa [fourierInv_neg_eq_fourier, integral_fourierInv_eq_zero] using hhs_n
    exact hZ_nr (hpart1 N hN Z hZ_tb hZ_ug ⟨C, hAcc, hZ_spec⟩)
  obtain ⟨m, C_bad, hCbad_pos, hbad_bound⟩ := hex_finite
  -- Apply Parseval to each `f k` for `k ≤ m`
  choose Cf hCf_pos hCf_bound using fun k : Fin (m + 1) => hparseval (f k.1) (hf_cs k.1)
  -- Collect supports in `ball 0 1` and in `W`
  let K_B : Set E4 := ⋃ k ∈ (Finset.range (m + 1)).filter (fun k => k = 0 ∨ k % 2 = 1),
    tsupport (⇑(𝓕 (f k) : 𝓢(E4, ℂ)))
  let K_W : Set E4 := ⋃ k ∈ (Finset.range (m + 1)).filter (fun k => k ≠ 0 ∧ k % 2 ≠ 1),
    tsupport (⇑(𝓕 (f k) : 𝓢(E4, ℂ)))
  have hKB_comp : IsCompact K_B :=
    Set.Finite.isCompact_biUnion (Finset.finite_toSet _) fun k _ => hf_cs k
  have hKW_comp : IsCompact K_W :=
    Set.Finite.isCompact_biUnion (Finset.finite_toSet _) fun k _ => hf_cs k
  have hKB_sub : K_B ⊆ Metric.ball (0 : E4) 1 := by
    refine Set.iUnion₂_subset fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rcases hk.2 with rfl | h1
    · simpa [f] using hψ₀_supp
    · have h0 : k ≠ 0 := by omega
      simp only [f, h0, h1, ↓reduceIte]
      rw [fourier_fourierInv_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ))]
      exact (hG1_supp (k / 2)).2
  have hKW_sub : K_W ⊆ W := by
    refine Set.iUnion₂_subset fun k hk => ?_
    rw [Finset.mem_filter] at hk
    simp only [f, hk.2.1, hk.2.2, ↓reduceIte]
    rw [fourier_fourierInv_eq (E := 𝓢(E4, ℂ)) (F := 𝓢(E4, ℂ))]
    exact (hGW_supp (k / 2 - 1)).2
  -- Pick `r_C ∈ (0, 1)` with `K_B ⊆ closedBall 0 r_C`
  obtain ⟨r_C, hrC0, hrC1, hKB_rC⟩ : ∃ r_C : ℝ, 0 < r_C ∧ r_C < 1 ∧
      K_B ⊆ Metric.closedBall (0 : E4) r_C := by
    by_cases hne : K_B.Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hKB_comp.exists_isMaxOn hne continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < 1 := by
        have := hKB_sub hx₀; rwa [Metric.mem_ball, dist_zero_right] at this
      refine ⟨max (1 / 2) ‖x₀‖, by positivity, max_lt (by norm_num) hx₀_lt, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hmax hx).trans (le_max_right _ _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨1 / 2, by norm_num, by norm_num, Set.empty_subset _⟩
  let C_sum : ℝ := ∑ k : Fin (m + 1), Cf k
  have hCsum_pos : 0 < C_sum :=
    Finset.sum_pos (fun k _ => hCf_pos k) Finset.univ_nonempty
  refine ⟨r_C, K_W, C_bad * C_sum, hrC0, hrC1, hKW_comp, hKW_sub, by positivity, ?_⟩
  intro X P hX_hd
  -- Average `X.defect θ ≤ C_bad * ∑ k ≤ m, discrepancy (f k) X` over `t ∈ latticeFundDomain P.basis`
  have hX_tb : X.TranslationBounded := presentation_translationBounded P
  have hpt : ∀ t ∈ latticeFundDomain P.basis,
      (X.translate t).defect θ ≤ C_bad * ∑ k ∈ Finset.range (m + 1), discrepancy (f k) (X.translate t) := by
    intro t _
    have htr_tb : (X.translate t).TranslationBounded := by
      obtain ⟨N0, hN0⟩ := hX_tb
      refine ⟨N0, fun s => ?_⟩
      have htr : (X.translate t).translate s = X.translate (t + s) := by
        cases X; simp [Config.translate, add_assoc]
      rw [htr]; exact hN0 (t + s)
    exact hbad_bound (X.translate t) htr_tb
  have hvol_pos : 0 < volume.real (latticeFundDomain P.basis) :=
    (latticeFundDomain_volume_pos_and_bounded P).1
  have hdom_meas : MeasurableSet (latticeFundDomain P.basis) := by
    let b : Module.Basis (Fin 4) ℝ E4 :=
      basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
    let eL : (Fin 4 → ℝ) ≃L[ℝ] E4 := (b.equivFun.symm).toContinuousLinearEquiv
    have heq : latticeFundDomain P.basis =
        eL.symm ⁻¹' (Set.pi Set.univ fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have h1 : eL t = ∑ i : Fin 4, t i • P.basis i := by
          simp [eL, b, Module.Basis.equivFun_symm_apply]
        rw [← h1, Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact fun i _ => ht i
      · intro hx
        refine ⟨eL.symm x, fun i => hx i (Set.mem_univ i), ?_⟩
        have h1 : eL (eL.symm x) = ∑ i : Fin 4, (eL.symm x i) • P.basis i := by
          simp [eL, b, Module.Basis.equivFun_symm_apply]
        rw [← h1, ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage eL.symm.continuous.measurable
  have hmean_le : P.badMass θ ≤
      C_bad * ∑ k ∈ Finset.range (m + 1), P.mean (fun Y => discrepancy (f k) Y) := by
    have hint_fsum : ∀ (s : Finset ℕ),
        IntegrableOn (fun t => ∑ k ∈ s, discrepancy (f k) (X.translate t)) (latticeFundDomain P.basis) volume := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using integrableOn_zero
      | cons a s' ha ih =>
        simp_rw [Finset.sum_cons]
        exact (integrableOn_discrepancy_presentation P (f a)).add ih
    have hint_sum_eq : ∀ (s : Finset ℕ),
        ∫ t in latticeFundDomain P.basis, (∑ k ∈ s, discrepancy (f k) (X.translate t)) =
        ∑ k ∈ s, ∫ t in latticeFundDomain P.basis, discrepancy (f k) (X.translate t) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
        simp_rw [Finset.sum_cons]
        rw [integral_add (integrableOn_discrepancy_presentation P (f a)) (hint_fsum s'), ih]
    unfold Presentation.badMass Presentation.mean
    rw [Finset.mul_sum]
    have hsum_int :
        C_bad * ∑ k ∈ Finset.range (m + 1),
          (volume.real (latticeFundDomain P.basis))⁻¹ *
            ∫ t in latticeFundDomain P.basis, discrepancy (f k) (X.translate t) =
        (volume.real (latticeFundDomain P.basis))⁻¹ *
          ∫ t in latticeFundDomain P.basis,
            C_bad * ∑ k ∈ Finset.range (m + 1), discrepancy (f k) (X.translate t) := by
      rw [integral_const_mul, hint_sum_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [← Finset.mul_sum, hsum_int]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
    exact setIntegral_mono_on (integrableOn_defect_presentation P θ)
      ((hint_fsum (Finset.range (m + 1))).const_mul C_bad)
      hdom_meas hpt
  -- Note: `diffraction P` is finite on any compact set!
  have hdiff_fin : ∀ K : Set E4, IsCompact K → (diffraction P) K < ∞ := by
    intro K hK
    let b : Module.Basis (Fin 4) ℝ E4 :=
      basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
    let M : ℕ := Nat.ceil (max R 0 * ∑ i : Fin 4, ‖P.basis i‖) + 1
    let emb : modes P → (Fin 4 → ℤ) := fun ξ i => Classical.choose (ξ.2 i)
    have hemb_inj : Function.Injective emb := by
      intro ξ₁ ξ₂ h
      apply Subtype.ext
      have horth : ∀ i : Fin 4, ⟪(ξ₁ : E4) - (ξ₂ : E4), P.basis i⟫_ℝ = 0 := by
        intro i
        rw [inner_sub_left, Classical.choose_spec (ξ₁.2 i), Classical.choose_spec (ξ₂.2 i)]
        have hi := congrFun h i
        dsimp [emb] at hi
        rw [hi, sub_self]
      have hzero : ⟪(ξ₁ : E4) - (ξ₂ : E4), (ξ₁ : E4) - (ξ₂ : E4)⟫_ℝ = 0 := by
        have hsum : ⟪∑ i : Fin 4, b.repr ((ξ₁ : E4) - (ξ₂ : E4)) i • b i, (ξ₁ : E4) - (ξ₂ : E4)⟫_ℝ = 0 := by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [real_inner_smul_left, real_inner_comm]
          have hb : b i = P.basis i := by simp [b]
          rw [hb, horth i, mul_zero]
        rwa [b.sum_repr] at hsum
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    have hfin_modes : {ξ : modes P | (ξ : E4) ∈ K}.Finite := by
      let zbox : Finset (Fin 4 → ℤ) :=
        Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(M : ℤ)) (M : ℤ)
      refine (zbox.finite_toSet.preimage hemb_inj.injOn).subset fun ξ hξ => ?_
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hξR : ‖(ξ : E4)‖ ≤ max R 0 := by
        have := hR hξ; rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have hbi : ‖P.basis i‖ ≤ ∑ j : Fin 4, ‖P.basis j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (P.basis j)) (Finset.mem_univ i)
      have habs : |(emb ξ i : ℝ)| ≤ (M : ℝ) := by
        rw [← Classical.choose_spec (ξ.2 i)]
        calc |⟪(ξ : E4), P.basis i⟫_ℝ| ≤ ‖(ξ : E4)‖ * ‖P.basis i‖ := abs_real_inner_le_norm _ _
          _ ≤ max R 0 * ∑ j : Fin 4, ‖P.basis j‖ :=
              mul_le_mul hξR hbi (norm_nonneg _) (le_max_right _ _)
          _ ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (max R 0 * ∑ j : Fin 4, ‖P.basis j‖)]
      have hle := abs_le.mp habs
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    unfold diffraction
    rw [Measure.sum_apply _ hK.isClosed.measurableSet]
    calc ∑' ξ : modes P, (ENNReal.ofReal (‖amplitude P ξ.val‖ ^ 2) • Measure.dirac ξ.val) K
        = ∑ ξ ∈ hfin_modes.toFinset,
            (ENNReal.ofReal (‖amplitude P ξ.val‖ ^ 2) • Measure.dirac ξ.val) K := by
          refine tsum_eq_sum fun ξ hξ => ?_
          have hnot : (ξ : E4) ∉ K := fun h => hξ (hfin_modes.mem_toFinset.mpr h)
          simp [Measure.dirac_apply' _ hK.isClosed.measurableSet, hnot]
      _ < ∞ := ENNReal.sum_lt_top.mpr fun ξ _ => by
          simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hK.isClosed.measurableSet]
          by_cases h : (ξ : E4) ∈ K
          · simp [h]
          · simp [h]
  -- Combine Parseval bounds for each `k ∈ range (m + 1)`
  have hsum_parseval : ∑ k ∈ Finset.range (m + 1), P.mean (fun Y => discrepancy (f k) Y) ≤
      C_sum * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
        (diffraction P).real K_W) := by
    rw [Finset.sum_range]
    have hterm : ∀ k : Fin (m + 1),
        P.mean (fun Y => discrepancy (f k.1) Y) ≤
        Cf k * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
          (diffraction P).real K_W) := by
      intro k
      have hp := hCf_bound k X P hX_hd
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (hCf_pos k).le)
      by_cases hB : k.1 = 0 ∨ k.1 % 2 = 1
      · have hsub : tsupport (⇑(𝓕 (f k.1) : 𝓢(E4, ℂ))) \ {0} ⊆
            Metric.closedBall (0 : E4) r_C \ {0} := by
          refine Set.diff_subset_diff_left ?_
          refine (Set.subset_biUnion_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr k.2, hB⟩)).trans hKB_rC
        have hfin : (diffraction P) (Metric.closedBall (0 : E4) r_C \ {0}) < ∞ :=
          lt_of_le_of_lt (measure_mono Set.diff_subset)
            (hdiff_fin _ (isCompact_closedBall (0 : E4) r_C))
        have hmono := measureReal_mono hsub hfin.ne
        linarith [measureReal_nonneg (μ := diffraction P) (s := K_W)]
      · push Not at hB
        have hsub : tsupport (⇑(𝓕 (f k.1) : 𝓢(E4, ℂ))) \ {0} ⊆ K_W := by
          intro ξ hξ
          exact Set.mem_iUnion₂.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, hB⟩, hξ.1⟩
        have hfin : (diffraction P) K_W < ∞ := hdiff_fin K_W hKW_comp
        have hmono := measureReal_mono hsub hfin.ne
        linarith [measureReal_nonneg (μ := diffraction P)
          (s := Metric.closedBall (0 : E4) r_C \ {0})]
    calc ∑ k : Fin (m + 1), P.mean (fun Y => discrepancy (f k.1) Y)
        ≤ ∑ k : Fin (m + 1),
            Cf k * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
              (diffraction P).real K_W) := Finset.sum_le_sum fun k _ => hterm k
      _ = C_sum * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
            (diffraction P).real K_W) := by rw [← Finset.sum_mul]
  calc P.badMass θ
      ≤ C_bad * ∑ k ∈ Finset.range (m + 1), P.mean (fun Y => discrepancy (f k) Y) := hmean_le
    _ ≤ C_bad * (C_sum * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
          (diffraction P).real K_W)) := mul_le_mul_of_nonneg_left hsum_parseval hCbad_pos.le
    _ = (C_bad * C_sum) * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
          (diffraction P).real K_W) := by ring

theorem theorem1_proof {θ : ℝ}
    (hAG : AGInput θ) (hG : GInput θ) (hH : HInput) (hM : MInput) :
    ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (∀ X : Config, X.TranslationBounded → X.UnitGap →
        (∃ C : Finset E4, Accepted N C ∧ spectrum X ∩ unitAnnulus ⊆ E_C N C) →
        X.Rigid) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ a₀ δ₀ : ℝ, 0 < a₀ ∧ 0 < δ₀ ∧
          ∀ Y X : Config, Y.TranslationBounded → Y.HalfDensity →
            (∃ C : Finset E4, Accepted N C ∧ spectrum Y ∩ annulus β ⊆ E_C N C) →
            Config.Displaced Y X δ₀ →
            ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a) ∧
      (∀ β : ℝ, 0 < β → β < 1 →
        ∃ (c K T₀ β' r' : ℝ),
          0 < c ∧ 0 < K ∧ 0 < T₀ ∧ β < β' ∧ β' < 1 ∧ 1 < r' ∧ r' < √2 ∧
          ∀ a : ℝ, 0 < a → T₀ ≤ scale a →
            ∀ (X : Config) (P : Presentation X), X.HalfDensity →
              (∃ C : Finset E4, Accepted N C) ∧
              ∀ C : Finset E4, Accepted N C →
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real (annulus β \ E_C N C) ≤ delta X a ∧
                c * (P.badMass θ + P.strain θ) -
                  K * (diffraction P).real ({ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} \ E_C N C) ≤
                    delta X a) := by
  obtain ⟨g, hAGg⟩ := hAG
  obtain ⟨N_p1, hNp1_10, hpart1⟩ := theorem1_part1 hAGg hH
  obtain ⟨N_ex, hNex_10, hex⟩ := section1_accepted_example_proof (LinearIsometryEquiv.refl ℝ E4)
  let N₀ : ℕ := max N_p1 N_ex
  refine ⟨N₀, le_trans hNp1_10 (le_max_left _ _), fun N hN => ?_⟩
  have hNp1 : N_p1 ≤ N := le_trans (le_max_left _ _) hN
  have hNex : N_ex ≤ N := le_trans (le_max_right _ _) hN
  refine ⟨hpart1 N hNp1, fun β hβ0 hβ1 => theorem1_part2 hpart1 hM hNp1 hβ0 hβ1, ?_⟩
  intro β hβ0 hβ1
  -- Finite nonempty family of accepted sets at level N
  let AccSets : Finset (Finset E4) := (diffVN N).powerset.filter (fun C => Accepted N C)
  have hAcc_mem : ∀ C : Finset E4, Accepted N C ↔ C ∈ AccSets := by
    intro C
    simp only [AccSets, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩
  have hAcc_ne : AccSets.Nonempty := by
    obtain ⟨hAcc_ex, _⟩ := hex N hNex
    exact ⟨_, (hAcc_mem _).mp hAcc_ex⟩
  -- Apply `bad_cube_bound_for_C` to every `C ∈ AccSets`
  have hbound_C : ∀ C : AccSets, ∃ (r_C : ℝ) (K_C : Set E4) (C'_C : ℝ),
      0 < r_C ∧ r_C < 1 ∧ IsCompact K_C ∧ K_C ⊆ annulus β \ E_C N C.1 ∧ 0 < C'_C ∧
      ∀ (X : Config) (P : Presentation X), X.HalfDensity →
        P.badMass θ ≤
          C'_C * ((diffraction P).real (Metric.closedBall (0 : E4) r_C \ {0}) +
            (diffraction P).real K_C) := fun C =>
    bad_cube_bound_for_C hAGg hpart1 hNp1 hβ0 hβ1 ((hAcc_mem C.1).mpr C.2)
  choose r_of K_of C'_of hr0 hr1 hK_comp hK_sub hC'_pos hbad_of using hbound_C
  -- Take uniform `r < 1`, `C' > 0`, and compact subannulus `{β' ≤ ‖ξ‖ ≤ r'}` containing `⋃_C K_C`
  obtain ⟨C_rmax, _, hrmax⟩ := Finset.univ.exists_max_image (fun C : AccSets => r_of C)
    (Finset.univ_nonempty_iff.mpr hAcc_ne.to_subtype)
  let r : ℝ := r_of C_rmax
  have hr_pos : 0 < r := hr0 C_rmax
  have hr_lt1 : r < 1 := hr1 C_rmax
  have hr_ge : ∀ C : AccSets, r_of C ≤ r := fun C => hrmax C (Finset.mem_univ C)
  let C' : ℝ := ∑ C : AccSets, C'_of C
  have hC'_sum_pos : 0 < C' :=
    Finset.sum_pos (fun C _ => hC'_pos C) (Finset.univ_nonempty_iff.mpr hAcc_ne.to_subtype)
  let K_all : Set E4 := ⋃ C : AccSets, K_of C
  have hKall_comp : IsCompact K_all := isCompact_iUnion hK_comp
  have hKall_sub : K_all ⊆ annulus β := Set.iUnion_subset fun C => (hK_sub C).trans Set.diff_subset
  -- Choose `β' ∈ (β, 1)` and `r' ∈ (1, √2)` such that `K_all ⊆ {ξ | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'}`
  have hsubann : ∃ β' r' : ℝ, β < β' ∧ β' < 1 ∧ 1 < r' ∧ r' < √2 ∧
      K_all ⊆ {ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} := by
    have hsq2_gt1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    by_cases hne : K_all.Nonempty
    · obtain ⟨x_min, hxmin_mem, hxmin⟩ := hKall_comp.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨x_max, hxmax_mem, hxmax⟩ := hKall_comp.exists_isMaxOn hne continuous_norm.continuousOn
      have hmin_gt : β < ‖x_min‖ := (hKall_sub hxmin_mem).1
      have hmax_lt : ‖x_max‖ < √2 := (hKall_sub hxmax_mem).2
      refine ⟨min ((β + 1) / 2) ‖x_min‖, max ((1 + √2) / 2) ‖x_max‖,
        lt_min (by linarith) hmin_gt,
        (min_le_left _ _).trans_lt (by linarith),
        lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) hmax_lt, fun ξ hξ => ?_⟩
      exact ⟨(min_le_right _ _).trans (hxmin hξ), (hxmax hξ).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨(β + 1) / 2, (1 + √2) / 2, by linarith, by linarith, by linarith, by linarith,
        Set.empty_subset _⟩
  obtain ⟨β', r', hβ_lt, hβ'_lt, hr'_gt, hr'_lt, hKall_ann⟩ := hsubann
  -- Apply `hG.signed_residual` at `r`
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_pos, hres_r⟩ := hG.signed_residual
  obtain ⟨c₁, c₂, T_G, hc₁_pos, hc₂_pos, hTG_pos, hres⟩ := hres_r r hr_pos hr_lt1
  let K_const : ℝ := (C₀ + 1) * C'
  have hK_pos : 0 < K_const := by positivity
  let T₀ : ℝ := max T_G ((Real.log (K_const / c₁) + 1) / c₂)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le hTG_pos (le_max_left _ _)
  let c : ℝ := min c₀ 1
  have hc_pos : 0 < c := lt_min hc₀_pos one_pos
  refine ⟨c, K_const, T₀, β', r', hc_pos, hK_pos, hT₀_pos, hβ_lt, hβ'_lt, hr'_gt, hr'_lt, ?_⟩
  intro a ha_pos hscale X P hX_hd
  refine ⟨⟨hAcc_ne.choose, (hAcc_mem _).mpr hAcc_ne.choose_spec⟩, fun C hAcc => ?_⟩
  let Cs : AccSets := ⟨C, (hAcc_mem C).mp hAcc⟩
  have hbad := hbad_of Cs X P hX_hd
  have hres_a := hres a ha_pos (le_trans (le_max_left _ _) hscale) X P hX_hd
  have hexp_ge : K_const ≤ c₁ * Real.exp (c₂ * scale a) := by
    have h1 : (Real.log (K_const / c₁) + 1) / c₂ ≤ scale a :=
      le_trans (le_max_right _ _) hscale
    have h2 : Real.log (K_const / c₁) < c₂ * scale a := by
      have := (div_le_iff₀ hc₂_pos).mp h1
      linarith
    have h3 : K_const / c₁ ≤ Real.exp (c₂ * scale a) := by
      rw [← Real.exp_log (div_pos hK_pos hc₁_pos)]
      exact Real.exp_le_exp.mpr h2.le
    rwa [div_le_iff₀ hc₁_pos, mul_comm] at h3
  have hC'_le : C'_of Cs ≤ C' :=
    Finset.single_le_sum (fun D _ => (hC'_pos D).le) (Finset.mem_univ Cs)
  -- Helper: `diffraction P` is finite on any compact set (and bounded sets!)
  have hdiff_fin_bd : ∀ S : Set E4, Bornology.IsBounded S → (diffraction P) S < ∞ := by
    intro S hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : E4)
    refine lt_of_le_of_lt (measure_mono hR) ?_
    let b : Module.Basis (Fin 4) ℝ E4 :=
      basisOfLinearIndependentOfCardEqFinrank P.independent (by simp)
    let M : ℕ := Nat.ceil (max R 0 * ∑ i : Fin 4, ‖P.basis i‖) + 1
    let emb : modes P → (Fin 4 → ℤ) := fun ξ i => Classical.choose (ξ.2 i)
    have hemb_inj : Function.Injective emb := by
      intro ξ₁ ξ₂ h
      apply Subtype.ext
      have horth : ∀ i : Fin 4, ⟪(ξ₁ : E4) - (ξ₂ : E4), P.basis i⟫_ℝ = 0 := by
        intro i
        rw [inner_sub_left, Classical.choose_spec (ξ₁.2 i), Classical.choose_spec (ξ₂.2 i)]
        have hi := congrFun h i; dsimp [emb] at hi; rw [hi, sub_self]
      have hzero : ⟪(ξ₁ : E4) - (ξ₂ : E4), (ξ₁ : E4) - (ξ₂ : E4)⟫_ℝ = 0 := by
        have hsum : ⟪∑ i : Fin 4, b.repr ((ξ₁ : E4) - (ξ₂ : E4)) i • b i, (ξ₁ : E4) - (ξ₂ : E4)⟫_ℝ = 0 := by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [real_inner_smul_left, real_inner_comm]
          have hb : b i = P.basis i := by simp [b]
          rw [hb, horth i, mul_zero]
        rwa [b.sum_repr] at hsum
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    have hfin_modes : {ξ : modes P | (ξ : E4) ∈ Metric.closedBall (0 : E4) R}.Finite := by
      let zbox : Finset (Fin 4 → ℤ) :=
        Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(M : ℤ)) (M : ℤ)
      refine (zbox.finite_toSet.preimage hemb_inj.injOn).subset fun ξ hξ => ?_
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hξR : ‖(ξ : E4)‖ ≤ max R 0 := by
        have hmem : (ξ : E4) ∈ Metric.closedBall (0 : E4) R := hξ
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left _ _)
      have hbi : ‖P.basis i‖ ≤ ∑ j : Fin 4, ‖P.basis j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (P.basis j)) (Finset.mem_univ i)
      have habs : |(emb ξ i : ℝ)| ≤ (M : ℝ) := by
        rw [← Classical.choose_spec (ξ.2 i)]
        calc |⟪(ξ : E4), P.basis i⟫_ℝ| ≤ ‖(ξ : E4)‖ * ‖P.basis i‖ := abs_real_inner_le_norm _ _
          _ ≤ max R 0 * ∑ j : Fin 4, ‖P.basis j‖ :=
              mul_le_mul hξR hbi (norm_nonneg _) (le_max_right _ _)
          _ ≤ (M : ℝ) := by
              dsimp [M]; push_cast
              linarith [Nat.le_ceil (max R 0 * ∑ j : Fin 4, ‖P.basis j‖)]
      have hle := abs_le.mp habs
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    unfold diffraction
    rw [Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet]
    calc ∑' ξ : modes P,
            (ENNReal.ofReal (‖amplitude P ξ.val‖ ^ 2) • Measure.dirac ξ.val) (Metric.closedBall 0 R)
        = ∑ ξ ∈ hfin_modes.toFinset,
            (ENNReal.ofReal (‖amplitude P ξ.val‖ ^ 2) • Measure.dirac ξ.val) (Metric.closedBall 0 R) := by
          refine tsum_eq_sum fun ξ hξ => ?_
          have hnot : (ξ : E4) ∉ Metric.closedBall 0 R := fun h => hξ (hfin_modes.mem_toFinset.mpr h)
          simp [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, hnot]
      _ < ∞ := ENNReal.sum_lt_top.mpr fun ξ _ => by
          simp only [Measure.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet]
          by_cases h : (ξ : E4) ∈ Metric.closedBall 0 R <;> simp [h]
  have hB_mono : (diffraction P).real (Metric.closedBall (0 : E4) (r_of Cs) \ {0}) ≤
      (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) :=
    measureReal_mono (Set.diff_subset_diff_left (Metric.closedBall_subset_closedBall (hr_ge Cs)))
      (hdiff_fin_bd _ (Metric.isBounded_closedBall.subset Set.diff_subset)).ne
  have hbad_nn : 0 ≤ P.badMass θ := by
    unfold Presentation.badMass Presentation.mean
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun t => by
      dsimp [Config.defect]; split_ifs <;> positivity)
  have hstrain_nn : 0 ≤ P.strain θ := by
    unfold Presentation.strain Presentation.mean
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
    refine setIntegral_nonneg_of_ae (ae_of_all _ fun t => ?_)
    dsimp [Config.strain]
    split_ifs
    · refine mul_nonneg (by norm_num) (tsum_nonneg fun i => ?_)
      split_ifs
      · unfold Config.strainAt
        exact Real.sSup_nonneg fun s ⟨F, _, hs⟩ => hs ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
      · rfl
    · rfl
  have hcomb : c * (P.badMass θ + P.strain θ) - K_const * (diffraction P).real (K_of Cs) ≤
      delta X a := by
    have hK_bad : (C₀ + 1) * P.badMass θ ≤
        K_const * (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) +
        K_const * (diffraction P).real (K_of Cs) := by
      have h1 : (C₀ + 1) * P.badMass θ ≤
          (C₀ + 1) * C'_of Cs * ((diffraction P).real (Metric.closedBall (0 : E4) (r_of Cs) \ {0}) +
            (diffraction P).real (K_of Cs)) := by
        have := mul_le_mul_of_nonneg_left hbad (by linarith : 0 ≤ C₀ + 1)
        linarith
      have h2 : (C₀ + 1) * C'_of Cs ≤ K_const := by
        dsimp [K_const]; exact mul_le_mul_of_nonneg_left hC'_le (by linarith)
      have hnn_sum : 0 ≤ (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) +
          (diffraction P).real (K_of Cs) := add_nonneg measureReal_nonneg measureReal_nonneg
      have h3 : (C₀ + 1) * C'_of Cs *
          ((diffraction P).real (Metric.closedBall (0 : E4) (r_of Cs) \ {0}) +
            (diffraction P).real (K_of Cs)) ≤
          K_const * ((diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) +
            (diffraction P).real (K_of Cs)) := by
        have hposC : 0 ≤ (C₀ + 1) * C'_of Cs := mul_nonneg (by linarith) (hC'_pos Cs).le
        calc (C₀ + 1) * C'_of Cs *
              ((diffraction P).real (Metric.closedBall (0 : E4) (r_of Cs) \ {0}) +
                (diffraction P).real (K_of Cs))
            ≤ (C₀ + 1) * C'_of Cs *
              ((diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) +
                (diffraction P).real (K_of Cs)) :=
              mul_le_mul_of_nonneg_left (by linarith [hB_mono]) hposC
          _ ≤ K_const * ((diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) +
                (diffraction P).real (K_of Cs)) :=
              mul_le_mul_of_nonneg_right h2 hnn_sum
      linarith
    have hexp_term : K_const * (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) ≤
        c₁ * Real.exp (c₂ * scale a) *
          (diffraction P).real (Metric.closedBall (0 : E4) r \ {0}) :=
      mul_le_mul_of_nonneg_right hexp_ge measureReal_nonneg
    have hc_le1 : c * P.badMass θ ≤ P.badMass θ := by
      have := min_le_right c₀ 1; nlinarith
    have hc_lec0 : c * P.strain θ ≤ c₀ * P.strain θ := by
      have := min_le_left c₀ 1; nlinarith
    linarith
  have hann_bd : Bornology.IsBounded (annulus β \ E_C N C) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E4)]
    exact ⟨√2, fun ξ hξ => by rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.1.2.le⟩
  have hsubann_bd : Bornology.IsBounded ({ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} \ E_C N C) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E4)]
    exact ⟨r', fun ξ hξ => by rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.1.2⟩
  have hK_ann1 : (diffraction P).real (K_of Cs) ≤ (diffraction P).real (annulus β \ E_C N C) :=
    measureReal_mono (hK_sub Cs) (hdiff_fin_bd _ hann_bd).ne
  have hK_ann2 : (diffraction P).real (K_of Cs) ≤
      (diffraction P).real ({ξ : E4 | β' ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r'} \ E_C N C) := by
    refine measureReal_mono ?_ (hdiff_fin_bd _ hsubann_bd).ne
    intro ξ hξ
    exact ⟨hKall_ann (Set.mem_iUnion.mpr ⟨Cs, hξ⟩), (hK_sub Cs hξ).2⟩
  exact ⟨by nlinarith, by nlinarith⟩

end CheckerboardWeights
