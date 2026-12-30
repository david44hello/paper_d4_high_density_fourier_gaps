-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CheckerboardWeights.Sec6Lower
public import CheckerboardWeights.Sec6Upper

/-!
# Section 6 Assembly: Theorem 3 (Sharp Arithmetic Oscillation of Worst-Case Cost)

Combines `symWorstL_eq_shellH`, `section6_lower_bound`, and `section6_upper_bound` to deduce
the full `theorem3` statement, including exact optimality at odd reciprocals and non-existence
of a constant sixth-order Taylor coefficient.
-/

@[expose] public section
noncomputable section

namespace CheckerboardWeights

open Real MeasureTheory Filter Asymptotics
open scoped InnerProductSpace Matrix Topology ENNReal Classical BigOperators

private lemma distEven_nonneg (t : ℝ) : 0 ≤ distEven t :=
  Real.iInf_nonneg fun _ => abs_nonneg _

private lemma distOdd_nonneg (t : ℝ) : 0 ≤ distOdd t :=
  Real.iInf_nonneg fun _ => abs_nonneg _

private lemma distEven_le_one (t : ℝ) : distEven t ≤ 1 := by
  have hbdd : BddBelow (Set.range fun n : ℤ => |t - 2 * (n : ℝ)|) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  refine (ciInf_le hbdd (round (t / 2))).trans ?_
  have hr : |t / 2 - (round (t / 2) : ℝ)| ≤ 1 / 2 := abs_sub_round (t / 2)
  have heq : t - 2 * (round (t / 2) : ℝ) = 2 * (t / 2 - (round (t / 2) : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma distOdd_le_one (t : ℝ) : distOdd t ≤ 1 := by
  have hbdd : BddBelow (Set.range fun n : ℤ => |t - (2 * (n : ℝ) + 1)|) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  refine (ciInf_le hbdd (round ((t - 1) / 2))).trans ?_
  have hr : |(t - 1) / 2 - (round ((t - 1) / 2) : ℝ)| ≤ 1 / 2 := abs_sub_round ((t - 1) / 2)
  have heq : t - (2 * (round ((t - 1) / 2) : ℝ) + 1) =
      2 * ((t - 1) / 2 - (round ((t - 1) / 2) : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma distOdd_eq_zero_of_odd {t : ℝ} {k : ℤ} (hk : Odd k) (ht : t = (k : ℝ)) :
    distOdd t = 0 := by
  apply le_antisymm _ (distOdd_nonneg t)
  rcases hk with ⟨n, rfl⟩
  have hbdd : BddBelow (Set.range fun m : ℤ => |t - (2 * (m : ℝ) + 1)|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  refine (ciInf_le hbdd n).trans ?_
  rw [ht]
  push_cast
  simp

private lemma distEven_eq_zero_of_even {t : ℝ} {k : ℤ} (hk : Even k) (ht : t = (k : ℝ)) :
    distEven t = 0 := by
  apply le_antisymm _ (distEven_nonneg t)
  rcases hk with ⟨n, rfl⟩
  have hbdd : BddBelow (Set.range fun m : ℤ => |t - 2 * (m : ℝ)|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  refine (ciInf_le hbdd n).trans ?_
  rw [ht]
  push_cast
  have : (n : ℝ) + (n : ℝ) - 2 * (n : ℝ) = 0 := by ring
  simp [this]

private lemma odd_of_one_le_distEven {t : ℝ} (h : 1 ≤ distEven t) :
    ∃ k : ℤ, Odd k ∧ t = (k : ℝ) := by
  let n : ℤ := round (t / 2)
  have hbdd : BddBelow (Set.range fun m : ℤ => |t - 2 * (m : ℝ)|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  have hge : 1 ≤ |t - 2 * (n : ℝ)| := h.trans (ciInf_le hbdd n)
  have hle : |t - 2 * (n : ℝ)| ≤ 1 := by
    have hr : |t / 2 - (n : ℝ)| ≤ 1 / 2 := abs_sub_round (t / 2)
    have heq : t - 2 * (n : ℝ) = 2 * (t / 2 - (n : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have heq : |t - 2 * (n : ℝ)| = 1 := le_antisymm hle hge
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with h1 | h2
  · refine ⟨2 * n + 1, ⟨n, rfl⟩, ?_⟩
    push_cast
    linarith
  · refine ⟨2 * (n - 1) + 1, ⟨n - 1, rfl⟩, ?_⟩
    push_cast
    linarith

/-! ### Elementary eighth-order Taylor bounds for `cos` on `[0, ∞)` -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma cos_taylor8_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) ∧
    Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) ≤ u ^ 8 / 40320 := by
  have h0 : ∀ x ≥ 0, 0 ≤ 1 - Real.cos x := fun x _ => sub_nonneg.mpr (Real.cos_le_one x)
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.sin x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
      (by simp) h0
  have h2 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        convert (Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x).div_const 2))) using 1
        ring)
      (by simp) h1
  have h3 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6))
            (Real.cos x - (1 - 3 * x ^ (3 - 1) / 6)) x :=
          (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6))
        convert hd using 1
        norm_num
        ring)
      (by simp) h2
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
            ((0 - 2 * x ^ (2 - 1) / 2 + 4 * x ^ (4 - 1) / 24) - (-Real.sin x)) x :=
          (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)
        convert hd using 1
        norm_num
        ring)
      (by simp) h3
  have h5 : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
            ((1 - 3 * x ^ (3 - 1) / 6 + 5 * x ^ (5 - 1) / 120) - Real.cos x) x :=
          (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        convert hd using 1
        norm_num
        ring)
      (by simp) h4
  have h6 : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
            ((-Real.sin x) - (0 - 2 * x ^ (2 - 1) / 2 + 4 * x ^ (4 - 1) / 24 - 6 * x ^ (6 - 1) / 720)) x :=
          (Real.hasDerivAt_cos x).sub
            ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720))
        convert hd using 1
        norm_num
        ring)
      (by simp) h5
  have h7 : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
            (Real.cos x - (1 - 3 * x ^ (3 - 1) / 6 + 5 * x ^ (5 - 1) / 120 - 7 * x ^ (7 - 1) / 5040)) x :=
          (Real.hasDerivAt_sin x).sub
            ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
              ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040))
        convert hd using 1
        norm_num
        ring)
      (by simp) h6
  have h8 : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x :=
    nonneg_of_hasDerivAt_nonneg
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
            ((0 - 2 * x ^ (2 - 1) / 2 + 4 * x ^ (4 - 1) / 24 - 6 * x ^ (6 - 1) / 720 +
              8 * x ^ (8 - 1) / 40320) - (-Real.sin x)) x :=
          (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
            ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)
        convert hd using 1
        norm_num
        ring)
      (by simp) h7
  exact ⟨h6 u hu, by linarith [h8 u hu]⟩

private lemma symWorstL_taylor8 :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      |symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 -
        7 * Real.pi ^ 6 * r ^ 6 / 1440)| ≤ C_L * r ^ 8 := by
  let a : ℝ := Real.pi ^ 8
  refine ⟨a, by positivity, fun r hr0 hr1 => ?_⟩
  set u : ℝ := Real.pi * r
  have hu : 0 ≤ u := mul_nonneg Real.pi_pos.le hr0
  have hu_le : u ≤ 4 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith
  have hcos := cos_taylor8_bounds hu
  set R : ℝ := Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
  have hR0 : 0 ≤ R := hcos.1
  have hR1 : R ≤ u ^ 8 / 40320 := hcos.2
  have hcos_eq : Real.cos u = 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + R := by ring
  have hdiff : symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 -
      7 * Real.pi ^ 6 * r ^ 6 / 1440) =
      (u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200) +
      R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880) + R ^ 2 / 8 := by
    rw [symWorstL]
    change (3 + Real.cos u ^ 2 - 4 * Real.cos u) / 8 -
      (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 -
        7 * Real.pi ^ 6 * r ^ 6 / 1440) = _
    rw [hcos_eq]
    have hu_def : u = Real.pi * r := rfl
    rw [hu_def]
    ring
  rw [hdiff]
  have hu2 : u ^ 2 ≤ 16 := by nlinarith
  have hu4 : u ^ 4 ≤ 256 := by nlinarith
  have hu6 : u ^ 6 ≤ 4096 := by nlinarith
  have hu8 : 0 ≤ u ^ 8 := by positivity
  have hterm1 : |u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200| ≤ u ^ 8 / 4 := by
    have hfact : u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200 =
        u ^ 8 * (1 / 2560 - u ^ 2 / 69120 + u ^ 4 / 4147200) := by ring
    rw [hfact, abs_mul, abs_of_nonneg hu8]
    have hc : |1 / 2560 - u ^ 2 / 69120 + u ^ 4 / 4147200| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hmul := mul_le_mul_of_nonneg_left hc hu8
    linarith
  have hterm2 : |R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880)| ≤ u ^ 8 / 4 := by
    rw [abs_mul, abs_of_nonneg hR0]
    have hcoeff : |-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880| ≤ 10 := by
      rw [abs_le]; constructor <;> nlinarith
    have hmul : R * |-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880| ≤
        (u ^ 8 / 40320) * 10 :=
      mul_le_mul hR1 hcoeff (abs_nonneg _) (by positivity)
    linarith
  have hR_le2 : R ≤ 2 := by
    have : u ^ 8 ≤ 65536 := by
      calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
        _ ≤ 256 * 256 := by nlinarith
        _ = 65536 := by norm_num
    linarith
  have hterm3 : |R ^ 2 / 8| ≤ u ^ 8 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have htotal : |(u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200) +
      R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880) + R ^ 2 / 8| ≤ u ^ 8 := by
    have h12 : |(u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200) +
        R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880)| ≤
        |u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200| +
        |R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880)| := abs_add_le _ _
    have h123 : |(u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200) +
        R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880) + R ^ 2 / 8| ≤
        |(u ^ 8 / 2560 - u ^ 10 / 69120 + u ^ 12 / 4147200) +
          R * (-(1 / 4 : ℝ) - u ^ 2 / 8 + u ^ 4 / 96 - u ^ 6 / 2880)| + |R ^ 2 / 8| := abs_add_le _ _
    linarith
  have hu8_eq : u ^ 8 = a * r ^ 8 := by
    simp only [u, a]
    ring
  calc _ ≤ u ^ 8 := htotal
    _ = a * r ^ 8 := hu8_eq

theorem theorem3_proof :
    (∀ r : ℝ, symWorstL r = shellH ((1 + r) • stdBasis 0)) ∧
    (∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        sSup (shellH '' shellNeighborhood r) = symWorstL r ∧
        c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ symWorstL r - worstCost r ∧
        symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) ∧
        (worstCost r = symWorstL r ↔ ∃ k : ℤ, Odd k ∧ 1 / r = (k : ℝ))) ∧
      (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Odd k →
        worstCost (1 / (k : ℝ)) = symWorstL (1 / (k : ℝ)))) ∧
    ((fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48))
        =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) ∧
    (¬ ∃ c₆ : ℝ,
      (fun r : ℝ =>
        worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 + c₆ * r ^ 6))
        =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 6)) := by
  obtain ⟨c, r₁, hc, hr₁, hlow⟩ := section6_lower_bound
  obtain ⟨C, r₂, hC, hr₂, hupp⟩ := section6_upper_bound
  let r₀ : ℝ := min (min r₁ r₂) 1
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) zero_lt_one
  have hr₀_le₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le₂ : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have hmain : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      sSup (shellH '' shellNeighborhood r) = symWorstL r ∧
      c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ symWorstL r - worstCost r ∧
      symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) ∧
      (worstCost r = symWorstL r ↔ ∃ k : ℤ, Odd k ∧ 1 / r = (k : ℝ)) := by
    intro r hr0 hr
    have hL := hlow r hr0 (hr.trans hr₀_le₁)
    have hU := hupp r hr0 (hr.trans hr₀_le₂)
    refine ⟨hL.1, hL.2, hU, ?_⟩
    constructor
    · intro heq
      have hle : c * r ^ 6 * (1 - distEven (1 / r) ^ 2) ≤ 0 := by linarith [hL.2]
      have hcr : 0 < c * r ^ 6 := mul_pos hc (pow_pos hr0 6)
      have h1 : 1 - distEven (1 / r) ^ 2 ≤ 0 := by nlinarith
      have hde0 : 0 ≤ distEven (1 / r) := distEven_nonneg (1 / r)
      have hde1 : 1 ≤ distEven (1 / r) := by nlinarith
      exact odd_of_one_le_distEven hde1
    · rintro ⟨k, hk, hkr⟩
      have hdo : distOdd (1 / r) = 0 := distOdd_eq_zero_of_odd hk hkr
      have hge : symWorstL r ≤ worstCost r := by
        rw [hdo, mul_zero] at hU
        linarith
      have hle : worstCost r ≤ symWorstL r := by
        rw [← hL.1]
        exact worstCost_le_of_admissible r shellH_admissible
      exact le_antisymm hle hge
  obtain ⟨C_L, hCL, hTaylor⟩ := symWorstL_taylor8
  refine ⟨symWorstL_eq_shellH, ?_, ?_, ?_⟩
  · refine ⟨c, C, r₀, hc, hC, hr₀, hmain, ?_⟩
    refine ⟨max 1 ⌈1 / r₀⌉₊, fun k hk hodd => ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hr_pos : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
    have hr_le : 1 / (k : ℝ) ≤ r₀ := by
      have hceil : 1 / r₀ ≤ (k : ℝ) :=
        (Nat.le_ceil (1 / r₀)).trans (by exact_mod_cast ((le_max_right 1 ⌈1 / r₀⌉₊).trans hk))
      rw [div_le_iff₀ hk_pos]
      have := (div_le_iff₀ hr₀).mp hceil
      linarith
    refine (hmain (1 / (k : ℝ)) hr_pos hr_le).2.2.2.mpr ?_
    refine ⟨(k : ℤ), ?_, by field_simp; norm_cast⟩
    rcases hodd with ⟨m, rfl⟩
    exact ⟨(m : ℤ), by push_cast; ring⟩
  · -- Big-O bound `worstCost r - (π² r² / 8 + π⁴ r⁴ / 48) = O(r⁶)`
    rw [Asymptotics.isBigO_iff]
    refine ⟨C + 7 * Real.pi ^ 6 / 1440 + C_L, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hr0 : 0 < r := hr.1
    have hrr₀ : r ≤ r₀ := hr.2.le
    have hr1 : r ≤ 1 := hrr₀.trans hr₀_le1
    have hM := hmain r hr0 hrr₀
    have hW_le : worstCost r ≤ symWorstL r := by
      rw [← hM.1]
      exact worstCost_le_of_admissible r shellH_admissible
    have hdiff_W : |worstCost r - symWorstL r| ≤ C * r ^ 6 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hW_le)]
      have hdo1 : distOdd (1 / r) ≤ 1 := distOdd_le_one (1 / r)
      have hCr : 0 ≤ C * r ^ 6 := by positivity
      calc symWorstL r - worstCost r ≤ C * r ^ 6 * distOdd (1 / r) := hM.2.2.1
        _ ≤ C * r ^ 6 * 1 := mul_le_mul_of_nonneg_left hdo1 hCr
        _ = C * r ^ 6 := mul_one _
    have hT := hTaylor r hr0.le hr1
    have hr8_le : r ^ 8 ≤ r ^ 6 := by
      have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
      rw [this]
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hr0.le 6]
    have hL_bound : |symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48)| ≤
        (7 * Real.pi ^ 6 / 1440 + C_L) * r ^ 6 := by
      have hsplit : symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48) =
          (symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 -
            7 * Real.pi ^ 6 * r ^ 6 / 1440)) + (-(7 * Real.pi ^ 6 * r ^ 6 / 1440)) := by ring
      rw [hsplit]
      calc _ ≤ |symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 -
                  7 * Real.pi ^ 6 * r ^ 6 / 1440)| + |-(7 * Real.pi ^ 6 * r ^ 6 / 1440)| :=
             abs_add_le _ _
        _ ≤ C_L * r ^ 8 + 7 * Real.pi ^ 6 * r ^ 6 / 1440 := by
             have hnn : 0 ≤ 7 * Real.pi ^ 6 * r ^ 6 / 1440 := by positivity
             rw [abs_neg, abs_of_nonneg hnn]
             linarith
        _ ≤ C_L * r ^ 6 + 7 * Real.pi ^ 6 * r ^ 6 / 1440 := by nlinarith
        _ = (7 * Real.pi ^ 6 / 1440 + C_L) * r ^ 6 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le 6)]
    have htri : worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48) =
        (worstCost r - symWorstL r) +
        (symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48)) := by ring
    rw [htri]
    calc _ ≤ |worstCost r - symWorstL r| +
             |symWorstL r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48)| := abs_add_le _ _
      _ ≤ C * r ^ 6 + (7 * Real.pi ^ 6 / 1440 + C_L) * r ^ 6 := add_le_add hdiff_W hL_bound
      _ = (C + 7 * Real.pi ^ 6 / 1440 + C_L) * r ^ 6 := by ring
  · -- No constant `c₆` with `worstCost r = π² r² / 8 + π⁴ r⁴ / 48 + c₆ r⁶ + o(r⁶)`
    rintro ⟨c₆, ho⟩
    let a₆ : ℝ := -(7 * Real.pi ^ 6 / 1440)
    -- Step A: test along odd reciprocals `r_n = 1 / (2n + 1)` to force `c₆ = a₆` (or directly compare odd and even!)
    have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        |worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 + c₆ * r ^ 6)| ≤
          ε * r ^ 6 := by
      intro ε hε
      filter_upwards [ho.bound hε, self_mem_nhdsWithin] with r hr hr0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_of_lt hr0) 6)] at hr
      exact hr
    -- Choose `ε = c / 8 > 0`
    have hε : 0 < c / 8 := by linarith
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        |worstCost r - (Real.pi ^ 2 * r ^ 2 / 8 + Real.pi ^ 4 * r ^ 4 / 48 + c₆ * r ^ 6)| ≤
          (c / 8) * r ^ 6 ∧
        0 < r ∧ r ≤ r₀ ∧ C_L * r ^ 2 ≤ c / 8 := by
      have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), C_L * r ^ 2 ≤ c / 8 := by
        have hlim : Tendsto (fun r : ℝ => C_L * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have : Tendsto (fun r : ℝ => C_L * r ^ 2) (𝓝 0) (𝓝 (C_L * 0 ^ 2)) :=
            (continuous_const.mul (continuous_pow 2)).continuousAt
          simpa using this.mono_left nhdsWithin_le_nhds
        exact hlim.eventually (ge_mem_nhds hε)
      filter_upwards [hbound (c / 8) hε, Ioo_mem_nhdsGT hr₀, hsmall] with r h1 h2 h3
      exact ⟨h1, h2.1, h2.2.le, h3⟩
    -- Pull back along `1 / (2n + 1)` and `1 / (2n + 2)` which both tend to `𝓝[>] 0`
    have htend_odd : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
      have hinf : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hinf
    have htend_even : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
      have hinf : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact tendsto_const_nhds.div_atTop hinf
    obtain ⟨n, hodd_n, heven_n⟩ := ((htend_odd.eventually hev).and (htend_even.eventually hev)).exists
    -- From odd `r_odd = 1 / (2n + 1)`, `worstCost r_odd = symWorstL r_odd`, so `|a₆ - c₆| ≤ c / 4`
    set r_odd : ℝ := 1 / (2 * (n : ℝ) + 1)
    have hW_odd : worstCost r_odd = symWorstL r_odd := by
      refine (hmain r_odd hodd_n.2.1 hodd_n.2.2.1).2.2.2.mpr ?_
      refine ⟨2 * (n : ℤ) + 1, ⟨(n : ℤ), rfl⟩, ?_⟩
      simp only [r_odd]
      push_cast
      have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hT_odd := hTaylor r_odd hodd_n.2.1.le (hodd_n.2.2.1.trans hr₀_le1)
    have hr_odd_pos : 0 < r_odd ^ 6 := pow_pos hodd_n.2.1 6
    have ha_c_bound : |a₆ - c₆| ≤ c / 4 := by
      have h1 := hodd_n.1
      rw [hW_odd] at h1
      have hsplit : (a₆ - c₆) * r_odd ^ 6 =
          (symWorstL r_odd - (Real.pi ^ 2 * r_odd ^ 2 / 8 + Real.pi ^ 4 * r_odd ^ 4 / 48 + c₆ * r_odd ^ 6)) -
          (symWorstL r_odd - (Real.pi ^ 2 * r_odd ^ 2 / 8 + Real.pi ^ 4 * r_odd ^ 4 / 48 -
            7 * Real.pi ^ 6 * r_odd ^ 6 / 1440)) := by
        simp only [a₆]; ring
      have habs : |(a₆ - c₆) * r_odd ^ 6| ≤ (c / 4) * r_odd ^ 6 := by
        rw [hsplit]
        calc _ ≤ |symWorstL r_odd - (Real.pi ^ 2 * r_odd ^ 2 / 8 + Real.pi ^ 4 * r_odd ^ 4 / 48 + c₆ * r_odd ^ 6)| +
                 |symWorstL r_odd - (Real.pi ^ 2 * r_odd ^ 2 / 8 + Real.pi ^ 4 * r_odd ^ 4 / 48 -
                    7 * Real.pi ^ 6 * r_odd ^ 6 / 1440)| := abs_sub _ _
          _ ≤ (c / 8) * r_odd ^ 6 + C_L * r_odd ^ 8 := add_le_add h1 hT_odd
          _ = (c / 8 + C_L * r_odd ^ 2) * r_odd ^ 6 := by ring
          _ ≤ (c / 8 + c / 8) * r_odd ^ 6 := by nlinarith [hodd_n.2.2.2]
          _ = (c / 4) * r_odd ^ 6 := by ring
      rw [abs_mul, abs_of_pos hr_odd_pos] at habs
      nlinarith
    -- From even `r_even = 1 / (2(n+1))`, `distEven (1 / r_even) = 0`, so `symWorstL r_even - worstCost r_even ≥ c * r_even^6`
    set r_even : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hde_even : distEven (1 / r_even) = 0 := by
      refine distEven_eq_zero_of_even (k := 2 * ((n : ℤ) + 1)) ⟨(n : ℤ) + 1, by ring⟩ ?_
      simp only [r_even]
      push_cast
      have hne : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hlow_even : c * r_even ^ 6 ≤ symWorstL r_even - worstCost r_even := by
      have := (hmain r_even heven_n.2.1 heven_n.2.2.1).2.1
      rw [hde_even] at this
      simpa using this
    have hT_even := hTaylor r_even heven_n.2.1.le (heven_n.2.2.1.trans hr₀_le1)
    have hr_even_pos : 0 < r_even ^ 6 := pow_pos heven_n.2.1 6
    have hupper_even : symWorstL r_even - worstCost r_even ≤ (c / 2) * r_even ^ 6 := by
      have hsplit : symWorstL r_even - worstCost r_even =
          (symWorstL r_even - (Real.pi ^ 2 * r_even ^ 2 / 8 + Real.pi ^ 4 * r_even ^ 4 / 48 -
            7 * Real.pi ^ 6 * r_even ^ 6 / 1440)) -
          (worstCost r_even - (Real.pi ^ 2 * r_even ^ 2 / 8 + Real.pi ^ 4 * r_even ^ 4 / 48 +
            c₆ * r_even ^ 6)) + (a₆ - c₆) * r_even ^ 6 := by
        simp only [a₆]; ring
      have h1 : symWorstL r_even - (Real.pi ^ 2 * r_even ^ 2 / 8 + Real.pi ^ 4 * r_even ^ 4 / 48 -
          7 * Real.pi ^ 6 * r_even ^ 6 / 1440) ≤ (c / 8) * r_even ^ 6 := by
        have := (abs_le.mp hT_even).2
        have hCr : C_L * r_even ^ 8 = (C_L * r_even ^ 2) * r_even ^ 6 := by ring
        nlinarith [heven_n.2.2.2]
      have h2 : -(worstCost r_even - (Real.pi ^ 2 * r_even ^ 2 / 8 + Real.pi ^ 4 * r_even ^ 4 / 48 +
          c₆ * r_even ^ 6)) ≤ (c / 8) * r_even ^ 6 := by
        have := (abs_le.mp heven_n.1).1
        linarith
      have h3 : (a₆ - c₆) * r_even ^ 6 ≤ (c / 4) * r_even ^ 6 := by
        have := (abs_le.mp ha_c_bound).2
        nlinarith
      linarith
    have hcontr : c * r_even ^ 6 ≤ (c / 2) * r_even ^ 6 := hlow_even.trans hupper_even
    nlinarith

end CheckerboardWeights
