-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Section 2 Core: Isolated Simple Deltas and the 2×2 Block Sampling Lemma
Version 1.00. Proves:
1. `isolated_freq_delta`: an isolated point `v ∈ supp μ̂` of a translation-bounded counting measure
   is a simple delta `c_v δ_v` (via the Liouville scaling identity `h = η_λ * h` + DCT).
2. `coeff_props`: `c_0 = q`, `c_{-v} = star (c_v)`, `‖c_v‖ ≤ q`, and `‖c_v‖ = q → μ.Saturated v`.
3. `sampling_lemma`: the `2 × 2` block inverse operator argument of Section 2.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.Sampling

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- Uniform bound on `x ↦ ∑' i, (1 + ‖X.pos i - x‖)^{-(n + 2)}` for any translation-bounded `X`. -/
theorem uniform_inv_pow_sum_bound {n : ℕ} {X : ConfigD n}
    (hTB : X.TranslationBounded) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ x : E n,
      Summable (fun i : X.Site => (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2)) ∧
      ∑' i : X.Site, (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) ≤ S₀ := by
  obtain ⟨N, hN⟩ := hTB.window_card_le
  let C : ℝ := (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 5) ^ n
  have hC : 0 ≤ C := by positivity
  have hsum_k : Summable (fun k : ℕ => C * (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have h3 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by simpa only [one_div] using h2
    exact (by simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr h3 :
      Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹)).mul_left C
  let S₀ : ℝ := ∑' k : ℕ, C * (((k : ℝ) + 1) ^ 2)⁻¹
  refine ⟨S₀, tsum_nonneg fun _ => by positivity, fun x => ?_⟩
  have hfin : ∀ F : Finset X.Site, ∑ i ∈ F, (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) ≤ S₀ := by
    intro F
    let M : ℕ := F.sup (fun i => Nat.floor ‖X.pos i - x‖)
    have hpart : ∑ i ∈ F, (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) ≤
        ∑ k ∈ Finset.range (M + 1),
          ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k), (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖X.pos i - x‖, ?_, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => Nat.floor ‖X.pos j - x‖) hi))
        · intro i _ _; positivity
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (h1.symm.trans h2)
    have hterm : ∀ k : ℕ,
        ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k), (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) ≤
          C * (((k : ℝ) + 1) ^ 2)⁻¹ := by
      intro k
      have hsub : F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k) ⊆
          ((X.translate (-x)).window (k + 1 : ℕ) : Finset X.Site) := by
        intro i hi
        refine (Set.Finite.mem_toFinset ((X.translate (-x)).finite (k + 1 : ℕ))).mpr ?_
        change ‖X.pos i + -x‖ < ↑(k + 1)
        rw [← sub_eq_add_neg]
        have hf := (Finset.mem_filter.mp hi).2
        have hlt : ‖X.pos i - x‖ < (Nat.floor ‖X.pos i - x‖ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hf] at hlt
        exact_mod_cast hlt
      have hle_each : ∀ i ∈ F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k),
          (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) ≤ (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
        intro i hi
        have hf := (Finset.mem_filter.mp hi).2
        have hge : (k : ℝ) ≤ ‖X.pos i - x‖ := by rw [← hf]; exact Nat.floor_le (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) _
      calc
        ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k), (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2)
            ≤ ((F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k)).card : ℝ) * (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
          calc
            _ ≤ ∑ _i ∈ F.filter (fun i => Nat.floor ‖X.pos i - x‖ = k), (((k : ℝ) + 1)⁻¹) ^ (n + 2) :=
              Finset.sum_le_sum hle_each
            _ = _ := by simp
        _ ≤ (((X.translate (-x)).window (k + 1 : ℕ)).card : ℝ) * (((k : ℝ) + 1)⁻¹) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
        _ ≤ (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + 5) ^ n *
              (((k : ℝ) + 1)⁻¹) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (hN (-x) (k + 1 : ℕ) (by positivity)) (by positivity)
        _ ≤ (N : ℝ) * ((2 * ((n + 1 : ℕ) : ℝ) + 5) * ((k : ℝ) + 1)) ^ n *
              (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
          nlinarith
        _ = C * (((k : ℝ) + 1) ^ 2)⁻¹ := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [mul_pow, pow_add, inv_pow, inv_pow]
          dsimp only [C]; field_simp
    exact hpart.trans ((Finset.sum_le_sum fun k _ => hterm k).trans
      (hsum_k.sum_le_tsum (Finset.range (M + 1)) (fun k _ => by positivity)))
  have hsum : Summable (fun i : X.Site => (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2)) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨hsum, le_of_tendsto hsum.hasSum (Filter.Eventually.of_forall hfin)⟩

/-- Uniform bound on `x ↦ ∑' i, ‖f (X.pos i - x)‖` for any Schwartz function `f` and
translation-bounded counting measure `X`. -/
theorem uniform_schwartz_sum_bound {n : ℕ} {X : ConfigD n}
    (hTB : X.TranslationBounded) (f : 𝓢(E n, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E n,
      Summable (fun i : X.Site => ‖f (X.pos i - x)‖) ∧
      ∑' i : X.Site, ‖f (X.pos i - x)‖ ≤ M := by
  obtain ⟨S₀, hS₀, hinv⟩ := uniform_inv_pow_sum_bound hTB
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := f.decay' (n + 2) 0
  let B : ℝ := 2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)
  have hB : 0 ≤ B := by positivity
  have hf_le : ∀ y : E n, ‖f y‖ ≤ B * (1 + ‖y‖)⁻¹ ^ (n + 2) := by
    intro y
    have hi0 : ‖f y‖ ≤ max C₀ 0 := by
      have := hC₀ y
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left C₀ 0)
    have hi1 : ‖y‖ ^ (n + 2) * ‖f y‖ ≤ max C₁ 0 := by
      have := hC₁ y
      simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left C₁ 0)
    have h1 : (1 + ‖y‖) ^ (n + 2) * ‖f y‖ ≤ B := by
      by_cases hlt : ‖y‖ ≤ 1
      · have hpow : (1 + ‖y‖) ^ (n + 2) ≤ 2 ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        calc
          (1 + ‖y‖) ^ (n + 2) * ‖f y‖ ≤ 2 ^ (n + 2) * max C₀ 0 :=
            mul_le_mul hpow hi0 (norm_nonneg _) (by positivity)
          _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right C₁ 0)) (by positivity)
      · push Not at hlt
        have hpow : (1 + ‖y‖) ^ (n + 2) ≤ (2 * ‖y‖) ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at hpow
        calc
          (1 + ‖y‖) ^ (n + 2) * ‖f y‖
              ≤ 2 ^ (n + 2) * (‖y‖ ^ (n + 2) * ‖f y‖) := by
                have := mul_le_mul_of_nonneg_right hpow (norm_nonneg (f y))
                linarith
          _ ≤ 2 ^ (n + 2) * max C₁ 0 := by gcongr
          _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_max_right C₀ 0)) (by positivity)
    have hpos : 0 < (1 + ‖y‖) ^ (n + 2) := by positivity
    rw [inv_pow]
    calc
      ‖f y‖ = ((1 + ‖y‖) ^ (n + 2) * ‖f y‖) * ((1 + ‖y‖) ^ (n + 2))⁻¹ := by field_simp
      _ ≤ B * ((1 + ‖y‖) ^ (n + 2))⁻¹ := by gcongr
  refine ⟨B * S₀, mul_nonneg hB hS₀, fun x => ?_⟩
  obtain ⟨hsum_inv, hle_inv⟩ := hinv x
  have hsum_f : Summable (fun i : X.Site => ‖f (X.pos i - x)‖) :=
    (hsum_inv.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hf_le _)
  refine ⟨hsum_f, ?_⟩
  calc
    ∑' i : X.Site, ‖f (X.pos i - x)‖
        ≤ ∑' i : X.Site, B * (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) :=
          Summable.tsum_le_tsum (fun i => hf_le _) hsum_f (hsum_inv.mul_left B)
    _ = B * ∑' i : X.Site, (1 + ‖X.pos i - x‖)⁻¹ ^ (n + 2) := tsum_mul_left
    _ ≤ B * S₀ := mul_le_mul_of_nonneg_left hle_inv hB

/-- Fourier transform of pointwise product `mulSchwartz u v` is the convolution of `𝓕 u` and `𝓕 v`:
`(𝓕 (mulSchwartz u v)) x = ∫ y, (𝓕 u) (x - y) * (𝓕 v) y`. -/
theorem fourier_mulSchwartz {n : ℕ} (u v : 𝓢(E n, ℂ)) (x : E n) :
    (𝓕 (mulSchwartz u v)) x = ∫ y : E n, (𝓕 u) (x - y) * (𝓕 v) y := by
  have hconv : SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 u) (𝓕 v) x =
      ∫ y : E n, (𝓕 u) y * (𝓕 v) (x - y) := by
    rw [SchwartzMap.convolution_apply]; rfl
  have hcomm : (∫ y : E n, (𝓕 u) (x - y) * (𝓕 v) y) = ∫ y : E n, (𝓕 u) y * (𝓕 v) (x - y) := by
    have := integral_sub_left_eq_self (μ := (volume : Measure (E n)))
      (fun y : E n => (𝓕 u) y * (𝓕 v) (x - y)) x
    simpa [sub_sub_cancel] using this
  rw [hcomm, ← hconv]
  have hff : ∀ (w : 𝓢(E n, ℂ)) (ξ : E n), (𝓕 (𝓕 w)) ξ = w (-ξ) := by
    intro w ξ
    have hinv : (𝓕⁻ (𝓕 w)) (-ξ) = w (-ξ) := by rw [FourierPair.fourierInv_fourier_eq]
    rw [← hinv, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq', Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [inner_neg_right]
  have heq : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 u) (𝓕 v)) =
      𝓕 (𝓕 (mulSchwartz u v)) := by
    ext ξ
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    change (𝓕 (𝓕 u)) ξ * (𝓕 (𝓕 v)) ξ = (𝓕 (𝓕 (mulSchwartz u v))) ξ
    rw [hff u ξ, hff v ξ, hff (mulSchwartz u v) ξ, mulSchwartz_apply]
  have hinj := congrArg (fun g : 𝓢(E n, ℂ) => (𝓕⁻ g) x) heq
  simpa [FourierPair.fourierInv_fourier_eq] using hinj.symm

/-- Fubini swap for `∑' i, (𝓕 (mulSchwartz u v)) (X.pos i) = ∫ y, (∑' i, (𝓕 u)(X.pos i - y)) * (𝓕 v) y`
for any translation-bounded counting measure `X` and Schwartz functions `u, v`. -/
theorem tsum_fourier_mulSchwartz {n : ℕ} {X : ConfigD n}
    (hTB : X.TranslationBounded) (u v : 𝓢(E n, ℂ)) :
    (∑' i : X.Site, (𝓕 (mulSchwartz u v)) (X.pos i)) =
      ∫ y : E n, (∑' i : X.Site, (𝓕 u) (X.pos i - y)) * (𝓕 v) y := by
  simp_rw [fourier_mulSchwartz u v]
  obtain ⟨M, hM, hbound⟩ := uniform_schwartz_sum_bound hTB (𝓕 u)
  have hcount : Countable X.Site := by
    have hU : (Set.univ : Set X.Site) = ⋃ k : ℕ, (X.window k : Set X.Site) := by
      ext i; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, ConfigD.mem_window, true_iff]
      exact exists_nat_gt ‖X.pos i‖
    have hcnt : (Set.univ : Set X.Site).Countable := by
      rw [hU]
      exact Set.countable_iUnion fun k => (X.window k).countable_toSet
    exact Set.countable_univ_iff.mp hcnt
  have hint_i : ∀ i : X.Site, Integrable (fun y : E n => (𝓕 u) (X.pos i - y) * (𝓕 v) y) := by
    intro i
    obtain ⟨Cu, hCu⟩ := (𝓕 u).decay' 0 0
    refine (((𝓕 v).integrable (μ := volume)).norm.const_mul (max Cu 0)).mono' ?_
      (Filter.Eventually.of_forall fun y => ?_)
    · exact (((𝓕 u).continuous.comp (continuous_const.sub continuous_id)).mul
        (𝓕 v).continuous).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : ‖(𝓕 u) (X.pos i - y)‖ ≤ max Cu 0 := by
        have := hCu (X.pos i - y)
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left Cu 0)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hsum_int : Summable (fun i : X.Site => ∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖) := by
    have hlt : ∑' i : X.Site, ∫⁻ y : E n, ENNReal.ofReal ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖ ≠ ⊤ := by
      rw [← lintegral_tsum fun i =>
        (((𝓕 u).continuous.comp (continuous_const.sub continuous_id)).mul
          (𝓕 v).continuous).norm.aemeasurable.ennreal_ofReal]
      have hle : (∫⁻ y : E n, ∑' i : X.Site, ENNReal.ofReal ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖) ≤
          ∫⁻ y : E n, ENNReal.ofReal (M * ‖(𝓕 v) y‖) := by
        refine lintegral_mono fun y => ?_
        have hterm : ∀ i : X.Site,
            ENNReal.ofReal ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖ =
            ENNReal.ofReal (‖(𝓕 u) (X.pos i - y)‖ * ‖(𝓕 v) y‖) := by
          intro i; rw [norm_mul]
        simp_rw [hterm]
        have hs := (hbound y).1.mul_right ‖(𝓕 v) y‖
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs, tsum_mul_right]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbound y).2 (norm_nonneg _))
      have hfin : (∫⁻ y : E n, ENNReal.ofReal (M * ‖(𝓕 v) y‖)) < ⊤ := by
        have hi : Integrable (fun y : E n => M * ‖(𝓕 v) y‖) :=
          ((𝓕 v).integrable (μ := volume)).norm.const_mul M
        simpa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
          mul_nonneg hM (norm_nonneg _))] using hi.hasFiniteIntegral
      exact (hle.trans_lt hfin).ne
    have hnn : ∀ i : X.Site,
        ENNReal.ofReal (∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖) =
        ∫⁻ y : E n, ENNReal.ofReal ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖ := fun i =>
      ofReal_integral_eq_lintegral_ofReal (hint_i i).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    have hsum_enn : (∑' i : X.Site, ENNReal.ofReal (∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖)) ≠ ⊤ := by
      simp_rw [hnn]; exact hlt
    refine summable_of_sum_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (c := (∑' i : X.Site, ENNReal.ofReal (∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖)).toReal) fun F => ?_
    have hle_F : ∑ i ∈ F, ENNReal.ofReal (∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖) ≤
        ∑' i : X.Site, ENNReal.ofReal (∫ y : E n, ‖(𝓕 u) (X.pos i - y) * (𝓕 v) y‖) :=
      sum_le_tsum F
    have hto := ENNReal.toReal_mono hsum_enn hle_F
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hto
    simp_rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at hto
    exact hto
  rw [integral_tsum_of_summable_integral_norm hint_i hsum_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact tsum_mul_right

/-- Every locally finite counting measure has a countable site index type. -/
theorem countable_site {n : ℕ} (X : ConfigD n) : Countable X.Site := by
  have hU : (Set.univ : Set X.Site) = ⋃ k : ℕ, (X.window k : Set X.Site) := by
    ext i; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, ConfigD.mem_window, true_iff]
    exact exists_nat_gt ‖X.pos i‖
  exact Set.countable_univ_iff.mp (hU ▸ Set.countable_iUnion fun k => (X.window k).countable_toSet)

/-- Liouville scaling lemma: if a bounded measurable function `h : E n → ℂ` satisfies
`h x = ∫ y, lam^n * (𝓕 b)(lam • (x - y)) * h y` for some Schwartz `b` and all `lam ∈ (0, 1]`,
then `h` is constant. -/
theorem const_of_scale_conv {n : ℕ} (b : 𝓢(E n, ℂ)) {h : E n → ℂ} {M : ℝ}
    (hh_meas : Measurable h) (hM : 0 ≤ M) (hh_bound : ∀ y, ‖h y‖ ≤ M)
    (hconv : ∀ (lam : ℝ), 0 < lam → lam ≤ 1 → ∀ x : E n,
      h x = ∫ y : E n, ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)) * h y) :
    ∀ x₁ x₂ : E n, h x₁ = h x₂ := by
  intro x₁ x₂
  have hnorm_le : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ‖h x₁ - h x₂‖ ≤ M * ∫ u : E n, ‖(𝓕 b) (u + lam • (x₁ - x₂)) - (𝓕 b) u‖ := by
    intro lam hlam0 hlam1
    rw [hconv lam hlam0 hlam1 x₁, hconv lam hlam0 hlam1 x₂]
    have hint_j : ∀ x : E n, Integrable (fun y : E n =>
        ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)) * h y) := by
      intro x
      have hfb_int : Integrable (fun y : E n => ‖(𝓕 b) (lam • (x - y))‖) := by
        have h1 : Integrable (fun u : E n => ‖(𝓕 b) u‖) := ((𝓕 b).integrable (μ := volume)).norm
        exact (h1.comp_smul hlam0.ne').comp_sub_left x
      refine (hfb_int.const_mul (lam ^ n * M)).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · have hc1 : Continuous (fun y : E n => ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y))) :=
          continuous_const.mul ((𝓕 b).continuous.comp (by fun_prop : Continuous fun y : E n => lam • (x - y)))
        exact (hc1.measurable.mul hh_meas).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam0.le n)]
        calc
          lam ^ n * ‖(𝓕 b) (lam • (x - y))‖ * ‖h y‖
              ≤ lam ^ n * ‖(𝓕 b) (lam • (x - y))‖ * M :=
            mul_le_mul_of_nonneg_left (hh_bound y) (by positivity)
          _ = lam ^ n * M * ‖(𝓕 b) (lam • (x - y))‖ := by ring
    rw [← integral_sub (hint_j x₁) (hint_j x₂)]
    have htri : ‖∫ y : E n, (((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x₁ - y)) * h y -
          ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x₂ - y)) * h y)‖ ≤
        ∫ y : E n, M * (lam ^ n * ‖(𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y))‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_int : Integrable (fun y : E n =>
          M * (lam ^ n * ‖(𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y))‖)) := by
        have h1 : Integrable (fun u : E n => ‖(𝓕 b) u‖) := ((𝓕 b).integrable (μ := volume)).norm
        have ha : Integrable (fun y : E n => ‖(𝓕 b) (lam • (x₁ - y))‖) := (h1.comp_smul hlam0.ne').comp_sub_left x₁
        have hb' : Integrable (fun y : E n => ‖(𝓕 b) (lam • (x₂ - y))‖) := (h1.comp_smul hlam0.ne').comp_sub_left x₂
        have hc_diff : Continuous (fun y : E n =>
            M * (lam ^ n * ‖(𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y))‖)) :=
          continuous_const.mul (continuous_const.mul
            ((((𝓕 b).continuous.comp (by fun_prop : Continuous fun y : E n => lam • (x₁ - y))).sub
              ((𝓕 b).continuous.comp (by fun_prop : Continuous fun y : E n => lam • (x₂ - y)))).norm))
        refine ((ha.add hb').const_mul (M * lam ^ n)).mono' hc_diff.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Pi.add_apply]
        have h1 : 0 ≤ M * lam ^ n := by positivity
        nlinarith [norm_sub_le ((𝓕 b) (lam • (x₁ - y))) ((𝓕 b) (lam • (x₂ - y)))]
      refine integral_mono ((hint_j x₁).sub (hint_j x₂)).norm hdom_int fun y => ?_
      have hfac : ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x₁ - y)) * h y -
          ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x₂ - y)) * h y =
          (((lam ^ n : ℝ) : ℂ) * ((𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y)))) * h y := by ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hlam0.le n)]
      have h1 := hh_bound y
      have h2 : 0 ≤ lam ^ n * ‖(𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y))‖ := by positivity
      nlinarith
    rw [integral_const_mul] at htri
    refine htri.trans_eq ?_
    congr 1
    have hsub_ch : (∫ y : E n, lam ^ n * ‖(𝓕 b) (lam • (x₁ - y)) - (𝓕 b) (lam • (x₂ - y))‖) =
        ∫ z : E n, lam ^ n * ‖(𝓕 b) (lam • z + lam • (x₁ - x₂)) - (𝓕 b) (lam • z)‖ := by
      have h1 := integral_sub_left_eq_self (μ := (volume : Measure (E n)))
        (fun z : E n => lam ^ n * ‖(𝓕 b) (lam • z + lam • (x₁ - x₂)) - (𝓕 b) (lam • z)‖) x₂
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [show lam • (x₂ - y) + lam • (x₁ - x₂) = lam • (x₁ - y) by module]
    rw [hsub_ch, integral_const_mul]
    have hsm := Measure.integral_comp_smul (μ := (volume : Measure (E n)))
      (f := fun u : E n => ‖(𝓕 b) (u + lam • (x₁ - x₂)) - (𝓕 b) u‖) lam
    rw [finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hlam0 n))] at hsm
    rw [hsm, ← mul_assoc, mul_inv_cancel₀ (pow_pos hlam0 n).ne', one_mul]
  let w : E n := x₁ - x₂
  have htend : Tendsto (fun k : ℕ => ∫ u : E n, ‖(𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) - (𝓕 b) u‖)
      atTop (𝓝 0) := by
    obtain ⟨C₀, hC₀⟩ := (𝓕 b).decay' 0 0
    obtain ⟨C₁, hC₁⟩ := (𝓕 b).decay' (n + 2) 0
    let R : ℝ := ‖w‖ + 1
    let K : ℝ := 2 * (2 * (R + 1)) ^ (n + 2) * (max C₀ 0 + max C₁ 0)
    have hdom_int : Integrable (fun u : E n => K * (1 + ‖u‖)⁻¹ ^ (n + 2)) := by
      have h1 : Integrable (fun u : E n => (1 + ‖u‖) ^ (-((n + 2 : ℕ) : ℝ))) :=
        integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_cast; omega)
      refine (h1.const_mul K).congr (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    have hbound_k : ∀ (k : ℕ) (u : E n),
        ‖‖(𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) - (𝓕 b) u‖‖ ≤ K * (1 + ‖u‖)⁻¹ ^ (n + 2) := by
      intro k u
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hfb_le : ∀ z : E n, ‖(𝓕 b) z‖ ≤ (2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)) * (1 + ‖z‖)⁻¹ ^ (n + 2) := by
        intro z
        have hi0 : ‖(𝓕 b) z‖ ≤ max C₀ 0 := by
          have := hC₀ z; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
          exact this.trans (le_max_left C₀ 0)
        have hi1 : ‖z‖ ^ (n + 2) * ‖(𝓕 b) z‖ ≤ max C₁ 0 := by
          have := hC₁ z; simp only [norm_iteratedFDeriv_zero] at this
          exact this.trans (le_max_left C₁ 0)
        have hpos : 0 < (1 + ‖z‖) ^ (n + 2) := by positivity
        rw [inv_pow]
        have hprod : (1 + ‖z‖) ^ (n + 2) * ‖(𝓕 b) z‖ ≤ 2 ^ (n + 2) * (max C₀ 0 + max C₁ 0) := by
          by_cases hz1 : ‖z‖ ≤ 1
          · have hp : (1 + ‖z‖) ^ (n + 2) ≤ 2 ^ (n + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
            calc _ ≤ 2 ^ (n + 2) * max C₀ 0 := mul_le_mul hp hi0 (norm_nonneg _) (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right C₁ 0)) (by positivity)
          · push Not at hz1
            have hp : (1 + ‖z‖) ^ (n + 2) ≤ (2 * ‖z‖) ^ (n + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
            rw [mul_pow] at hp
            calc _ ≤ 2 ^ (n + 2) * (‖z‖ ^ (n + 2) * ‖(𝓕 b) z‖) := by
                  have := mul_le_mul_of_nonneg_right hp (norm_nonneg ((𝓕 b) z)); linarith
              _ ≤ 2 ^ (n + 2) * max C₁ 0 := by gcongr
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_max_right C₀ 0)) (by positivity)
        calc ‖(𝓕 b) z‖ = ((1 + ‖z‖) ^ (n + 2) * ‖(𝓕 b) z‖) * ((1 + ‖z‖) ^ (n + 2))⁻¹ := by field_simp
          _ ≤ _ := by gcongr
      have ht_le : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
      have hshift_norm : 1 + ‖u‖ ≤ (R + 1) * (1 + ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖) := by
        have htri : ‖u‖ ≤ ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖ + ‖((k + 1 : ℕ) : ℝ)⁻¹ • w‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) (((k + 1 : ℕ) : ℝ)⁻¹ • w)
        have hwn : ‖((k + 1 : ℕ) : ℝ)⁻¹ • w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg w) ht_le
        dsimp only [R]; nlinarith [norm_nonneg (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w), norm_nonneg w]
      have hinv_le : (1 + ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖)⁻¹ ^ (n + 2) ≤
          (R + 1) ^ (n + 2) * (1 + ‖u‖)⁻¹ ^ (n + 2) := by
        have h1 : (1 + ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖)⁻¹ ≤ (R + 1) * (1 + ‖u‖)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have : (R + 1) * (1 + ‖u‖)⁻¹ * (1 + ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖) =
              ((R + 1) * (1 + ‖u + ((k + 1 : ℕ) : ℝ)⁻¹ • w‖)) / (1 + ‖u‖) := by ring
          rw [this, one_le_div (by positivity)]
          exact hshift_norm
        calc _ ≤ ((R + 1) * (1 + ‖u‖)⁻¹) ^ (n + 2) := pow_le_pow_left₀ (by positivity) h1 _
          _ = _ := mul_pow _ _ _
      have h1_le : (1 : ℝ) ≤ (R + 1) ^ (n + 2) := one_le_pow₀ (by dsimp only [R]; linarith [norm_nonneg w])
      have hA := hfb_le (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w)
      have hB := hfb_le u
      have hC : 0 ≤ 2 ^ (n + 2) * (max C₀ 0 + max C₁ 0) := by positivity
      have hKeq : K = 2 * (R + 1) ^ (n + 2) * (2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)) := by
        dsimp only [K]; rw [mul_pow]; ring
      rw [hKeq]
      calc
        ‖(𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) - (𝓕 b) u‖
            ≤ ‖(𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w)‖ + ‖(𝓕 b) u‖ := norm_sub_le _ _
        _ ≤ (2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)) * ((R + 1) ^ (n + 2) * (1 + ‖u‖)⁻¹ ^ (n + 2)) +
            (2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)) * (1 + ‖u‖)⁻¹ ^ (n + 2) :=
              add_le_add (hA.trans (mul_le_mul_of_nonneg_left hinv_le hC)) hB
        _ ≤ 2 * (R + 1) ^ (n + 2) * (2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)) * (1 + ‖u‖)⁻¹ ^ (n + 2) := by
              have hnn : 0 ≤ (1 + ‖u‖)⁻¹ ^ (n + 2) := by positivity
              nlinarith [mul_le_mul_of_nonneg_right h1_le hnn]
    have hzero_eq : (0 : ℝ) = ∫ _u : E n, (0 : ℝ) := by simp
    rw [hzero_eq]
    refine tendsto_integral_of_dominated_convergence (fun u => K * (1 + ‖u‖)⁻¹ ^ (n + 2))
      (fun k => ((((𝓕 b).continuous.comp (continuous_id.add continuous_const)).sub
        (𝓕 b).continuous).norm).aestronglyMeasurable)
      hdom_int
      (fun k => Filter.Eventually.of_forall (hbound_k k))
      (Filter.Eventually.of_forall fun u => ?_)
    have hinv0 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hpt : Tendsto (fun k : ℕ => (𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w)) atTop (𝓝 ((𝓕 b) u)) := by
      have harg : Tendsto (fun k : ℕ => u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) atTop (𝓝 (u + (0 : ℝ) • w)) :=
        tendsto_const_nhds.add (hinv0.smul tendsto_const_nhds)
      simpa using ((𝓕 b).continuous.tendsto u).comp (by simpa using harg)
    have hsub := (hpt.sub (tendsto_const_nhds (x := (𝓕 b) u))).norm
    rwa [sub_self, norm_zero] at hsub
  have hle0 : ‖h x₁ - h x₂‖ ≤ 0 := by
    have hmul_tend : Tendsto (fun k : ℕ => M * ∫ u : E n, ‖(𝓕 b) (u + ((k + 1 : ℕ) : ℝ)⁻¹ • w) - (𝓕 b) u‖)
        atTop (𝓝 0) := by
      simpa using htend.const_mul M
    exact ge_of_tendsto' hmul_tend fun k =>
      hnorm_le ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity) (inv_le_one_of_one_le₀ (by norm_cast; omega))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- **Isolated frequency is a simple delta (`isolated_freq_delta`, Section 2):**
If `X` is translation-bounded and `v` is isolated in `X.fourierSupport` inside `ball v δ` (`δ > 0`),
then there exists `c : ℂ` such that `∑' i, (𝓕 f)(X.pos i) = c * f v` for every compactly supported
Schwartz test `f` with `tsupport f ⊆ ball v δ`. -/
theorem isolated_freq_delta {n : ℕ} {X : ConfigD n}
    (hTB : X.TranslationBounded) {v : E n} {δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ ξ ∈ Metric.ball v δ, ξ ≠ v → ξ ∉ X.fourierSupport) :
    ∃ c : ℂ, ∀ f : 𝓢(E n, ℂ), HasCompactSupport (f : E n → ℂ) →
      tsupport (f : E n → ℂ) ⊆ Metric.ball v δ →
      ∑' i : X.Site, (𝓕 f) (X.pos i) = c * f v := by
  haveI : Countable X.Site := countable_site X
  let χ : 𝓢(E n, ℂ) := bumpAt v (r₁ := δ / 3) (r₂ := δ / 2) (by linarith) (by linarith)
  have hχ_supp : tsupport (χ : E n → ℂ) ⊆ Metric.ball v (δ / 2) := bumpAt_tsupport_subset v _ _
  let g : E n → ℂ := fun y => ∑' i : X.Site, (𝓕 χ) (X.pos i - y)
  let h : E n → ℂ := fun y => Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) * g y
  obtain ⟨M, hM, hbound⟩ := uniform_schwartz_sum_bound hTB (𝓕 χ)
  have hh_bound : ∀ y : E n, ‖h y‖ ≤ M := by
    intro y
    dsimp only [h, g]
    rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (⟪v, y⟫_ℝ : ℂ) =
      ((-2 * Real.pi * ⟪v, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_tsum_le_tsum_norm (hbound y).1).trans (hbound y).2
  have hh_meas : Measurable h := by
    have hg_meas : Measurable g :=
      Measurable.tsum fun i => ((𝓕 χ).continuous.comp (continuous_const.sub continuous_id)).measurable
    have hexp_meas : Measurable (fun y : E n => Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ))) :=
      (Continuous.cexp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const : Continuous fun _ : E n => v).inner continuous_id)))).measurable
    exact hexp_meas.mul hg_meas
  let b : 𝓢(E n, ℂ) := bumpAt (0 : E n) (r₁ := δ / 12) (r₂ := δ / 6) (by linarith) (by linarith)
  have hconv_id : ∀ (lam : ℝ), 0 < lam → lam ≤ 1 → ∀ x : E n,
      h x = ∫ y : E n, ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)) * h y := by
    intro lam hlam0 _hlam1 x
    let e_lam : E n ≃L[ℝ] E n :=
      (LinearEquiv.smulOfNeZero ℝ (E n) lam⁻¹ (inv_ne_zero hlam0.ne')).toContinuousLinearEquiv
    let η : 𝓢(E n, ℂ) := b.compCLMOfContinuousLinearEquiv ℂ e_lam
    let η_v : 𝓢(E n, ℂ) := η.compSubConstCLM ℂ v
    obtain ⟨χ_x, _, hχx_supp, hχx_fourier⟩ := ConfigD.schwartz_modulate x χ
    have hχx_ball : tsupport (χ_x : E n → ℂ) ⊆ Metric.ball v (δ / 2) := hχx_supp ▸ hχ_supp
    have hdiff_zero : ∑' i : X.Site, (𝓕 (mulSchwartz χ_x η_v)) (X.pos i) =
        ∑' i : X.Site, (𝓕 χ_x) (X.pos i) := by
      have hsub : ∑' i : X.Site, (𝓕 (mulSchwartz χ_x η_v - χ_x)) (X.pos i) = 0 := by
        apply tsum_fourier_eq_zero_of_disjoint_support hTB
        · have hc1 : HasCompactSupport (mulSchwartz χ_x η_v : E n → ℂ) :=
            IsCompact.of_isClosed_subset (isCompact_closedBall v (δ / 2)) (isClosed_tsupport _)
              (((tsupport_mulSchwartz_subset_left χ_x η_v).trans hχx_ball).trans Metric.ball_subset_closedBall)
          have hc2 : HasCompactSupport (χ_x : E n → ℂ) :=
            IsCompact.of_isClosed_subset (isCompact_closedBall v (δ / 2)) (isClosed_tsupport _)
              (hχx_ball.trans Metric.ball_subset_closedBall)
          exact hc1.sub hc2
        · rw [Set.disjoint_left]
          intro ξ hξ hξS
          have hξ_ball : ξ ∈ Metric.ball v (δ / 2) := by
            have h1 : tsupport (mulSchwartz χ_x η_v - χ_x : E n → ℂ) ⊆
                tsupport (mulSchwartz χ_x η_v : E n → ℂ) ∪ tsupport (χ_x : E n → ℂ) := tsupport_sub _ _
            rcases h1 hξ with ha | hb
            · exact hχx_ball (tsupport_mulSchwartz_subset_left _ _ ha)
            · exact hχx_ball hb
          have hξ_eq_v : ξ = v := by
            by_contra hne
            exact hiso ξ (Metric.ball_subset_ball (by linarith) hξ_ball) hne hξS
          rw [hξ_eq_v] at hξ
          have hnbhd : Metric.ball v (lam * δ / 12) ⊆ (Function.support (mulSchwartz χ_x η_v - χ_x : E n → ℂ))ᶜ := by
            intro ζ hζ
            simp only [Set.mem_compl_iff, Function.mem_support, not_not]
            change mulSchwartz χ_x η_v ζ - χ_x ζ = 0
            rw [mulSchwartz_apply]
            have hη1 : η_v ζ = 1 := by
              change b (lam⁻¹ • (ζ - v)) = 1
              apply bumpAt_eq_one 0
              rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam0)]
              have hlt : ‖ζ - v‖ < lam * δ / 12 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
              rw [inv_mul_le_iff₀ hlam0]
              linarith
            rw [hη1, mul_one, sub_self]
          have hnot : v ∉ tsupport (mulSchwartz χ_x η_v - χ_x : E n → ℂ) := by
            rw [tsupport, _root_.mem_closure_iff]
            push Not
            exact ⟨Metric.ball v (lam * δ / 12), Metric.isOpen_ball,
              Metric.mem_ball_self (by positivity),
              Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun ζ hζ hsupp => hnbhd hζ hsupp)⟩
          exact hnot hξ
      have hlin : ∀ i : X.Site,
          (𝓕 (mulSchwartz χ_x η_v - χ_x)) (X.pos i) =
          (𝓕 (mulSchwartz χ_x η_v)) (X.pos i) - (𝓕 χ_x) (X.pos i) := by
        intro i
        rw [sub_eq_add_neg, FourierAdd.fourier_add,
          show (-χ_x : 𝓢(E n, ℂ)) = (-1 : ℂ) • χ_x by ext ζ; simp, FourierSMul.fourier_smul]
        simp [sub_eq_add_neg]
      simp_rw [hlin] at hsub
      rw [(hTB.summable_schwartz (𝓕 (mulSchwartz χ_x η_v))).tsum_sub
        (hTB.summable_schwartz (𝓕 χ_x))] at hsub
      exact sub_eq_zero.mp hsub
    rw [tsum_fourier_mulSchwartz hTB χ_x η_v] at hdiff_zero
    have hη_fourier : ∀ z : E n, (𝓕 η) z = ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • z) := by
      intro z
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
      have hsm := Measure.integral_comp_smul (μ := (volume : Measure (E n)))
        (f := fun ξ : E n => Complex.exp (((-2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) • b (lam⁻¹ • ξ)) lam
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hlam0 n))] at hsm
      have hsimp : ∀ u : E n,
          Complex.exp (((-2 * Real.pi * ⟪lam • u, z⟫_ℝ : ℝ) : ℂ) * Complex.I) • b (lam⁻¹ • (lam • u)) =
          Complex.exp (((-2 * Real.pi * ⟪u, lam • z⟫_ℝ : ℝ) : ℂ) * Complex.I) • b u := by
        intro u
        rw [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul, real_inner_smul_left, real_inner_smul_right]
      simp_rw [hsimp] at hsm
      have hmul := congrArg (fun w : ℂ => ((lam ^ n : ℝ) : ℂ) * w) hsm
      simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_pos hlam0 n).ne', Complex.ofReal_one, one_mul] at hmul
      exact hmul.symm
    have hηv_fourier : ∀ z : E n,
        (𝓕 η_v) z = Complex.exp (-2 * Real.pi * Complex.I * (⟪v, z⟫_ℝ : ℂ)) *
          (((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • z)) := by
      intro z
      rw [fourier_compSubConst v η z, hη_fourier z]
    have hrhs : (∑' i : X.Site, (𝓕 χ_x) (X.pos i)) = g x := by
      dsimp only [g]; exact tsum_congr fun i => hχx_fourier (X.pos i)
    have hlhs : (∫ z : E n, (∑' i : X.Site, (𝓕 χ_x) (X.pos i - z)) * (𝓕 η_v) z) =
        ∫ y : E n, g y * (𝓕 η_v) (y - x) := by
      have h1 : ∀ z : E n, (∑' i : X.Site, (𝓕 χ_x) (X.pos i - z)) * (𝓕 η_v) z =
          g (z + x) * (𝓕 η_v) z := by
        intro z
        congr 1; dsimp only [g]
        refine tsum_congr fun i => ?_
        rw [hχx_fourier, sub_sub, add_comm]
      simp_rw [h1]
      have := integral_sub_right_eq_self (μ := (volume : Measure (E n)))
        (fun y : E n => g (y + x) * (𝓕 η_v) y) x
      simpa [sub_add_cancel] using this.symm
    rw [hlhs, hrhs] at hdiff_zero
    have hb_even : ∀ w : E n, (𝓕 b) (-w) = (𝓕 b) w := by
      intro w
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
      conv_lhs => rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hbe : b (-ξ) = b ξ := by
        change radialBumpSchwartz _ (-ξ - 0) = radialBumpSchwartz _ (ξ - 0)
        simp [radialBumpSchwartz_apply, norm_neg]
      simp only [inner_neg_left, inner_neg_right, neg_neg, hbe]
    dsimp only [h]
    rw [← hdiff_zero, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hηv_fourier (y - x), show lam • (y - x) = -(lam • (x - y)) by module, hb_even]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y - x⟫_ℝ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [inner_sub_right, Complex.ofReal_sub]
      ring
    calc
      Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
          (g y * (Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y - x⟫_ℝ : ℂ)) *
            (((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)))))
          = ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)) *
              ((Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y - x⟫_ℝ : ℂ))) * g y) := by ring
      _ = ((lam ^ n : ℝ) : ℂ) * (𝓕 b) (lam • (x - y)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) * g y) := by rw [hexp]
  have hh_const : ∀ x₁ x₂ : E n, h x₁ = h x₂ :=
    const_of_scale_conv b hh_meas hM hh_bound hconv_id
  refine ⟨h 0, fun f hf_comp hf_supp => ?_⟩
  have hg_eq : ∀ y : E n, g y = h 0 * Complex.exp (2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) := by
    intro y
    have h1 := hh_const y 0
    dsimp only [h] at h1
    have hmul := congrArg (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) * z) h1
    have hcancel : Complex.exp (2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪v, y⟫_ℝ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪v, y⟫_ℝ : ℂ) +
          -2 * (Real.pi : ℂ) * Complex.I * (⟪v, y⟫_ℝ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    rw [hmul]; ring
  have hreplace : ∑' i : X.Site, (𝓕 f) (X.pos i) = ∑' i : X.Site, (𝓕 (mulSchwartz χ f)) (X.pos i) := by
    have hsub : ∑' i : X.Site, (𝓕 (f - mulSchwartz χ f)) (X.pos i) = 0 := by
      apply tsum_fourier_eq_zero_of_disjoint_support hTB
      · exact hf_comp.sub (IsCompact.of_isClosed_subset hf_comp (isClosed_tsupport _)
          (tsupport_mulSchwartz_subset_right χ f))
      · rw [Set.disjoint_left]
        intro ξ hξ hξS
        have hξ_ball : ξ ∈ Metric.ball v δ := by
          have h1 : tsupport (f - mulSchwartz χ f : E n → ℂ) ⊆
              tsupport (f : E n → ℂ) ∪ tsupport (mulSchwartz χ f : E n → ℂ) := tsupport_sub _ _
          rcases h1 hξ with ha | hb
          · exact hf_supp ha
          · exact hf_supp (tsupport_mulSchwartz_subset_right _ _ hb)
        have hξ_eq_v : ξ = v := by
          by_contra hne; exact hiso ξ hξ_ball hne hξS
        rw [hξ_eq_v] at hξ
        have hnbhd : Metric.ball v (δ / 3) ⊆ (Function.support (f - mulSchwartz χ f : E n → ℂ))ᶜ := by
          intro ζ hζ
          simp only [Set.mem_compl_iff, Function.mem_support, not_not]
          change f ζ - mulSchwartz χ f ζ = 0
          rw [mulSchwartz_apply, bumpAt_eq_one v _ _ (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hζ)),
            one_mul, sub_self]
        have hnot : v ∉ tsupport (f - mulSchwartz χ f : E n → ℂ) := by
          rw [tsupport, _root_.mem_closure_iff]; push Not
          exact ⟨Metric.ball v (δ / 3), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
            Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun ζ hζ hs => hnbhd hζ hs)⟩
        exact hnot hξ
    have hlin : ∀ i : X.Site, (𝓕 (f - mulSchwartz χ f)) (X.pos i) =
        (𝓕 f) (X.pos i) - (𝓕 (mulSchwartz χ f)) (X.pos i) := by
      intro i
      rw [sub_eq_add_neg, FourierAdd.fourier_add,
        show (-mulSchwartz χ f : 𝓢(E n, ℂ)) = (-1 : ℂ) • mulSchwartz χ f by ext ζ; simp,
        FourierSMul.fourier_smul]
      simp [sub_eq_add_neg]
    simp_rw [hlin] at hsub
    rw [(hTB.summable_schwartz (𝓕 f)).tsum_sub (hTB.summable_schwartz (𝓕 (mulSchwartz χ f)))] at hsub
    exact sub_eq_zero.mp hsub
  rw [hreplace, tsum_fourier_mulSchwartz hTB χ f]
  change (∫ y : E n, g y * (𝓕 f) y) = h 0 * f v
  simp_rw [hg_eq, mul_assoc, integral_const_mul]
  congr 1
  have hinv : (𝓕⁻ (𝓕 f)) v = f v := by rw [FourierPair.fourierInv_fourier_eq]
  rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, real_inner_comm y v, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; congr 1; ring

end AnnularFourierD4.Sampling
