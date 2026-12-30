-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Basic Lemmas for Counting Measures, Translation Boundedness, and Fourier Support
Version 1.00. Core properties of `ConfigD`, uniform ball count bounds, Schwartz summability,
Fourier support invariance under translation, and vague/Schwartz convergence.
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

namespace ConfigD

theorem mem_window {n : ℕ} {X : ConfigD n} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [window]

theorem window_mono {n : ℕ} (X : ConfigD n) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    X.window r₁ ⊆ X.window r₂ := by
  intro i hi
  exact mem_window.mpr ((mem_window.mp hi).trans_le h)

theorem translate_pos {n : ℕ} (X : ConfigD n) (t : E n) (i : X.Site) :
    (X.translate t).pos i = X.pos i + t := rfl

theorem translate_translate {n : ℕ} (X : ConfigD n) (t₁ t₂ : E n) :
    (X.translate t₁).translate t₂ = X.translate (t₁ + t₂) := by
  cases X
  simp only [translate, add_assoc]

theorem mem_translate_window {n : ℕ} {X : ConfigD n} {t : E n} {r : ℝ} {i : X.Site} :
    i ∈ ((X.translate t).window r : Finset X.Site) ↔ ‖X.pos i + t‖ < r :=
  Set.Finite.mem_toFinset ((X.translate t).finite r)

theorem TranslationBounded.translate {n : ℕ} {X : ConfigD n}
    (h : X.TranslationBounded) (t : E n) : (X.translate t).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun s => ?_⟩
  have hcard : (((X.translate t).translate s).window 1 : Finset X.Site) =
      ((X.translate (t + s)).window 1 : Finset X.Site) := by
    ext i
    have hmid : ‖X.pos i + t + s‖ < 1 ↔ ‖X.pos i + (t + s)‖ < 1 := by rw [add_assoc]
    exact (Set.Finite.mem_toFinset (((X.translate t).translate s).finite 1)).trans
      (hmid.trans (Set.Finite.mem_toFinset ((X.translate (t + s)).finite 1)).symm)
  exact (congrArg Finset.card hcard).trans_le (hN (t + s))

/-- Covering a ball of radius `R ≥ 0` in `ℝⁿ` by integer-grid balls of radius `1` (grid spacing
`1 / (n + 1)`): every point `x` with `‖x‖ < R` lies in the open unit ball around a grid point
with coordinates in `[-M, M]` where `M = ⌈(n + 1) * R⌉ + 1`. -/
theorem TranslationBounded.window_card_le {n : ℕ} {X : ConfigD n}
    (h : X.TranslationBounded) :
    ∃ N : ℕ, ∀ (t : E n) (R : ℝ), 0 ≤ R →
      (((X.translate t).window R).card : ℝ) ≤ (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * R + 5) ^ n := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t R hR => ?_⟩
  let s : ℝ := ((n + 1 : ℕ) : ℝ)
  have hs : 0 < s := by positivity
  let M : ℕ := Nat.ceil (s * R) + 1
  have hM : s * R + 1 ≤ (M : ℝ) := by
    have := Nat.le_ceil (s * R)
    push_cast [M]
    linarith
  let grid : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hgrid_card : (grid.card : ℝ) = (2 * (M : ℝ) + 1) ^ n := by
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have hcard : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [hcard]
    push_cast
    ring
  let cell : (Fin n → ℤ) → Finset X.Site := fun z =>
    (X.translate (t - WithLp.toLp 2 (fun k => (z k : ℝ) / s))).window 1
  have hcell_card : ∀ z : Fin n → ℤ, (cell z).card ≤ N := fun z => hN _
  have hcov : ((X.translate t).window R : Finset X.Site) ⊆ grid.biUnion cell := by
    intro i hi
    have hlt : ‖X.pos i + t‖ < R := mem_translate_window.mp hi
    let z : Fin n → ℤ := fun k => Int.floor (s * (X.pos i + t) k)
    have hz_mem : z ∈ grid := by
      refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
      have hk : |(X.pos i + t) k| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (X.pos i + t) k).trans hlt.le
      have hsk : |s * (X.pos i + t) k| ≤ s * R := by
        rw [abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left hk hs.le
      have hlow : ((-(M : ℤ) : ℤ) : ℝ) ≤ (z k : ℝ) := by
        have h1 : -(s * R) ≤ s * (X.pos i + t) k := (abs_le.mp hsk).1
        have h2 : s * (X.pos i + t) k < (z k : ℝ) + 1 := Int.lt_floor_add_one _
        rw [Int.cast_neg, Int.cast_natCast]
        linarith
      have hhigh : (z k : ℝ) ≤ ((M : ℤ) : ℝ) := by
        have h1 : s * (X.pos i + t) k ≤ s * R := (abs_le.mp hsk).2
        have h2 : (z k : ℝ) ≤ s * (X.pos i + t) k := Int.floor_le _
        rw [Int.cast_natCast]
        linarith
      exact ⟨Int.cast_le.mp hlow, Int.cast_le.mp hhigh⟩
    refine Finset.mem_biUnion.mpr ⟨z, hz_mem, ?_⟩
    refine (Set.Finite.mem_toFinset ((X.translate (t - WithLp.toLp 2 (fun k => (z k : ℝ) / s))).finite 1)).mpr ?_
    change ‖X.pos i + (t - WithLp.toLp 2 (fun k => (z k : ℝ) / s))‖ < 1
    have hdiff : X.pos i + (t - WithLp.toLp 2 (fun k => (z k : ℝ) / s)) =
        (X.pos i + t) - WithLp.toLp 2 (fun k => (z k : ℝ) / s) := by abel
    rw [hdiff]
    have hsq : ‖(X.pos i + t) - WithLp.toLp 2 (fun k => (z k : ℝ) / s)‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin n,
          ‖((X.pos i + t) - WithLp.toLp 2 (fun j => (z j : ℝ) / s)) k‖ ^ 2 ≤ (1 / s) ^ 2 := by
        intro k
        have hf1 : (z k : ℝ) ≤ s * (X.pos i + t) k := Int.floor_le _
        have hf2 : s * (X.pos i + t) k < (z k : ℝ) + 1 := Int.lt_floor_add_one _
        have hdiv : |(X.pos i + t) k - (z k : ℝ) / s| ≤ 1 / s := by
          have hrewrite : (X.pos i + t) k - (z k : ℝ) / s =
              (s * (X.pos i + t) k - (z k : ℝ)) / s := by field_simp
          rw [hrewrite, abs_div, abs_of_pos hs, abs_of_nonneg (by linarith)]
          exact div_le_div_of_nonneg_right (by linarith) hs.le
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      calc
        ∑ k : Fin n, ‖((X.pos i + t) - WithLp.toLp 2 (fun j => (z j : ℝ) / s)) k‖ ^ 2
            ≤ ∑ _k : Fin n, (1 / s) ^ 2 := Finset.sum_le_sum fun k _ => hcoord k
        _ = (n : ℝ) * (1 / s) ^ 2 := by simp
        _ < 1 := by
            have hns : (n : ℝ) < s := by simp [s]
            have hs1 : (1 : ℝ) ≤ s := by simp [s]
            rw [show (n : ℝ) * (1 / s) ^ 2 = (n : ℝ) / s ^ 2 by ring, div_lt_one (by positivity)]
            nlinarith
    nlinarith [norm_nonneg ((X.pos i + t) - WithLp.toLp 2 (fun k => (z k : ℝ) / s))]
  have hcard_le : ((X.translate t).window R).card ≤ grid.card * N := by
    calc
      ((X.translate t).window R : Finset X.Site).card ≤ (grid.biUnion cell).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ z ∈ grid, (cell z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ grid, N := Finset.sum_le_sum fun z _ => hcell_card z
      _ = grid.card * N := by simp
  have hMlt : (M : ℝ) ≤ s * R + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ s * R)
    push_cast [M]
    linarith
  calc
    (((X.translate t).window R).card : ℝ)
        ≤ (grid.card : ℝ) * (N : ℝ) := by exact_mod_cast hcard_le
    _ = (N : ℝ) * (2 * (M : ℝ) + 1) ^ n := by rw [hgrid_card, mul_comm]
    _ ≤ (N : ℝ) * (2 * (s * R + 2) + 1) ^ n := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * R + 5) ^ n := by dsimp only [s]; ring

/-- Polynomial-decay summability over any translation-bounded counting measure in `ℝⁿ`:
`∑' i, (1 + ‖X.pos i‖)^{-(n + 2)}` converges. -/
theorem TranslationBounded.summable_inv_pow {n : ℕ} {X : ConfigD n}
    (h : X.TranslationBounded) :
    Summable (fun i : X.Site => (1 + ‖X.pos i‖)⁻¹ ^ (n + 2)) := by
  obtain ⟨N, hN⟩ := h.window_card_le
  have hshell : ∀ k : ℕ,
      (((X.window (k + 1 : ℕ)).card : ℝ)) ≤ (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + 5) ^ n := by
    intro k
    have h0 := hN 0 (k + 1 : ℕ) (by positivity)
    have htr : ((X.translate 0).window (k + 1 : ℕ) : Finset X.Site) = X.window (k + 1 : ℕ) := by
      ext i
      have hmid : ‖X.pos i + 0‖ < ↑(k + 1) ↔ ‖X.pos i‖ < ↑(k + 1) := by rw [add_zero]
      exact (Set.Finite.mem_toFinset ((X.translate 0).finite (k + 1 : ℕ))).trans
        (hmid.trans (Set.Finite.mem_toFinset (X.finite (k + 1 : ℕ))).symm)
    have hcard : ((X.translate 0).window (k + 1 : ℕ)).card = (X.window (k + 1 : ℕ)).card :=
      congrArg Finset.card htr
    rwa [hcard] at h0
  let C : ℝ := (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 5) ^ n
  have hC : 0 ≤ C := by positivity
  have hsum_k : Summable (fun k : ℕ => C * (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have hbase : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have h3 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
        simpa only [one_div] using h2
      simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr h3
    exact hbase.mul_left C
  refine summable_of_sum_le (fun i => by positivity) (c := ∑' k : ℕ, C * (((k : ℝ) + 1) ^ 2)⁻¹) ?_
  intro F
  -- Every i ∈ F has k = ⌊‖X.pos i‖⌋₊ ≤ M for some M
  let M : ℕ := F.sup (fun i => Nat.floor ‖X.pos i‖)
  have hpart : ∑ i ∈ F, (1 + ‖X.pos i‖)⁻¹ ^ (n + 2) ≤
      ∑ k ∈ Finset.range (M + 1),
        ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i‖ = k), (1 + ‖X.pos i‖)⁻¹ ^ (n + 2) := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖X.pos i‖, ?_, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => Nat.floor ‖X.pos j‖) hi))
      · intro i _ _; positivity
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (h1.symm.trans h2)
  have hterm : ∀ k : ℕ,
      ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i‖ = k), (1 + ‖X.pos i‖)⁻¹ ^ (n + 2) ≤
        C * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k
    have hsub : F.filter (fun i => Nat.floor ‖X.pos i‖ = k) ⊆ X.window (k + 1 : ℕ) := by
      intro i hi
      rw [mem_window]
      have hf := (Finset.mem_filter.mp hi).2
      have hlt : ‖X.pos i‖ < (Nat.floor ‖X.pos i‖ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hf] at hlt
      exact_mod_cast hlt
    have hle_each : ∀ i ∈ F.filter (fun i => Nat.floor ‖X.pos i‖ = k),
        (1 + ‖X.pos i‖)⁻¹ ^ (n + 2) ≤ (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
      intro i hi
      have hf := (Finset.mem_filter.mp hi).2
      have hge : (k : ℝ) ≤ ‖X.pos i‖ := by
        rw [← hf]; exact Nat.floor_le (norm_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) _
    calc
      ∑ i ∈ F.filter (fun i => Nat.floor ‖X.pos i‖ = k), (1 + ‖X.pos i‖)⁻¹ ^ (n + 2)
          ≤ ((F.filter (fun i => Nat.floor ‖X.pos i‖ = k)).card : ℝ) * (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
        calc
          _ ≤ ∑ _i ∈ F.filter (fun i => Nat.floor ‖X.pos i‖ = k), (((k : ℝ) + 1)⁻¹) ^ (n + 2) :=
            Finset.sum_le_sum hle_each
          _ = _ := by simp
      _ ≤ ((X.window (k + 1 : ℕ)).card : ℝ) * (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
      _ ≤ (N : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) + 5) ^ n *
            (((k : ℝ) + 1)⁻¹) ^ (n + 2) := by
        exact mul_le_mul_of_nonneg_right (hshell k) (by positivity)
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
        dsimp only [C]
        field_simp
  exact hpart.trans ((Finset.sum_le_sum fun k _ => hterm k).trans
    (hsum_k.sum_le_tsum (Finset.range (M + 1)) (fun k _ => by positivity)))

/-- Every Schwartz function is absolutely summable over any translation-bounded counting measure. -/
theorem TranslationBounded.summable_schwartz {n : ℕ} {X : ConfigD n}
    (h : X.TranslationBounded) (f : 𝓢(E n, ℂ)) :
    Summable (fun i : X.Site => f (X.pos i)) := by
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := f.decay' (n + 2) 0
  let M : ℝ := 2 ^ (n + 2) * (max C₀ 0 + max C₁ 0)
  have hnorm : Summable (fun i : X.Site => ‖f (X.pos i)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      (h.summable_inv_pow.mul_left M)
    have hi0 : ‖f (X.pos i)‖ ≤ max C₀ 0 := by
      have := hC₀ (X.pos i)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left C₀ 0)
    have hi1 : ‖X.pos i‖ ^ (n + 2) * ‖f (X.pos i)‖ ≤ max C₁ 0 := by
      have := hC₁ (X.pos i)
      simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left C₁ 0)
    have h1 : (1 + ‖X.pos i‖) ^ (n + 2) * ‖f (X.pos i)‖ ≤ M := by
      by_cases hlt : ‖X.pos i‖ ≤ 1
      · have hpow : (1 + ‖X.pos i‖) ^ (n + 2) ≤ 2 ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        calc
          (1 + ‖X.pos i‖) ^ (n + 2) * ‖f (X.pos i)‖ ≤ 2 ^ (n + 2) * max C₀ 0 :=
            mul_le_mul hpow hi0 (norm_nonneg _) (by positivity)
          _ ≤ M := by
            dsimp only [M]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right C₁ 0)) (by positivity)
      · push Not at hlt
        have hpow : (1 + ‖X.pos i‖) ^ (n + 2) ≤ (2 * ‖X.pos i‖) ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at hpow
        calc
          (1 + ‖X.pos i‖) ^ (n + 2) * ‖f (X.pos i)‖
              ≤ 2 ^ (n + 2) * (‖X.pos i‖ ^ (n + 2) * ‖f (X.pos i)‖) := by
                have := mul_le_mul_of_nonneg_right hpow (norm_nonneg (f (X.pos i)))
                linarith
          _ ≤ 2 ^ (n + 2) * max C₁ 0 := by gcongr
          _ ≤ M := by
            dsimp only [M]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_max_right C₀ 0)) (by positivity)
    have hpos : 0 < (1 + ‖X.pos i‖) ^ (n + 2) := by positivity
    rw [inv_pow]
    calc
      ‖f (X.pos i)‖ = ((1 + ‖X.pos i‖) ^ (n + 2) * ‖f (X.pos i)‖) * ((1 + ‖X.pos i‖) ^ (n + 2))⁻¹ := by
        field_simp
      _ ≤ M * ((1 + ‖X.pos i‖) ^ (n + 2))⁻¹ := by gcongr
  exact hnorm.of_norm

/-- Modulating a Schwartz function `f` by `ξ ↦ exp (2πi ⟨s, ξ⟩)` gives a Schwartz function
with the same topological support whose Fourier transform is `x ↦ (𝓕 f)(x - s)`. -/
theorem schwartz_modulate {n : ℕ} (s : E n) (f : 𝓢(E n, ℂ)) :
    ∃ g : 𝓢(E n, ℂ),
      (∀ ξ : E n, g ξ = Complex.exp (2 * Real.pi * Complex.I * (⟪s, ξ⟫_ℝ : ℂ)) * f ξ) ∧
      tsupport (g : E n → ℂ) = tsupport (f : E n → ℂ) ∧
      ∀ x : E n, (𝓕 g) x = (𝓕 f) (x - s) := by
  let g : 𝓢(E n, ℂ) := 𝓕⁻ ((𝓕 f).compSubConstCLM ℂ s)
  have hfg : ∀ x : E n, (𝓕 g) x = (𝓕 f) (x - s) := by
    intro x
    change (𝓕 (𝓕⁻ ((𝓕 f).compSubConstCLM ℂ s))) x = _
    rw [FourierInvPair.fourier_fourierInv_eq]
    rfl
  have hg_apply : ∀ ξ : E n, g ξ = Complex.exp (2 * Real.pi * Complex.I * (⟪s, ξ⟫_ℝ : ℂ)) * f ξ := by
    intro ξ
    have h1 : g ξ = (𝓕⁻ (((𝓕 f).compSubConstCLM ℂ s) : E n → ℂ)) ξ := by
      dsimp only [g]
      rw [SchwartzMap.fourierInv_coe]
    rw [h1, Real.fourierInv_eq']
    have hshift :
        ∫ x : E n, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) (x - s) =
        ∫ y : E n, Complex.exp (((2 * Real.pi * ⟪y + s, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) y := by
      have := integral_sub_right_eq_self (μ := (volume : Measure (E n)))
        (fun x : E n => Complex.exp (((2 * Real.pi * ⟪x + s, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) x) s
      simpa [sub_add_cancel] using this
    have hlhs :
        (∫ v : E n, Complex.exp (((2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          ((𝓕 f).compSubConstCLM ℂ s) v) =
        ∫ x : E n, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) (x - s) :=
      rfl
    rw [hlhs, hshift]
    have hfac : ∀ y : E n,
        Complex.exp (((2 * Real.pi * ⟪y + s, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) y =
        Complex.exp (2 * Real.pi * Complex.I * (⟪s, ξ⟫_ℝ : ℂ)) *
          (Complex.exp (((2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 f) y) := by
      intro y
      simp only [smul_eq_mul, inner_add_left, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_ofNat]
      rw [show (2 * (Real.pi : ℂ) * ((⟪y, ξ⟫_ℝ : ℂ) + (⟪s, ξ⟫_ℝ : ℂ))) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * (⟪s, ξ⟫_ℝ : ℂ) +
        (2 * (Real.pi : ℂ) * (⟪y, ξ⟫_ℝ : ℂ)) * Complex.I by ring, Complex.exp_add]
      ring
    simp_rw [hfac, integral_const_mul]
    congr 1
    have hinv : (𝓕⁻ (𝓕 f)) ξ = f ξ := by
      rw [FourierPair.fourierInv_fourier_eq]
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hsupp : tsupport (g : E n → ℂ) = tsupport (f : E n → ℂ) := by
    have hfun : Function.support (g : E n → ℂ) = Function.support (f : E n → ℂ) := by
      ext ξ
      simp [Function.mem_support, hg_apply ξ, Complex.exp_ne_zero]
    simp [tsupport, hfun]
  exact ⟨g, hg_apply, hsupp, hfg⟩

/-- Translation invariance of `fourierSupport` for counting measures. -/
theorem fourierSupport_translate {n : ℕ} (X : ConfigD n) (t : E n) :
    (X.translate t).fourierSupport = X.fourierSupport := by
  ext ξ
  constructor
  · intro hξ U hU hξU
    obtain ⟨f, hf_comp, hf_supp, hne⟩ := hξ U hU hξU
    obtain ⟨g, _, hg_supp, hfg⟩ := schwartz_modulate (-t) f
    refine ⟨g, ?_, hg_supp.symm ▸ hf_supp, ?_⟩
    · rw [HasCompactSupport, hg_supp]; exact hf_comp
    · convert hne using 1
      refine tsum_congr fun i => ?_
      rw [hfg, sub_neg_eq_add]
      rfl
  · intro hξ U hU hξU
    obtain ⟨f, hf_comp, hf_supp, hne⟩ := hξ U hU hξU
    obtain ⟨g, _, hg_supp, hfg⟩ := schwartz_modulate t f
    refine ⟨g, ?_, hg_supp.symm ▸ hf_supp, ?_⟩
    · rw [HasCompactSupport, hg_supp]; exact hf_comp
    · convert hne using 1
      refine tsum_congr fun i => ?_
      change (𝓕 g) (X.pos i + t) = _
      rw [hfg, add_sub_cancel_right]

/-- An open Fourier gap `X̂ = q δ₀` on `B_r(0)` excludes all nonzero frequencies in `B_r(0)` from
`fourierSupport X`. -/
theorem notMem_fourierSupport_of_gap {n : ℕ} {X : ConfigD n} {q r : ℝ}
    (hgap : X.FourierGap q r) {ξ : E n} (h0 : ξ ≠ 0) (hr : ‖ξ‖ < r) :
    ξ ∉ X.fourierSupport := by
  intro hmem
  let U := Metric.ball (0 : E n) r \ {0}
  have hU : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hξU : ξ ∈ U := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hr, h0⟩
  obtain ⟨f, hf_comp, hf_supp, hne⟩ := hmem U hU hξU
  have hball : tsupport (f : E n → ℂ) ⊆ Metric.ball (0 : E n) r :=
    hf_supp.trans Set.sdiff_subset
  have hf0 : f 0 = 0 := by
    by_contra h0ne
    have : (0 : E n) ∈ tsupport (f : E n → ℂ) := subset_closure h0ne
    exact (hf_supp this).2 rfl
  have hsum := hgap f hf_comp hball
  rw [hf0, mul_zero] at hsum
  exact hne hsum.tsum_eq

end ConfigD

end AnnularFourierD4
