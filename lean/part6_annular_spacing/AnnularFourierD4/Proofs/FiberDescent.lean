-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AnnularFourierD4.Defs
public import AnnularFourierD4.Proofs.Basic
public import AnnularFourierD4.Proofs.Sampling
public import AnnularFourierD4.Proofs.SamplingCore
public import AnnularFourierD4.Proofs.SamplingMain
public import AnnularFourierD4.Proofs.SamplingLemma
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Section 3: Descent to Fibers
Version 1.00. Proves the fiber descent step of Section 3:
* Isometry transport of configurations (`ConfigD.rotate`).
* Saturated frequencies give integer inner products (when `0` is a site) and act as periods of `X̂`.
* Coordinate split `splitJK` / `joinJK` for `j + k = 4`, tensor-product Schwartz tests, and
  explicit smooth lattice partition of unity `exists_lattice_smooth_pou` via 1D periodic bump normalization.
* Uniqueness of projected classes via simultaneous midpoint lifts under condition (1).
* Exact fiber Fourier formula on `μ₀`, open gap `q = 1/(2δ)` on `B_{√(1-d²)}(0)`, 3-point
  no-double-partner bound under condition (2), and saturation lift from `μ₀` to `X`
  (`fiber_descent_step` and `fiber_descent_step_limit`).
-/

@[expose] public section
noncomputable section

namespace AnnularFourierD4.FiberDescent

open Real MeasureTheory Filter FourierTransform Sampling
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Orthogonal rotation transport of configurations -/

/-- Rotate every occurrence of `X` by a linear isometry equivalence `V : E n ≃ₗᵢ[ℝ] E n`. -/
def rotateConfig {n : ℕ} (X : ConfigD n) (V : E n ≃ₗᵢ[ℝ] E n) : ConfigD n where
  Site := X.Site
  pos i := V (X.pos i)
  finite r := by
    have hset : {i : X.Site | ‖V (X.pos i)‖ < r} = {i : X.Site | ‖X.pos i‖ < r} := by
      ext i; simp [V.norm_map]
    rw [hset]
    exact X.finite r

theorem rotateConfig_translationBounded {n : ℕ} {X : ConfigD n} (V : E n ≃ₗᵢ[ℝ] E n)
    (hTB : X.TranslationBounded) : (rotateConfig X V).TranslationBounded := by
  rcases hTB with ⟨N, hN⟩
  refine ⟨N, fun t => ?_⟩
  have hcard : (((rotateConfig X V).translate t).window 1).card =
      ((X.translate (V.symm t)).window 1).card := by
    have hmem : ∀ (Y : ConfigD n) (i : Y.Site) (r : ℝ), i ∈ Y.window r ↔ ‖Y.pos i‖ < r :=
      fun Y i r => Set.Finite.mem_toFinset (Y.finite r)
    refine Finset.card_bij (fun (i : X.Site) _ => i) (fun i hi => ?_) (fun _ _ _ _ h => h)
      (fun i hi => ⟨i, ?_, rfl⟩)
    · rw [hmem ((rotateConfig X V).translate t) i 1] at hi
      rw [hmem (X.translate (V.symm t)) i 1]
      change ‖V (X.pos i) + t‖ < 1 at hi
      change ‖X.pos i + V.symm t‖ < 1
      have : ‖V (X.pos i) + t‖ = ‖X.pos i + V.symm t‖ := by
        calc
          ‖V (X.pos i) + t‖ = ‖V (X.pos i + V.symm t)‖ := by simp [map_add]
          _ = ‖X.pos i + V.symm t‖ := V.norm_map _
      linarith
    · rw [hmem (X.translate (V.symm t)) i 1] at hi
      rw [hmem ((rotateConfig X V).translate t) i 1]
      change ‖X.pos i + V.symm t‖ < 1 at hi
      change ‖V (X.pos i) + t‖ < 1
      have : ‖V (X.pos i) + t‖ = ‖X.pos i + V.symm t‖ := by
        calc
          ‖V (X.pos i) + t‖ = ‖V (X.pos i + V.symm t)‖ := by simp [map_add]
          _ = ‖X.pos i + V.symm t‖ := V.norm_map _
      linarith
  rw [hcard]
  exact hN (V.symm t)

/-- Pull back a Schwartz function along a linear isometry equivalence `V`. -/
def schwartzCompLIE {n : ℕ} (V : E n ≃ₗᵢ[ℝ] E n) (f : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  f.compCLMOfContinuousLinearEquiv ℂ V.toContinuousLinearEquiv

theorem schwartzCompLIE_apply {n : ℕ} (V : E n ≃ₗᵢ[ℝ] E n) (f : 𝓢(E n, ℂ)) (ξ : E n) :
    schwartzCompLIE V f ξ = f (V ξ) := rfl

theorem fourier_schwartzCompLIE {n : ℕ} (V : E n ≃ₗᵢ[ℝ] E n) (f : 𝓢(E n, ℂ)) (x : E n) :
    (𝓕 (schwartzCompLIE V f)) x = (𝓕 f) (V x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hmp : MeasurePreserving V.toHomeomorph.toMeasurableEquiv volume volume := V.measurePreserving
  have hcomp := hmp.integral_comp' (g := fun ζ : E n =>
    Complex.exp (((-2 * Real.pi * ⟪ζ, V x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ζ)
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change Complex.exp (((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (V ξ) =
    Complex.exp (((-2 * Real.pi * ⟪V ξ, V x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (V ξ)
  rw [V.inner_map_map]

theorem rotateConfig_fourierGap {n : ℕ} {X : ConfigD n} {q r : ℝ} (V : E n ≃ₗᵢ[ℝ] E n)
    (hGap : X.FourierGap q r) : (rotateConfig X V).FourierGap q r := by
  intro f hfc hfs
  let g := schwartzCompLIE V f
  have hg_tsupp : tsupport (g : E n → ℂ) ⊆ V ⁻¹' tsupport (f : E n → ℂ) := by
    refine closure_minimal (fun ξ hξ => ?_) ((isClosed_tsupport _).preimage V.continuous)
    simp only [Function.mem_support, ne_eq, g, schwartzCompLIE_apply] at hξ
    exact subset_closure hξ
  have hg_comp : HasCompactSupport (g : E n → ℂ) :=
    IsCompact.of_isClosed_subset (V.toHomeomorph.isCompact_preimage.mpr hfc)
      (isClosed_tsupport _) hg_tsupp
  have hg_supp : tsupport (g : E n → ℂ) ⊆ Metric.ball (0 : E n) r := by
    intro ξ hξ
    have hVξ : V ξ ∈ Metric.ball (0 : E n) r := hfs (hg_tsupp hξ)
    simpa [Metric.mem_ball, dist_zero_right, V.norm_map] using hVξ
  have hsum := hGap g hg_comp hg_supp
  have hg0 : g 0 = f 0 := by simp [g, schwartzCompLIE_apply]
  rw [hg0] at hsum
  refine hsum.congr_fun fun i => ?_
  exact (fourier_schwartzCompLIE V f (X.pos i)).symm

theorem rotateConfig_fourierSupport {n : ℕ} {X : ConfigD n} (V : E n ≃ₗᵢ[ℝ] E n) (ξ : E n) :
    ξ ∈ (rotateConfig X V).fourierSupport ↔ V.symm ξ ∈ X.fourierSupport := by
  constructor
  · intro hξ U hU hmem
    let U' : Set (E n) := V.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage V.symm.continuous
    obtain ⟨f, hfc, hfs, hne⟩ := hξ U' hU' hmem
    let g := schwartzCompLIE V f
    have hg_tsupp : tsupport (g : E n → ℂ) ⊆ V ⁻¹' tsupport (f : E n → ℂ) := by
      refine closure_minimal (fun ζ hζ => ?_) ((isClosed_tsupport _).preimage V.continuous)
      exact subset_closure hζ
    have hg_comp : HasCompactSupport (g : E n → ℂ) :=
      IsCompact.of_isClosed_subset (V.toHomeomorph.isCompact_preimage.mpr hfc)
        (isClosed_tsupport _) hg_tsupp
    have hg_supp : tsupport (g : E n → ℂ) ⊆ U := by
      intro ζ hζ
      have h1 : V ζ ∈ U' := hfs (hg_tsupp hζ)
      simpa [U'] using h1
    refine ⟨g, hg_comp, hg_supp, ?_⟩
    have heq : ∑' i : X.Site, (𝓕 g) (X.pos i) = ∑' i : X.Site, (𝓕 f) (V (X.pos i)) :=
      tsum_congr fun i => fourier_schwartzCompLIE V f (X.pos i)
    rw [heq]; exact hne
  · intro hξ U hU hmem
    let U' : Set (E n) := V ⁻¹' U
    have hU' : IsOpen U' := hU.preimage V.continuous
    have hmem' : V.symm ξ ∈ U' := by simpa [U'] using hmem
    obtain ⟨f, hfc, hfs, hne⟩ := hξ U' hU' hmem'
    let g := schwartzCompLIE V.symm f
    have hg_tsupp : tsupport (g : E n → ℂ) ⊆ V.symm ⁻¹' tsupport (f : E n → ℂ) := by
      refine closure_minimal (fun ζ hζ => ?_) ((isClosed_tsupport _).preimage V.symm.continuous)
      exact subset_closure hζ
    have hg_comp : HasCompactSupport (g : E n → ℂ) :=
      IsCompact.of_isClosed_subset (V.symm.toHomeomorph.isCompact_preimage.mpr hfc)
        (isClosed_tsupport _) hg_tsupp
    have hg_supp : tsupport (g : E n → ℂ) ⊆ U := by
      intro ζ hζ
      have h1 : V.symm ζ ∈ U' := hfs (hg_tsupp hζ)
      simpa [U'] using h1
    refine ⟨g, hg_comp, hg_supp, ?_⟩
    have heq : ∑' i : X.Site, (𝓕 g) (V (X.pos i)) = ∑' i : X.Site, (𝓕 f) (X.pos i) :=
      tsum_congr fun i => by rw [fourier_schwartzCompLIE V.symm f (V (X.pos i)), V.symm_apply_apply]
    change ∑' i : X.Site, (𝓕 g) (V (X.pos i)) ≠ 0
    rw [heq]; exact hne

theorem rotateConfig_annularSpaced {X : Config} (V : E4 ≃ₗᵢ[ℝ] E4)
    (hSp : AnnularSpaced X) : AnnularSpaced (rotateConfig X V) := by
  intro ξ₁ h₁ ξ₂ h₂ hne
  have h1' : V.symm ξ₁ ∈ X.fourierSupport ∩ unitAnnulus :=
    ⟨(rotateConfig_fourierSupport V ξ₁).mp h₁.1, by simpa [unitAnnulus, V.symm.norm_map] using h₁.2⟩
  have h2' : V.symm ξ₂ ∈ X.fourierSupport ∩ unitAnnulus :=
    ⟨(rotateConfig_fourierSupport V ξ₂).mp h₂.1, by simpa [unitAnnulus, V.symm.norm_map] using h₂.2⟩
  have hne' : V.symm ξ₁ ≠ V.symm ξ₂ := fun h => hne (V.symm.injective h)
  have hd := hSp _ h1' _ h2' hne'
  simpa [dist_eq_norm, ← map_sub, V.symm.norm_map] using hd

theorem rotateConfig_saturated {n : ℕ} {X : ConfigD n} (V : E n ≃ₗᵢ[ℝ] E n) (v : E n) :
    (rotateConfig X V).Saturated v ↔ X.Saturated (V.symm v) := by
  simp only [ConfigD.Saturated, rotateConfig]
  refine exists_congr fun z => forall_congr' fun i => ?_
  have hin : ⟪v, V (X.pos i)⟫_ℝ = ⟪V.symm v, X.pos i⟫_ℝ := by
    calc
      ⟪v, V (X.pos i)⟫_ℝ = ⟪V (V.symm v), V (X.pos i)⟫_ℝ := by rw [V.apply_symm_apply]
      _ = ⟪V.symm v, X.pos i⟫_ℝ := V.inner_map_map _ _
  rw [hin]

/-! ### 2. Saturated frequencies as lattice periods of `X̂` -/

/-- If `0` is a site of `X` and `v` is saturated on `X`, then `⟪v, x⟫ ∈ ℤ` for every site `x`. -/
theorem saturated_inner_int {n : ℕ} {X : ConfigD n} {v : E n}
    (h0 : ∃ i₀ : X.Site, X.pos i₀ = 0) (hsat : X.Saturated v) :
    ∀ i : X.Site, ∃ m : ℤ, ⟪v, X.pos i⟫_ℝ = (m : ℝ) := by
  rcases h0 with ⟨i₀, hi₀⟩
  rcases hsat with ⟨z, hz⟩
  have hz1 : z = 1 := by
    have h := hz i₀
    rw [hi₀, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    exact h.symm
  intro i
  have hi := hz i
  rw [hz1, Complex.exp_eq_one_iff] at hi
  rcases hi with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have heq : (⟪v, X.pos i⟫_ℝ : ℂ) = ((-k : ℤ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    push_cast
    linear_combination -hk
  exact Complex.ofReal_injective (by simpa using heq)

/-- Every integer combination of saturated frequencies is saturated and has integer inner products
with all sites of `X`. -/
theorem lattice_comb_inner_int {n j : ℕ} {X : ConfigD n} {u : Fin j → E n}
    (h0 : ∃ i₀ : X.Site, X.pos i₀ = 0) (hsat : ∀ r : Fin j, X.Saturated (u r))
    (m : Fin j → ℤ) (i : X.Site) :
    ∃ k : ℤ, ⟪∑ r : Fin j, (m r : ℝ) • u r, X.pos i⟫_ℝ = (k : ℝ) := by
  have h1 : ∀ r : Fin j, ∃ k : ℤ, ⟪u r, X.pos i⟫_ℝ = (k : ℝ) := fun r =>
    saturated_inner_int h0 (hsat r) i
  refine ⟨∑ r : Fin j, m r * (h1 r).choose, ?_⟩
  rw [sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_smul_left]
  exact congrArg (fun x : ℝ => (m r : ℝ) * x) (h1 r).choose_spec

/-- Translating a test function by a frequency `u` with `⟪u, X.pos i⟫ ∈ ℤ` preserves `∑' i, (𝓕 f)(X.pos i)`. -/
theorem tsum_fourier_compSubConst_of_int {n : ℕ} {X : ConfigD n} {u : E n}
    (hint : ∀ i : X.Site, ∃ k : ℤ, ⟪u, X.pos i⟫_ℝ = (k : ℝ)) (f : 𝓢(E n, ℂ)) :
    ∑' i : X.Site, (𝓕 (f.compSubConstCLM ℂ u)) (X.pos i) = ∑' i : X.Site, (𝓕 f) (X.pos i) := by
  refine tsum_congr fun i => ?_
  rw [fourier_compSubConst u f (X.pos i)]
  rcases hint i with ⟨k, hk⟩
  rw [hk]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  rw [hexp, one_mul]

/-- Any frequency `u` with integer inner products against all sites of `X` is a period of `X.fourierSupport`. -/
theorem fourierSupport_add_of_int {n : ℕ} {X : ConfigD n} {u : E n}
    (hint : ∀ i : X.Site, ∃ k : ℤ, ⟪u, X.pos i⟫_ℝ = (k : ℝ)) (ξ : E n) :
    ξ + u ∈ X.fourierSupport ↔ ξ ∈ X.fourierSupport := by
  have hdir : ∀ (w : E n), (∀ i : X.Site, ∃ k : ℤ, ⟪w, X.pos i⟫_ℝ = (k : ℝ)) →
      ∀ ζ : E n, ζ ∈ X.fourierSupport → ζ + w ∈ X.fourierSupport := by
    intro w hw ζ hζ U hU hmem
    let U' : Set (E n) := (fun y => y + w) ⁻¹' U
    have hU' : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
    obtain ⟨f, hfc, hfs, hne⟩ := hζ U' hU' hmem
    let g := f.compSubConstCLM ℂ w
    have hg_tsupp : tsupport (g : E n → ℂ) ⊆ (fun y => y - w) ⁻¹' tsupport (f : E n → ℂ) := by
      refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
      exact subset_closure hy
    have hg_comp : HasCompactSupport (g : E n → ℂ) :=
      IsCompact.of_isClosed_subset ((Homeomorph.subRight w).isCompact_preimage.mpr hfc)
        (isClosed_tsupport _) hg_tsupp
    have hg_supp : tsupport (g : E n → ℂ) ⊆ U := by
      intro y hy
      have h1 : y - w ∈ U' := hfs (hg_tsupp hy)
      simpa [U', sub_add_cancel] using h1
    refine ⟨g, hg_comp, hg_supp, ?_⟩
    rw [tsum_fourier_compSubConst_of_int hw f]
    exact hne
  constructor
  · intro h
    have hneg : ∀ i : X.Site, ∃ k : ℤ, ⟪-u, X.pos i⟫_ℝ = (k : ℝ) := fun i => by
      rcases hint i with ⟨k, hk⟩
      exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩
    simpa [add_neg_cancel_right] using hdir (-u) hneg (ξ + u) h
  · exact hdir u hint ξ

/-! ### 3. Coordinate splitting `E4 ≃ᵐ E j × E k` (`j + k = 4`) and tensor Schwartz tests -/

/-- Split `E4` into `E j × E k` along the first `j` and last `k` coordinates (`j + k = 4`). -/
def splitJK {j k : ℕ} (hjk : j + k = 4) : E4 ≃ᵐ E j × E k where
  toFun x :=
    (WithLp.toLp 2 (fun r : Fin j => x.ofLp ⟨r.1, by omega⟩),
     WithLp.toLp 2 (fun r : Fin k => x.ofLp ⟨j + r.1, by omega⟩))
  invFun sw :=
    WithLp.toLp 2 (fun i : Fin 4 =>
      if h : i.1 < j then sw.1.ofLp ⟨i.1, h⟩ else sw.2.ofLp ⟨i.1 - j, by omega⟩)
  left_inv x := by
    apply PiLp.ext; intro i
    change (if h : i.1 < j then x.ofLp ⟨i.1, by omega⟩ else x.ofLp ⟨j + (i.1 - j), by omega⟩) = x.ofLp i
    split_ifs with h
    · rfl
    · exact congrArg (fun a : Fin 4 => x.ofLp a) (Fin.ext (by dsimp only; omega))
  right_inv sw := by
    rcases sw with ⟨s, w⟩
    apply Prod.ext
    · apply PiLp.ext; intro r
      change (if h : r.1 < j then s.ofLp ⟨r.1, h⟩ else w.ofLp ⟨r.1 - j, by omega⟩) = s.ofLp r
      rw [dif_pos r.2]
    · apply PiLp.ext; intro r
      change (if h : j + r.1 < j then s.ofLp ⟨j + r.1, h⟩ else w.ofLp ⟨j + r.1 - j, by omega⟩) = w.ofLp r
      have hnot : ¬ (j + r.1 < j) := by omega
      rw [dif_neg hnot]
      exact congrArg (fun a : Fin k => w.ofLp a) (Fin.ext (by dsimp only; omega))
  measurable_toFun := by
    have h1 : Continuous fun x : E4 => WithLp.toLp 2 (fun r : Fin j => x.ofLp ⟨r.1, by omega⟩) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin j => ℝ)).comp
        (continuous_pi fun r => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) ⟨r.1, by omega⟩)
    have h2 : Continuous fun x : E4 => WithLp.toLp 2 (fun r : Fin k => x.ofLp ⟨j + r.1, by omega⟩) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
        (continuous_pi fun r => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) ⟨j + r.1, by omega⟩)
    exact (h1.prodMk h2).measurable
  measurable_invFun := by
    have h : Continuous fun sw : E j × E k =>
        WithLp.toLp 2 (fun i : Fin 4 =>
          if h : i.1 < j then sw.1.ofLp ⟨i.1, h⟩ else sw.2.ofLp ⟨i.1 - j, by omega⟩) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
        (continuous_pi fun i => by
          by_cases h : i.1 < j
          · simp only [dif_pos h]
            exact (PiLp.continuous_apply 2 (fun _ : Fin j => ℝ) ⟨i.1, h⟩).comp continuous_fst
          · simp only [dif_neg h]
            exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨i.1 - j, by omega⟩).comp continuous_snd)
    exact h.measurable

/-- Join `(s, w) : E j × E k` back into `E4`. -/
def joinJK {j k : ℕ} (hjk : j + k = 4) (sw : E j × E k) : E4 := (splitJK hjk).symm sw

theorem splitJK_joinJK {j k : ℕ} (hjk : j + k = 4) (sw : E j × E k) :
    splitJK hjk (joinJK hjk sw) = sw := (splitJK hjk).apply_symm_apply sw

theorem joinJK_splitJK {j k : ℕ} (hjk : j + k = 4) (x : E4) :
    joinJK hjk (splitJK hjk x) = x := (splitJK hjk).symm_apply_apply x

theorem joinJK_apply {j k : ℕ} (hjk : j + k = 4) (s : E j) (w : E k) (i : Fin 4) :
    (joinJK hjk (s, w)).ofLp i =
      if h : i.1 < j then s.ofLp ⟨i.1, h⟩ else w.ofLp ⟨i.1 - j, by omega⟩ := rfl

theorem joinJK_add {j k : ℕ} (hjk : j + k = 4) (s₁ s₂ : E j) (w₁ w₂ : E k) :
    joinJK hjk (s₁ + s₂, w₁ + w₂) = joinJK hjk (s₁, w₁) + joinJK hjk (s₂, w₂) := by
  ext i
  rw [PiLp.add_apply, joinJK_apply, joinJK_apply, joinJK_apply]
  split_ifs <;> rfl

theorem joinJK_sub {j k : ℕ} (hjk : j + k = 4) (s₁ s₂ : E j) (w₁ w₂ : E k) :
    joinJK hjk (s₁ - s₂, w₁ - w₂) = joinJK hjk (s₁, w₁) - joinJK hjk (s₂, w₂) := by
  ext i
  rw [PiLp.sub_apply, joinJK_apply, joinJK_apply, joinJK_apply]
  split_ifs <;> rfl

theorem joinJK_smul {j k : ℕ} (hjk : j + k = 4) (c : ℝ) (s : E j) (w : E k) :
    joinJK hjk (c • s, c • w) = c • joinJK hjk (s, w) := by
  ext i
  rw [PiLp.smul_apply, joinJK_apply, joinJK_apply]
  split_ifs <;> rfl

theorem joinJK_zero {j k : ℕ} (hjk : j + k = 4) : joinJK hjk (0, 0) = 0 := by
  ext i
  rw [PiLp.zero_apply, joinJK_apply]
  split_ifs <;> rfl

theorem inner_joinJK {j k : ℕ} (hjk : j + k = 4) (s₁ s₂ : E j) (w₁ w₂ : E k) :
    ⟪joinJK hjk (s₁, w₁), joinJK hjk (s₂, w₂)⟫_ℝ = ⟪s₁, s₂⟫_ℝ + ⟪w₁, w₂⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  let p : Fin 4 → Prop := fun i => i.1 < j
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  congr 1
  · refine (Finset.sum_bij (fun (r : Fin j) _ => (⟨r.1, by omega⟩ : Fin 4))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun r₁ _ r₂ _ h => Fin.ext (show r₁.1 = r₂.1 from congrArg (Fin.val (n := 4)) h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun r _ => by simp [joinJK_apply, r.2])).symm
  · refine (Finset.sum_bij (fun (r : Fin k) _ => (⟨j + r.1, by omega⟩ : Fin 4))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega⟩)
      (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun i hi => by
        have hnot : ¬ i.1 < j := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.1 - j, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩)
      (fun r _ => by
        have hnot : ¬ (j + r.1 < j) := by omega
        have hsub : j + r.1 - j = r.1 := by omega
        simp [joinJK_apply, hnot, hsub])).symm

theorem norm_sq_joinJK {j k : ℕ} (hjk : j + k = 4) (s : E j) (w : E k) :
    ‖joinJK hjk (s, w)‖ ^ 2 = ‖s‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_joinJK, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem measurePreserving_splitJK {j k : ℕ} (hjk : j + k = 4) :
    MeasurePreserving (splitJK hjk) volume (volume.prod volume) := by
  let p : Fin 4 → Prop := fun i => i.1 < j
  let eL : {i : Fin 4 // p i} ≃ Fin j :=
    { toFun := fun i => ⟨i.1.1, i.2⟩
      invFun := fun r => ⟨⟨r.1, by omega⟩, r.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun r => by ext; rfl }
  let eR : {i : Fin 4 // ¬ p i} ≃ Fin k :=
    { toFun := fun i => ⟨i.1.1 - j, by have := i.1.2; have := i.2; dsimp only [p] at *; omega⟩
      invFun := fun r => ⟨⟨j + r.1, by omega⟩, by dsimp only [p]; omega⟩
      left_inv := fun i => by ext; dsimp only [p] at *; have := i.2; omega
      right_inv := fun r => by ext; simp }
  let m1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  let m2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p
  let m3 := (measurePreserving_piCongrLeft (fun _ : Fin j => (volume : Measure ℝ)) eL).prod
    (measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure ℝ)) eR)
  let m4 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin j)).symm.prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
  have hcomp := (m4.comp m3).comp (m2.comp m1)
  have heq : (fun x : E4 =>
      (((MeasurableEquiv.toLp 2 (Fin j → ℝ)) ((MeasurableEquiv.piCongrLeft (fun _ : Fin j => ℝ) eL)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p
            ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm x)).1)),
       ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) ((MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) eR)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => ℝ) p
            ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm x)).2)))) = (splitJK hjk : E4 → E j × E k) := by
    funext x
    apply Prod.ext
    · ext r; simp [splitJK, eL, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    · ext r; simp [splitJK, eR, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  exact heq ▸ hcomp

/-- Smoothness of `splitJK` projections as continuous linear maps. -/
def splitJK_fstCLM {j k : ℕ} (hjk : j + k = 4) : E4 →L[ℝ] E j :=
  { toFun := fun x => (splitJK hjk x).1
    map_add' := fun x y => by ext r; rfl
    map_smul' := fun c x => by ext r; rfl
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin j => ℝ)).comp
      (continuous_pi fun r => PiLp.continuous_apply 2 _ _) }

def splitJK_sndCLM {j k : ℕ} (hjk : j + k = 4) : E4 →L[ℝ] E k :=
  { toFun := fun x => (splitJK hjk x).2
    map_add' := fun x y => by ext r; rfl
    map_smul' := fun c x => by ext r; rfl
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
      (continuous_pi fun r => PiLp.continuous_apply 2 _ _) }

/-- Tensor product of compactly supported Schwartz functions `χ : 𝓢(E j, ℂ)` and `g : 𝓢(E k, ℂ)`
as a compactly supported Schwartz function on `E4`. -/
def tensorSchwartz {j k : ℕ} (hjk : j + k = 4)
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)) : 𝓢(E4, ℂ) :=
  let F : E4 → ℂ := fun x => χ (splitJK_fstCLM hjk x) * g (splitJK_sndCLM hjk x)
  have hsmooth : ContDiff ℝ ∞ F :=
    ((χ.smooth ⊤).comp (splitJK_fstCLM hjk).contDiff).mul
      ((g.smooth ⊤).comp (splitJK_sndCLM hjk).contDiff)
  have htsupp : tsupport F ⊆ (splitJK hjk) ⁻¹' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) := by
    have hcont_split : Continuous (splitJK hjk) :=
      (splitJK_fstCLM hjk).continuous.prodMk (splitJK_sndCLM hjk).continuous
    refine closure_minimal (fun x hx => ?_)
      (((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage hcont_split)
    simp only [Function.mem_support, ne_eq, F, mul_eq_zero, not_or] at hx
    exact ⟨subset_closure hx.1, subset_closure hx.2⟩
  have hcomp : HasCompactSupport F := by
    have hcont_join : Continuous (joinJK hjk) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
        (continuous_pi fun i => by
          by_cases h : i.1 < j
          · simp only [dif_pos h]
            exact (PiLp.continuous_apply 2 (fun _ : Fin j => ℝ) ⟨i.1, h⟩).comp continuous_fst
          · simp only [dif_neg h]
            exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨i.1 - j, by omega⟩).comp continuous_snd)
    have himg : (splitJK hjk) ⁻¹' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) =
        joinJK hjk '' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) := by
      ext x; constructor
      · intro hx; exact ⟨splitJK hjk x, hx, joinJK_splitJK hjk x⟩
      · rintro ⟨sw, hsw, rfl⟩; simp only [Set.mem_preimage, splitJK_joinJK]; exact hsw
    rw [HasCompactSupport]
    exact IsCompact.of_isClosed_subset
      (himg ▸ (hχ_comp.prod hg_comp).image hcont_join) (isClosed_tsupport _) htsupp
  hcomp.toSchwartzMap hsmooth

theorem tensorSchwartz_apply {j k : ℕ} (hjk : j + k = 4)
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)) (s : E j) (w : E k) :
    tensorSchwartz hjk χ hχ_comp g hg_comp (joinJK hjk (s, w)) = χ s * g w := by
  change χ (splitJK hjk (joinJK hjk (s, w))).1 * g (splitJK hjk (joinJK hjk (s, w))).2 = _
  rw [splitJK_joinJK]

theorem tensorSchwartz_tsupport_subset {j k : ℕ} (hjk : j + k = 4)
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)) :
    tsupport (tensorSchwartz hjk χ hχ_comp g hg_comp : E4 → ℂ) ⊆
      (splitJK hjk) ⁻¹' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) := by
  have hcont_split : Continuous (splitJK hjk) :=
    (splitJK_fstCLM hjk).continuous.prodMk (splitJK_sndCLM hjk).continuous
  refine closure_minimal (fun x hx => ?_)
    (((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage hcont_split)
  simp only [Function.mem_support, ne_eq] at hx
  change χ (splitJK hjk x).1 * g (splitJK hjk x).2 ≠ 0 at hx
  rw [mul_ne_zero_iff] at hx
  exact ⟨subset_closure hx.1, subset_closure hx.2⟩

theorem tensorSchwartz_hasCompactSupport {j k : ℕ} (hjk : j + k = 4)
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)) :
    HasCompactSupport (tensorSchwartz hjk χ hχ_comp g hg_comp : E4 → ℂ) := by
  have hcont_join : Continuous (joinJK hjk) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by
        by_cases h : i.1 < j
        · simp only [dif_pos h]
          exact (PiLp.continuous_apply 2 (fun _ : Fin j => ℝ) ⟨i.1, h⟩).comp continuous_fst
        · simp only [dif_neg h]
          exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) ⟨i.1 - j, by omega⟩).comp continuous_snd)
  have himg : (splitJK hjk) ⁻¹' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) =
      joinJK hjk '' (tsupport (χ : E j → ℂ) ×ˢ tsupport (g : E k → ℂ)) := by
    ext x; constructor
    · intro hx; exact ⟨splitJK hjk x, hx, joinJK_splitJK hjk x⟩
    · rintro ⟨sw, hsw, rfl⟩; simp only [Set.mem_preimage, splitJK_joinJK]; exact hsw
  exact IsCompact.of_isClosed_subset
    (himg ▸ (hχ_comp.prod hg_comp).image hcont_join) (isClosed_tsupport _)
    (tensorSchwartz_tsupport_subset hjk χ hχ_comp g hg_comp)

theorem fourier_tensorSchwartz {j k : ℕ} (hjk : j + k = 4)
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)) (p : E j) (y : E k) :
    (𝓕 (tensorSchwartz hjk χ hχ_comp g hg_comp)) (joinJK hjk (p, y)) = (𝓕 χ) p * (𝓕 g) y := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
  have hmp := (measurePreserving_splitJK hjk).symm
  have hcomp := hmp.integral_comp' (g := fun x : E4 =>
    Complex.exp (((-2 * Real.pi * ⟪x, joinJK hjk (p, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      tensorSchwartz hjk χ hχ_comp g hg_comp x)
  rw [← hcomp]
  have hrew : (fun sw : E j × E k =>
      Complex.exp (((-2 * Real.pi * ⟪joinJK hjk sw, joinJK hjk (p, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        tensorSchwartz hjk χ hχ_comp g hg_comp (joinJK hjk sw)) =
      fun sw : E j × E k =>
        (Complex.exp (((-2 * Real.pi * ⟪sw.1, p⟫_ℝ : ℝ) : ℂ) * Complex.I) • χ sw.1) *
        (Complex.exp (((-2 * Real.pi * ⟪sw.2, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • g sw.2) := by
    funext ⟨s, w⟩
    rw [inner_joinJK, tensorSchwartz_apply]
    simp only [smul_eq_mul, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  change (∫ sw : E j × E k,
      Complex.exp (((-2 * Real.pi * ⟪joinJK hjk sw, joinJK hjk (p, y)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        tensorSchwartz hjk χ hχ_comp g hg_comp (joinJK hjk sw) ∂(volume.prod volume)) = _
  rw [hrew]
  exact integral_prod_mul
    (fun s : E j => Complex.exp (((-2 * Real.pi * ⟪s, p⟫_ℝ : ℝ) : ℂ) * Complex.I) • χ s)
    (fun w : E k => Complex.exp (((-2 * Real.pi * ⟪w, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • g w)

/-! ### 4. Smooth 1D and `j`-dimensional lattice partition of unity -/

/-- Lattice linear combination `∑ r, (m r : ℝ) • b r` in `E j`. -/
def latShift {j : ℕ} (b : Fin j → E j) (m : Fin j → ℤ) : E j :=
  ∑ r : Fin j, (m r : ℝ) • b r

/-- Matrix whose columns are `b 0, ..., b (j-1)`. -/
def basisMat {j : ℕ} (b : Fin j → E j) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun r c => b c r

/-- Existence of a 1D smooth compactly supported partition of unity `φ : ℝ → ℝ` with
`∑_{m : ℤ} φ(t + m) = 1` and `∫ φ(t) e^{-2π i k t} dt = δ_{k, 0}` for all `k : ℤ`. -/
theorem exists_1d_smooth_pou :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo (-1 : ℝ) 1 ∧
      (∀ t : ℝ, ∑' m : ℤ, φ (t + m) = 1) ∧
      (∀ k : ℤ, ∫ t : ℝ, Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ) =
        if k = 0 then 1 else 0) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hb_zero : ∀ x : ℝ, (3 / 4 : ℝ) ≤ |x| → b x = 0 := fun x hx =>
    b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  let P : ℝ → ℝ := fun t => ∑' m : ℤ, b (t + m)
  have hP_fin : ∀ t₀ : ℝ, ∀ t ∈ Set.Ioo (t₀ - 1 / 4) (t₀ + 1 / 4),
      P t = ∑ m ∈ Finset.Icc (-⌊t₀⌋ - 2) (-⌊t₀⌋ + 2), b (t + m) := by
    intro t₀ t ht
    refine tsum_eq_sum fun m hm => ?_
    apply hb_zero
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    have hfl1 : (⌊t₀⌋ : ℝ) ≤ t₀ := Int.floor_le t₀
    have hfl2 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
    rcases hm with hlt | hgt
    · have hm' : (m : ℝ) ≤ -(⌊t₀⌋ : ℝ) - 3 := by exact_mod_cast (show m ≤ -⌊t₀⌋ - 3 by omega)
      rw [abs_of_neg (by linarith [ht.2])]
      linarith [ht.2]
    · have hm' : -(⌊t₀⌋ : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast (show -⌊t₀⌋ + 3 ≤ m by omega)
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
  have hP_ge1 : ∀ t : ℝ, 1 ≤ P t := by
    intro t
    have hfl1 : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hfl2 : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    let m₀ : ℤ := -⌊t + 1 / 2⌋
    have hm₀_mem : m₀ ∈ Finset.Icc (-⌊t⌋ - 2) (-⌊t⌋ + 2) := by
      have h1 : ⌊t⌋ ≤ ⌊t + 1 / 2⌋ := Int.floor_mono (by linarith)
      have h2 : ⌊t + 1 / 2⌋ ≤ ⌊t⌋ + 1 := by
        rw [← Int.floor_add_intCast]
        exact Int.floor_mono (by linarith)
      simp only [Finset.mem_Icc, m₀]; omega
    have hb1 : b (t + m₀) = 1 := by
      apply b.one_of_mem_closedBall
      have hdist : |t + (m₀ : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]; dsimp only [m₀]; push_cast; constructor <;> linarith
      simpa [b, Metric.mem_closedBall, Real.dist_eq] using hdist
    rw [hP_fin t t ⟨by linarith, by linarith⟩, ← hb1]
    exact Finset.single_le_sum (f := fun m : ℤ => b (t + m)) (fun m _ => b.nonneg) hm₀_mem
  have hP_smooth : ContDiff ℝ ∞ P := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    have hloc : P =ᶠ[𝓝 t₀] fun t => ∑ m ∈ Finset.Icc (-⌊t₀⌋ - 2) (-⌊t₀⌋ + 2), b (t + m) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) (hP_fin t₀)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
    have hcd : ContDiff ℝ ∞ (fun t : ℝ => ∑ m ∈ Finset.Icc (-⌊t₀⌋ - 2) (-⌊t₀⌋ + 2), b (t + m)) := by
      refine Finset.induction (by simp only [Finset.sum_empty]; exact contDiff_const)
        (fun m s hm hs => ?_) (Finset.Icc (-⌊t₀⌋ - 2) (-⌊t₀⌋ + 2))
      have heq : (fun t : ℝ => ∑ x ∈ insert m s, b (t + x)) =
          fun t : ℝ => b (t + m) + ∑ x ∈ s, b (t + x) := by
        funext t; exact Finset.sum_insert hm
      rw [heq]
      exact (b.contDiff.comp (contDiff_id.add contDiff_const)).add hs
    exact hcd.contDiffAt
  have hP_per : ∀ (t : ℝ) (n : ℤ), P (t + n) = P t := by
    intro t n
    dsimp only [P]
    have h := (Equiv.addRight n).tsum_eq (fun m : ℤ => b (t + m))
    rw [← h]
    refine tsum_congr fun m => ?_
    change b (t + (n : ℝ) + (m : ℝ)) = b (t + ((m + n : ℤ) : ℝ))
    push_cast; congr 1; ring
  let φ : ℝ → ℝ := fun t => b t / P t
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    b.contDiff.div hP_smooth fun t => by linarith [hP_ge1 t]
  have hφ_supp : tsupport φ ⊆ Set.Ioo (-1 : ℝ) 1 := by
    refine (closure_minimal (fun t ht => ?_) (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := 3 / 4))).trans ?_
    · simp only [Function.mem_support, ne_eq, φ, div_eq_zero_iff, not_or] at ht
      have hlt : |t| < 3 / 4 := by
        by_contra hge; push Not at hge; exact ht.1 (hb_zero t hge)
      simpa [Metric.mem_closedBall, Real.dist_eq] using hlt.le
    · intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht
      exact ⟨by linarith, by linarith⟩
  have hφ_comp : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (isClosed_tsupport _)
      (hφ_supp.trans Set.Ioo_subset_Icc_self)
  have hφ_pou : ∀ t : ℝ, ∑' m : ℤ, φ (t + m) = 1 := by
    intro t
    have hrew : ∀ m : ℤ, φ (t + m) = b (t + m) / P t := fun m => by
      dsimp only [φ]; rw [hP_per t m]
    simp_rw [hrew, div_eq_mul_inv, tsum_mul_right]
    exact mul_inv_cancel₀ (by linarith [hP_ge1 t])
  refine ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_pou, ?_⟩
  intro k
  have hzero_out : ∀ t : ℝ, 1 ≤ |t| → φ t = 0 := fun t ht => by
    dsimp only [φ]; rw [hb_zero t (by linarith), zero_div]
  have hint_supp : ∫ t : ℝ, Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ) =
      ∫ t in Set.Ioc (-1 : ℝ) 1,
        Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hge : 1 ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only
      rw [hzero_out t hge, Complex.ofReal_zero, mul_zero]
  rw [hint_supp, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont_f : Continuous (fun t : ℝ =>
      Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ)) :=
    (Continuous.cexp (by fun_prop)).mul (Complex.continuous_ofReal.comp hφ_smooth.continuous)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (-1) 0) (hcont_f.intervalIntegrable 0 1)]
  have hshift : ∫ t in (-1 : ℝ)..0,
        Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ) =
      ∫ u in (0 : ℝ)..1,
        Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ (u - 1) : ℂ) := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num, show (0 : ℝ) = 1 - 1 by norm_num,
      ← intervalIntegral.integral_comp_sub_right
        (fun t : ℝ => Complex.exp (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) * (φ t : ℂ)) (1 : ℝ)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp : Complex.exp (((-2 * Real.pi * (k : ℝ) * (u - 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
      have hper : Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
      calc
        Complex.exp (((-2 * Real.pi * (k : ℝ) * (u - 1) : ℝ) : ℂ) * Complex.I)
            = Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I +
                ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        _ = Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) := Complex.exp_add _ _
        _ = _ := by rw [hper, mul_one]
    rw [hexp]
  rw [hshift, ← intervalIntegral.integral_add
    (f := fun u : ℝ => Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ (u - 1) : ℂ))
    (g := fun u : ℝ => Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ u : ℂ))
    (((Continuous.cexp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (hφ_smooth.continuous.comp (continuous_id.sub continuous_const)))).intervalIntegrable 0 1)
    (hcont_f.intervalIntegrable 0 1)]
  have hsum_on_01 : Set.EqOn
      (fun u : ℝ => Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ (u - 1) : ℂ) +
        Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ u : ℂ))
      (fun u : ℝ => Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I))
      (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h2 : φ (u - 1) + φ u = 1 := by
      have h1 := hφ_pou u
      have hfin : ∑' m : ℤ, φ (u + m) = ∑ m ∈ ({-1, 0} : Finset ℤ), φ (u + m) := by
        refine tsum_eq_sum fun m hm => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        apply hzero_out
        have hcases : m ≤ -2 ∨ 1 ≤ m := by omega
        rcases hcases with hle | hge
        · have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast hle
          rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2]
        · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
      rw [hfin] at h1
      simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0} : Finset ℤ)), Finset.sum_singleton,
        Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero, ← sub_eq_add_neg] at h1
      exact h1
    dsimp only
    rw [← mul_add, ← Complex.ofReal_add, h2, Complex.ofReal_one, mul_one]
  rw [intervalIntegral.integral_congr hsum_on_01]
  split_ifs with hk0
  · subst hk0; simp
  · have hcoef : ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hk'
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ =>
          (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)⁻¹ *
            Complex.exp (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * (t : ℂ)))
          (Complex.exp (((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I)) u := by
      intro u _
      have hd : HasDerivAt (fun t : ℝ => (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ))
          (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)
      have hce := (hd.cexp).const_mul ((((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)⁻¹)
      refine hce.congr_deriv ?_
      have harg : ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * (u : ℂ) =
          ((-2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg]; field_simp [hcoef]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Continuous.cexp (by fun_prop)).intervalIntegrable 0 1)]
    have h1 : Complex.exp (((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨-k, by push_cast; ring⟩
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

theorem basisMat_det_ne_zero {j : ℕ} (b : Fin j → E j) (hb : LinearIndependent ℝ b) :
    (basisMat b).det ≠ 0 := by
  intro h0
  have hnd : ¬ LinearIndependent ℝ (fun c : Fin j => (basisMat b).col c) := by
    rw [Matrix.linearIndependent_col_iff_isUnit]
    exact fun hu => (isUnit_iff_ne_zero.mp (hu.map Matrix.detMonoidHom)) h0
  apply hnd
  have heq : (fun c : Fin j => (basisMat b).col c) = fun c => WithLp.ofLp (b c) := by
    funext c r; rfl
  rw [heq]
  exact hb.map' (WithLp.linearEquiv 2 ℝ (Fin j → ℝ)).toLinearMap (LinearEquiv.ker _)

/-- Linear equivalence `(Fin j → ℝ) ≃ₗ[ℝ] E j` sending `t` to `∑ r, t r • b r`. -/
def basisMatEquiv {j : ℕ} (b : Fin j → E j) (hb : LinearIndependent ℝ b) :
    (Fin j → ℝ) ≃ₗ[ℝ] E j :=
  let hdet : IsUnit (basisMat b).det := isUnit_iff_ne_zero.mpr (basisMat_det_ne_zero b hb)
  let e : (Fin j → ℝ) ≃ₗ[ℝ] (Fin j → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (basisMat b)
      invFun := (basisMat b)⁻¹.mulVec
      left_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
      right_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet] }
  e.trans (WithLp.linearEquiv 2 ℝ (Fin j → ℝ)).symm

theorem basisMatEquiv_apply {j : ℕ} (b : Fin j → E j) (hb : LinearIndependent ℝ b) (t : Fin j → ℝ) :
    basisMatEquiv b hb t = ∑ r : Fin j, t r • b r := by
  apply PiLp.ext; intro i
  change ((basisMat b).mulVec t) i = (∑ r : Fin j, t r • b r).ofLp i
  simp only [Matrix.mulVec, dotProduct, basisMat, Matrix.of_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => mul_comm ((b r).ofLp i) (t r)

/-- Change of variables in `∫ y : Fin j → ℝ, f y` under an invertible linear map `L`. -/
theorem integral_comp_mulVecLin {j : ℕ} (A : Matrix (Fin j) (Fin j) ℝ) (hA : A.det ≠ 0)
    (f : (Fin j → ℝ) → ℂ) :
    ∫ t : Fin j → ℝ, f (Matrix.mulVecLin A t) =
      (|A.det⁻¹| : ℝ) • ∫ y : Fin j → ℝ, f y := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let eLin : (Fin j → ℝ) ≃ₗ[ℝ] (Fin j → ℝ) :=
    { toLinearMap := Matrix.mulVecLin A
      invFun := A⁻¹.mulVec
      left_inv := fun v => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
      right_inv := fun v => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet] }
  let eMeas : (Fin j → ℝ) ≃ᵐ (Fin j → ℝ) := eLin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hL_ne : LinearMap.det (Matrix.mulVecLin A) ≠ 0 := by rwa [Matrix.det_mulVecLin]
  have hmap : Measure.map eMeas volume = ENNReal.ofReal |A.det⁻¹| • (volume : Measure (Fin j → ℝ)) := by
    ext s hs
    rw [Measure.map_apply eMeas.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin j → ℝ)) hL_ne s
    rw [Matrix.det_mulVecLin] at hpre
    exact hpre
  have h1 : ∫ y : Fin j → ℝ, f y ∂(Measure.map eMeas volume) = ∫ t : Fin j → ℝ, f (eMeas t) :=
    integral_map_equiv eMeas f
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  exact h1.symm

/-- Existence of a `j`-dimensional smooth compactly supported partition of unity `χ : 𝓢(E j, ℂ)`
adapted to a lattice basis `b : Fin j → E j` (`LinearIndependent ℝ b`) of covolume
`δ = |(basisMat b).det| > 0`:
1. `HasCompactSupport χ`
2. `∑' m : Fin j → ℤ, χ (s + latShift b m) = 1` for every `s : E j`
3. `(𝓕 χ) 0 = δ`, and `(𝓕 χ) p = 0` for every nonzero `p : E j` with `∀ r, ∃ k : ℤ, ⟪b r, p⟫ = k`. -/
theorem exists_lattice_smooth_pou {j : ℕ} (b : Fin j → E j) (hb : LinearIndependent ℝ b) :
    ∃ χ : 𝓢(E j, ℂ),
      HasCompactSupport (χ : E j → ℂ) ∧
      (∀ s : E j, ∑' m : Fin j → ℤ, χ (s + latShift b m) = 1) ∧
      (𝓕 χ) 0 = ((|(basisMat b).det| : ℝ) : ℂ) ∧
      (∀ p : E j, p ≠ 0 → (∀ r : Fin j, ∃ k : ℤ, ⟪b r, p⟫_ℝ = (k : ℝ)) → (𝓕 χ) p = 0) := by
  obtain ⟨φ, hφ_smooth, hφ_comp, hφ_supp, hφ_pou, hφ_hat⟩ := exists_1d_smooth_pou
  let L : (Fin j → ℝ) →ₗ[ℝ] (Fin j → ℝ) := Matrix.mulVecLin (basisMat b)
  have hdet_ne : (basisMat b).det ≠ 0 := basisMat_det_ne_zero b hb
  have hL_det : LinearMap.det L = (basisMat b).det := Matrix.det_mulVecLin (basisMat b)
  have hL_ne : LinearMap.det L ≠ 0 := hL_det ▸ hdet_ne
  let eL : (Fin j → ℝ) ≃ₗ[ℝ] E j := basisMatEquiv b hb
  have heL_apply : ∀ t : Fin j → ℝ, eL t = ∑ r : Fin j, t r • b r := basisMatEquiv_apply b hb
  have heL_shift : ∀ m : Fin j → ℤ, eL (fun r => (m r : ℝ)) = latShift b m := fun m => by
    rw [heL_apply]; rfl
  let eL_cont : (Fin j → ℝ) ≃L[ℝ] E j := eL.toContinuousLinearEquiv
  let χFun : E j → ℂ := fun s => ∏ r : Fin j, (φ (eL_cont.symm s r) : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χFun := by
    have hfac : ∀ r : Fin j, ContDiff ℝ ∞ (fun s : E j => (φ (eL_cont.symm s r) : ℂ)) := fun r =>
      Complex.ofRealCLM.contDiff.comp
        (hφ_smooth.comp ((ContinuousLinearMap.proj (R := ℝ) r).contDiff.comp eL_cont.symm.contDiff))
    change ContDiff ℝ ∞ (fun s : E j => ∏ r ∈ (Finset.univ : Finset (Fin j)), (φ (eL_cont.symm s r) : ℂ))
    refine Finset.induction (contDiff_const) (fun r s hr hs => ?_) (Finset.univ : Finset (Fin j))
    have heq : (fun x : E j => ∏ i ∈ insert r s, (φ (eL_cont.symm x i) : ℂ)) =
        fun x : E j => (φ (eL_cont.symm x r) : ℂ) * ∏ i ∈ s, (φ (eL_cont.symm x i) : ℂ) := by
      funext x; exact Finset.prod_insert hr
    rw [heq]
    exact (hfac r).mul hs
  have hχ_tsupp : tsupport χFun ⊆ eL_cont.symm ⁻¹' (Set.pi Set.univ fun _ : Fin j => Set.Icc (-1 : ℝ) 1) := by
    refine closure_minimal (fun s hs => ?_)
      ((isClosed_set_pi fun _ _ => isClosed_Icc).preimage eL_cont.symm.continuous)
    simp only [Function.mem_support, ne_eq, χFun, Finset.prod_eq_zero_iff, not_exists, not_and] at hs
    intro r _
    have hne : φ (eL_cont.symm s r) ≠ 0 := fun hz =>
      hs r (Finset.mem_univ r) (by rw [hz, Complex.ofReal_zero])
    exact Set.Ioo_subset_Icc_self (hφ_supp (subset_closure hne))
  have hχ_comp : HasCompactSupport χFun := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin j => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact IsCompact.of_isClosed_subset (eL_cont.symm.toHomeomorph.isCompact_preimage.mpr hbox)
      (isClosed_tsupport _) hχ_tsupp
  let χ : 𝓢(E j, ℂ) := hχ_comp.toSchwartzMap hχ_smooth
  refine ⟨χ, hχ_comp, ?_, ?_, ?_⟩
  · -- Periodization: ∑' m, χ (s + latShift b m) = 1
    intro s
    let t : Fin j → ℝ := eL_cont.symm s
    have hterm : ∀ m : Fin j → ℤ, χ (s + latShift b m) = ∏ r : Fin j, (φ (t r + m r) : ℂ) := by
      intro m
      change ∏ r : Fin j, (φ (eL_cont.symm (s + latShift b m) r) : ℂ) = _
      have heq : eL_cont.symm (s + latShift b m) = fun r => t r + m r := by
        rw [map_add, show eL_cont.symm (latShift b m) = fun r => (m r : ℝ) by
          rw [← heL_shift m]; exact eL_cont.symm_apply_apply _]
        rfl
      rw [heq]
    simp_rw [hterm]
    -- Restrict to the finite box |m r + ⌊t r⌋| ≤ 2 where φ(t r + m r) can be nonzero
    let B : Fin j → Finset ℤ := fun r => Finset.Icc (-⌊t r⌋ - 2) (-⌊t r⌋ + 2)
    have hzero_out : ∀ r : Fin j, ∀ m : ℤ, m ∉ B r → φ (t r + m) = 0 := by
      intro r m hm
      simp only [B, Finset.mem_Icc, not_and_or, not_le] at hm
      have hfl1 : (⌊t r⌋ : ℝ) ≤ t r := Int.floor_le _
      have hfl2 : t r < (⌊t r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hoo := hφ_supp hmem
      rcases hm with hlt | hgt
      · have hm' : (m : ℝ) ≤ -(⌊t r⌋ : ℝ) - 3 := by exact_mod_cast (show m ≤ -⌊t r⌋ - 3 by omega)
        linarith [hoo.1]
      · have hm' : -(⌊t r⌋ : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast (show -⌊t r⌋ + 3 ≤ m by omega)
        linarith [hoo.2]
    rw [tsum_eq_sum (s := Fintype.piFinset B)]
    · rw [← Finset.prod_univ_sum (f := fun (r : Fin j) (m : ℤ) => (φ (t r + m) : ℂ))]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [← Complex.ofReal_sum]
      have hsum1 : ∑ m ∈ B r, φ (t r + m) = 1 :=
        (tsum_eq_sum (f := fun m : ℤ => φ (t r + m)) (fun m hm => hzero_out r m hm)).symm.trans (hφ_pou (t r))
      rw [hsum1, Complex.ofReal_one]
    · intro m hm
      simp only [Fintype.mem_piFinset, not_forall] at hm
      rcases hm with ⟨r, hr⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hzero_out r (m r) hr, Complex.ofReal_zero])
  · -- (𝓕 χ) 0 = |det (basisMat b)|
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    have htoLp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin j)).symm
    have h1 := htoLp.integral_comp' (g := fun s : E j => (χ : E j → ℂ) s)
    rw [← h1]
    have hL_int := integral_comp_mulVecLin (basisMat b) hdet_ne
      (fun y : Fin j → ℝ => (χ : E j → ℂ) (WithLp.toLp 2 y))
    have h2 : ∫ t : Fin j → ℝ, (χ : E j → ℂ) (WithLp.toLp 2 (L t)) =
        ∫ t : Fin j → ℝ, ∏ r : Fin j, (φ (t r) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change ∏ r : Fin j, (φ (eL_cont.symm (eL t) r) : ℂ) = _
      have : eL_cont.symm (eL t) = t := eL.symm_apply_apply t
      rw [this]
    have hprod_int : ∫ t : Fin j → ℝ, ∏ r : Fin j, (φ (t r) : ℂ) = ∏ _r : Fin j, ∫ u : ℝ, (φ u : ℂ) := by
      change ∫ t : Fin j → ℝ, ∏ r : Fin j, (φ (t r) : ℂ) ∂(Measure.pi fun _ : Fin j => (volume : Measure ℝ)) = _
      exact integral_fintype_prod_eq_prod (f := fun (_ : Fin j) (u : ℝ) => (φ u : ℂ))
    rw [h2, hprod_int] at hL_int
    have hphi1 : ∫ u : ℝ, (φ u : ℂ) = 1 := by
      have h0 := hφ_hat 0
      simpa using h0
    simp only [hphi1, Finset.prod_const_one, abs_inv] at hL_int
    have hmul := congrArg (fun z : ℂ => ((|(basisMat b).det| : ℝ) : ℂ) * z) hL_int
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), Complex.ofReal_one, one_mul, mul_one] at hmul
    exact hmul.symm
  · -- (𝓕 χ) p = 0 for nonzero dual lattice vector p
    intro p hp_ne hp_int
    have hex_nz : ∃ r₀ : Fin j, (hp_int r₀).choose ≠ 0 := by
      by_contra hall; push Not at hall
      apply hp_ne
      have h0 : ∀ r : Fin j, ⟪b r, p⟫_ℝ = 0 := fun r => by
        rw [(hp_int r).choose_spec, hall r, Int.cast_zero]
      have hpp : ⟪p, p⟫_ℝ = 0 := by
        calc
          ⟪p, p⟫_ℝ = ⟪∑ r : Fin j, eL.symm p r • b r, p⟫_ℝ := by
            rw [← heL_apply, eL.apply_symm_apply]
          _ = ∑ r : Fin j, eL.symm p r * ⟪b r, p⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun r _ => real_inner_smul_left _ _ _
          _ = 0 := Finset.sum_eq_zero fun r _ => by rw [h0 r, mul_zero]
      exact inner_self_eq_zero.mp hpp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    have htoLp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin j)).symm
    have h1 := htoLp.integral_comp' (g := fun s : E j =>
      Complex.exp (((-2 * Real.pi * ⟪s, p⟫_ℝ : ℝ) : ℂ) * Complex.I) • (χ : E j → ℂ) s)
    rw [← h1]
    have hL_int := integral_comp_mulVecLin (basisMat b) hdet_ne
      (fun y : Fin j → ℝ =>
        Complex.exp (((-2 * Real.pi * ⟪WithLp.toLp 2 y, p⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (χ : E j → ℂ) (WithLp.toLp 2 y))
    have h2 : ∫ t : Fin j → ℝ,
        Complex.exp (((-2 * Real.pi * ⟪WithLp.toLp 2 (L t), p⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (χ : E j → ℂ) (WithLp.toLp 2 (L t)) =
        ∫ t : Fin j → ℝ, ∏ r : Fin j,
          (Complex.exp (((-2 * Real.pi * ((hp_int r).choose : ℝ) * t r : ℝ) : ℂ) * Complex.I) * (φ (t r) : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hLt : WithLp.toLp 2 (L t) = eL t := rfl
      rw [hLt]
      have hχt : (χ : E j → ℂ) (eL t) = ∏ r : Fin j, (φ (t r) : ℂ) := by
        change ∏ r : Fin j, (φ (eL_cont.symm (eL t) r) : ℂ) = _
        rw [show eL_cont.symm (eL t) = t from eL.symm_apply_apply t]
      rw [hχt, heL_apply, sum_inner]
      simp only [smul_eq_mul, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 2
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_left]
      have hmul : -2 * Real.pi * (t r * ⟪b r, p⟫_ℝ) = -2 * Real.pi * ((hp_int r).choose : ℝ) * t r :=
        (congrArg (fun x : ℝ => -2 * Real.pi * (t r * x)) (hp_int r).choose_spec).trans (by ring)
      rw [hmul]
    have hprod_int : ∫ t : Fin j → ℝ, ∏ r : Fin j,
        (Complex.exp (((-2 * Real.pi * ((hp_int r).choose : ℝ) * t r : ℝ) : ℂ) * Complex.I) * (φ (t r) : ℂ)) =
        ∏ r : Fin j, ∫ u : ℝ,
          (Complex.exp (((-2 * Real.pi * ((hp_int r).choose : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ u : ℂ)) := by
      change ∫ t : Fin j → ℝ, _ ∂(Measure.pi fun _ : Fin j => (volume : Measure ℝ)) = _
      exact integral_fintype_prod_eq_prod
        (f := fun (r : Fin j) (u : ℝ) =>
          Complex.exp (((-2 * Real.pi * ((hp_int r).choose : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ u : ℂ))
    rw [h2, hprod_int] at hL_int
    rcases hex_nz with ⟨r₀, hr₀⟩
    have hprod0 : (∏ r : Fin j, ∫ u : ℝ,
        Complex.exp (((-2 * Real.pi * ((hp_int r).choose : ℝ) * u : ℝ) : ℂ) * Complex.I) * (φ u : ℂ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [hφ_hat (hp_int r₀).choose, if_neg hr₀]
    rw [hprod0] at hL_int
    have hne : ((|(basisMat b).det⁻¹| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (inv_ne_zero hdet_ne))
    have : ((|(basisMat b).det⁻¹| : ℝ) : ℂ) *
        (∫ y : Fin j → ℝ, Complex.exp (((-2 * Real.pi * ⟪WithLp.toLp 2 y, p⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (χ : E j → ℂ) (WithLp.toLp 2 y)) = 0 := by
      simpa [Complex.real_smul] using hL_int.symm
    exact (mul_eq_zero.mp this).resolve_left hne

/-! ### 5. Simultaneous midpoint lifts and 3-point centroid identity -/

/-- Three-point centroid identity: if `x, y, z ∈ B_{D/2}(0)` then
`‖x - y‖² + ‖y - z‖² + ‖z - x‖² < 9 D² / 4`. -/
theorem three_point_sq_dist_lt {k : ℕ} {D : ℝ} (hD : 0 < D) {x y z : E k}
    (hx : ‖x‖ < D / 2) (hy : ‖y‖ < D / 2) (hz : ‖z‖ < D / 2) :
    ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - x‖ ^ 2 < 9 * D ^ 2 / 4 := by
  have hident : ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - x‖ ^ 2 =
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) - ‖x + y + z‖ ^ 2 := by
    have h1 := norm_sub_sq_real x y
    have h2 := norm_sub_sq_real y z
    have h3 := norm_sub_sq_real z x
    have h4 := norm_add_sq_real (x + y) z
    have h5 := norm_add_sq_real x y
    rw [inner_add_left] at h4
    linarith [real_inner_comm y z, real_inner_comm z x, real_inner_comm x y]
  have hx2 : ‖x‖ ^ 2 < (D / 2) ^ 2 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 < (D / 2) ^ 2 := by nlinarith [norm_nonneg y]
  have hz2 : ‖z‖ ^ 2 < (D / 2) ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [sq_nonneg ‖x + y + z‖]

/-- **Simultaneous midpoint lifts (Section 3):**
Given `s₁, s₂ ∈ E j` and a lattice `Λ` with covering radius `d`, if `s₁ - s₂ ∉ Λ` then there exist
`m₁, m₂ : Fin j → ℤ` such that `a₁ = s₁ - latShift b m₁` and `a₂ = s₂ - latShift b m₂` satisfy
`a₁ ≠ a₂`, `‖a₁ - a₂‖ ≤ d`, `‖a₁‖ ≤ 3 d / 2`, and `‖a₂‖ ≤ 3 d / 2`. -/
theorem simultaneous_midpoint_lifts {j : ℕ} {b : Fin j → E j} {d : ℝ}
    (hcov : ∀ s : E j, ∃ m : Fin j → ℤ, ‖s - latShift b m‖ ≤ d)
    (s₁ s₂ : E j) (hdiff : ∀ m : Fin j → ℤ, s₁ - s₂ ≠ latShift b m) :
    ∃ m₁ m₂ : Fin j → ℤ,
      let a₁ := s₁ - latShift b m₁
      let a₂ := s₂ - latShift b m₂
      a₁ ≠ a₂ ∧ ‖a₁ - a₂‖ ≤ d ∧ ‖a₁‖ ≤ 3 * d / 2 ∧ ‖a₂‖ ≤ 3 * d / 2 := by
  obtain ⟨u, hu⟩ := hcov (s₁ - s₂)
  let s₂' : E j := s₂ + latShift b u
  have h12 : ‖s₁ - s₂'‖ ≤ d := by
    have : s₁ - s₂' = s₁ - s₂ - latShift b u := by dsimp only [s₂']; abel
    rwa [this]
  obtain ⟨v, hv⟩ := hcov ((1 / 2 : ℝ) • (s₁ + s₂'))
  refine ⟨v, v - u, ?_, ?_, ?_, ?_⟩
  · intro heq
    apply hdiff u
    have hlat : latShift b (v - u) = latShift b v - latShift b u := by
      simp only [latShift, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hlat] at heq
    have : s₁ - s₂ = latShift b u := by
      have hsub : (s₁ - latShift b v) - (s₂ - (latShift b v - latShift b u)) = 0 :=
        sub_eq_zero.mpr heq
      exact eq_of_sub_eq_zero (by convert hsub using 1; abel)
    exact this
  · have hlat : latShift b (v - u) = latShift b v - latShift b u := by
      simp only [latShift, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    rw [show (s₁ - latShift b v) - (s₂ - latShift b (v - u)) = s₁ - s₂' by
      rw [hlat]; dsimp only [s₂']; abel]
    exact h12
  · have hdecomp : s₁ - latShift b v =
        ((1 / 2 : ℝ) • (s₁ + s₂') - latShift b v) + (1 / 2 : ℝ) • (s₁ - s₂') := by module
    rw [hdecomp]
    calc
      ‖((1 / 2 : ℝ) • (s₁ + s₂') - latShift b v) + (1 / 2 : ℝ) • (s₁ - s₂')‖
          ≤ ‖(1 / 2 : ℝ) • (s₁ + s₂') - latShift b v‖ + ‖(1 / 2 : ℝ) • (s₁ - s₂')‖ := norm_add_le _ _
      _ ≤ d + (1 / 2) * d := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
      _ = 3 * d / 2 := by ring
  · have hlat : latShift b (v - u) = latShift b v - latShift b u := by
      simp only [latShift, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    have hdecomp : s₂ - latShift b (v - u) =
        ((1 / 2 : ℝ) • (s₁ + s₂') - latShift b v) - (1 / 2 : ℝ) • (s₁ - s₂') := by
      rw [hlat]; dsimp only [s₂']; module
    rw [hdecomp]
    calc
      ‖((1 / 2 : ℝ) • (s₁ + s₂') - latShift b v) - (1 / 2 : ℝ) • (s₁ - s₂')‖
          ≤ ‖(1 / 2 : ℝ) • (s₁ + s₂') - latShift b v‖ + ‖(1 / 2 : ℝ) • (s₁ - s₂')‖ := norm_sub_le _ _
      _ ≤ d + (1 / 2) * d := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
      _ = 3 * d / 2 := by ring

/-! ### 6. Zero fiber `μ₀` and main fiber descent theorems -/

/-- Zero fiber `μ₀ : ConfigD k` consisting of sites of `X` whose `E j`-projection is `0`. -/
def zeroFiber {j k : ℕ} (hjk : j + k = 4) (X : Config) : ConfigD k where
  Site := {i : X.Site // (splitJK hjk (X.pos i)).1 = 0}
  pos i := (splitJK hjk (X.pos i.1)).2
  finite r := by
    refine ((X.finite r).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    intro i hi
    change ‖(splitJK hjk (X.pos i.1)).2‖ < r at hi
    change ‖X.pos i.1‖ < r
    have hsq : ‖X.pos i.1‖ ^ 2 = ‖(splitJK hjk (X.pos i.1)).2‖ ^ 2 := by
      have h1 := norm_sq_joinJK hjk (splitJK hjk (X.pos i.1)).1 (splitJK hjk (X.pos i.1)).2
      rw [joinJK_splitJK, i.2, norm_zero, zero_pow two_ne_zero, zero_add] at h1
      exact h1
    nlinarith [norm_nonneg (X.pos i.1), norm_nonneg (splitJK hjk (X.pos i.1)).2]

theorem zeroFiber_translationBounded {j k : ℕ} (hjk : j + k = 4) {X : Config}
    (hTB : X.TranslationBounded) : (zeroFiber hjk X).TranslationBounded := by
  have hmem_win : ∀ {n : ℕ} (Y : ConfigD n) (i : Y.Site) (r : ℝ), i ∈ Y.window r ↔ ‖Y.pos i‖ < r :=
    fun Y i r => Set.Finite.mem_toFinset (Y.finite r)
  rcases hTB with ⟨N, hN⟩
  refine ⟨N, fun w => ?_⟩
  let S := ((zeroFiber hjk X).translate w).window 1
  let T := (X.translate (joinJK hjk (0, w))).window 1
  have hinj : S.card ≤ T.card := by
    have hcard_img : (S.image (fun i : (zeroFiber hjk X).Site => i.1)).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    rw [← hcard_img]
    refine Finset.card_le_card fun i₀ hi₀ => ?_
    rcases Finset.mem_image.mp hi₀ with ⟨⟨i₀', hi₀'⟩, hmem, rfl⟩
    have hi : ‖(splitJK hjk (X.pos i₀')).2 + w‖ < 1 :=
      (hmem_win ((zeroFiber hjk X).translate w) ⟨i₀', hi₀'⟩ 1).mp hmem
    have hsq : ‖X.pos i₀' + joinJK hjk (0, w)‖ ^ 2 = ‖(splitJK hjk (X.pos i₀')).2 + w‖ ^ 2 := by
      have hx : X.pos i₀' = joinJK hjk (0, (splitJK hjk (X.pos i₀')).2) := by
        rw [← hi₀']; exact (joinJK_splitJK hjk (X.pos i₀')).symm
      conv_lhs => rw [hx, ← joinJK_add, zero_add]
      rw [norm_sq_joinJK, norm_zero, zero_pow two_ne_zero, zero_add]
    have hlt : ‖X.pos i₀' + joinJK hjk (0, w)‖ < 1 := by
      nlinarith only [hsq, hi, norm_nonneg (X.pos i₀' + joinJK hjk (0, w)),
        norm_nonneg ((splitJK hjk (X.pos i₀')).2 + w)]
    exact (hmem_win (X.translate (joinJK hjk (0, w))) i₀' 1).mpr hlt
  exact hinj.trans (hN (joinJK hjk (0, w)))

/-- Finiteness of `X.fourierSupport ∩ B_{4/3}(0)` for unit-gap annular-spaced `X`. -/
theorem finite_fourierSupport_ball_four_thirds {X : Config}
    (hGap : X.UnitGap) (hSp : AnnularSpaced X) :
    (X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3)).Finite := by
  have hcomp := isCompact_closedBall (0 : E4) (4 / 3)
  obtain ⟨C, _, hC_fin, hCcov⟩ := hcomp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := sigmaConst / 2))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (by unfold sigmaConst; positivity)))
  have hbdd : (X.fourierSupport ∩ unitAnnulus).Finite := by
    have hsub : (X.fourierSupport ∩ unitAnnulus) ⊆
        ⋃ x ∈ C, (X.fourierSupport ∩ unitAnnulus) ∩ Metric.ball x (sigmaConst / 2) := by
      intro ξ hξ
      have hmem : ξ ∈ Metric.closedBall (0 : E4) (4 / 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.2.le
      have h1 := hCcov hmem
      simp only [Set.mem_iUnion] at h1 ⊢
      rcases h1 with ⟨x, hxC, hxb⟩
      exact ⟨x, hxC, hξ, hxb⟩
    refine (hC_fin.biUnion fun x _ => ?_).subset hsub
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hne
    have hsep := hSp a ha.1 b hb.1 hne
    have hd1 : dist a x < sigmaConst / 2 := ha.2
    have hd2 : dist b x < sigmaConst / 2 := hb.2
    linarith [dist_triangle_right a b x]
  have hsub0 : X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3) ⊆
      insert 0 (X.fourierSupport ∩ unitAnnulus) := by
    intro ξ hξ
    by_cases h0ξ : ξ = 0
    · exact Set.mem_insert_iff.mpr (Or.inl h0ξ)
    · right
      refine ⟨hξ.1, ?_, by simpa [Metric.mem_ball, dist_zero_right] using hξ.2⟩
      by_contra hlt; push Not at hlt
      exact ConfigD.notMem_fourierSupport_of_gap hGap h0ξ hlt hξ.1
  exact (hbdd.insert 0).subset hsub0

set_option maxHeartbeats 400000 in
/-- Helper: evaluate `∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i)` when every hit of `X.fourierSupport` on
`tsupport (χ ⊗ g)` lies in a single coset `(s₀ + Λ) × {w₀}` with `‖(s₀, w₀)‖ < 4/3`. -/
theorem fiber_coset_eval {j k : ℕ} (hjk : j + k = 4)
    {X : Config} (hTB : X.TranslationBounded)
    (b : Fin j → E j) (hb : LinearIndependent ℝ b)
    (hlat_int : ∀ m : Fin j → ℤ, ∀ i : X.Site, ∃ l : ℤ, ⟪joinJK hjk (latShift b m, 0), X.pos i⟫_ℝ = (l : ℝ))
    (χ : 𝓢(E j, ℂ)) (hχ_comp : HasCompactSupport (χ : E j → ℂ))
    (hχ_pou : ∀ s : E j, ∑' m : Fin j → ℤ, χ (s + latShift b m) = 1)
    (FX : Finset E4) (cX : E4 → ℂ)
    (hcX_out : ∀ v, v ∉ FX → cX v = 0)
    (hX_exp : ∀ f : 𝓢(E4, ℂ), HasCompactSupport (f : E4 → ℂ) →
      tsupport (f : E4 → ℂ) ⊆ Metric.ball (0 : E4) (4 / 3) →
      ∑' i : X.Site, (𝓕 f) (X.pos i) = ∑ v ∈ FX, cX v * f v)
    (s₀ : E j) (w₀ : E k) (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ))
    (hnorm_lt : ‖joinJK hjk (s₀, w₀)‖ < 4 / 3)
    (hhits : ∀ ξ ∈ tsupport (tensorSchwartz hjk χ hχ_comp g hg_comp : E4 → ℂ),
      ξ ∈ X.fourierSupport → ∃ m : Fin j → ℤ, ξ = joinJK hjk (s₀ + latShift b m, w₀)) :
    ∑' i : X.Site, (𝓕 (tensorSchwartz hjk χ hχ_comp g hg_comp)) (X.pos i) =
      cX (joinJK hjk (s₀, w₀)) * g w₀ := by
  let f := tensorSchwartz hjk χ hχ_comp g hg_comp
  have hf_comp := tensorSchwartz_hasCompactSupport hjk χ hχ_comp g hg_comp
  let hits_m : Set (Fin j → ℤ) := {m | joinJK hjk (s₀ + latShift b m, w₀) ∈ tsupport (f : E4 → ℂ)}
  have hhits_fin : hits_m.Finite := by
    obtain ⟨R, hR⟩ := hf_comp.isBounded.subset_closedBall (0 : E4)
    let eL : (Fin j → ℝ) ≃L[ℝ] E j := (basisMatEquiv b hb).toContinuousLinearEquiv
    have heL_shift : ∀ m : Fin j → ℤ, eL (fun r => (m r : ℝ)) = latShift b m := fun m => by
      change basisMatEquiv b hb (fun r => (m r : ℝ)) = latShift b m
      rw [basisMatEquiv_apply]; rfl
    obtain ⟨M, hM⟩ := exists_nat_gt (‖eL.symm.toContinuousLinearMap‖ * (max R 0 + ‖s₀‖))
    let B : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j => Finset.Icc (-(M : ℤ)) (M : ℤ)
    refine B.finite_toSet.subset fun m hm => ?_
    have hmemR : ‖joinJK hjk (s₀ + latShift b m, w₀)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
    have hsnorm : ‖s₀ + latShift b m‖ ≤ R := by
      have hsq := norm_sq_joinJK hjk (s₀ + latShift b m) w₀
      nlinarith [norm_nonneg (s₀ + latShift b m), norm_nonneg w₀, norm_nonneg (joinJK hjk (s₀ + latShift b m, w₀))]
    have hlnorm : ‖latShift b m‖ ≤ max R 0 + ‖s₀‖ := by
      have htri : ‖latShift b m‖ ≤ ‖s₀ + latShift b m‖ + ‖s₀‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (s₀ + latShift b m) s₀
      linarith [le_max_left R 0]
    have hmnorm : ‖(fun r : Fin j => (m r : ℝ))‖ ≤ (M : ℝ) := by
      calc
        ‖(fun r : Fin j => (m r : ℝ))‖ = ‖eL.symm.toContinuousLinearMap (latShift b m)‖ := by
          change _ = ‖eL.symm (latShift b m)‖
          rw [← heL_shift m, eL.symm_apply_apply]
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖latShift b m‖ := eL.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖eL.symm.toContinuousLinearMap‖ * (max R 0 + ‖s₀‖) := mul_le_mul_of_nonneg_left hlnorm (norm_nonneg _)
        _ ≤ (M : ℝ) := hM.le
    refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
    have hr : |(m r : ℝ)| ≤ (M : ℝ) := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (fun r : Fin j => (m r : ℝ)) r).trans hmnorm
    exact ⟨(Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hr).1),
           (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hr).2)⟩
  let Mset : Finset (Fin j → ℤ) := hhits_fin.toFinset
  have hlat_inj : Function.Injective (latShift b) := by
    intro m₁ m₂ heq
    have hsub : ∑ r : Fin j, ((m₁ r - m₂ r : ℤ) : ℝ) • b r = 0 := by
      push_cast; simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
    have h0r := Fintype.linearIndependent_iff.mp hb (fun r => ((m₁ r - m₂ r : ℤ) : ℝ)) hsub
    ext r
    have := Int.cast_eq_zero.mp (h0r r)
    omega
  have hex_ρ : ∃ ρ > 0, ‖joinJK hjk (s₀, w₀)‖ + ρ < 4 / 3 ∧
      (∀ v ∈ FX, v ≠ joinJK hjk (s₀, w₀) → ρ ≤ dist v (joinJK hjk (s₀, w₀))) ∧
      (∀ m₁ ∈ Mset, ∀ m₂ ∈ Mset, m₁ ≠ m₂ → 2 * ρ ≤ dist (latShift b m₁) (latShift b m₂)) := by
    let S_sep : Finset ℝ := (Mset.offDiag).image fun p => dist (latShift b p.1) (latShift b p.2) / 3
    let S_fx : Finset ℝ := (FX.erase (joinJK hjk (s₀, w₀))).image fun v => dist v (joinJK hjk (s₀, w₀)) / 2
    let S_all : Finset ℝ := insert ((4 / 3 - ‖joinJK hjk (s₀, w₀)‖) / 2) (S_sep ∪ S_fx)
    have hSall_ne : S_all.Nonempty := ⟨(4 / 3 - ‖joinJK hjk (s₀, w₀)‖) / 2, Finset.mem_insert_self _ _⟩
    let ρ := S_all.min' hSall_ne
    have hρ_le : ∀ a ∈ S_all, ρ ≤ a := fun a ha => Finset.min'_le S_all a ha
    have hρ_pos : 0 < ρ := by
      refine (Finset.lt_min'_iff S_all hSall_ne).mpr fun a ha => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · linarith only [hnorm_lt]
      · rcases Finset.mem_union.mp ha' with ha1 | ha2
        · rcases Finset.mem_image.mp ha1 with ⟨p, hp, rfl⟩
          have hne : latShift b p.1 ≠ latShift b p.2 := fun h => (Finset.mem_offDiag.mp hp).2.2 (hlat_inj h)
          linarith only [dist_pos.mpr hne]
        · rcases Finset.mem_image.mp ha2 with ⟨v, hv, rfl⟩
          linarith only [dist_pos.mpr (Finset.ne_of_mem_erase hv)]
    refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
    · have hle : ρ ≤ (4 / 3 - ‖joinJK hjk (s₀, w₀)‖) / 2 := hρ_le _ (Finset.mem_insert_self _ _)
      linarith only [hle, hnorm_lt]
    · intro v hvF hvne
      have hle : ρ ≤ dist v (joinJK hjk (s₀, w₀)) / 2 :=
        hρ_le _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvne, hvF⟩, rfl⟩)))
      linarith only [hle, dist_nonneg (x := v) (y := joinJK hjk (s₀, w₀))]
    · intro m₁ hm₁ m₂ hm₂ hne
      have hle : ρ ≤ dist (latShift b m₁) (latShift b m₂) / 3 :=
        hρ_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_offDiag.mpr ⟨hm₁, hm₂, hne⟩, rfl⟩)))
      linarith only [hle, dist_nonneg (x := latShift b m₁) (y := latShift b m₂)]
  obtain ⟨ρ, hρ_pos, hρ_ball, hρ_fx, hρ_sep⟩ := hex_ρ
  obtain ⟨η, hη_one, hη_supp⟩ : ∃ η : (Fin j → ℤ) → 𝓢(E4, ℂ),
      (∀ m ζ, dist ζ (joinJK hjk (s₀ + latShift b m, w₀)) ≤ ρ / 4 → η m ζ = 1) ∧
      (∀ m, tsupport (η m : E4 → ℂ) ⊆ Metric.ball (joinJK hjk (s₀ + latShift b m, w₀)) (ρ / 2)) :=
    ⟨fun m => bumpAt (joinJK hjk (s₀ + latShift b m, w₀)) (r₁ := ρ / 4) (r₂ := ρ / 2) (by linarith) (by linarith),
     fun m ζ hζ => bumpAt_eq_one _ _ _ hζ,
     fun m => bumpAt_tsupport_subset _ (by linarith) (by linarith)⟩
  let rem : 𝓢(E4, ℂ) := f - ∑ m ∈ Mset, mulSchwartz (η m) f
  have hrem0 : ∑' i : X.Site, (𝓕 rem) (X.pos i) = 0 := by
    apply tsum_fourier_eq_zero_of_disjoint_support hTB rem
    · refine hf_comp.sub ?_
      have hsum_eq : (⇑(∑ m ∈ Mset, mulSchwartz (η m) f) : E4 → ℂ) =
          ∑ m ∈ Mset, (⇑(mulSchwartz (η m) f) : E4 → ℂ) := by
        funext ξ; simp [sum_apply]
      rw [hsum_eq]
      exact HasCompactSupport.finset_sum fun m _ =>
        IsCompact.of_isClosed_subset hf_comp (isClosed_tsupport _) (tsupport_mulSchwartz_subset_right (η m) f)
    · rw [Set.disjoint_left]
      intro ξ hξ hξS
      have hξf : ξ ∈ tsupport (f : E4 → ℂ) := by
        have h1 : tsupport (rem : E4 → ℂ) ⊆ tsupport (f : E4 → ℂ) ∪
            tsupport ((∑ m ∈ Mset, mulSchwartz (η m) f : 𝓢(E4, ℂ)) : E4 → ℂ) := tsupport_sub _ _
        rcases h1 hξ with ha | hb
        · exact ha
        · refine closure_minimal (fun ζ hζ => ?_) (isClosed_tsupport _) hb
          simp only [Function.mem_support, ne_eq, sum_apply] at hζ
          by_contra hfζ
          apply hζ; apply Finset.sum_eq_zero; intro m _
          rw [mulSchwartz_apply, image_eq_zero_of_notMem_tsupport hfζ, mul_zero]
      obtain ⟨m, rfl⟩ := hhits ξ hξf hξS
      have hmM : m ∈ Mset := hhits_fin.mem_toFinset.mpr hξf
      have hnbhd : Metric.ball (joinJK hjk (s₀ + latShift b m, w₀)) (ρ / 4) ⊆
          (Function.support (rem : E4 → ℂ))ᶜ := by
        intro ζ hζ
        simp only [Set.mem_compl_iff, Function.mem_support, not_not]
        change f ζ - (∑ m' ∈ Mset, mulSchwartz (η m') f) ζ = 0
        rw [sum_apply]
        have hsum_eq : ∑ m' ∈ Mset, mulSchwartz (η m') f ζ = f ζ := by
          rw [Finset.sum_eq_single m]
          · rw [mulSchwartz_apply, hη_one m ζ (le_of_lt (by simpa [Metric.mem_ball] using hζ)), one_mul]
          · intro m' hm' hne
            rw [mulSchwartz_apply]
            have hnot : ζ ∉ tsupport (η m' : E4 → ℂ) := by
              intro hmem
              have hb1 := hη_supp m' hmem
              rw [Metric.mem_ball] at hζ hb1
              have hd : dist (joinJK hjk (s₀ + latShift b m, w₀)) (joinJK hjk (s₀ + latShift b m', w₀)) =
                  dist (latShift b m) (latShift b m') := by
                rw [dist_eq_norm, dist_eq_norm, ← joinJK_sub]
                have hsq : ‖joinJK hjk ((s₀ + latShift b m) - (s₀ + latShift b m'), w₀ - w₀)‖ ^ 2 =
                    ‖latShift b m - latShift b m'‖ ^ 2 := by
                  rw [norm_sq_joinJK, sub_self, norm_zero, zero_pow two_ne_zero, add_zero, add_sub_add_left_eq_sub]
                nlinarith [norm_nonneg (joinJK hjk ((s₀ + latShift b m) - (s₀ + latShift b m'), w₀ - w₀)),
                  norm_nonneg (latShift b m - latShift b m')]
              have hsep := hρ_sep m hmM m' hm' hne.symm
              linarith [dist_triangle_left (joinJK hjk (s₀ + latShift b m, w₀))
                (joinJK hjk (s₀ + latShift b m', w₀)) ζ]
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
          · intro hno; exact absurd hmM hno
        rw [hsum_eq, sub_self]
      have hnot : joinJK hjk (s₀ + latShift b m, w₀) ∉ tsupport (rem : E4 → ℂ) := by
        rw [tsupport, _root_.mem_closure_iff]; push Not
        exact ⟨Metric.ball _ (ρ / 4), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
          Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun ζ hζ hs => hnbhd hζ hs)⟩
      exact hnot hξ
  have hlin : ∑' i : X.Site, (𝓕 f) (X.pos i) =
      ∑ m ∈ Mset, ∑' i : X.Site, (𝓕 (mulSchwartz (η m) f)) (X.pos i) := by
    have h1 : ∀ i : X.Site, (𝓕 rem) (X.pos i) =
        (𝓕 f) (X.pos i) - ∑ m ∈ Mset, (𝓕 (mulSchwartz (η m) f)) (X.pos i) := by
      intro i
      dsimp only [rem]
      rw [sub_eq_add_neg, FourierAdd.fourier_add,
        show (-(∑ m ∈ Mset, mulSchwartz (η m) f) : 𝓢(E4, ℂ)) =
          (-1 : ℂ) • (∑ m ∈ Mset, mulSchwartz (η m) f) by ext ζ; simp,
        FourierSMul.fourier_smul]
      have hfs : 𝓕 (∑ m ∈ Mset, mulSchwartz (η m) f) = ∑ m ∈ Mset, 𝓕 (mulSchwartz (η m) f) :=
        map_sum (SchwartzMap.fourierTransformCLM ℂ) _ Mset
      rw [hfs]; simp [sub_eq_add_neg]
    simp_rw [h1] at hrem0
    have hss : Summable (fun i : X.Site => ∑ m ∈ Mset, (𝓕 (mulSchwartz (η m) f)) (X.pos i)) :=
      summable_sum fun m _ => hTB.summable_schwartz (𝓕 (mulSchwartz (η m) f))
    rw [(hTB.summable_schwartz (𝓕 f)).tsum_sub hss,
      Summable.tsum_finsetSum fun m _ => hTB.summable_schwartz (𝓕 (mulSchwartz (η m) f))] at hrem0
    exact sub_eq_zero.mp hrem0
  rw [hlin]
  have hterm_m : ∀ m ∈ Mset,
      ∑' i : X.Site, (𝓕 (mulSchwartz (η m) f)) (X.pos i) =
        cX (joinJK hjk (s₀, w₀)) * (χ (s₀ + latShift b m) * g w₀) := by
    intro m _
    let um : E4 := joinJK hjk (latShift b m, 0)
    let fm : 𝓢(E4, ℂ) := (mulSchwartz (η m) f).compSubConstCLM ℂ (-um)
    have hshift_eq : ∑' i : X.Site, (𝓕 (mulSchwartz (η m) f)) (X.pos i) =
        ∑' i : X.Site, (𝓕 fm) (X.pos i) := by
      have hneg : ∀ i : X.Site, ∃ l : ℤ, ⟪-um, X.pos i⟫_ℝ = (l : ℝ) := fun i => by
        rcases hlat_int m i with ⟨l, hl⟩
        exact ⟨-l, by rw [inner_neg_left, hl]; push_cast; ring⟩
      exact (tsum_fourier_compSubConst_of_int hneg _).symm
    rw [hshift_eq]
    have hfm_ball : tsupport (fm : E4 → ℂ) ⊆ Metric.ball (joinJK hjk (s₀, w₀)) ρ := by
      refine (closure_minimal (fun ζ hζ => ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith : ρ / 2 < ρ))
      simp only [Function.mem_support, ne_eq] at hζ
      have hmem : ζ - -um ∈ Metric.ball (joinJK hjk (s₀ + latShift b m, w₀)) (ρ / 2) :=
        hη_supp m (tsupport_mulSchwartz_subset_left _ _ (subset_closure hζ))
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : (ζ + um) - joinJK hjk (s₀ + latShift b m, w₀) = ζ - joinJK hjk (s₀, w₀) := by
        dsimp only [um]
        rw [show joinJK hjk (s₀ + latShift b m, w₀) = joinJK hjk (s₀, w₀) + joinJK hjk (latShift b m, 0) by
          rw [← joinJK_add, add_zero]]
        abel
      rw [heq] at hmem; exact hmem.le
    have hfm_supp : tsupport (fm : E4 → ℂ) ⊆ Metric.ball (0 : E4) (4 / 3) := by
      intro ζ hζ
      have hb1 := hfm_ball hζ
      rw [Metric.mem_ball, dist_eq_norm] at hb1
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖ζ‖ ≤ ‖ζ - joinJK hjk (s₀, w₀)‖ + ‖joinJK hjk (s₀, w₀)‖ := by
        simpa [sub_add_cancel] using norm_add_le (ζ - joinJK hjk (s₀, w₀)) (joinJK hjk (s₀, w₀))
      linarith
    have hfm_comp : HasCompactSupport (fm : E4 → ℂ) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 (4 / 3)) (isClosed_tsupport _)
        (hfm_supp.trans Metric.ball_subset_closedBall)
    rw [hX_exp fm hfm_comp hfm_supp]
    have hsum_single : ∑ v ∈ FX, cX v * fm v = cX (joinJK hjk (s₀, w₀)) * fm (joinJK hjk (s₀, w₀)) := by
      by_cases hmem : joinJK hjk (s₀, w₀) ∈ FX
      · rw [Finset.sum_eq_single (joinJK hjk (s₀, w₀))]
        · intro v hvF hvne
          have hnot : v ∉ tsupport (fm : E4 → ℂ) := fun hm => by
            have hlt : dist v (joinJK hjk (s₀, w₀)) < ρ := hfm_ball hm
            linarith [hρ_fx v hvF hvne]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        · intro hno; exact absurd hmem hno
      · rw [hcX_out _ hmem, zero_mul]
        refine Finset.sum_eq_zero fun v hvF => ?_
        have hvne : v ≠ joinJK hjk (s₀, w₀) := fun heq => hmem (heq ▸ hvF)
        have hnot : v ∉ tsupport (fm : E4 → ℂ) := fun hm => by
          have hlt : dist v (joinJK hjk (s₀, w₀)) < ρ := hfm_ball hm
          linarith [hρ_fx v hvF hvne]
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [hsum_single]
    have hfm_val : fm (joinJK hjk (s₀, w₀)) = χ (s₀ + latShift b m) * g w₀ := by
      change (mulSchwartz (η m) f) (joinJK hjk (s₀, w₀) - -um) = _
      rw [sub_neg_eq_add, show joinJK hjk (s₀, w₀) + um = joinJK hjk (s₀ + latShift b m, w₀) by
        dsimp only [um]; rw [← joinJK_add, add_zero],
        mulSchwartz_apply, hη_one m _ (by simp; linarith), one_mul, tensorSchwartz_apply]
    rw [hfm_val]
  rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_pou : ∑ m ∈ Mset, χ (s₀ + latShift b m) * g w₀ = g w₀ := by
    rw [← Finset.sum_mul]
    have htsum_eq : ∑ m ∈ Mset, χ (s₀ + latShift b m) * g w₀ =
        ∑' m : Fin j → ℤ, χ (s₀ + latShift b m) * g w₀ := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : joinJK hjk (s₀ + latShift b m, w₀) ∉ tsupport (f : E4 → ℂ) := by
        intro hmem; exact hm (hhits_fin.mem_toFinset.mpr hmem)
      have hf0 := image_eq_zero_of_notMem_tsupport hnot
      simpa [f, tensorSchwartz_apply] using hf0
    rw [Finset.sum_mul, htsum_eq, tsum_mul_right, hχ_pou s₀, one_mul]
  rw [Finset.sum_mul, hsum_pou]

set_option maxHeartbeats 400000 in
/-- **Section 3 Fiber Descent Step (`fiber_descent_step`):**
Under conditions (1) and (2) and `1/(2δ) < |B_{D/2}^k(0)|`, there exists a new saturated frequency
`joinJK (s, w) ∈ X.fourierSupport` with `‖s‖ ≤ d` and `0 < ‖w‖ < D`. -/
theorem fiber_descent_step {j k : ℕ} (hjk : j + k = 4)
    {X : Config} (hTB : X.TranslationBounded) (hGap : X.UnitGap) (hSp : AnnularSpaced X)
    (h0 : ∃ i₀ : X.Site, X.pos i₀ = 0)
    (b : Fin j → E j) (hb : LinearIndependent ℝ b)
    (hb_sat : ∀ r : Fin j, X.Saturated (joinJK hjk (b r, 0)))
    {d D H : ℝ} (hd_pos : 0 < d) (hd_lt : d < sigmaConst)
    (hcov : ∀ s : E j, ∃ m : Fin j → ℤ, ‖s - latShift b m‖ ≤ d)
    (hD_pos : 0 < D) (hcond1 : D ^ 2 + 9 * d ^ 2 / 4 < 16 / 9)
    (hcond2 : 9 * D ^ 2 / 4 < 2 + sigmaConst ^ 2 - H)
    (hH : ∀ s₁ s₂ : E j, ∃ m₁ m₂ m₃ : Fin j → ℤ,
      ‖s₁ - latShift b m₁‖ ^ 2 + ‖s₂ - latShift b m₂‖ ^ 2 + ‖s₁ - s₂ - latShift b m₃‖ ^ 2 ≤ H)
    (hvol : 1 / (2 * |(basisMat b).det|) < volume.real (Metric.ball (0 : E k) (D / 2))) :
    ∃ (s : E j) (w : E k),
      ‖s‖ ≤ d ∧ 0 < ‖w‖ ∧ ‖w‖ < D ∧
      joinJK hjk (s, w) ∈ X.fourierSupport ∧ X.Saturated (joinJK hjk (s, w)) := by
  let δ : ℝ := |(basisMat b).det|
  have hdet_ne : (basisMat b).det ≠ 0 := basisMat_det_ne_zero b hb
  have hδ_pos : 0 < δ := abs_pos.mpr hdet_ne
  let q : ℝ := 1 / (2 * δ)
  have hq_pos : 0 < q := by positivity
  have hd_lt1 : d < 1 := hd_lt.trans (by
    unfold sigmaConst
    have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith)
  let r_gap : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r_gap := Real.sqrt_pos.mpr (by nlinarith)
  -- Every site X.pos i = joinJK (p, y) has ⟪b r, p⟫ ∈ ℤ
  have hsite_int : ∀ i : X.Site, ∀ r : Fin j,
      ∃ m : ℤ, ⟪b r, (splitJK hjk (X.pos i)).1⟫_ℝ = (m : ℝ) := by
    intro i r
    obtain ⟨m, hm⟩ := saturated_inner_int h0 (hb_sat r) i
    refine ⟨m, ?_⟩
    have hx : X.pos i = joinJK hjk ((splitJK hjk (X.pos i)).1, (splitJK hjk (X.pos i)).2) :=
      (joinJK_splitJK hjk (X.pos i)).symm
    rw [hx, inner_joinJK, inner_zero_left, add_zero] at hm
    exact hm
  -- Every lattice vector joinJK (latShift b m, 0) is a period of X̂
  have hlat_int : ∀ m : Fin j → ℤ, ∀ i : X.Site,
      ∃ l : ℤ, ⟪joinJK hjk (latShift b m, 0), X.pos i⟫_ℝ = (l : ℝ) := by
    intro m i
    let ι : E j →ₗ[ℝ] E4 :=
      { toFun := fun s => joinJK hjk (s, 0)
        map_add' := fun s₁ s₂ => by rw [← joinJK_add, add_zero]
        map_smul' := fun c s => by simp [← joinJK_smul] }
    have heq : joinJK hjk (latShift b m, 0) = ∑ r : Fin j, (m r : ℝ) • joinJK hjk (b r, 0) := by
      change ι (∑ r : Fin j, (m r : ℝ) • b r) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => map_smul ι (m r : ℝ) (b r)
    rw [heq]
    exact lattice_comb_inner_int h0 hb_sat m i
  have hper_supp : ∀ (s : E j) (w : E k) (m : Fin j → ℤ),
      joinJK hjk (s + latShift b m, w) ∈ X.fourierSupport ↔ joinJK hjk (s, w) ∈ X.fourierSupport := by
    intro s w m
    rw [show joinJK hjk (s + latShift b m, w) = joinJK hjk (s, w) + joinJK hjk (latShift b m, 0) by
      rw [← joinJK_add, add_zero]]
    exact fourierSupport_add_of_int (hlat_int m) (joinJK hjk (s, w))
  -- Smooth lattice partition of unity χ on E j
  obtain ⟨χ, hχ_comp, hχ_pou, hχ_hat0, hχ_hat_nz⟩ := exists_lattice_smooth_pou b hb
  let μ₀ := zeroFiber hjk X
  have hμ₀_TB : μ₀.TranslationBounded := zeroFiber_translationBounded hjk hTB
  -- Key projection identity: for EVERY compactly supported g : 𝓢(E k, ℂ),
  -- ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) = (δ⁻¹ : ℂ) * ∑' i : X.Site, (𝓕 (tensor χ g)) (X.pos i)!
  have hproj_eq : ∀ (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)),
      ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) =
        ((δ⁻¹ : ℝ) : ℂ) * ∑' i : X.Site, (𝓕 (tensorSchwartz hjk χ hχ_comp g hg_comp)) (X.pos i) := by
    intro g hg_comp
    let f := tensorSchwartz hjk χ hχ_comp g hg_comp
    have hterm : ∀ i : X.Site,
        ((δ⁻¹ : ℝ) : ℂ) * (𝓕 f) (X.pos i) =
          if (splitJK hjk (X.pos i)).1 = 0 then (𝓕 g) (splitJK hjk (X.pos i)).2 else 0 := by
      intro i
      have hx : X.pos i = joinJK hjk ((splitJK hjk (X.pos i)).1, (splitJK hjk (X.pos i)).2) :=
        (joinJK_splitJK hjk (X.pos i)).symm
      conv_lhs => rw [hx, fourier_tensorSchwartz]
      by_cases hp : (splitJK hjk (X.pos i)).1 = 0
      · rw [if_pos hp, hp, hχ_hat0, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hδ_pos.ne', Complex.ofReal_one, one_mul]
      · rw [if_neg hp, hχ_hat_nz _ hp (hsite_int i), zero_mul, mul_zero]
    rw [← tsum_mul_left]
    change ∑' i : ↑{i : X.Site | (splitJK hjk (X.pos i)).1 = 0}, (𝓕 g) (splitJK hjk (X.pos i.1)).2 =
      ∑' i : X.Site, ((δ⁻¹ : ℝ) : ℂ) * (𝓕 f) (X.pos i)
    simp_rw [hterm]
    refine Eq.trans (tsum_subtype {i : X.Site | (splitJK hjk (X.pos i)).1 = 0}
      (fun i : X.Site => (𝓕 g) (splitJK hjk (X.pos i)).2)) (tsum_congr fun i => ?_)
    by_cases hp : (splitJK hjk (X.pos i)).1 = 0
    · rw [if_pos hp, Set.indicator_of_mem hp]
    · rw [if_neg hp, Set.indicator_of_notMem hp]
  -- Step A: Every w ∈ μ₀.fourierSupport has a lift (s, w) ∈ X.fourierSupport with ‖s‖ ≤ d!
  have hlift : ∀ w ∈ μ₀.fourierSupport,
      ∃ s : E j, ‖s‖ ≤ d ∧ joinJK hjk (s, w) ∈ X.fourierSupport := by
    intro w hw
    have hex_s : ∃ s ∈ tsupport (χ : E j → ℂ), joinJK hjk (s, w) ∈ X.fourierSupport := by
      by_contra hnone; push Not at hnone
      -- For every s ∈ tsupport χ, pick an open ball around (s, w) disjoint from X.fourierSupport
      have hloc : ∀ s ∈ tsupport (χ : E j → ℂ),
          ∃ ε > 0, Disjoint (Metric.ball (joinJK hjk (s, w)) ε) X.fourierSupport := by
        intro s hs
        have hnot := hnone s hs
        -- X.fourierSupport is closed (complement of open vanishing region)
        have hopen : ∃ U : Set E4, IsOpen U ∧ joinJK hjk (s, w) ∈ U ∧ Disjoint U X.fourierSupport := by
          simp only [ConfigD.fourierSupport, Set.mem_ofPred_eq, not_forall] at hnot
          rcases hnot with ⟨U, hU, hmem, hvan⟩
          push Not at hvan
          refine ⟨U, hU, hmem, Set.disjoint_left.mpr fun ξ hξU hξS => ?_⟩
          rcases hξS U hU hξU with ⟨f, hfc, hfs, hne⟩
          exact hne (hvan f hfc hfs)
        rcases hopen with ⟨U, hU, hmem, hdisj⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hmem
        exact ⟨ε, hε, Disjoint.mono_left hball hdisj⟩
      let cov : (s : tsupport (χ : E j → ℂ)) → Set (E j) :=
        fun s => Metric.ball s.1 ((hloc s.1 s.2).choose / 2)
      obtain ⟨S, hScov⟩ := hχ_comp.elim_finite_subcover cov (fun _ => Metric.isOpen_ball) (fun s hs =>
        Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (by linarith [(hloc s hs).choose_spec.1])⟩)
      let ε₀ : ℝ := if hne : S.Nonempty then S.inf' hne (fun s => (hloc s.1 s.2).choose / 2) else 1
      have hε₀_pos : 0 < ε₀ := by
        dsimp only [ε₀]
        split_ifs with hne
        · rw [Finset.lt_inf'_iff]; intro s _; linarith [(hloc s.1 s.2).choose_spec.1]
        · norm_num
      obtain ⟨g, hgc, hgs, hgne⟩ := hw (Metric.ball w ε₀) Metric.isOpen_ball (Metric.mem_ball_self hε₀_pos)
      apply hgne
      rw [hproj_eq g hgc]
      have hzero : ∑' i : X.Site, (𝓕 (tensorSchwartz hjk χ hχ_comp g hgc)) (X.pos i) = 0 := by
        apply tsum_fourier_eq_zero_of_disjoint_support hTB
          (tensorSchwartz hjk χ hχ_comp g hgc)
          (tensorSchwartz_hasCompactSupport hjk χ hχ_comp g hgc)
        rw [Set.disjoint_left]
        intro ξ hξ hξS
        have hmem := tensorSchwartz_tsupport_subset hjk χ hχ_comp g hgc hξ
        rcases hmem with ⟨hs_mem, hw_mem⟩
        have hw_ball : (splitJK hjk ξ).2 ∈ Metric.ball w ε₀ := hgs hw_mem
        have hsc := hScov hs_mem
        simp only [Set.mem_iUnion] at hsc
        rcases hsc with ⟨s, hsS, hs_ball⟩
        have hε_le : ε₀ ≤ (hloc s.1 s.2).choose / 2 := by
          dsimp only [ε₀]
          rw [dif_pos ⟨s, hsS⟩]
          exact Finset.inf'_le _ hsS
        have hdist : dist ξ (joinJK hjk (s.1, w)) < (hloc s.1 s.2).choose := by
          have hξ_eq : ξ = joinJK hjk ((splitJK hjk ξ).1, (splitJK hjk ξ).2) := (joinJK_splitJK hjk ξ).symm
          rw [dist_eq_norm, hξ_eq, ← joinJK_sub]
          have hsq : ‖joinJK hjk ((splitJK hjk ξ).1 - s.1, (splitJK hjk ξ).2 - w)‖ ^ 2 =
              ‖(splitJK hjk ξ).1 - s.1‖ ^ 2 + ‖(splitJK hjk ξ).2 - w‖ ^ 2 := norm_sq_joinJK _ _ _
          have h1 : ‖(splitJK hjk ξ).1 - s.1‖ < (hloc s.1 s.2).choose / 2 := by
            simpa [cov, Metric.mem_ball, dist_eq_norm] using hs_ball
          have h2 : ‖(splitJK hjk ξ).2 - w‖ < (hloc s.1 s.2).choose / 2 := by
            have : ‖(splitJK hjk ξ).2 - w‖ < ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
            linarith
          have hsq_lt : ‖joinJK hjk ((splitJK hjk ξ).1 - s.1, (splitJK hjk ξ).2 - w)‖ ^ 2 <
              ((hloc s.1 s.2).choose) ^ 2 := by
            rw [hsq]
            nlinarith [norm_nonneg ((splitJK hjk ξ).1 - s.1), norm_nonneg ((splitJK hjk ξ).2 - w),
              (hloc s.1 s.2).choose_spec.1]
          nlinarith [norm_nonneg (joinJK hjk ((splitJK hjk ξ).1 - s.1, (splitJK hjk ξ).2 - w)),
            (hloc s.1 s.2).choose_spec.1]
        exact Set.disjoint_left.mp (hloc s.1 s.2).choose_spec.2 hdist hξS
      rw [hzero, mul_zero]
    rcases hex_s with ⟨s₀, _, hs₀⟩
    obtain ⟨m, hm⟩ := hcov s₀
    refine ⟨s₀ - latShift b m, hm, ?_⟩
    have hneg : latShift b (-m) = -latShift b m := by
      simp [latShift, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg, ← hneg]
    exact (hper_supp s₀ w (-m)).mpr hs₀
  -- Step B: Global finite delta expansion of X on B_{4/3}(0)!
  have hX_fin : (X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3)).Finite :=
    finite_fourierSupport_ball_four_thirds hGap hSp
  let FX : Finset E4 := hX_fin.toFinset
  have hFX : (FX : Set E4) = X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3) := hX_fin.coe_toFinset
  obtain ⟨cX, _, hcX_out, h0FX, hcX0, _, hX_exp, _, _, _, _, hX_sat⟩ :=
    finite_ball_delta_expansion (by norm_num : (0 : ℝ) < 1 / 2) one_pos (by norm_num : (0 : ℝ) < 4 / 3)
      hTB hGap FX hFX
  have hcoset_eval : ∀ (s₀ : E j) (w₀ : E k) (g : 𝓢(E k, ℂ)) (hg_comp : HasCompactSupport (g : E k → ℂ)),
      ‖joinJK hjk (s₀, w₀)‖ < 4 / 3 →
      (∀ ξ ∈ tsupport (tensorSchwartz hjk χ hχ_comp g hg_comp : E4 → ℂ),
        ξ ∈ X.fourierSupport → ∃ m : Fin j → ℤ, ξ = joinJK hjk (s₀ + latShift b m, w₀)) →
      ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) = ((δ⁻¹ : ℝ) : ℂ) * cX (joinJK hjk (s₀, w₀)) * g w₀ := by
    intro s₀ w₀ g hg_comp hnorm_lt hhits
    rw [hproj_eq g hg_comp,
      fiber_coset_eval hjk hTB b hb hlat_int χ hχ_comp hχ_pou FX cX hcX_out hX_exp
        s₀ w₀ g hg_comp hnorm_lt hhits,
      mul_assoc]
  -- Step C: Open gap of μ₀ with density q = 1/(2δ) and radius r_gap = √(1 - d²)
  have hμ₀_gap : μ₀.FourierGap q r_gap := by
    intro g hgc hgs
    have hval : ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) = (q : ℂ) * g 0 := by
      have h1 := hcoset_eval 0 0 g hgc (by rw [joinJK_zero, norm_zero]; norm_num) ?_
      · rw [h1, joinJK_zero, hcX0]
        dsimp only [q]; push_cast; ring
      · intro ξ hξ hξS
        have hmem := tensorSchwartz_tsupport_subset hjk χ hχ_comp g hgc hξ
        have hw_r : ‖(splitJK hjk ξ).2‖ < r_gap := by
          simpa [Metric.mem_ball, dist_zero_right] using hgs hmem.2
        obtain ⟨m, hm⟩ := hcov (splitJK hjk ξ).1
        let s' := (splitJK hjk ξ).1 - latShift b m
        have hs'_supp : joinJK hjk (s', (splitJK hjk ξ).2) ∈ X.fourierSupport := by
          have hneg : latShift b (-m) = -latShift b m := by simp [latShift, Finset.sum_neg_distrib]
          have heq : joinJK hjk (s', (splitJK hjk ξ).2) =
              joinJK hjk ((splitJK hjk ξ).1 + latShift b (-m), (splitJK hjk ξ).2) := by
            dsimp only [s']; rw [hneg, sub_eq_add_neg]
          rw [heq, hper_supp, joinJK_splitJK]
          exact hξS
        have hnorm_lt1 : ‖joinJK hjk (s', (splitJK hjk ξ).2)‖ < 1 := by
          have hsq : ‖joinJK hjk (s', (splitJK hjk ξ).2)‖ ^ 2 < 1 := by
            rw [norm_sq_joinJK]
            have hw2 : ‖(splitJK hjk ξ).2‖ ^ 2 < 1 - d ^ 2 := by
              have := pow_lt_pow_left₀ hw_r (norm_nonneg _) two_ne_zero
              rwa [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - d ^ 2)] at this
            have hs2 : ‖s'‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
            linarith
          nlinarith [norm_nonneg (joinJK hjk (s', (splitJK hjk ξ).2))]
        have hzero : joinJK hjk (s', (splitJK hjk ξ).2) = 0 := by
          by_contra hne
          exact ConfigD.notMem_fourierSupport_of_gap hGap hne hnorm_lt1 hs'_supp
        have hsp := congrArg (splitJK hjk) hzero
        rw [splitJK_joinJK, show splitJK hjk 0 = (0, 0) by
          apply Prod.ext <;> (ext r; rfl)] at hsp
        have hs0 : s' = 0 := congrArg Prod.fst hsp
        have hw0 : (splitJK hjk ξ).2 = 0 := congrArg Prod.snd hsp
        refine ⟨m, ?_⟩
        rw [zero_add, ← hw0, ← show (splitJK hjk ξ).1 = latShift b m from sub_eq_zero.mp hs0,
          joinJK_splitJK]
    rw [← hval]
    exact (hμ₀_TB.summable_schwartz (𝓕 g)).hasSum
  -- Step D: Uniqueness of lifts modulo Λ on B_D(0)
  have hlift_uniq : ∀ (w : E k), ‖w‖ < D → ∀ s₁ s₂ : E j,
      joinJK hjk (s₁, w) ∈ X.fourierSupport → joinJK hjk (s₂, w) ∈ X.fourierSupport →
      ∃ m : Fin j → ℤ, s₁ - s₂ = latShift b m := by
    intro w hw s₁ s₂ h1 h2
    by_contra hdiff; push Not at hdiff
    obtain ⟨m₁, m₂, hne, hdist, ha1, ha2⟩ := simultaneous_midpoint_lifts hcov s₁ s₂ hdiff
    let a₁ := s₁ - latShift b m₁
    let a₂ := s₂ - latShift b m₂
    have ha1_supp : joinJK hjk (a₁, w) ∈ X.fourierSupport := by
      have hneg : latShift b (-m₁) = -latShift b m₁ := by simp [latShift, Finset.sum_neg_distrib]
      rw [show a₁ = s₁ + latShift b (-m₁) by dsimp only [a₁]; rw [hneg, sub_eq_add_neg]]
      exact (hper_supp s₁ w (-m₁)).mpr h1
    have ha2_supp : joinJK hjk (a₂, w) ∈ X.fourierSupport := by
      have hneg : latShift b (-m₂) = -latShift b m₂ := by simp [latShift, Finset.sum_neg_distrib]
      rw [show a₂ = s₂ + latShift b (-m₂) by dsimp only [a₂]; rw [hneg, sub_eq_add_neg]]
      exact (hper_supp s₂ w (-m₂)).mpr h2
    have hnorm1 : ‖joinJK hjk (a₁, w)‖ < 4 / 3 := by
      have hsq : ‖joinJK hjk (a₁, w)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
        rw [norm_sq_joinJK]
        have : ‖a₁‖ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha1 2
        have : ‖w‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
        linarith
      nlinarith [norm_nonneg (joinJK hjk (a₁, w))]
    have hnorm2 : ‖joinJK hjk (a₂, w)‖ < 4 / 3 := by
      have hsq : ‖joinJK hjk (a₂, w)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
        rw [norm_sq_joinJK]
        have : ‖a₂‖ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha2 2
        have : ‖w‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
        linarith
      nlinarith [norm_nonneg (joinJK hjk (a₂, w))]
    have hj_ne : joinJK hjk (a₁, w) ≠ joinJK hjk (a₂, w) := fun heq =>
      hne (congrArg (fun x => (splitJK hjk x).1) heq |>.trans (by rw [splitJK_joinJK]) |> fun h => by
        rwa [splitJK_joinJK] at h)
    have hdist_j : dist (joinJK hjk (a₁, w)) (joinJK hjk (a₂, w)) < sigmaConst := by
      rw [dist_eq_norm, ← joinJK_sub]
      have hsq : ‖joinJK hjk (a₁ - a₂, w - w)‖ ^ 2 = ‖a₁ - a₂‖ ^ 2 := by
        rw [norm_sq_joinJK, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      have hnorm_eq : ‖joinJK hjk (a₁ - a₂, w - w)‖ = ‖a₁ - a₂‖ := by
        nlinarith [norm_nonneg (joinJK hjk (a₁ - a₂, w - w)), norm_nonneg (a₁ - a₂)]
      linarith
    have hnz1 : joinJK hjk (a₁, w) ≠ 0 := by
      intro hz
      have hsp := congrArg (splitJK hjk) hz
      rw [splitJK_joinJK, show splitJK hjk 0 = (0, 0) by apply Prod.ext <;> (ext r; rfl)] at hsp
      have ha10 : a₁ = 0 := congrArg Prod.fst hsp
      have hw0 : w = 0 := congrArg Prod.snd hsp
      have ha2_nz : joinJK hjk (a₂, w) ≠ 0 := fun hz2 => hj_ne (hz.trans hz2.symm)
      have ha2_lt1 : ‖joinJK hjk (a₂, w)‖ < 1 := by
        have hsq : ‖joinJK hjk (a₂, w)‖ ^ 2 = ‖a₂‖ ^ 2 := by
          rw [norm_sq_joinJK, hw0, norm_zero, zero_pow two_ne_zero, add_zero]
        have hle : ‖a₂‖ ≤ d := by
          have : ‖a₁ - a₂‖ = ‖a₂‖ := by rw [ha10, zero_sub, norm_neg]
          linarith
        nlinarith [norm_nonneg (joinJK hjk (a₂, w)), norm_nonneg a₂]
      exact ConfigD.notMem_fourierSupport_of_gap hGap ha2_nz ha2_lt1 ha2_supp
    have hnz2 : joinJK hjk (a₂, w) ≠ 0 := by
      intro hz
      have hsp := congrArg (splitJK hjk) hz
      rw [splitJK_joinJK, show splitJK hjk 0 = (0, 0) by apply Prod.ext <;> (ext r; rfl)] at hsp
      have ha20 : a₂ = 0 := congrArg Prod.fst hsp
      have hw0 : w = 0 := congrArg Prod.snd hsp
      have ha1_lt1 : ‖joinJK hjk (a₁, w)‖ < 1 := by
        have hsq : ‖joinJK hjk (a₁, w)‖ ^ 2 = ‖a₁‖ ^ 2 := by
          rw [norm_sq_joinJK, hw0, norm_zero, zero_pow two_ne_zero, add_zero]
        have hle : ‖a₁‖ ≤ d := by
          have : ‖a₁ - a₂‖ = ‖a₁‖ := by rw [ha20, sub_zero]
          linarith
        nlinarith [norm_nonneg (joinJK hjk (a₁, w)), norm_nonneg a₁]
      exact ConfigD.notMem_fourierSupport_of_gap hGap hnz1 ha1_lt1 ha1_supp
    have hge1 : 1 ≤ ‖joinJK hjk (a₁, w)‖ := by
      by_contra hlt; push Not at hlt
      exact ConfigD.notMem_fourierSupport_of_gap hGap hnz1 hlt ha1_supp
    have hge2 : 1 ≤ ‖joinJK hjk (a₂, w)‖ := by
      by_contra hlt; push Not at hlt
      exact ConfigD.notMem_fourierSupport_of_gap hGap hnz2 hlt ha2_supp
    have hsep := hSp _ ⟨ha1_supp, hge1, hnorm1⟩ _ ⟨ha2_supp, hge2, hnorm2⟩ hj_ne
    linarith
  -- Step E: Finiteness of μ₀.fourierSupport ∩ B_D(0)
  have hμ₀_fin : (μ₀.fourierSupport ∩ Metric.ball (0 : E k) D).Finite := by
    have hsub : μ₀.fourierSupport ∩ Metric.ball (0 : E k) D ⊆
        (fun ξ : E4 => (splitJK hjk ξ).2) '' (FX : Set E4) := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := hlift w hw.1
      have hnorm : ‖joinJK hjk (s, w)‖ < 4 / 3 := by
        have hwD : ‖w‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hw.2
        have hsq : ‖joinJK hjk (s, w)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
          rw [norm_sq_joinJK]
          have : ‖s‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
          have : ‖w‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hwD (norm_nonneg _) two_ne_zero
          nlinarith
        nlinarith [norm_nonneg (joinJK hjk (s, w))]
      refine ⟨joinJK hjk (s, w), ?_, by dsimp only; rw [splitJK_joinJK]⟩
      rw [hFX]; exact ⟨hsw, by simpa [Metric.mem_ball, dist_zero_right] using hnorm⟩
    exact (FX.finite_toSet.image _).subset hsub
  -- Step F: No double partner on Ω = Metric.ball (0 : E k) (D / 2)
  have hone : ∀ t ∈ Metric.ball (0 : E k) (D / 2),
      ∀ s₁ ∈ Metric.ball (0 : E k) (D / 2), ∀ s₂ ∈ Metric.ball (0 : E k) (D / 2),
      s₁ ≠ t → s₂ ≠ t →
      t - s₁ ∈ μ₀.fourierSupport ∩ Metric.ball (0 : E k) D →
      t - s₂ ∈ μ₀.fourierSupport ∩ Metric.ball (0 : E k) D → s₁ = s₂ := by
    intro t ht s₁ hs₁ s₂ hs₂ h1t h2t hw1 hw2
    by_contra h12
    let w₁ := t - s₁
    let w₂ := t - s₂
    have hw1_nz : w₁ ≠ 0 := sub_ne_zero.mpr h1t.symm
    have hw2_nz : w₂ ≠ 0 := sub_ne_zero.mpr h2t.symm
    have hw12_nz : w₁ ≠ w₂ := fun heq => h12 (by
      have := congrArg (fun z : E k => t - z) heq; simpa [w₁, w₂] using this)
    have hw1_D : ‖w₁‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hw1.2
    have hw2_D : ‖w₂‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hw2.2
    obtain ⟨u₁, _, hu1_supp⟩ := hlift w₁ hw1.1
    obtain ⟨u₂, _, hu2_supp⟩ := hlift w₂ hw2.1
    obtain ⟨m₁, m₂, m₃, hH_le⟩ := hH u₁ u₂
    have hnorm1 : 1 ≤ ‖u₁ - latShift b m₁‖ ^ 2 + ‖w₁‖ ^ 2 := by
      have hs : joinJK hjk (u₁ - latShift b m₁, w₁) ∈ X.fourierSupport := by
        have hneg : latShift b (-m₁) = -latShift b m₁ := by simp [latShift, Finset.sum_neg_distrib]
        rw [show u₁ - latShift b m₁ = u₁ + latShift b (-m₁) by rw [hneg, sub_eq_add_neg]]
        exact (hper_supp u₁ w₁ (-m₁)).mpr hu1_supp
      have hnz : joinJK hjk (u₁ - latShift b m₁, w₁) ≠ 0 := fun hz => by
        have := congrArg (fun x => (splitJK hjk x).2) hz
        rw [splitJK_joinJK, show (splitJK hjk 0).2 = 0 by ext r; rfl] at this
        exact hw1_nz this
      have hge1 : 1 ≤ ‖joinJK hjk (u₁ - latShift b m₁, w₁)‖ := by
        by_contra hlt; push Not at hlt
        exact ConfigD.notMem_fourierSupport_of_gap hGap hnz hlt hs
      rw [← norm_sq_joinJK hjk]; nlinarith
    have hnorm2 : 1 ≤ ‖u₂ - latShift b m₂‖ ^ 2 + ‖w₂‖ ^ 2 := by
      have hs : joinJK hjk (u₂ - latShift b m₂, w₂) ∈ X.fourierSupport := by
        have hneg : latShift b (-m₂) = -latShift b m₂ := by simp [latShift, Finset.sum_neg_distrib]
        rw [show u₂ - latShift b m₂ = u₂ + latShift b (-m₂) by rw [hneg, sub_eq_add_neg]]
        exact (hper_supp u₂ w₂ (-m₂)).mpr hu2_supp
      have hnz : joinJK hjk (u₂ - latShift b m₂, w₂) ≠ 0 := fun hz => by
        have := congrArg (fun x => (splitJK hjk x).2) hz
        rw [splitJK_joinJK, show (splitJK hjk 0).2 = 0 by ext r; rfl] at this
        exact hw2_nz this
      have hge1 : 1 ≤ ‖joinJK hjk (u₂ - latShift b m₂, w₂)‖ := by
        by_contra hlt; push Not at hlt
        exact ConfigD.notMem_fourierSupport_of_gap hGap hnz hlt hs
      rw [← norm_sq_joinJK hjk]; nlinarith
    have hnorm12 : sigmaConst ^ 2 ≤ ‖u₁ - u₂ - latShift b m₃‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
      -- For any m* with ‖u₁ - u₂ - latShift b m*‖ ≤ d, simultaneous midpoint lifts put (a₁, w₁), (a₂, w₂)
      -- in unitAnnulus with a₁ - a₂ = u₁ - u₂ - latShift b m*, giving σ² ≤ ‖u₁ - u₂ - latShift b m*‖² + ‖w₁ - w₂‖².
      have hfor_small : ∀ m' : Fin j → ℤ, ‖u₁ - u₂ - latShift b m'‖ ≤ d →
          sigmaConst ^ 2 ≤ ‖u₁ - u₂ - latShift b m'‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
        intro m' hm'
        let u₂' := u₂ + latShift b m'
        obtain ⟨mv, hmv⟩ := hcov ((1 / 2 : ℝ) • (u₁ + u₂'))
        let a₁ := u₁ - latShift b mv
        let a₂ := u₂' - latShift b mv
        have ha12 : a₁ - a₂ = u₁ - u₂ - latShift b m' := by dsimp only [a₁, a₂, u₂']; abel
        have ha1_le : ‖a₁‖ ≤ 3 * d / 2 := by
          have hd1 : a₁ = ((1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv) + (1 / 2 : ℝ) • (a₁ - a₂) := by
            dsimp only [a₁, a₂]; module
          rw [hd1]
          calc
            ‖((1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv) + (1 / 2 : ℝ) • (a₁ - a₂)‖
                ≤ ‖(1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv‖ + ‖(1 / 2 : ℝ) • (a₁ - a₂)‖ := norm_add_le _ _
            _ ≤ d + (1 / 2) * d := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ha12]; linarith
            _ = 3 * d / 2 := by ring
        have ha2_le : ‖a₂‖ ≤ 3 * d / 2 := by
          have hd2 : a₂ = ((1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv) - (1 / 2 : ℝ) • (a₁ - a₂) := by
            dsimp only [a₁, a₂]; module
          rw [hd2]
          calc
            ‖((1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv) - (1 / 2 : ℝ) • (a₁ - a₂)‖
                ≤ ‖(1 / 2 : ℝ) • (u₁ + u₂') - latShift b mv‖ + ‖(1 / 2 : ℝ) • (a₁ - a₂)‖ := norm_sub_le _ _
            _ ≤ d + (1 / 2) * d := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ha12]; linarith
            _ = 3 * d / 2 := by ring
        have ha1_supp : joinJK hjk (a₁, w₁) ∈ X.fourierSupport := by
          have hneg : latShift b (-mv) = -latShift b mv := by simp [latShift, Finset.sum_neg_distrib]
          rw [show a₁ = u₁ + latShift b (-mv) by dsimp only [a₁]; rw [hneg, sub_eq_add_neg]]
          exact (hper_supp u₁ w₁ (-mv)).mpr hu1_supp
        have ha2_supp : joinJK hjk (a₂, w₂) ∈ X.fourierSupport := by
          have hlat : latShift b (m' - mv) = latShift b m' - latShift b mv := by
            simp only [latShift, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
          rw [show a₂ = u₂ + latShift b (m' - mv) by dsimp only [a₂, u₂']; rw [hlat]; abel]
          exact (hper_supp u₂ w₂ (m' - mv)).mpr hu2_supp
        have ha1_nz : joinJK hjk (a₁, w₁) ≠ 0 := fun hz => by
          have := congrArg (fun x => (splitJK hjk x).2) hz
          rw [splitJK_joinJK, show (splitJK hjk 0).2 = 0 by ext r; rfl] at this; exact hw1_nz this
        have ha2_nz : joinJK hjk (a₂, w₂) ≠ 0 := fun hz => by
          have := congrArg (fun x => (splitJK hjk x).2) hz
          rw [splitJK_joinJK, show (splitJK hjk 0).2 = 0 by ext r; rfl] at this; exact hw2_nz this
        have ha1_ge1 : 1 ≤ ‖joinJK hjk (a₁, w₁)‖ := by
          by_contra hlt; push Not at hlt
          exact ConfigD.notMem_fourierSupport_of_gap hGap ha1_nz hlt ha1_supp
        have ha2_ge1 : 1 ≤ ‖joinJK hjk (a₂, w₂)‖ := by
          by_contra hlt; push Not at hlt
          exact ConfigD.notMem_fourierSupport_of_gap hGap ha2_nz hlt ha2_supp
        have ha1_lt : ‖joinJK hjk (a₁, w₁)‖ < 4 / 3 := by
          have hsq : ‖joinJK hjk (a₁, w₁)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
            rw [norm_sq_joinJK]
            have h1sq : ‖a₁‖ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha1_le 2
            have h2sq : ‖w₁‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw1_D (norm_nonneg _) two_ne_zero
            linarith only [h1sq, h2sq, hcond1]
          nlinarith only [hsq, norm_nonneg (joinJK hjk (a₁, w₁))]
        have ha2_lt : ‖joinJK hjk (a₂, w₂)‖ < 4 / 3 := by
          have hsq : ‖joinJK hjk (a₂, w₂)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
            rw [norm_sq_joinJK]
            have h1sq : ‖a₂‖ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha2_le 2
            have h2sq : ‖w₂‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw2_D (norm_nonneg _) two_ne_zero
            linarith only [h1sq, h2sq, hcond1]
          nlinarith only [hsq, norm_nonneg (joinJK hjk (a₂, w₂))]
        have hne_j : joinJK hjk (a₁, w₁) ≠ joinJK hjk (a₂, w₂) := fun heq => by
          have h2eq : (splitJK hjk (joinJK hjk (a₁, w₁))).2 = (splitJK hjk (joinJK hjk (a₂, w₂))).2 :=
            congrArg (fun x => (splitJK hjk x).2) heq
          rw [splitJK_joinJK, splitJK_joinJK] at h2eq; exact hw12_nz h2eq
        have hsep := hSp _ ⟨ha1_supp, ha1_ge1, ha1_lt⟩ _ ⟨ha2_supp, ha2_ge1, ha2_lt⟩ hne_j
        rw [dist_eq_norm, ← joinJK_sub, ha12] at hsep
        have hsq := pow_le_pow_left₀ (by unfold sigmaConst; positivity) hsep 2
        rwa [norm_sq_joinJK] at hsq
      by_cases hle : ‖u₁ - u₂ - latShift b m₃‖ ≤ d
      · exact hfor_small m₃ hle
      · push Not at hle
        obtain ⟨m₃', hm₃'⟩ := hcov (u₁ - u₂)
        have hsmall := hfor_small m₃' hm₃'
        have hsq_le : ‖u₁ - u₂ - latShift b m₃'‖ ^ 2 ≤ ‖u₁ - u₂ - latShift b m₃‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hm₃'.trans hle.le) 2
        linarith only [hsmall, hsq_le]
    have htri := three_point_sq_dist_lt hD_pos
      (by simpa [Metric.mem_ball, dist_zero_right] using ht)
      (by simpa [Metric.mem_ball, dist_zero_right] using hs₁)
      (by simpa [Metric.mem_ball, dist_zero_right] using hs₂)
    have hrew : ‖t - s₁‖ ^ 2 + ‖s₁ - s₂‖ ^ 2 + ‖s₂ - t‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
      have h1 : s₁ - s₂ = -(w₁ - w₂) := by dsimp only [w₁, w₂]; abel
      have h2 : s₂ - t = -w₂ := by dsimp only [w₂]; abel
      rw [h1, h2, norm_neg, norm_neg]; ring
    linarith only [hnorm1, hnorm2, hnorm12, hH_le, htri, hrew, hcond2]
  -- Step G: Invoke sampling_lemma on μ₀ with Ω = Metric.ball (0 : E k) (D / 2)
  obtain ⟨w, hw_mem, hw_nz, hw_sat⟩ := sampling_lemma hq_pos hr_pos hD_pos hμ₀_TB hμ₀_gap
    Metric.isOpen_ball Set.Subset.rfl hvol hμ₀_fin hone
  -- Step H: Lift w to (s, w) ∈ X.fourierSupport with ‖s‖ ≤ d and prove X.Saturated (joinJK (s, w))!
  obtain ⟨s, hs_le, hsw_supp⟩ := hlift w hw_mem.1
  have hw_D : ‖w‖ < D := by simpa [Metric.mem_ball, dist_zero_right] using hw_mem.2
  have hsw_lt : ‖joinJK hjk (s, w)‖ < 4 / 3 := by
    have hsq : ‖joinJK hjk (s, w)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
      rw [norm_sq_joinJK]
      have : ‖s‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_le 2
      have : ‖w‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw_D (norm_nonneg _) two_ne_zero
      nlinarith
    nlinarith [norm_nonneg (joinJK hjk (s, w))]
  have hsw_FX : joinJK hjk (s, w) ∈ FX := by
    rw [← Finset.mem_coe, hFX]
    exact ⟨hsw_supp, by simpa [Metric.mem_ball, dist_zero_right] using hsw_lt⟩
  refine ⟨s, w, hs_le, norm_pos_iff.mpr hw_nz, hw_D, hsw_supp, ?_⟩
  apply hX_sat (joinJK hjk (s, w)) hsw_FX
  -- Show ‖cX (joinJK (s, w))‖ = 1/2 by comparing with c_μ w via finite_ball_delta_expansion on μ₀!
  let Fμ : Finset (E k) := hμ₀_fin.toFinset
  have hFμ : (Fμ : Set (E k)) = μ₀.fourierSupport ∩ Metric.ball (0 : E k) D := hμ₀_fin.coe_toFinset
  obtain ⟨cμ, f₀μ, _, _, _, _, hμ_exp, hf₀μ_nn, hpsiμ_sum, hpsiμ_eq, _, _⟩ :=
    finite_ball_delta_expansion hq_pos hr_pos hD_pos hμ₀_TB hμ₀_gap Fμ hFμ
  have hw_Fμ : w ∈ Fμ := by rw [← Finset.mem_coe, hFμ]; exact hw_mem
  have hcμ_norm : ‖cμ w‖ = q := by
    rcases hw_sat with ⟨z, hz⟩
    have hz_norm : ‖z‖ = 1 := by
      -- μ₀ has at least one site (since 0 is a site of X and splitJK 0 = (0, 0)!)
      rcases h0 with ⟨i₀, hi₀⟩
      have h0_fib : (splitJK hjk (X.pos i₀)).1 = 0 := by rw [hi₀]; ext r; rfl
      have h1 := hz ⟨i₀, h0_fib⟩
      rw [← h1, show -2 * (Real.pi : ℂ) * Complex.I * (⟪w, μ₀.pos ⟨i₀, h0_fib⟩⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪w, μ₀.pos ⟨i₀, h0_fib⟩⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hcw : cμ w = (q : ℂ) * z := by
      rw [← hpsiμ_eq w hw_Fμ]
      have hterm : ∀ i : μ₀.Site,
          ((((𝓕 f₀μ) (μ₀.pos i)).re : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪w, μ₀.pos i⟫_ℝ : ℂ)) =
          ((((𝓕 f₀μ) (μ₀.pos i)).re : ℝ) : ℂ) * z := fun i => by rw [hz i]
      simp_rw [hterm, tsum_mul_right]
      have hsum_re : Summable (fun i : μ₀.Site => ((𝓕 f₀μ) (μ₀.pos i)).re) :=
        (hμ₀_TB.summable_schwartz (𝓕 f₀μ)).map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
      change (∑' x : μ₀.Site, Complex.ofRealCLM ((𝓕 f₀μ) (μ₀.pos x)).re) * z = (q : ℂ) * z
      rw [← Complex.ofRealCLM.map_tsum hsum_re, hpsiμ_sum]; rfl
    rw [hcw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_pos.le, hz_norm, mul_one]
  -- Pick a small bump g around w isolating w from all other points of Fμ AND all (splitJK v).2 for v ∈ FX!
  let Wset : Finset (E k) := Fμ ∪ FX.image (fun v => (splitJK hjk v).2)
  have hex_ε : ∃ ε > 0, Metric.ball w ε ⊆ Metric.ball (0 : E k) D ∧
      (∀ w' ∈ Wset, w' ≠ w → ε ≤ dist w' w) := by
    let S_sep : Finset ℝ := (Wset.erase w).image fun w' => dist w' w / 2
    let S_all : Finset ℝ := insert ((D - ‖w‖) / 2) S_sep
    have hSall_ne : S_all.Nonempty := ⟨(D - ‖w‖) / 2, Finset.mem_insert_self _ _⟩
    let ε := S_all.min' hSall_ne
    have hε_le : ∀ a ∈ S_all, ε ≤ a := fun a ha => Finset.min'_le S_all a ha
    have hε_pos : 0 < ε := by
      refine (Finset.lt_min'_iff S_all hSall_ne).mpr fun a ha => ?_
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · linarith only [hw_D]
      · rcases Finset.mem_image.mp ha' with ⟨w', hw', rfl⟩
        linarith only [dist_pos.mpr (Finset.ne_of_mem_erase hw')]
    refine ⟨ε, hε_pos, ?_, ?_⟩
    · intro ζ hζ
      have hle : ε ≤ (D - ‖w‖) / 2 := hε_le _ (Finset.mem_insert_self _ _)
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖ζ‖ ≤ ‖ζ - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (ζ - w) w
      linarith
    · intro w' hw' hne
      have hle : ε ≤ dist w' w / 2 := hε_le _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hw'⟩)))
      linarith [dist_nonneg (x := w') (y := w)]
  obtain ⟨ε, hε_pos, hε_ball, hε_sep⟩ := hex_ε
  obtain ⟨g, hg_comp, hg_ball, hg_one⟩ : ∃ g : 𝓢(E k, ℂ),
      HasCompactSupport (g : E k → ℂ) ∧ tsupport (g : E k → ℂ) ⊆ Metric.ball w ε ∧ g w = 1 :=
    ⟨bumpAt w (r₁ := ε / 4) (r₂ := ε / 2) (by linarith) (by linarith),
     bumpAt_hasCompactSupport w (by linarith : 0 < ε / 4) (by linarith : ε / 4 < ε / 2),
     (bumpAt_tsupport_subset w _ _).trans (Metric.ball_subset_ball (by linarith)),
     bumpAt_eq_one w _ _ (by simp; linarith)⟩
  have hlhs_μ : ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) = cμ w := by
    rw [hμ_exp g hg_comp (hg_ball.trans hε_ball), Finset.sum_eq_single w]
    · rw [hg_one, mul_one]
    · intro w' hw' hne
      have hnot : w' ∉ tsupport (g : E k → ℂ) := fun hm => by
        have hlt : dist w' w < ε := hg_ball hm
        linarith only [hlt, hε_sep w' (Finset.mem_union_left _ hw') hne]
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · intro hno; exact absurd hw_Fμ hno
  have hrhs_X : ∑' i : μ₀.Site, (𝓕 g) (μ₀.pos i) = ((δ⁻¹ : ℝ) : ℂ) * cX (joinJK hjk (s, w)) := by
    have h1 := hcoset_eval s w g hg_comp hsw_lt ?_
    · rw [h1, hg_one, mul_one]
    · intro ξ hξ hξS
      have hmem := tensorSchwartz_tsupport_subset hjk χ hχ_comp g hg_comp hξ
      have hw'_ball : (splitJK hjk ξ).2 ∈ Metric.ball w ε := hg_ball hmem.2
      have hw'_D : ‖(splitJK hjk ξ).2‖ < D := by
        simpa [Metric.mem_ball, dist_zero_right] using hε_ball hw'_ball
      -- Reduce (splitJK ξ).1 mod Λ to get a representative in FX!
      obtain ⟨m₀, hm₀⟩ := hcov (splitJK hjk ξ).1
      let s' := (splitJK hjk ξ).1 - latShift b m₀
      have hs'_supp : joinJK hjk (s', (splitJK hjk ξ).2) ∈ X.fourierSupport := by
        have hneg : latShift b (-m₀) = -latShift b m₀ := by
          simp only [latShift, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]
        have hs'_eq : joinJK hjk (s', (splitJK hjk ξ).2) =
            joinJK hjk ((splitJK hjk ξ).1 + latShift b (-m₀), (splitJK hjk ξ).2) := by
          dsimp only [s']; rw [hneg, sub_eq_add_neg]
        rw [hs'_eq, hper_supp, joinJK_splitJK]; exact hξS
      have hs'_FX : joinJK hjk (s', (splitJK hjk ξ).2) ∈ FX := by
        rw [← Finset.mem_coe, hFX]
        refine ⟨hs'_supp, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖joinJK hjk (s', (splitJK hjk ξ).2)‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
          rw [norm_sq_joinJK]
          have h1sq : ‖s'‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm₀ 2
          have h2sq : ‖(splitJK hjk ξ).2‖ ^ 2 < D ^ 2 := pow_lt_pow_left₀ hw'_D (norm_nonneg _) two_ne_zero
          nlinarith only [h1sq, h2sq, hcond1]
        nlinarith only [hsq, norm_nonneg (joinJK hjk (s', (splitJK hjk ξ).2))]
      have hw'_eq : (splitJK hjk ξ).2 = w := by
        by_contra hne
        have hw'_W : (splitJK hjk ξ).2 ∈ Wset := by
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨joinJK hjk (s', (splitJK hjk ξ).2), hs'_FX, ?_⟩)
          rw [splitJK_joinJK]
        have hlt : dist (splitJK hjk ξ).2 w < ε := hw'_ball
        linarith only [hlt, hε_sep _ hw'_W hne]
      have hξ_w : joinJK hjk ((splitJK hjk ξ).1, w) ∈ X.fourierSupport := by
        rw [← hw'_eq, joinJK_splitJK]; exact hξS
      obtain ⟨m, hm⟩ := hlift_uniq w hw_D (splitJK hjk ξ).1 s hξ_w hsw_supp
      refine ⟨m, ?_⟩
      have h1 : (splitJK hjk ξ).1 = s + latShift b m := by
        have := congrArg (fun z => z + s) hm; simpa [add_comm] using this
      rw [← h1, ← hw'_eq, joinJK_splitJK]
  have hnorm_eq : ‖cX (joinJK hjk (s, w))‖ = 1 / 2 := by
    have heq : cμ w = ((δ⁻¹ : ℝ) : ℂ) * cX (joinJK hjk (s, w)) := hlhs_μ.symm.trans hrhs_X
    have hn := congrArg norm heq
    rw [hcμ_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)] at hn
    have hq_eq : q = 1 / (2 * δ) := rfl
    rw [hq_eq] at hn
    have hmul := congrArg (fun t : ℝ => δ * t) hn
    rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul
    have hlhs : δ * (1 / (2 * δ)) = 1 / 2 := by field_simp [hδ_pos.ne']
    linarith
  exact hnorm_eq

/-- **Limit version of Section 3 Fiber Descent (`fiber_descent_step_limit`, used in Section 5):**
When conditions (1) and (2) hold strictly at the critical diameter `D₀` (where `|B_{D₀/2}^k(0)| = 1/(2δ)`),
decreasing diameters `D_m ↓ D₀` produce a saturated frequency `joinJK (s, w) ∈ X.fourierSupport`
with `‖s‖ ≤ d` and `0 < ‖w‖ ≤ D₀`. -/
theorem fiber_descent_step_limit {j k : ℕ} (hjk : j + k = 4) (hk : 0 < k)
    {X : Config} (hTB : X.TranslationBounded) (hGap : X.UnitGap) (hSp : AnnularSpaced X)
    (h0 : ∃ i₀ : X.Site, X.pos i₀ = 0)
    (b : Fin j → E j) (hb : LinearIndependent ℝ b)
    (hb_sat : ∀ r : Fin j, X.Saturated (joinJK hjk (b r, 0)))
    {d D₀ H : ℝ} (hd_pos : 0 < d) (hd_lt : d < sigmaConst)
    (hcov : ∀ s : E j, ∃ m : Fin j → ℤ, ‖s - latShift b m‖ ≤ d)
    (hD₀_pos : 0 < D₀) (hcond1 : D₀ ^ 2 + 9 * d ^ 2 / 4 < 16 / 9)
    (hcond2 : 9 * D₀ ^ 2 / 4 < 2 + sigmaConst ^ 2 - H)
    (hH : ∀ s₁ s₂ : E j, ∃ m₁ m₂ m₃ : Fin j → ℤ,
      ‖s₁ - latShift b m₁‖ ^ 2 + ‖s₂ - latShift b m₂‖ ^ 2 + ‖s₁ - s₂ - latShift b m₃‖ ^ 2 ≤ H)
    (hvol_eq : 1 / (2 * |(basisMat b).det|) ≤ volume.real (Metric.ball (0 : E k) (D₀ / 2))) :
    ∃ (s : E j) (w : E k),
      ‖s‖ ≤ d ∧ 0 < ‖w‖ ∧ ‖w‖ ≤ D₀ ∧
      joinJK hjk (s, w) ∈ X.fourierSupport ∧ X.Saturated (joinJK hjk (s, w)) := by
  -- Pick η > 0 small enough that D_hi = D₀ + η still satisfies (1) and (2) strictly
  have hex_η : ∃ η > 0, (D₀ + η) ^ 2 + 9 * d ^ 2 / 4 < 16 / 9 ∧
      9 * (D₀ + η) ^ 2 / 4 < 2 + sigmaConst ^ 2 - H := by
    have hcont1 : Continuous (fun η : ℝ => (D₀ + η) ^ 2 + 9 * d ^ 2 / 4) := by fun_prop
    have hcont2 : Continuous (fun η : ℝ => 9 * (D₀ + η) ^ 2 / 4) := by fun_prop
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), (D₀ + η) ^ 2 + 9 * d ^ 2 / 4 < 16 / 9 :=
      hcont1.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hcond1))
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), 9 * (D₀ + η) ^ 2 / 4 < 2 + sigmaConst ^ 2 - H :=
      hcont2.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hcond2))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    have hmem := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    exact ⟨δ / 2, by linarith, hmem.1, hmem.2⟩
  obtain ⟨η, hη_pos, hhi1, hhi2⟩ := hex_η
  -- For each m : ℕ, D_m = D₀ + η / (m + 1) satisfies (1), (2), and strictly larger ball volume!
  have hstep : ∀ m : ℕ, ∃ (s : E j) (w : E k),
      ‖s‖ ≤ d ∧ 0 < ‖w‖ ∧ ‖w‖ < D₀ + η / ((m : ℝ) + 1) ∧
      joinJK hjk (s, w) ∈ X.fourierSupport ∧ X.Saturated (joinJK hjk (s, w)) := by
    intro m
    let Dm := D₀ + η / ((m : ℝ) + 1)
    have hDm_gt : D₀ < Dm := by dsimp only [Dm]; linarith [div_pos hη_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have hDm_le : Dm ≤ D₀ + η := by
      dsimp only [Dm]
      have : η / ((m : ℝ) + 1) ≤ η := div_le_self hη_pos.le (by linarith)
      linarith
    have hDm_sq : Dm ^ 2 ≤ (D₀ + η) ^ 2 := pow_le_pow_left₀ (by linarith) hDm_le 2
    have hvol_lt : volume.real (Metric.ball (0 : E k) (D₀ / 2)) <
        volume.real (Metric.ball (0 : E k) (Dm / 2)) := by
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hscale : ∀ r : ℝ, 0 < r →
          volume.real (Metric.ball (0 : E k) r) = r ^ k * volume.real (Metric.ball (0 : E k) 1) := by
        intro r hr
        rw [Measure.real, Measure.real, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
          Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
      rw [hscale (D₀ / 2) (by linarith), hscale (Dm / 2) (by linarith)]
      have hpow : (D₀ / 2) ^ k < (Dm / 2) ^ k := pow_lt_pow_left₀ (by linarith) (by linarith) hk.ne'
      have hball1 : 0 < volume.real (Metric.ball (0 : E k) 1) := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨Metric.measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩
      exact mul_lt_mul_of_pos_right hpow hball1
    exact fiber_descent_step hjk hTB hGap hSp h0 b hb hb_sat hd_pos hd_lt hcov
      (by linarith) (by linarith) (by linarith) hH (hvol_eq.trans_lt hvol_lt)
  -- All produced points joinJK (s_m, w_m) lie in the finite set X.fourierSupport ∩ B_{4/3}(0)!
  have hX_fin : (X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3)).Finite :=
    finite_fourierSupport_ball_four_thirds hGap hSp
  let seq : ℕ → E4 := fun m => joinJK hjk ((hstep m).choose, (hstep m).choose_spec.choose)
  have hseq_mem : ∀ m : ℕ, seq m ∈ X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3) := by
    intro m
    have hspec := (hstep m).choose_spec.choose_spec
    refine ⟨hspec.2.2.2.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖seq m‖ ^ 2 < (4 / 3 : ℝ) ^ 2 := by
      dsimp only [seq]; rw [norm_sq_joinJK]
      have h1 : ‖(hstep m).choose‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hspec.1 2
      have hDm_le : D₀ + η / ((m : ℝ) + 1) ≤ D₀ + η := by
        linarith [div_le_self hη_pos.le (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)]
      have h2 : ‖(hstep m).choose_spec.choose‖ ^ 2 < (D₀ + η) ^ 2 :=
        pow_lt_pow_left₀ (hspec.2.2.1.trans_le hDm_le) (norm_nonneg _) two_ne_zero
      nlinarith
    nlinarith [norm_nonneg (seq m)]
  haveI : Finite ↥(X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3)) := hX_fin.to_subtype
  obtain ⟨v, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨seq m, hseq_mem m⟩ :
    ↥(X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3))))
  obtain ⟨m₀, hm₀⟩ := (Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hinf)) 0
  have hspec₀ := (hstep m₀).choose_spec.choose_spec
  refine ⟨(hstep m₀).choose, (hstep m₀).choose_spec.choose, hspec₀.1, hspec₀.2.1, ?_, hspec₀.2.2.2.1, hspec₀.2.2.2.2⟩
  by_contra hgt; push Not at hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (η / (‖(hstep m₀).choose_spec.choose‖ - D₀))
  obtain ⟨m₁, hm₁_fib, hm₁_gt⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp hinf) N
  have hseq_eq : seq m₁ = seq m₀ := by
    have h1 : (⟨seq m₁, hseq_mem m₁⟩ : ↥(X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3))) = v := hm₁_fib
    have h0' : (⟨seq m₀, hseq_mem m₀⟩ : ↥(X.fourierSupport ∩ Metric.ball (0 : E4) (4 / 3))) = v := hm₀.1
    exact congrArg Subtype.val (h1.trans h0'.symm)
  have hw_eq : (hstep m₁).choose_spec.choose = (hstep m₀).choose_spec.choose := by
    have := congrArg (fun x => (splitJK hjk x).2) hseq_eq
    simpa [seq, splitJK_joinJK] using this
  have hlt1 := (hstep m₁).choose_spec.choose_spec.2.2.1
  rw [hw_eq] at hlt1
  have hdiv : η / ((m₁ : ℝ) + 1) < ‖(hstep m₀).choose_spec.choose‖ - D₀ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)]
    have hNlt : (N : ℝ) < (m₁ : ℝ) + 1 := by exact_mod_cast (Nat.lt_succ_of_lt hm₁_gt)
    have h2 := (div_lt_iff₀ (by linarith : 0 < ‖(hstep m₀).choose_spec.choose‖ - D₀)).mp hN
    nlinarith
  linarith

end AnnularFourierD4.FiberDescent
