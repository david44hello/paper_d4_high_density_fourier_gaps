-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Foundation.LatticePoisson
public import Annular.Decay
public import Annular.Vague
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compactness of Fourier pairs

Translated Gaussians control the mass of unit balls on the Fourier side.
Uniform local bounds on both sides then allow passage to the limit on
Schwartz tests. Smooth cutoffs determine the limiting Fourier measure.
-/

@[expose] public section
noncomputable section
namespace Annular

open D4GaussianOptimality FourierGaps MeasureTheory FourierTransform Filter Metric Set
open scoped ENNReal Topology SchwartzMap ContDiff

variable {σ η : Measure V} {μ ν : ℕ → Measure V}

/-- Translation costs only a Fourier phase, so a single integral controls
the mass of every unit ball. The factor two comes from `FourierPair`. -/
theorem FourierPair.unitBall_le (h : FourierPair σ η) (y : V) :
    η (ball y 1) ≤ ENNReal.ofReal
      (Real.exp 1 * (2 * ∫ x, ‖(𝓕 (gaussianSchwartz 1 one_pos)) x‖ ∂σ)) := by
  let g := gaussianSchwartz 1 one_pos
  let f := SchwartzMap.compSubConstCLM ℂ y g
  let u (x : V) := Real.exp (-1 * ‖x - y‖ ^ 2)
  have hu (x : V) : f x = (u x : ℂ) := by
    simp only [f, g, u, SchwartzMap.compSubConstCLM_apply, gaussianSchwartz_apply]
  have hnorm (x : V) : ‖f x‖ = u x := by
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hphase (x : V) : ‖(𝓕 f) x‖ = ‖(𝓕 g) x‖ := by
    have ht := fourier_lattice_translate g (-y) x
    rw [neg_neg] at ht
    unfold f
    rw [ht, norm_mul]
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  obtain ⟨_, hi, hp⟩ := h f
  have he : (∫ x, f x ∂η) = 2 * ∫ x, (𝓕 f) x ∂σ := by
    rw [hp]
    ring
  have hpos : (∫ x, ‖f x‖ ∂η) = ‖∫ x, f x ∂η‖ := by
    simp_rw [hnorm, hu]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x => (Real.exp_pos _).le)]
  have hball (x : V) (hx : x ∈ ball y 1) : 1 ≤ Real.exp 1 * ‖f x‖ := by
    rw [mem_ball, dist_eq_norm] at hx
    rw [hnorm]
    unfold u
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [norm_nonneg (x - y)]
  refine ((hi.norm.const_mul (Real.exp 1)).measure_le_integral
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    hball).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_const_mul, hpos, he, norm_mul, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.exp_pos _).le
  have hb := norm_integral_le_integral_norm (μ := σ) (fun x => (𝓕 f) x)
  simp_rw [hphase] at hb
  exact hb

/-- Integrability in the pairing itself suffices for a local mass bound. -/
theorem FourierPair.physicalBound_right (h : FourierPair σ η) : PhysicalBound η :=
  ⟨_, h.unitBall_le⟩

/-- A common unit-ball bound on the physical measures gives a common
unit-ball bound on their Fourier partners. -/
theorem FourierPair.uniform_bound
    (h : ∀ j, FourierPair (μ j) (ν j))
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C) :
    ∃ D : ℝ, ∀ j y, ν j (ball y 1) ≤ ENNReal.ofReal D := by
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨B, _, hB⟩ := (rapid_schwartz (𝓕 (gaussianSchwartz 1 one_pos))).tail_bound C
  refine ⟨Real.exp 1 * (2 * B), fun j y => ((h j).unitBall_le y).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.exp_pos _).le)
  simpa using (hB (μ j) (hC j)).2 0 le_rfl

/-- The pairing is closed under simultaneous vague convergence when the
physical measures have one common unit-ball bound. -/
theorem FourierPair.of_vagueLimit [IsLocallyFiniteMeasure σ] [IsLocallyFiniteMeasure η]
    (h : ∀ j, FourierPair (μ j) (ν j))
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C)
    (hσ : VagueLimit μ σ) (hη : VagueLimit ν η) : FourierPair σ η := by
  obtain ⟨D, hD⟩ := FourierPair.uniform_bound h hμ
  obtain ⟨C, hC⟩ := hμ
  intro f
  refine ⟨(hσ.physicalBound hC).integrable_schwartz (𝓕 f),
    (hη.physicalBound hD).integrable_schwartz f, ?_⟩
  apply tendsto_nhds_unique (hσ.tendsto_integral_schwartz hC (𝓕 f))
  exact ((hη.tendsto_integral_schwartz hD f).const_mul (1 / 2 : ℂ)).congr fun j =>
    (h j f).2.2.symm

private theorem measure_open_le_of_integral_schwartz_eq [IsLocallyFiniteMeasure σ]
    (heq : ∀ f : 𝓢(V, ℂ), (∫ x, f x ∂σ) = ∫ x, f x ∂η)
    {U : Set V} (ho : IsOpen U) (hb : Bornology.IsBounded U) : σ U ≤ η U := by
  rw [ho.measure_eq_iSup_isCompact σ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf, hr, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKU
  have hc : HasCompactSupport f := by
    rw [hasCompactSupport_def, hs]
    exact hb.isCompact_closure
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ f) := hc.comp_left rfl
  have hi := heq (hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf))
  change (∫ x, (f x : ℂ) ∂σ) = ∫ x, (f x : ℂ) ∂η at hi
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hi
  have hfI (x : V) : f x ∈ Icc (0 : ℝ) 1 := hr (mem_range_self x)
  have hint : Integrable f σ := hf.continuous.integrable_of_hasCompactSupport hc
  refine (hint.measure_le_integral (Eventually.of_forall fun x => (hfI x).1)
    (fun x hx => ((hone x).mp hx).ge)).trans ?_
  rw [hi]
  refine integral_le_measure (fun x _ => (hfI x).2) fun x hx => ?_
  exact (Function.notMem_support.mp (by rwa [hs])).le

/-- Complex Schwartz tests determine a locally finite measure. Smooth
functions between the indicators of a compact set and a bounded open
neighborhood recover the open-set inequalities in both directions. -/
theorem measure_eq_of_integral_schwartz_eq [IsLocallyFiniteMeasure σ]
    [IsLocallyFiniteMeasure η]
    (heq : ∀ f : 𝓢(V, ℂ), (∫ x, f x ∂σ) = ∫ x, f x ∂η) : σ = η := by
  refine Measure.OuterRegular.ext_isOpen_isBounded fun _ ho hb => ?_
  exact le_antisymm (measure_open_le_of_integral_schwartz_eq heq ho hb)
    (measure_open_le_of_integral_schwartz_eq (fun f => (heq f).symm) ho hb)

/-- The physical measure determines its Fourier partner uniquely. -/
theorem FourierPair.unique_right {η' : Measure V} (h : FourierPair σ η)
    (h' : FourierPair σ η') : η = η' := by
  let _ := h.physicalBound_right.isLocallyFiniteMeasure
  let _ := h'.physicalBound_right.isLocallyFiniteMeasure
  apply measure_eq_of_integral_schwartz_eq
  intro f
  exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    ((h f).2.2.symm.trans (h' f).2.2)

/-- Along a vaguely converging physical sequence one can extract a
subsequence on which the Fourier partners converge to a partner of the limit. -/
theorem VagueLimit.exists_fourierPair_subseq [IsLocallyFiniteMeasure σ]
    (hσ : VagueLimit μ σ) (h : ∀ j, FourierPair (μ j) (ν j))
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C) :
    ∃ (n : ℕ → ℕ) (η : Measure V), StrictMono n ∧ IsLocallyFiniteMeasure η ∧
      VagueLimit (fun j => ν (n j)) η ∧ FourierPair σ η := by
  obtain ⟨n, η, hn, hloc, hη⟩ := exists_vagueLimit_subseq ν (FourierPair.uniform_bound h hμ)
  obtain ⟨C, hC⟩ := hμ
  refine ⟨n, η, hn, hloc, hη, FourierPair.of_vagueLimit
    (μ := fun j => μ (n j)) (fun j => h (n j)) ⟨C, fun j => hC (n j)⟩ ?_ hη⟩
  exact fun f hf hc => (hσ f hf hc).comp hn.tendsto_atTop

/-- If the limiting physical measure has a given Fourier partner, the
whole sequence of Fourier measures converges vaguely to that partner. -/
theorem FourierPair.vagueLimit_right [IsLocallyFiniteMeasure σ] (hp : FourierPair σ η)
    (h : ∀ j, FourierPair (μ j) (ν j))
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C)
    (hσ : VagueLimit μ σ) : VagueLimit ν η := by
  intro f hf hc
  refine tendsto_of_subseq_tendsto fun n hn => ?_
  have hsub : VagueLimit (fun j => μ (n j)) σ :=
    fun g hg hs => (hσ g hg hs).comp hn
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨m, η', _, _, hη', hp'⟩ := hsub.exists_fourierPair_subseq
    (ν := fun j => ν (n j)) (fun j => h (n j)) ⟨C, fun j => hC (n j)⟩
  rw [hp.unique_right hp']
  exact ⟨m, hη' f hf hc⟩

/-- A physical vague limit with a common unit-ball bound determines a
locally finite Fourier partner and the full vague limit on the Fourier side. -/
theorem VagueLimit.exists_fourierPair [IsLocallyFiniteMeasure σ]
    (hσ : VagueLimit μ σ) (h : ∀ j, FourierPair (μ j) (ν j))
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C) :
    ∃ η : Measure V, IsLocallyFiniteMeasure η ∧ FourierPair σ η ∧ VagueLimit ν η := by
  obtain ⟨_, η, _, hloc, _, hp⟩ := hσ.exists_fourierPair_subseq h hμ
  exact ⟨η, hloc, hp, hp.vagueLimit_right h hμ hσ⟩

end Annular
