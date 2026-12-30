-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Subsequential vague compactness

Record the mass and the normalized restriction on each closed ball of integer
radius. A single subsequence converges in all these coordinates. The limits of
integrals on compactly supported tests define a positive linear functional,
which gives the limiting measure by Riesz–Markov–Kakutani.
-/

@[expose] public section
noncomputable section

namespace Annular

open MeasureTheory Filter Metric
open scoped CompactlySupported ENNReal NNReal Topology

/-- The mass factor also handles a zero restriction, whose normalization is arbitrary. -/
private theorem integral_mass_normalize {X : Type} [MeasurableSpace X] [Nonempty X]
    (ν : FiniteMeasure X) (g : X → ℝ) :
    (∫ x, g x ∂ν) = (ν.mass : ℝ) * ∫ x, g x ∂ν.normalize := by
  calc
    _ = ∫ x, g x ∂(ν.mass • ν.normalize.toFiniteMeasure : FiniteMeasure X) := by
      rw [← ν.self_eq_mass_smul_normalize]
    _ = _ := by
      rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
      rfl

/-- Extract simultaneously on all the balls. For each test only one ball
containing its support is needed, so its boundary need not be a null set. -/
private theorem exists_subseq_tendsto_integral (μ : ℕ → Measure V)
    (hμ : ∀ K : Set V, IsCompact K → ∃ C : ℝ≥0, ∀ j, μ j K ≤ C) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ f : C_c(V, ℝ), ∃ a : ℝ,
      Tendsto (fun j => ∫ x, f x ∂μ (n j)) atTop (𝓝 a) := by
  let K (m : ℕ) := closedBall (0 : V) (m : ℝ)
  have hK (m : ℕ) : IsCompact (K m) := isCompact_closedBall _ _
  have (m : ℕ) : Nonempty (K m) := ⟨⟨0, mem_closedBall_self (by positivity)⟩⟩
  choose C hC using fun m => hμ (K m) (hK m)
  have bound (j m : ℕ) :
      (μ j).comap (Subtype.val : K m → V) Set.univ ≤ C m := by
    rw [comap_subtypeVal_apply (hK m).measurableSet, Set.image_univ, Subtype.range_val]
    exact hC m j
  let ν (j m : ℕ) : FiniteMeasure (K m) :=
    ⟨(μ j).comap Subtype.val, ⟨(bound j m).trans_lt ENNReal.coe_lt_top⟩⟩
  have mass_le (j m : ℕ) : (ν j m).mass ≤ C m := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact bound j m
  let data (j : ℕ) (m : ℕ) : Set.Icc (0 : ℝ≥0) (C m) × ProbabilityMeasure (K m) :=
    (⟨(ν j m).mass, bot_le, mass_le j m⟩, (ν j m).normalize)
  obtain ⟨p, n, hn, hp⟩ := CompactSpace.tendsto_subseq data
  refine ⟨n, hn, fun f => ?_⟩
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : V)
  obtain ⟨m, hm⟩ := exists_nat_gt r
  have hs : tsupport f ⊆ K m := hr.trans (closedBall_subset_closedBall hm.le)
  have heq (j : ℕ) : (∫ x, f x ∂μ j) =
      ((ν j m).mass : ℝ) * ∫ x : K m, f x ∂(ν j m).normalize := by
    rw [← integral_mass_normalize]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))).symm.trans
        (integral_subtype_comap (hK m).measurableSet f).symm
  have h := (Prod.tendsto_iff _ _).mp (tendsto_pi_nhds.mp hp m)
  have hmass : Tendsto (fun j => (ν (n j) m).mass) atTop (𝓝 (p m).1.val) :=
    tendsto_subtype_rng.mp h.1
  have hprob : Tendsto (fun j => (ν (n j) m).normalize) atTop (𝓝 (p m).2) := h.2
  have hf : Continuous (fun x : K m => f x) := f.continuous.comp continuous_subtypeVal
  simp_rw [heq]
  exact ⟨_, (NNReal.tendsto_coe.mpr hmass).mul
    (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hf hprob)⟩

/-- Uniform bounds on each compact set suffice for subsequential vague convergence. -/
theorem exists_vagueLimit_subseq_of_compact_bound (μ : ℕ → Measure V)
    (hμ : ∀ K : Set V, IsCompact K → ∃ C : ℝ≥0, ∀ j, μ j K ≤ C) :
    ∃ (n : ℕ → ℕ) (σ : Measure V), StrictMono n ∧ IsLocallyFiniteMeasure σ ∧
      VagueLimit (fun j => μ (n j)) σ := by
  have (j : ℕ) : IsFiniteMeasureOnCompacts (μ j) := by
    constructor
    intro K hK
    obtain ⟨C, hC⟩ := hμ K hK
    exact (hC j).trans_lt ENNReal.coe_lt_top
  obtain ⟨n, hn, h⟩ := exists_subseq_tendsto_integral μ hμ
  choose L hL using h
  have hint (j : ℕ) (f : C_c(V, ℝ)) : Integrable f (μ (n j)) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(V, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (f + g))
        exact ((hL f).add (hL g)).congr fun j => (integral_add (hint j f) (hint j g)).symm
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (hL (c • f))
        exact ((hL f).const_smul c).congr fun j => (integral_smul (μ := μ (n j)) c f).symm
      monotone' := by
        intro f g hfg
        exact le_of_tendsto_of_tendsto' (hL f) (hL g) fun j =>
          integral_mono (hint j f) (hint j g) hfg }
  refine ⟨n, RealRMK.rieszMeasure Λ, hn, inferInstance, ?_⟩
  intro f hf hc
  let g : C_c(V, ℝ) := ⟨⟨f, hf⟩, hc⟩
  change Tendsto (fun j => ∫ x, g x ∂μ (n j)) atTop (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact hL g

/-- A sequence of measures with a common bound on the mass of every unit
ball admits a vaguely convergent subsequence with a locally finite limit. -/
theorem exists_vagueLimit_subseq (μ : ℕ → Measure V)
    (hμ : ∃ C : ℝ, ∀ j y, μ j (ball y 1) ≤ ENNReal.ofReal C) :
    ∃ (n : ℕ → ℕ) (σ : Measure V), StrictMono n ∧ IsLocallyFiniteMeasure σ ∧
      VagueLimit (fun j => μ (n j)) σ := by
  obtain ⟨C, hC⟩ := hμ
  apply exists_vagueLimit_subseq_of_compact_bound
  intro K hK
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover (fun y => ball y 1)
    (fun y _ => ball_mem_nhds y one_pos)
  refine ⟨t.card * C.toNNReal, fun j => ?_⟩
  calc
    μ j K ≤ μ j (⋃ y ∈ t, ball y 1) := measure_mono hcover
    _ ≤ ∑ y ∈ t, μ j (ball y 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ t, ENNReal.ofReal C := Finset.sum_le_sum fun y _ => hC j y
    _ = _ := by simp [nsmul_eq_mul, ENNReal.ofReal]

end Annular
