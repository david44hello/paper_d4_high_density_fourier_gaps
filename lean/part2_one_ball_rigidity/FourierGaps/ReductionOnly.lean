-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Extraction
public import FourierGaps.Detecting
public import FourierGaps.ProbeCount
public import FourierGaps.Packing
public import FourierGaps.PeriodicEnergy
public import FourierGaps.Rigidity
public import FourierGaps.Matching
public import FourierGaps.ChartReduction
public import FourierGaps.SampleMoments
public import FourierGaps.SampleRows
public import FourierGaps.SampleVolume

/-!
# The gap reduction and its applications
Version 2.10. Only the gap reduction and its prerequisites are retained.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

/-- Deducing (4) from the rough estimate, chart rigidity and the positive lower limit of signed excess per unit strain. -/
theorem signed_from_bounds (pre : PreliminaryBound)
    (lim : PositiveStrainLimit) : SignedEstimate :=
  estimate_from_strain_limit (fun P θ => P.badMass_nonneg θ) pre chartRigidity lim

/-- The positive probe controls the local population. The remaining countably
many cutoffs test every compact subset of the open frequency ball. -/
theorem detectingProbes : ∃ (φ : ℕ → Probe) (K : ℝ), 0 < K ∧ Detecting φ K := by
  obtain ⟨ψ, c, hc, hp, hb⟩ := positive_probe
  obtain ⟨K, hk, hcontrol⟩ := probe_count ψ c hc hp hb
  apply detecting_of_control (ψ := ψ) hk
  intro X hper hd
  obtain ⟨P⟩ := (periodic_iff X).mp hper
  exact hcontrol X P (P.size_pos hd) (P.density_eq hd)

/-- The periodic branch has the exact row formula even with multiplicities. -/
theorem periodicEnergy : PeriodicEnergy :=
  fun P hd a ha => ⟨periodic_energy P hd a ha, periodic_row_ge_one P hd a ha⟩

/-- The periodic and nonperiodic alternatives, with quantitative control of the exceptional set. -/
theorem collar : Collar := collar_from_packing periodicEnergy packing

/-- Section 5, using the signed-energy lemma of Sections 3 and 4. -/
theorem reduction_from_signed (h : SignedEstimate) : GapReduction :=
  reduction_iff_extraction.mpr
    (extraction_from_estimates h collar periodicFourier detectingProbes (@good_of_rigid_limit))

/-- The two bounds suffice since the equality assertion is proved. -/
theorem reduction_from_bounds (pre : PreliminaryBound)
    (lim : PositiveStrainLimit) : GapReduction :=
  reduction_from_signed (signed_from_bounds pre lim)

/-- The signed-energy lemma (4) and its rigidity assertion. -/
theorem signed_estimate : SignedEstimate := signed_from_bounds (rough_from_charts sample_moments sample_rows)
    (positive_from_charts sample_moments sample_rows)

/-- Theorem 2. For classes of half-density configurations satisfying the limiting
gap hypothesis, Gaussian comparison and periodic equality rigidity hold uniformly
for all large indices and sufficiently small positive parameters. -/
theorem gap_reduction : GapReduction := reduction_from_signed signed_estimate

end FourierGaps
