-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Combine
public import Annular.PairLimits

/-!
# Quantitative periodic and limiting comparison
Version 1.00. Separate the local detection problem, the estimate on the
corrected reciprocal test, and the signed defect inequality.
-/
@[expose] public section
noncomputable section
namespace Annular

open MeasureTheory Filter FourierGaps Real
open scoped Classical Topology ENNReal

/-- The signed inequality of G, Sections 2–3, after dropping the nonnegative
residual. The second field is G's zero-defect criterion. -/
def SignedBound (θ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ a : ℝ, 0 < a → scale a = T → ∀ (X : Config) (P : Presentation X), X.HalfDensity →
      c * P.strain θ - C * P.badMass θ ≤ delta X a ∧
      (P.badMass θ = 0 → P.strain θ = 0 → X.Rigid)

/-- Equation (4). The radius is allowed to increase after the estimate. -/
def Detection (g : Profiles) (θ : ℝ) : Prop :=
  ∃ r D : ℝ, r < 1 ∧ 0 < D ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    P.badMass θ ≤ D * (lowMass (diffraction P) r + penalty g (rows P))

def radialTest (k : ℝ → ℝ) (x : V) := k (‖x‖ ^ 2)

/-- The coefficient 1/2 comes from the physical density. -/
def discrepancy (η : Measure V) (k : ℝ → ℝ) :=
  ((∫ x, radialTest k x ∂away η) -
    ∫ x, radialTest k x ∂away (Measure.sum (fun v : dualD4 => Measure.dirac v.val))) / 2

/-- Corrected test estimate (5), on the same tolerance as the signed estimate. -/
def TestEstimate (g : Profiles) (θ : ℝ) : Prop :=
  ∀ s : ℝ, s < 1 → ∃ r : ℝ, s < r ∧ r < 1 ∧
    ∃ (u : Cutoffs g r) (c : ℝ → ℝ) (M : ℝ), 0 < M ∧ ∀ᶠ T : ℝ in atTop,
      |c T| ≤ M ∧ ∀ (X : Config) (P : Presentation X), X.HalfDensity →
        Integrable (radialTest (u.k T (c T))) (away (diffraction P)) ∧
        |discrepancy (diffraction P) (u.k T (c T))| ≤ M * (P.badMass θ + P.strain θ)

/-- The Gaussian difference formula before subtracting any test. -/
def GaussianFormula : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (X : Config) (P : Presentation X), X.HalfDensity →
    Integrable (radialTest (gaussian (scale a))) (away (diffraction P)) ∧
    delta X a = discrepancy (diffraction P) (gaussian (scale a))

/-- The reference energy of the residual cancels on the integer shells. -/
def ReferenceModes : Prop :=
  ∀ᵐ x ∂away (Measure.sum fun v : dualD4 => Measure.dirac v.val), ∃ n : ℕ,
    1 ≤ n ∧ ‖x‖^2 = n

variable {g : Profiles} {θ r T a : ℝ} {X : Config} {η : Measure V}

theorem residual_identity (hm : ReferenceModes) (hf : GaussianFormula) (hr : r < 1)
    (u : Cutoffs g r) (ha : 0 < a) (P : Presentation X) (hd : X.HalfDensity)
    (c : ℝ) (hk : Integrable (radialTest (u.k (scale a) c)) (away (diffraction P))) :
    (∫ x, radialTest (residual (scale a) (u.k (scale a) c)) x ∂away (diffraction P)) =
      2 * delta X a - 2 * discrepancy (diffraction P) (u.k (scale a) c) / scale a := by
  let μ := away (Measure.sum fun v : dualD4 => Measure.dirac v.val)
  let k := u.k (scale a) c
  have hc : (∫ x, radialTest (gaussian (scale a)) x ∂μ) =
      (∫ x, radialTest k x ∂μ) / scale a := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    obtain ⟨n, hn, h⟩ := hx
    unfold radialTest
    rw [h]
    exact sub_eq_zero.mp (u.integer_contact hr n hn (scale a) c)
  obtain ⟨hi, he⟩ := hf a ha X P hd
  change (∫ x, radialTest (gaussian (scale a)) x - radialTest k x / scale a ∂away (diffraction P)) = _
  rw [integral_sub hi (hk.div_const _), integral_div, he]
  unfold discrepancy
  rw [hc]
  ring

theorem low_mono [IsLocallyFiniteMeasure η] {s : ℝ} (h : s ≤ r) :
    lowMass η s ≤ lowMass η r := by
  unfold lowMass away
  exact measureReal_mono (fun _ hx => le_trans hx h) (low_compact r).measure_lt_top.ne

/-- Uniform constants obtained by integrating (6), controlling the low ball
and taking a positive linear combination with the signed estimate. -/
theorem periodic_estimate (hg : Magic g) (hz : VanishesOnShells g) (hc : ProfileContinuity g)
    (hl : SliceSummation g) (hm : ReferenceModes) (hf : GaussianFormula)
    (hs : SignedBound θ) (hd : Detection g θ) (hk : TestEstimate g θ)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ K : Constants β, PeriodicEstimate g θ β K := by
  obtain ⟨s, D, hs', hD, hd⟩ := hd
  obtain ⟨r, hr, hr', u, c, M, hM, hk⟩ :=
    hk (max s (β^2)) (max_lt hs' (by nlinarith))
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hr
  obtain ⟨d, C, hdp, hC, hsign⟩ := hs
  obtain ⟨ε, b, L, hε, hb, hL, hcomb⟩ := combine hD hdp hC
  obtain ⟨T₀, hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop (M / ε)).and (hsign.and
      (hk.and (u.domination hg hc hβ h2 hr' M)))))
  have hw := u.window hg hc hβ h2
  refine ⟨⟨b, L, T₀, u.weight β, hb, hL, (hT T₀ le_rfl).1, hw⟩, ?_⟩
  intro a ha ht Y P hY
  obtain ⟨htp, hsmall, hsign', ⟨hcoef, he⟩, hdom⟩ := hT (scale a) ht
  obtain ⟨hsg, heq⟩ := hsign' a ha rfl Y P hY
  refine ⟨periodic_energy_ne_top P hY ha, fun h hh => ?_, heq⟩
  let := diffraction_locally_finite P
  have hp := periodic_pair P hY
  have hbad := bad_nonneg P θ
  have hstrain := strain_nonneg P θ
  have hpen := periodic_penalty hg Y P hY
  have hd' := (hd Y P hY).trans (mul_le_mul_of_nonneg_left (add_le_add
    (low_mono h1.le) le_rfl) hD.le)
  refine hcomb _ _ _ _ _ _ hbad hstrain hpen measureReal_nonneg hd' hsg ?_
  obtain ⟨hi, he'⟩ := he Y P hY
  have hint : Integrable (radialTest (residual (scale a) (u.k (scale a) (c (scale a)))))
      (away (diffraction P)) := (hf a ha Y P hY).1.sub (hi.div_const _)
  have hres := integrated_residual hg hz hp (hl _ _ hp) hw hh hint
    (r := r) (hdom _ hcoef _ hh.bounds)
  rw [residual_identity hm hf hr' u ha P hY _ hi] at hres
  apply hres.trans
  have hsm : M ≤ ε * scale a := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hsmall
  have err := (abs_le.mp he').1
  have hm' := mul_le_mul_of_nonneg_right hsm (add_nonneg hbad hstrain)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ htp]
  linarith

theorem quantitative (hg : Magic g) (hz : VanishesOnShells g) (hc : ProfileContinuity g)
    (hl : SliceSummation g) (hm : ReferenceModes) (hf : GaussianFormula)
    (ht : 0 < θ) (hs : SignedBound θ) (hd : Detection g θ) (hk : TestEstimate g θ)
    (hp : PhysicalApproximation) : Quantitative ∧ HighDensity ∧ PairCriterion := by
  have he := periodic_estimate hg hz hc hl hm hf hs hd hk
  have hper := periodize_of_physical hg hp
  refine ⟨⟨g, hg, θ, ht, fun β hb hb' => ?_⟩,
    comparison_of_periodic he (periodic_penalty hg) hper pair_existence restoring cell_support⟩
  obtain ⟨K, hK⟩ := he β hb hb'
  exact ⟨K, hK, transfer hK pair_existence hper⟩

end Annular
