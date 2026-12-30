-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth cutoffs for the reciprocal correction

The argument of each cutoff is squared length. We first fix a bump about one
inside the tangent neighborhood, then take the low-frequency threshold inside
its plateau. The bump at zero stays below this threshold.
-/

@[expose] public section
noncomputable section
namespace Annular
open Real
open scoped ContDiff SchwartzMap

/-- A one-sided quadratic bound near one suffices for the cutoff construction. -/
theorem smoothChoice_of_tangent {g : Profiles} {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (ht : Tangent g B ε) : SmoothChoice g := by
  let δ := min (min ε (1 / 2)) (1 / 4 / (B + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hhalf : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : B * δ ≤ 1 / 4 := calc
    B * δ ≤ δ * (B + 1) := by linarith only [hδ]
    _ ≤ 1 / 4 := (le_div_iff₀ (by positivity : 0 < B + 1)).mp (min_le_right _ _)
  let χ : ContDiffBump (1 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let origin : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let far : ℝ → ℝ := fun t => smoothTransition (4 * t - 6)
  have hfar : ContDiff ℝ ∞ far := by unfold far; fun_prop
  intro s hs
  obtain ⟨r, hsr, hr⟩ := exists_between (max_lt hs (sub_lt_self 1 (half_pos hδ)))
  have hleft : 1 - δ / 2 < r := (le_max_right _ _).trans_lt hsr
  have hrhalf : 1 / 2 < r := by linarith only [hleft, hhalf]
  let u : Cutoffs g r := {
    χ := χ
    far := far
    origin := origin
    B := B
    δ := δ
    hB := hB
    hδ := hsmall
    tangent := fun t h => ht t (h.trans hδε)
    χ_bounds := fun _ => ⟨χ.nonneg, χ.le_one⟩
    χ_near := by
      intro t hn
      have h : |t - 1| < δ := by
        rw [← Real.dist_eq]
        exact lt_of_not_ge fun h => hn (χ.zero_of_le_dist h)
      exact ⟨h.le, by linarith only [(abs_lt.mp h).2, hhalf]⟩
    χ_one := by
      intro t hl hu
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |t - 1| ≤ δ / 2
      exact abs_le.mpr ⟨by linarith only [hleft, hl], by linarith only [hu, hδ]⟩
    far_zero := fun t h => smoothTransition.zero_of_nonpos (by linarith only [h])
    far_one := fun t h => smoothTransition.one_of_one_le (by linarith only [h])
    far_bounds := fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    origin_bounds := fun _ => ⟨origin.nonneg, origin.le_one⟩
    origin_zero := by
      intro t h
      apply origin.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (hrhalf.le.trans h).trans (le_abs_self _)
    origin_one := origin.one_of_mem_closedBall (Metric.mem_closedBall_self origin.rIn_pos.le)
    cont := χ.continuous
    far_cont := hfar.continuous
    origin_cont := origin.continuous }
  refine ⟨r, (le_max_left _ _).trans_lt hsr, u, ?_⟩
  refine ⟨by linarith only [hrhalf], hr, χ.contDiff, hfar, origin.contDiff, ?_,
    χ.eventuallyEq_one⟩
  intro t h
  apply χ.zero_of_le_dist
  rw [Real.dist_eq]
  exact le_trans (by linarith only [h, hhalf] : δ ≤ -(t - 1)) (neg_le_abs _)

/-- The shell zeros and the prescribed slope give smooth cutoffs for every
lower bound on the squared threshold strictly below one. -/
theorem smoothChoice {g : Profiles} (hg : Magic g) (hz : VanishesOnShells g)
    (hd : HasDerivAt g.direct (-(1 / 120 : ℝ)) 2) : SmoothChoice g := by
  obtain ⟨B, ε, hB, hε, ht⟩ := exists_tangent hg hz hd
  exact smoothChoice_of_tangent hB hε ht

/-- A smooth profile vanishing from `R` onwards gives a smooth test supported
in the closed ball of radius `√R`. -/
theorem radial_smooth_compact {f : ℝ → ℂ} {R : ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t, R ≤ t → f t = 0) :
    ContDiff ℝ ∞ (fun x : V => f (‖x‖ ^ 2)) ∧
      HasCompactSupport (fun x : V => f (‖x‖ ^ 2)) := by
  refine ⟨hf.comp (contDiff_norm_sq ℝ), ?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0 : V) (√R))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hz _ (Real.sqrt_le_iff.mp hx.le).2

namespace SmoothCuts
variable {g : Profiles} {r : ℝ} {u : Cutoffs g r} (hu : SmoothCuts u)

include hu in
theorem center_radial :
    ContDiff ℝ ∞ (fun x : V => (u.χ (‖x‖ ^ 2) : ℂ)) ∧
      HasCompactSupport (fun x : V => (u.χ (‖x‖ ^ 2) : ℂ)) := by
  apply radial_smooth_compact (f := fun t => (u.χ t : ℂ)) (R := 3 / 2)
    (Complex.ofRealCLM.contDiff.comp hu.center)
  intro t h
  have hz : u.χ t = 0 := by
    by_contra hn
    exact (u.χ_near t hn).2.not_ge h
  simp only [hz, Complex.ofReal_zero]

include hu in
theorem origin_radial :
    ContDiff ℝ ∞ (fun x : V => (u.origin (‖x‖ ^ 2) : ℂ)) ∧
      HasCompactSupport (fun x : V => (u.origin (‖x‖ ^ 2) : ℂ)) := by
  apply radial_smooth_compact (f := fun t => (u.origin t : ℂ)) (R := r)
    (Complex.ofRealCLM.contDiff.comp hu.zero)
  intro t h
  simp only [u.origin_zero t h, Complex.ofReal_zero]

include hu in
theorem one_sub_far_radial :
    ContDiff ℝ ∞ (fun x : V => 1 - (u.far (‖x‖ ^ 2) : ℂ)) ∧
      HasCompactSupport (fun x : V => 1 - (u.far (‖x‖ ^ 2) : ℂ)) := by
  apply radial_smooth_compact (f := fun t => 1 - (u.far t : ℂ)) (R := 7 / 4)
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hu.tail))
  intro t h
  simp only [u.far_one t h, Complex.ofReal_one, sub_self]

/-- The cutoff about squared length one, as a Schwartz test. -/
def centerSchwartz : 𝓢(V, ℂ) :=
  hu.center_radial.2.toSchwartzMap hu.center_radial.1

/-- The cutoff about zero, as a Schwartz test. -/
def originSchwartz : 𝓢(V, ℂ) :=
  hu.origin_radial.2.toSchwartzMap hu.origin_radial.1

/-- The complementary cutoff that removes the far tail. -/
def oneSubFarSchwartz : 𝓢(V, ℂ) :=
  hu.one_sub_far_radial.2.toSchwartzMap hu.one_sub_far_radial.1

@[simp] theorem centerSchwartz_apply (x : V) :
    hu.centerSchwartz x = (u.χ (‖x‖ ^ 2) : ℂ) := rfl

@[simp] theorem originSchwartz_apply (x : V) :
    hu.originSchwartz x = (u.origin (‖x‖ ^ 2) : ℂ) := rfl

@[simp] theorem oneSubFarSchwartz_apply (x : V) :
    hu.oneSubFarSchwartz x = 1 - (u.far (‖x‖ ^ 2) : ℂ) := rfl

end SmoothCuts
end Annular
