-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Propagation
public import BallRigidity.ExpControl
public import BallRigidity.Rates
public import FourierGaps.ReductionOnly

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-!
# Exponential recurrence
Version 1.00. The fixed weighted observations control all translated centers
in a ball of exponential radius. The scalar estimate is from the gap reduction.
-/

private theorem tolerances {C K ε b e q J g : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (hb : 0 < b) (hg : 0 ≤ g)
    (h : J + g ≤ C * b)
    (he : e ≤ (2 * K * C * (1 + ε⁻¹))⁻¹ * J)
    (hq : q ≤ (2 * K * C * (1 + ε⁻¹))⁻¹ * g) :
    K * (q + (1 + ε⁻¹) * e) < b := by
  let δ := (2 * K * C * (1 + ε⁻¹))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hq' : q ≤ δ * g := hq
  have he' : e ≤ δ * J := he
  have hcap : J + g + ε⁻¹ * J ≤ (1 + ε⁻¹) * (C * b) := by
    have h1 := mul_le_mul_of_nonneg_left (show J ≤ C * b by linarith) (inv_nonneg.mpr hε.le)
    linarith
  calc
    K * (q + (1 + ε⁻¹) * e) ≤ K * (δ * g + (1 + ε⁻¹) * (δ * J)) :=
      mul_le_mul_of_nonneg_left (add_le_add hq' (mul_le_mul_of_nonneg_left he' (by positivity))) hK.le
    _ = (K * δ) * (J + g + ε⁻¹ * J) := by ring
    _ ≤ (K * δ) * ((1 + ε⁻¹) * (C * b)) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = b / 2 := by unfold δ; field_simp
    _ < b := by linarith


set_option maxHeartbeats 700000 in
/-- Part V. In both alternatives an energy counterexample would yield a
bad periodic window whose observations force it to be good. -/
theorem exponential_of_rigidity {e r b R : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) (hb : 0 < b) (hR : 0 < R)
    (h1 : OneBall e r) (h2 : OneSep b R) : ExponentialLaw e r b R := by
  obtain ⟨θ, c, C, T₁, hθ, hc, hC, hT, hest⟩ := signed_estimate
  obtain ⟨φ, K, hK, hdet⟩ := detectingProbes
  obtain ⟨m, hm⟩ := finite_detection he he1 hb h1 h2 hθ hdet
  obtain ⟨ρ, hρ, hdecay⟩ := observed_decay φ m
  let B := 8 * radius r R + 1
  have hB : 0 < B := by
    unfold B radius
    linarith [le_max_left r R]
  obtain ⟨κ, hκ, hk⟩ := rates hC hK hρ (step_pos m) (show 0 < 2 * B by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdecay.and hk)
  refine ⟨κ, max (max T₁ N) 1, hκ, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro a ha hlarge X hx had
  let T := π^2/a
  let S := Real.exp (κ*T)
  let M := B*S
  have hM : 0 < M := by unfold M S; positivity
  have hs : 1 ≤ S := Real.one_le_exp (by unfold T; positivity)
  obtain ⟨ht₁, htN⟩ := max_le_iff.mp ((max_le_iff.mp hlarge).1)
  obtain ⟨hobs, hrate⟩ := hN T htN
  let ε := step m / (1+2*M)^8
  have hε : 0 < ε := div_pos (step_pos m) (by positivity)
  let δ := (2 * K * C * (1 + ε⁻¹))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hrate' : Real.exp (-ρ*T) ≤ δ := by
    change Real.exp (-ρ*T) ≤ (2 * K * C * (1 + (step m / (1+2*B*S)^8)⁻¹))⁻¹ at hrate
    rw [mul_assoc 2 B S] at hrate
    exact hrate
  by_contra hbad
  have hfail := (counterexample_iff X a (checkerboard_energy a ha)).mpr hbad
  obtain ⟨Y, P, q, d, g, hy, hg, hn, hbetter, hd, hd1, hq, hj, hseam, hcopy⟩ :=
    collar X a hx ha (hT.trans ht₁) hfail ((m+1)+2*M) (min δ (step m))
      (by positivity) (lt_min hδ (step_pos m))
  obtain ⟨hJ, hint, heq⟩ := hobs Y P hy
  obtain ⟨hsigned, hrigid⟩ := hest T ht₁ Y P hy
  obtain ⟨hpos, hcost, _, _⟩ := positive_bad_mass hc hC (P.strain_nonneg θ) hJ hg
    hsigned hbetter (fun hz hz' => hn (hrigid hz hz'))
  have ht := tolerances hC hK hε hpos hg
    (le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (P.strain_nonneg θ))) hcost)
    (heq.trans (mul_le_mul_of_nonneg_right hrate' hJ))
    (hseam.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg))
  have hp : Y.Periodic := (periodic_iff Y).mpr ⟨P⟩
  obtain ⟨t, hnot, hqt, hot⟩ := select_translation P hK hε
    (fun t => observed_nonneg φ m (Y.translate t)) hq
    (integrable_of_positive_bad_mass P θ hpos) hint hj
    (fun t => hdet.1 _ (hp.translate t) (hy.translate t) m) ht
  obtain ⟨v, hv⟩ := hcopy t hqt
  have hd' := hd1.trans (min_le_right _ _)
  have hd2 : |d| ≤ 2 := by
    rw [abs_of_pos hd]
    linarith [(abs_le.mp hd').2, step_le_one m]
  exact hnot (propagate hm (hp.translate t) (hy.translate t) hd' hd2 hv hot
    (translated_admissible had hr hR hs v))

end BallRigidity
