-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Deficit
public import BallRigidity.KissingCap
public import BallRigidity.TailBound
public import BallRigidity.RowEstimate
public import BallRigidity.SteepLower

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

private theorem average_bound {X : Config} {e a C c s : ℝ} (hs : Separated X 0)
    (he : 0 < e) (ha : 1 ≤ a)
    (hcount : ∀ (i : X.Site) (F : Finset X.Site), i ∉ F →
      (∀ j ∈ F, dist (X.pos i) (X.pos j)^2 ≤ 2+e) → F.card ≤ 24)
    (hrow : ∀ (x : E4) (F : Finset X.Site),
      (∑ j ∈ F, Real.exp (-(dist x (X.pos j)) ^ 2)) ≤ C)
    (hn : 0 < (X.window s).card)
    (hbad : ((X.window s).card : ℝ) * c ≤
      (((X.window s).filter (fun i => ¬ RegularAt X e i)).card : ℝ)) :
    X.finiteEnergy a s ≤ (24-c)*Real.exp (-2*a) + C*Real.exp (-(a-1)*(2+e)) := by
  let W := X.window s
  have hN : 0 < (W.card : ℝ) := by exact_mod_cast hn
  let B := W.filter (fun i => ¬ RegularAt X e i)
  have hsum : (∑ i ∈ W, (if RegularAt X e i then (0 : ℝ) else 1)) = (B.card : ℝ) := by
    rw [show (B.card : ℝ) = ∑ _i ∈ B, (1 : ℝ) by simp]
    unfold B
    rw [Finset.sum_filter]
    simp
  unfold Config.finiteEnergy
  apply (inv_mul_le_iff₀ hN).mpr
  refine (Finset.sum_le_sum (s := W) (fun i _ =>
    row_estimate hs he ha i (W.erase i) (Finset.notMem_erase _ _) (hcount i) (hrow (X.pos i)))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right
    (show (W.card : ℝ) * c ≤ (B.card : ℝ) from hbad) (Real.exp_pos (-2*a)).le
  linarith only [hmul]

/-- If every radius-r ball contains an irregular site, the number of
deficient rows has a positive lower density. Their loss at steep parameters
contradicts Goel's lower bound. -/
theorem exact_separated {e r : ℝ} (he : 0 < e) (hball : OneBall e r)
    (hk : Kissing) (hm : Steep) {X : Config} (ht : X.TranslationBounded)
    (hu : X.UnitGap) (hd : X.HalfDensity) (hs : Separated X 0) : X.Rigid := by
  apply hball X ht hu
  obtain ⟨η, hη, hcap⟩ := kissing_cap hk
  let u := min e η
  have hu0 : 0 < u := lt_min he hη
  suffices ∃ x, Window X u r x by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, fun i hi => (hx i hi).mono (min_le_left _ _)⟩
  by_contra hbad
  have hi : Function.Injective X.pos := by
    intro i j hij
    by_contra hn
    have hh := hs i j hn
    rw [hij, dist_self, sub_zero] at hh
    exact (show (0 : ℝ) < √2 by positivity).not_ge hh
  obtain ⟨M, hM, hlocal⟩ := uniform_window hu r
  obtain ⟨C, hC, hrow⟩ := gaussian_rows hu
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  apply steep_contradiction hm hd hi hu0 (show 0 < (1 : ℝ) / (2*M) by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) hC
  intro a ha
  filter_upwards [deficit hd hbad hM hlocal] with s hn
  apply average_bound hs hu0 ha _ hrow hn.1
  · simpa only [div_eq_mul_inv, one_mul] using hn.2
  · intro i F hF hdist
    exact hcap X hs i F hF (fun j hj =>
      (hdist j hj).trans (add_le_add_right (min_le_right e η) 2))

end BallRigidity
