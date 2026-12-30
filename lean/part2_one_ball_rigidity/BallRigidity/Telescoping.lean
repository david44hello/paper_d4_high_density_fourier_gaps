-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Modulation
public import BallRigidity.BandZero

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- A difference of two consecutive dilates of the same flat cutoff. -/
def Annulus (χ η : Probe4) : Prop := ∀ k, η k = χ k - χ ((2:ℝ) • k)

def CutData (χ η φ : Probe4) (a : ℝ) : Prop :=
  CardinalCut χ ∧ Annulus χ η ∧ Band a η ∧ ProbeAt 1 φ ∧
    tsupport φ ⊆ Metric.closedBall (0:E4) (a/2) ∧
    (∀ x, ‖x‖ ≤ a → χ x = 2)

def ratio (N j : ℕ) : ℝ := (2:ℝ)^N / (2:ℝ)^j

def bandFactor (N j : ℕ) : ℝ := min 1 (ratio N j)

theorem ratio_pos (N j : ℕ) : 0 < ratio N j := by unfold ratio; positivity

theorem ratio_smul (N j : ℕ) (x : E4) :
    ratio N j • ((2:ℝ)^j • x) = (2:ℝ)^N • x := by
  rw [smul_smul, ratio, div_mul_cancel₀ _ (by positivity)]

theorem scaledDiff_apply {θ ψ : Probe4} {S : ℝ} (hS : 0 < S) (h : scaledTest θ ψ S)
    (r x : E4) :
    scaledDiff θ S r x = (𝓕 ψ) (x-r) - (𝓕 ψ) x := by
  rw [band_fourier_scale hS h, band_fourier_scale hS h, Complex.real_smul,
    Complex.real_smul, scaledDiff, mul_sub, Complex.ofReal_inv]

/-- On an annulus outside the support of φ the two cutoffs agree exactly. -/
theorem restrict_factor {a : ℝ} (ha : 0 < a) {χ η φ ψ : Probe4}
    (hd : CutData χ η φ a) {N j : ℕ} (hm : modified η φ ψ (bandFactor N j)) :
    modified η φ ψ (ratio N j) := by
  intro k
  rw [hm]
  by_cases h : ratio N j ≤ 1
  · rw [bandFactor, min_eq_right h]
  rw [bandFactor, min_eq_left (le_of_not_ge h), one_smul]
  by_cases hk : η k = 0
  · rw [hk, zero_mul, zero_mul]
  have hk' := (hd.2.2.1.2 k (subset_tsupport η hk)).1
  have hv (y : E4) (hy : a ≤ ‖y‖) : φ y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm'
    have hc := hd.2.2.2.2.1 hm'
    rw [Metric.mem_closedBall, dist_zero_right] at hc
    linarith
  rw [hv k hk', hv (ratio N j • k)]
  rw [norm_smul, Real.norm_of_nonneg (ratio_pos _ _).le]
  exact hk'.trans (le_mul_of_one_le_left (norm_nonneg _) (le_of_not_ge h))

theorem modified_compact {θ φ ψ : Probe4} {t : ℝ} (hc : HasCompactSupport θ)
    (h : modified θ φ ψ t) : HasCompactSupport ψ :=
  IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport ψ) h.subset

/-- The edge difference at j is the annulus at j plus the difference at j+1. -/
theorem band_step {a : ℝ} (ha : 0 < a) {χ η φ p q b : Probe4}
    (hd : CutData χ η φ a) {N j : ℕ} (hp : modified χ φ p (ratio N j))
    (hq : modified χ φ q (ratio N (j+1))) (hb : modified η φ b (bandFactor N j))
    (r x : E4) :
    deltaAt p ((2:ℝ)^j) r x =
      deltaAt b ((2:ℝ)^j) r x + deltaAt q ((2:ℝ)^(j+1)) r x := by
  obtain ⟨p', ep, _⟩ := band_scale_test (modified_compact hd.1.1 hp)
    (show 0 < (2:ℝ)^j by positivity)
  obtain ⟨q', eq, _⟩ := band_scale_test (modified_compact hd.1.1 hq)
    (show 0 < (2:ℝ)^(j+1) by positivity)
  obtain ⟨b', eb, _⟩ := band_scale_test (modified_compact hd.2.2.1.1 hb)
    (show 0 < (2:ℝ)^j by positivity)
  have hb' := restrict_factor ha hd hb
  have hsum : p' = b' + q' := by
    ext1 k
    change p' k = b' k + q' k
    rw [ep, eq, eb, hp, hq, hb', hd.2.1, ratio_smul, ratio_smul, ← mul_smul,
      ← pow_succ', sub_mul, sub_add_cancel]
  unfold deltaAt
  rw [scaledDiff_apply (by positivity) ep, scaledDiff_apply (by positivity) eb,
    scaledDiff_apply (by positivity) eq, hsum]
  simp only [FourierTransform.fourier_add, SchwartzMap.add_apply, Complex.sub_re,
    Complex.add_re]
  ring

end BallRigidity
