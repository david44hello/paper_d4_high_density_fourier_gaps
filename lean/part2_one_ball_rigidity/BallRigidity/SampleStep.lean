-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

namespace Sample

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

private theorem eval_scale {ι : Type} (P : Sample ι) (v : E4)
    {θ ψ : Probe4} {s : ℝ} (hs : 0 < s) (h : scaledTest θ ψ s) :
    P.eval θ s v = P.eval ψ 1 v := by
  simp only [eval, one_pow, inv_one, one_mul, one_smul, kernel,
    band_fourier_scale hs h, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem eval_add {ι : Type} (P : Sample ι) (v : E4)
    (θ ψ : Probe4) (s : ℝ) :
    P.eval (θ + ψ) s v = P.eval θ s v + P.eval ψ s v := by
  simp only [eval, kernel, FourierTransform.fourier_add, SchwartzMap.add_apply,
    Complex.add_re, mul_add, Finset.sum_add_distrib]

theorem step {ι : Type} (P : Sample ι) (v : E4) {a : ℝ} (ha : 0 < a) {χ η φ p q b : Probe4}
    (hd : CutData χ η φ a) {N j : ℕ} (hp : modified χ φ p (ratio N j))
    (hq : modified χ φ q (ratio N (j+1))) (hb : modified η φ b (bandFactor N j)) :
    P.eval p ((2:ℝ)^j) v =
      P.eval b ((2:ℝ)^j) v + P.eval q ((2:ℝ)^(j+1)) v := by
  have hj : 0 < (2:ℝ)^j := by positivity
  have hj' : 0 < (2:ℝ)^(j+1) := by positivity
  obtain ⟨p', ep, _⟩ := band_scale_test (modified_compact hd.1.1 hp) hj
  obtain ⟨q', eq, _⟩ := band_scale_test (modified_compact hd.1.1 hq) hj'
  obtain ⟨b', eb, _⟩ := band_scale_test (modified_compact hd.2.2.1.1 hb) hj
  have hb' := restrict_factor ha hd hb
  have hsum : p' = b' + q' := by
    ext1 k
    change p' k = b' k + q' k
    rw [ep, eq, eb, hp, hq, hb', hd.2.1, ratio_smul, ratio_smul, ← mul_smul,
      ← pow_succ', sub_mul, sub_add_cancel]
  rw [eval_scale P v hj ep, eval_scale P v hj eb, eval_scale P v hj' eq,
    hsum, eval_add]

theorem initial {ι : Type} (P : Sample ι) (v : E4) {a : ℝ} (ha : 0 < a) {χ η φ p : Probe4}
    (hd : CutData χ η φ a) {N : ℕ} (hp : modified χ φ p (ratio N 0)) :
    P.eval p 1 v = P.eval χ 1 v - 2 * P.eval φ ((2:ℝ)^N) v := by
  have hS : 1 ≤ (2 : ℝ)^N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hSpos : 0 < (2 : ℝ)^N := zero_lt_one.trans_le hS
  obtain ⟨φ', hφ', _, hsupp⟩ := band_scale_test hd.2.2.2.1.1 hSpos
  have hcut : p = χ - (2 : ℂ) • φ' := by
    ext1 k
    change p k = χ k - (2 : ℂ) * φ' k
    rw [hp k, ratio, pow_zero, div_one, ← hφ' k, mul_sub, mul_one]
    by_cases hk : φ' k = 0
    · simp only [hk, mul_zero]
    have hb := hd.2.2.2.2.1 (hsupp k (subset_tsupport φ' hk))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hSpos.le] at hb
    have hle : ‖k‖ ≤ a :=
      (le_mul_of_one_le_left (norm_nonneg k) hS).trans
        (hb.trans (half_le_self ha.le))
    rw [hd.2.2.2.2.2 k hle]
  have hadd : χ = p + (φ' + φ') := by
    rw [hcut, two_smul, sub_add_cancel]
  rw [hadd, eval_add, eval_add, eval_scale P v hSpos hφ', two_mul,
    add_sub_cancel_right]

end Sample

end BallRigidity

end

end
