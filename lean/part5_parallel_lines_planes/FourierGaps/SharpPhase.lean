-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoublePhase

/-! The sharp one-dimensional phase bound. Version 1.10. -/

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

theorem double_phase_sharp {a b : SeqC} {H δ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (hg : DoubleGap H δ a b) (hH : H ≤ 1) (hr : 1/2 < H) :
    ∃ t, |t| ≤ 1-H ∧ (∀ n, a n = a 0 * freq t (n:ℂ)) ∧ ∀ n, b n = b 0 * freq t (n:ℂ) := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_between (show 1-H < 1/2 by linarith only [hr])
  obtain ⟨t, ht, hat, hbt⟩ := double_phase hd hd' ha hb hg hH hr₁ hr₂
  refine ⟨t, ?_, hat, hbt⟩
  by_contra! h
  obtain ⟨q, hq₁, hq₂⟩ := exists_between h
  have ht' : |t| < 1/2 := ht.trans_lt hr₂
  obtain ⟨s, hs, has, _⟩ := double_phase hd hd' ha hb hg hH hq₁ (hq₂.trans ht')
  have ha0 : a 0 ≠ 0 := norm_pos_iff.mp (by rw [ha 0]; exact zero_lt_one)
  have he := mul_left_cancel₀ ha0 ((hat 1).symm.trans (has 1))
  have hint : ∃ k : ℤ, t - s = (k : ℝ) := by
    rw [← exp_two_pi_I_mul_real_eq_one_iff, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    simpa only [freq, Int.cast_one, mul_one] using he
  obtain ⟨k, hk⟩ := hint
  have hkabs : |(k : ℝ)| < 1 := by
    rw [← hk, sub_eq_add_neg]
    refine (abs_add_le t (-s)).trans_lt ?_
    rw [abs_neg]
    linarith only [ht', hs, hq₂]
  have hklt : |k| < 1 := by exact_mod_cast hkabs
  have hk0 : k = 0 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hklt
    omega
  rw [hk0, Int.cast_zero] at hk
  rw [sub_eq_zero.mp hk] at hq₂
  exact (not_lt_of_ge hs) hq₂

end Line

end FourierGaps
