-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.FixedData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

namespace Fixed

variable {X : Config} {n : E4}

theorem sample_good (D : Fixed X n) {o : X.Site} {E : ℝ} (he : 0 < E) (J : ℕ)
    (h : ∀ s : ℝ, 1 ≤ s → ∀ F : Finset X.Site, (D.sample F o).energy s ≤ E) :
    ∃ F : Finset X.Site, o ∈ F ∧ ∀ j ≤ J, (D.sample F o).Good ((2:ℝ)^j) E := by
  obtain ⟨C, hC, htails⟩ := uniform_tails
  have hdiv : Tendsto (fun R : ℝ => (2:ℝ)^J / R) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2:ℝ)^J)).div_atTop tendsto_id
  have hlim : Tendsto (fun R : ℝ => C * ((2:ℝ)^J / R)^8) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (8 : ℕ) ≠ 0), mul_zero] using
      (hdiv.pow 8).const_mul C
  have hsmall : ∀ᶠ R : ℝ in atTop, C * ((2:ℝ)^J / R)^8 < E :=
    hlim.eventually (gt_mem_nhds he)
  obtain ⟨R, hR, hE⟩ := ((eventually_gt_atTop (1 : ℝ)).and hsmall).exists
  have hR0 : 0 < R := zero_lt_one.trans hR
  let y : E4 := (D.label o).val
  let F : Finset X.Site := (X.translate (-y)).window R
  have hmem (i : X.Site) : i ∈ F ↔ ‖X.pos i - y‖ < R := by
    rw [sub_eq_add_neg]
    exact Config.mem_window (X := X.translate (-y)) (r := R) (i := i)
  have ho : o ∈ F := (hmem o).mpr ((D.u_le o).trans_lt hR)
  have hout : ∀ i ∉ F, R/32 ≤ ‖X.pos i - y‖ := by
    intro i hi
    have hi' : R ≤ ‖X.pos i - y‖ := le_of_not_gt (mt (hmem i).mpr hi)
    linarith only [hR, hi']
  refine ⟨F, ho, ?_⟩
  intro j hj
  have hs : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  refine Sample.good_of_tail (D.sample F o) hs (h _ hs F)
    X D.gap y id (fun _ _ => rfl) ?_
  intro f A hA hf
  obtain ⟨hfs, hft⟩ := (htails X D.gap y _ hs).2.2 R hR.le F hout f A hA hf
  refine ⟨hfs, hft.trans ?_⟩
  rw [mul_assoc A C]
  have hjJ : (2:ℝ)^j ≤ (2:ℝ)^J := pow_le_pow_right₀ (by norm_num) hj
  have hpow : ((2:ℝ)^j / R)^8 ≤ ((2:ℝ)^J / R)^8 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hjJ hR0.le) 8
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hpow hC.le).trans hE.le) hA

end Fixed

end BallRigidity

end

end
