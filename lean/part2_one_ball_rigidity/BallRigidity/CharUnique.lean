-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Periodize

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical InnerProductSpace

private def phaseChar (q : E4) (x : D4) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪q, x.val⟫_ℝ : ℂ))

private theorem phaseChar_norm (q : E4) (x : D4) :
    ‖phaseChar q x‖ = 1 := by
  rw [phaseChar, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem phaseChar_add (q t : E4) (x : D4) :
    phaseChar (q + t) x = phaseChar q x * phaseChar t x := by
  unfold phaseChar
  rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

-- A half-period in the direction of the difference separates two sites.
private theorem phaseChar_opposite {x z : D4} (hxz : x ≠ z) :
    ∃ t : E4, phaseChar t x = -phaseChar t z := by
  have hd : x.val - z.val ≠ 0 :=
    sub_ne_zero.mpr (fun h => hxz (Subtype.ext h))
  let t : E4 := ((1 / 2 : ℝ) / ‖x.val - z.val‖ ^ 2) • (x.val - z.val)
  have ht : ⟪t, x.val⟫_ℝ - ⟪t, z.val⟫_ℝ = 1 / 2 := by
    dsimp only [t]
    rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
  have harg :
      2 * Real.pi * Complex.I * (⟪t, x.val⟫_ℝ : ℂ) =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I * (⟪t, z.val⟫_ℝ : ℂ) := by
    rw [sub_eq_iff_eq_add.mp ht]
    push_cast
    ring
  refine ⟨t, ?_⟩
  unfold phaseChar
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

-- Adding the translated sum to a unit multiple of the original sum
-- cancels one site and doubles both the bound and the norm at z.
private theorem phaseChar_bound (z : D4) (F : Finset D4) :
    z ∉ F → ∀ (u : D4 → ℂ) (ε : ℝ),
      (∀ q : E4, ‖∑ y ∈ insert z F, phaseChar q y * u y‖ ≤ ε) →
        ‖u z‖ ≤ ε := by
  induction F using Finset.induction_on with
  | empty =>
      intro _ u ε h
      simpa [norm_mul, phaseChar_norm] using h 0
  | insert x F hx ih =>
      intro hz u ε h
      have hxz : x ≠ z :=
        fun he => hz (Finset.mem_insert.mpr (Or.inl he.symm))
      have hzF : z ∉ F := fun he => hz (Finset.mem_insert_of_mem he)
      obtain ⟨t, ht⟩ := phaseChar_opposite hxz
      let v (y : D4) : ℂ := (phaseChar t z + phaseChar t y) * u y
      have hvx : v x = 0 := by
        dsimp only [v]
        rw [ht, add_neg_cancel, zero_mul]
      have hvz : ‖v z‖ = 2 * ‖u z‖ := by
        dsimp only [v]
        rw [← two_mul, norm_mul, norm_mul, Complex.norm_two, phaseChar_norm, mul_one]
      have hsum (q : E4) :
          (∑ y ∈ insert z F, phaseChar q y * v y) =
            phaseChar t z * (∑ y ∈ insert z (insert x F), phaseChar q y * u y) +
              ∑ y ∈ insert z (insert x F), phaseChar (q + t) y * u y := by
        calc
          _ = ∑ y ∈ insert z (insert x F), phaseChar q y * v y := by
            rw [Finset.sum_insert hz, Finset.sum_insert hx, Finset.sum_insert hzF,
              hvx, mul_zero, zero_add]
          _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [v]
            rw [phaseChar_add]
            ring
      have hv : ‖v z‖ ≤ ε + ε := by
        apply ih hzF v (ε + ε)
        intro q
        rw [hsum q]
        refine (norm_add_le _ _).trans (add_le_add ?_ (h (q + t)))
        rw [norm_mul, phaseChar_norm, one_mul]
        exact h q
      rw [hvz] at hv
      linarith only [hv]

theorem phase_unique {u : D4 → ℂ} (hs : Summable (fun x => ‖u x‖))
    (he : ∀ q : E4, phaseSum u q = 0) : ∀ x : D4, u x = 0 := by
  have hn : Tendsto (fun F : Finset D4 => ∑ x ∈ F, ‖u x‖)
      atTop (𝓝 (∑' x, ‖u x‖)) := hs.hasSum
  -- The absolute tail bounds every partial character sum uniformly in q.
  have hbound (F : Finset D4) (q : E4) :
      ‖∑ x ∈ F, phaseChar q x * u x‖ ≤
        (∑' x, ‖u x‖) - ∑ x ∈ F, ‖u x‖ := by
    let f (x : D4) : ℂ := phaseChar q x * u x
    have hf (x : D4) : ‖f x‖ = ‖u x‖ := by
      dsimp only [f]
      rw [norm_mul, phaseChar_norm, one_mul]
    have hsf : Summable f :=
      Summable.of_norm_bounded hs (fun x => (hf x).le)
    have ht : Tendsto (fun G : Finset D4 => ∑ x ∈ G, f x)
        atTop (𝓝 0) := by
      rw [← he q]
      exact hsf.hasSum
    have hdiff := (ht.sub_const (∑ x ∈ F, f x)).norm
    rw [zero_sub, norm_neg] at hdiff
    refine le_of_tendsto_of_tendsto hdiff (hn.sub_const (∑ x ∈ F, ‖u x‖)) ?_
    filter_upwards [eventually_ge_atTop F] with G hG
    change ‖(∑ x ∈ G, f x) - ∑ x ∈ F, f x‖ ≤
      (∑ x ∈ G, ‖u x‖) - ∑ x ∈ F, ‖u x‖
    have hFG : F ⊆ G := hG
    rw [← Finset.sum_sdiff hFG, ← Finset.sum_sdiff hFG]
    simpa [hf] using norm_sum_le (G \ F) f
  have htail := hn.const_sub (∑' x, ‖u x‖)
  rw [sub_self] at htail
  intro z
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto htail
  filter_upwards [eventually_ge_atTop ({z} : Finset D4)] with F hF
  have hsub : ({z} : Finset D4) ⊆ F := hF
  have hz : z ∈ F := hsub (by simp)
  refine phaseChar_bound z (F.erase z) (Finset.notMem_erase _ _) u _ ?_
  rw [Finset.insert_erase hz]
  exact hbound F

end BallRigidity

end

end
