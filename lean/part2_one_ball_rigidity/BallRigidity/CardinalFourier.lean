-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Periodize
public import BallRigidity.CharUnique

@[expose] public section
noncomputable section
namespace BallRigidity

open D4GaussianOptimality FourierGaps Filter Real FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace

set_option autoImplicit false

theorem cardinal_fourier (χ : Probe4) (h : ∀ q : E4, (∑' v : D4, χ (q - dualPt v)) = 2) :
    ∀ x : D4, (𝓕 χ) x.val = if x.val = 0 then 1 else 0 := by
  let a : D4 → ℂ := fun x => (𝓕 χ) x.val
  have ha : Summable (fun x => ‖a x‖) :=
    summable_D4_norm_schwartz (𝓕 χ)
  have hff (x : E4) : 𝓕 (𝓕 χ) x = χ (-x) := by
    have he : 𝓕⁻ (𝓕 χ) = χ := FourierTransform.fourierInv_fourier_eq χ
    have hfi := congrArg (fun g : 𝓢(E4, ℂ) => g (-x)) he
    change (𝓕 (𝓕 χ)) (- -x) = _ at hfi
    rwa [neg_neg] at hfi
  have hp (q : E4) : phaseSum a q = 1 := by
    have hp' := poisson_D4_schwartz_shift (𝓕 χ) q
    simp only [hff, neg_sub] at hp'
    change phaseSum a q = (1 / 2 : ℂ) * ∑' v : D4, χ (q - dualPt v) at hp'
    rw [hp', h q]
    norm_num
  let d : D4 → ℂ := fun x => if x.val = 0 then 1 else 0
  have hd : HasSum d 1 := by
    let z : D4 := ⟨0, d4_zero_mem⟩
    refine (hasSum_ite_eq z (1 : ℂ)).congr_fun ?_
    intro x
    by_cases hx : x = z
    · subst x
      simp [d, z]
    · have hx0 : x.val ≠ 0 := fun he => hx (Subtype.ext he)
      simp [d, hx, hx0]
  have hs : Summable (fun x => ‖a x - d x‖) :=
    ((Summable.of_norm ha).sub hd.summable).norm
  have he (q : E4) : phaseSum (fun x => a x - d x) q = 0 := by
    let w : D4 → ℂ := fun x =>
      Complex.exp (2 * Real.pi * Complex.I * (⟪q, x.val⟫_ℝ : ℂ))
    have hw (x : D4) : ‖w x‖ = 1 := by
      simp [w, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hwa : Summable (fun x => w x * a x) := by
      refine Summable.of_norm_bounded ha fun x => ?_
      simp [norm_mul, hw]
    have hwd (x : D4) : w x * d x = d x := by
      by_cases hx : x.val = 0 <;> simp [w, d, hx]
    change (∑' x : D4, w x * (a x - d x)) = 0
    simp only [mul_sub, hwd]
    rw [hwa.tsum_sub hd.summable, hd.tsum_eq]
    exact sub_eq_zero.mpr (hp q)
  intro x
  exact sub_eq_zero.mp (phase_unique (u := fun y => a y - d y) hs he x)

end BallRigidity
