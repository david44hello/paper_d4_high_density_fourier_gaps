-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.GridReduce
public import Projected.PeriodOrbit
public import Projected.PeriodHeight
public import Projected.Bandwidth

/-!
# Short periods through the closed endpoint
Version 1.00. Opposite phases combine two horizontal cosets, or give a doubled normal of a subcritical grid.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Classical Matrix

private def evenOdd (m : ℤ) : ℤ ≃ Bool × ℤ where
  toFun n := (decide (n%2=1), n/2 + if n%2=1 then m+1 else 0)
  invFun z := 2*z.2 - if z.1 then 2*m+1 else 0
  left_inv n := by simp; split <;> omega
  right_inv z := by
    rcases z with ⟨b,n⟩
    cases b <;> simp
    omega

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M α k : ℝ}

private theorem vertical_freq (t α : ℝ) : verticalPhase α t = freq (-α) t := by
  unfold verticalPhase freq
  congr 1
  push_cast
  ring

private theorem join_two {x : Bool → ℝ} (hα : 0 < α)
    (hx : verticalPhase α (x false) + verticalPhase α (x true) = 0) :
    ∃ e : ℤ ≃ Bool × ℤ, ∀ n, x (e n).1 + ((e n).2:ℝ) / α =
        x false + (n:ℝ)/(2*α) := by
  rw [vertical_freq,vertical_freq] at hx
  obtain ⟨m,hm⟩ := period_half_step hx
  refine ⟨evenOdd m,fun n => ?_⟩
  obtain ⟨⟨b,l⟩,rfl⟩ := (evenOdd m).symm.surjective n
  rw [Equiv.apply_symm_apply]
  cases b <;> simp [evenOdd] <;> field_simp
  linarith

private theorem paired_rows {I : Type} {t h : I → ℝ} {τ : ℝ} (hu : Axes a u)
    (e : I × ℤ ≃ S) (first : ∀ i n, ⟪u 0,X.pos (e (i,n)).val⟫_ℝ = t i + (n:ℝ)/α)
    (second : ∀ i n, ⟪u 1,X.pos (e (i,n)).val⟫_ℝ = h i)
    (hα : 0 < α) (hk : 0 < k) (hden : 2*k*α = q) (hl : M ≤ k^2) (hh : k^2 ≤ 4*M)
    (E : ℤ × Bool ≃ I) (he : ∀ j b, h (E (j,b)) = τ + (j:ℝ)/k)
    (hop : ∀ j, verticalPhase α (t (E (j,false))) + verticalPhase α (t (E (j,true))) = 0) :
    Nonempty (FiberRows X S a q M) := by
  choose r hr using fun j => join_two (x := fun b => t (E (j,b))) hα (hop j)
  let f : ℤ × ℤ ≃ ℤ × Bool × ℤ := Equiv.prodShear (Equiv.refl ℤ) r
  let g := (Equiv.prodComm ℤ ℤ).trans (f.trans
    ((Equiv.prodAssoc ℤ Bool ℤ).symm.trans ((Equiv.prodCongr E (Equiv.refl ℤ)).trans e)))
  refine ⟨⟨u,2*α,k,fun j => t (E (j,false)),τ,g,hu,by positivity,hk,by linarith,hl,hh,?_,?_⟩⟩
  · intro i j
    change ⟪u 0,X.pos (e (E (j,(r j i).1),(r j i).2)).val⟫_ℝ = _
    rw [first]
    exact hr j i
  · intro i j
    change ⟪u 1,X.pos (e (E (j,(r j i).1),(r j i).2)).val⟫_ℝ = _
    rw [second,he]

private theorem doubled_grid {I : Type} {t h : I → ℝ} {ξ : ℝ}
    (hu : Axes a u) (e : I × ℤ ≃ S)
    (first : ∀ i n, ⟪u 0,X.pos (e (i,n)).val⟫_ℝ = t i + (n:ℝ)/α)
    (second : ∀ i n, ⟪u 1,X.pos (e (i,n)).val⟫_ℝ = h i)
    (hα : 0 < α) (hbd : 4*(α^2+ξ^2) < 7/6)
    (E : ℤ × Bool ≃ I) (hc : PeriodCharacter k ξ h (fun i => verticalPhase α (t i)) E) :
    OnGrid X S a threshold := by
  have hm : PeriodCharacter k ξ h (fun i => freq (-α) (t i:ℂ)) E := by
    simpa only [vertical_freq] using hc
  obtain ⟨r,hr⟩ := hm.grid
  let v := (2*(-α)) • u 0 + (2*(-ξ)) • u 1
  have he : ‖v‖^2 = 4*(α^2+ξ^2) := by
    simp [v,norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
      hu.1.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide),hu.1.norm_eq_one, mul_pow, sq_abs]
    ring
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at he
    nlinarith [sq_nonneg ξ]
  refine ⟨v,?_,hv,?_,r,?_⟩
  · intro j
    simp [v,inner_add_right,real_inner_smul_right,hu.2 0 j,hu.2 1 j]
  · apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans one_le_threshold)).mp
    rw [he,threshold_sq]
    linarith [maximumD_bounds.1]
  intro i
  obtain ⟨⟨l,n⟩,rfl⟩ := e.surjective i
  obtain ⟨m,hm'⟩ := hr l
  refine ⟨m-2*n,?_⟩
  rw [show v = (2*(-α)) • u 0 + (2*(-ξ)) • u 1 from rfl,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,first,second]
  push_cast
  field_simp
  nlinarith [congrArg (fun x : ℝ => α*x) hm']

theorem rows_of_period (ha : LinearIndependent ℝ a) (ht : X.TranslationBounded)
    (hf : Flat X S a) (hd : DiskData q M) (hg : DiskGap X S a q M)
    (hp : ShortPeriod X S a 4) (hend : EndpointGrid) : Nonempty (FiberRows X S a q M) := by
  obtain ⟨u,hu,α,hα,I,t,h,e,htb,first,second,_⟩ := hp.orbits hf ha ht
  have hm : 0 < M := by linarith [hd.low]
  have hq := hd.pos
  have hα' : 0 < α := by linarith
  have hgap := hg.period_heightGap hu hα' e first second hm
  let k := q/α/2
  have hk : 0 < k := by unfold k; positivity
  have he : 2*k*α = q := by unfold k; field_simp
  rcases lt_or_ge k (Real.sqrt M) with hlow | hhigh
  · obtain ⟨τ,E,hE⟩ := exact_comb (by positivity) hlow htb hgap
    let f : S → ℤ := fun i => E.symm (e.symm i).1
    have hv (i : S) : ⟪u 1,X.pos i.val⟫_ℝ = τ + (f i:ℝ)/(q/α) := by
      obtain ⟨⟨l,n⟩,rfl⟩ := e.surjective i
      simp only [f,Equiv.symm_apply_apply,second,← hE,Equiv.apply_symm_apply]
    have hmin := hg.grid_min hu hq hm (by positivity : 0 < q/α) hv
    have hmax : (q/α)^2 ≤ 4*M := by
      have hsq := pow_le_pow_left₀ hk.le hlow.le 2
      rw [Real.sq_sqrt hm.le] at hsq
      unfold k at hsq
      linarith
    refine ⟨⟨u,α,q/α,fun j => t (E j),τ,
      (Equiv.prodComm ℤ ℤ).trans ((Equiv.prodCongr E (Equiv.refl ℤ)).trans e),
      hu,hα',by positivity,mul_div_cancel₀ _ hα'.ne',hmin,hmax,fun i j => first (E j) i,
      fun i j => (second (E j) i).trans (hE j)⟩⟩
  let s := Real.sqrt (M-α^2)
  have hw := period_bandwidth hd.low hd.high hq hd.density he hhigh hα (rfl : s = _)
  have hlt : α^2 < M := by linarith [hw.u_sq,hd.low]
  have hgap' := hg.period_phase_heightGap hu hα' e first second hlt
  have hp' : heightGap h (fun _ => 1) (2*k) (Real.sqrt M) := by
    rw [show 2*k = q/α by unfold k;ring]
    exact hgap
  have hunit (i : I) : ‖verticalPhase α (t i)‖ = 1 := by
    simp [verticalPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  obtain ⟨τ,τ',_,_,E,hE,hcases⟩ :=
    period_test_of_bounds hd.low hd.high hq hd.density he hhigh hα rfl htb hunit hp' hgap'
  rcases hcases with ⟨rfl,hop⟩ | ⟨_,ξ,hξ,hchar⟩
  · exact paired_rows hu e first second hα' hk he hw.k_sq.1
      (by linarith [hw.k_sq.2]) E (by simpa using hE) hop
  · exact rows_of_grid ha ht hf hd hg
      (doubled_grid hu e first second hα' (hw.doubled_normal_sq hξ) E hchar) hend

end Projected
