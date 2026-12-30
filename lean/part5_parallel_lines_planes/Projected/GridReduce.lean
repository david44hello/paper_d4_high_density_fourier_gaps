-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.GridTest
public import Projected.GridPhase
public import Projected.HighLengths
public import Projected.Collapse

/-!
# From a translated grid to rows of combs
Version 1.00. Allow equality in the row bandwidth exactly at the simultaneous limiting values.
-/
@[expose] public section
noncomputable section
namespace Projected

open D4GaussianOptimality FourierGaps FourierGaps.Line
open scoped InnerProductSpace Matrix Classical

variable {X : Config} {S : Set X.Site} {a u : Pair} {q M k τ : ℝ}

theorem OnGrid.axes {B : ℝ} (hg : OnGrid X S a B) (ha : LinearIndependent ℝ a) :
    ∃ (u : Pair) (k τ : ℝ) (f : S → ℤ), Axes a u ∧ 0 < k ∧ k ≤ B ∧
      ∀ i, ⟪u 1,X.pos i.val⟫_ℝ = τ + (f i:ℝ)/k := by
  obtain ⟨v,hv,hne,hb,t,he⟩ := hg
  have hp := norm_pos_iff.mpr hne
  have hz : horizontal a (‖v‖⁻¹ • v) := fun j => by rw [real_inner_smul_right,hv j,mul_zero]
  obtain ⟨w,hw,hw0⟩ := axes_first ha hz (norm_smul_inv_norm (𝕜 := ℝ) hne)
  choose f hf using he
  let U : Pair := ![w 1,w 0]
  have hu : Axes a U := by
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [U,orthonormal_iff_ite.mp hw.1,hw.1.norm_eq_one]
    · intro i
      fin_cases i
      · exact hw.2 1
      · exact hw.2 0
  refine ⟨U,‖v‖,t/‖v‖,f,hu,hp,hb,fun i => ?_⟩
  change ⟪w 0,_⟫_ℝ = _
  rw [hw0,real_inner_smul_left,hf,← add_div,mul_comm,div_eq_mul_inv]

theorem rows_of_combs (hu : Axes a u) (hk : 0 < k) (hq : 0 < q)
    (hl : M ≤ k^2) (hh : k^2 ≤ 4*M) (f : S → ℤ)
    (hf : ∀ i, ⟪u 1,X.pos i.val⟫_ℝ = τ + (f i:ℝ)/k)
    (hc : ∀ j : ℤ, Comb (q/k) (fun i : {i : S // f i = j} => ⟪u 0,X.pos i.val.val⟫_ℝ)) :
    Nonempty (FiberRows X S a q M) := by
  choose t e he using hc
  let E : Label ≃ S := (Equiv.prodComm ℤ ℤ).trans
    ((Equiv.sigmaEquivProdOfEquiv (fun j => (e j).symm)).symm.trans (Equiv.sigmaFiberEquiv f))
  refine ⟨⟨u,q/k,k,t,τ,E,hu,div_pos hq hk,hk,div_mul_cancel₀ _ hk.ne',hl,hh,?_,?_⟩⟩
  · exact fun i j => he j i
  · intro i j
    rw [hf]
    change τ + ((f (e j i).val:ℤ):ℝ)/k = _
    rw [(e j i).property]

def EndpointGrid : Prop :=
  ∀ (X : Config) (S : Set X.Site) (a u : Pair) (τ : ℝ) (f : S → ℤ),
    Axes a u → DiskGap X S a (1/2) (1/2) →
    (∀ i, ⟪u 1,X.pos i.val⟫_ℝ = τ + (f i:ℝ)/threshold) →
    (∀ j : ℤ, Twins (((1/2)/threshold)/2) (fun i : {i : S // f i = j} =>
      ⟪u 0,X.pos i.val.val⟫_ℝ)) → Nonempty (FiberRows X S a (1/2) (1/2))

theorem rows_of_grid (ha : LinearIndependent ℝ a) (ht : X.TranslationBounded)
    (hf : Flat X S a) (hd : DiskData q M) (hg : DiskGap X S a q M)
    (hh : OnGrid X S a threshold) (hend : EndpointGrid) : Nonempty (FiberRows X S a q M) := by
  obtain ⟨u,k,τ,f,hu,hk,hk',he⟩ := hh.axes ha
  have hm : 0 < M := by linarith [hd.low]
  have hq := hd.pos
  have hlo : k^2 ≤ 1+Real.sqrt 3/2 := (pow_le_pow_left₀ hk.le hk' 2).trans_eq threshold_sq
  have hb : k^2 < 4*M := by linarith [maximumD_bounds.2,hd.low,show k^2 ≤ maximumD from hlo]
  obtain ⟨hmin,hr⟩ := grid_test ha hu hf ht hg hq hm hk hb τ f he
  have hgap := grid_gap_nonneg hd.low hd.density hmin hlo
  have heq : (q/k/2)^2 = q^2/(4*k^2) := by ring
  rcases hgap.eq_or_lt with hx|hx
  · obtain ⟨rfl,rfl,hk₂⟩ := (grid_gap_eq_iff hd.low hq hd.density hmin hlo).mp hx.symm
    have hkt : k = threshold := (sq_eq_sq₀ hk.le (zero_le_one.trans one_le_threshold)).mp
      (hk₂.trans threshold_sq.symm)
    subst k
    apply hend X S a u τ f hu hg he
    intro j
    obtain ⟨htb,hg'⟩ := hr j
    have hsq : Real.sqrt (1/2 - threshold^2/4) = 1/2/threshold/2 := by
      rw [show (1/2:ℝ) - threshold^2/4 = (1/2/threshold/2)^2 by linarith,Real.sqrt_sq (by positivity)]
    rw [hsq] at hg'
    exact endpoint_comb (by positivity) htb hg'
  apply rows_of_combs hu hk hq hmin hb.le f he
  intro j
  exact exact_comb (by positivity) (Real.lt_sqrt_of_sq_lt (by linarith only [heq,hx]))
    (hr j).1 (hr j).2

end Projected
