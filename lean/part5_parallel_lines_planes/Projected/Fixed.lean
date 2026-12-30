-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.ArrayEncode
public import Projected.ArrayUse
public import Projected.TransverseTest
public import Projected.HeightsGap
public import Projected.HeightTB

/-!
# Arbitrary row heights and shifts
Version 1.20. Uniform bounds permit repeated rows, a common horizontal test, and passage to the limit by row labels.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierTransform Filter
open scoped InnerProductSpace Classical Topology SchwartzMap

namespace RowArray

variable {N : ℕ → ℕ} {C δ d : ℝ} {a : Pair} {F : Family} {X : Config}

theorem Valid.transverse (h : Valid N C δ d a F) (he : Represents F X)
    (ht : X.TranslationBounded) (hg : X.UnitGap) : TransverseGap F δ d := by
  intro l r hl hr hD
  obtain ⟨u,hu⟩ := axes_exists h.ortho.linearIndependent
  obtain ⟨R,hR,hreg⟩ := disk_margin hl hr hD
  obtain ⟨g,k,hg',hk,hs,hg0,hk0,hiso⟩ := uniform_atom ht h.ortho hu (2*δ) hR
  have H := orthogonal_test hg h.ortho hu hl hr hg' hk (by
    intro s hs' t ht' x hx y hy
    linarith only [hreg s hs' t ht',hs x hx y hy])
  rw [hg0,hk0,mul_one,mul_one] at H
  obtain ⟨e,hpos⟩ := he
  let E := (Equiv.prodAssoc (Live F) ℤ Label).trans e
  have hp : (2 * δ : ℂ) * ((1/2:ℂ)*(l 0*r 0)) = (δ:ℂ)*l 0*r 0 := by ring
  have hsum := (E.hasSum_iff.mpr H).mul_left (2 * δ : ℂ)
  rw [hp] at hsum
  refine hsum.prod_fiberwise ?_
  rintro ⟨i,m⟩
  let f : Label → X.Site := fun z => e (i,m,z)
  have hinj : Function.Injective f :=
    fun _ _ h => congrArg (fun w => w.2.2) (e.injective h)
  have hc : Coset X (Set.range f) a (basis F i.val m) :=
    ⟨h.indep i.property m,h.hor _ i.property m,point F i.val m,Equiv.ofInjective _ hinj,hpos i m⟩
  have hv := hiso _ _ hc (h.covol _ i.property m)
  let t := (𝓕 l) (d * (m:ℝ) + offset F i.val) * (𝓕 r) (height F i.val)
  have hv' := (((Equiv.ofInjective f hinj).hasSum_iff.mpr hv).mul_left t).mul_left (2*δ:ℂ)
  have hδ : (2*δ:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h.δpos.ne')
  rw [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_left_comm (2*δ:ℂ),mul_inv_cancel₀ hδ,mul_one] at hv'
  refine hv'.congr_fun ?_
  intro z
  have heq : planarValue a l r (X.pos (e (i,m,z))) = t := by
    have ho (j : Fin 2) : ⟪a j,shift₂ (basis F i.val m) z⟫_ℝ = 0 := by
      simp [shift₂,inner_add_right,real_inner_smul_right,h.hor i.val i.property m 0 j,
        h.hor i.val i.property m 1 j]
    rw [hpos,site,planarValue,inner_add_right,inner_add_right,ho,ho,add_zero,add_zero,
      h.across _ i.property m,h.along _ i.property m]
  change (2 * δ : ℂ) * (planarValue a l r (X.pos (e (i,m,z))) *
    planarValue u g k (X.pos (e (i,m,z)))) = _
  rw [heq]
  rfl

theorem limiting_rows {C η : ℝ} {X : ℕ → Config} {t : ℕ → E4} {Z : Config}
    (hx : ∀ n, FixedRows C η (X n))
    (hv : Config.Vague (fun n => (X n).translate (t n)) Z) (hg : Z.UnitGap) :
    ∃ (N : ℕ → ℕ) (δ d : ℝ) (a : Pair) (G : Family), Valid N C δ d a G ∧
      Represents G Z ∧ δ ≤ 1 ∧ δ*d ≤ 2-η := by
  obtain ⟨R,hC,_,δmin,dmin,D,hδmin,hdmin,_,s,A,δ,d,hs,hb,ha,hδ,hd,_,hlo,hhi,hd₀,_,_,hη⟩ :=
    fixedRows_compact hx hv hg
  let Y := fun k => (X (s k)).translate (t (s k))
  have hv' : Config.Vague Y Z := hv.comp hs.tendsto_atTop
  obtain ⟨N,hN⟩ := uniform_counts hv'
  obtain ⟨M,K,F,hbound,hvalid,hrep⟩ := encode (Y := Y) (D := D)
    (fun n => R (s n)) (fun n => hC (s n)) (fun n => (hb n).2.2) hN
  obtain ⟨G,_,u,hu,hlim⟩ := (compact_family C D K).tendsto_subseq (x := F) hbound
  have hval : Valid M C δ d A G := valid_limit hlim (hδ.comp hu.tendsto_atTop)
    (hd.comp hu.tendsto_atTop) (ha.comp hu.tendsto_atTop)
    (hδmin.trans_le hlo) (hdmin.trans_le hd₀) (fun n => hvalid (u n))
  refine ⟨M,δ,d,A,G,hval,?_,hhi,hη⟩
  exact identify (hv'.comp hu.tendsto_atTop) hlim hval hdmin hd₀ (fun k => (hb (u k)).2.1)
    (fun k => hvalid (u k)) (fun k => hrep (u k))

end RowArray

theorem fixed_limit : FixedStep := by
  intro C η hη _ _ X t Z _ hx hv ht hg
  obtain ⟨_,_,_,_,_,h,he,hδ,hu⟩ := RowArray.limiting_rows (C := C) (η := η)
    (fun n => (hx n).2) hv hg
  have hgap := h.transverse he ht hg
  exact h.reduce he hδ hη hu ht hg (h.height_tb he ht) (hgap.unweighted h.dpos)
    (hgap.weighted h.dpos)

/-- Theorem 2. Start with locally finite occurrences of centered open-ball
density 1/2. Use orthonormal transverse coordinates. In the first class the
finite or countable rows have arbitrary heights and shifts, possibly repeated,
and common step d. Each position occurrence carries one nonempty translated
planar Bravais lattice without internal repetitions, of common area 2δ with
0 < δ ≤ 1 and covering radius at most C. Require 0 < δd ≤ 2−η with 0 < η < 2.
The bounds can depend only on C and η. In the second class, heights are
integers and each row has its own shift and reciprocal step in [24/25,1].
Each fiber is empty or a single translated planar Bravais lattice without
repetitions. The bounds here are absolute. In each class there are ε,a₀ > 0
such that displacements of at most ε per occurrence give energy at least the
checkerboard energy for 0 < a ≤ a₀. Periodic equality after displacement
forces congruence to D₄. -/
theorem theorem_two : MainTwo := comparison_two_of_fixed fixed_limit

end Projected
