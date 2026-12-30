-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Uniform
public import Projected.AtomFormula
public import Projected.PlaneTest

/-!
# Testing at horizontal frequency zero
Version 1.00. Translation boundedness supplies a common neighborhood isolating the central atom of every lattice.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality FourierTransform
open scoped InnerProductSpace Classical Matrix SchwartzMap

theorem disk_margin {l r : Test} {M : ℝ} (hl : HasCompactSupport l)
    (hr : HasCompactSupport r) (hd : InDisk l r M) :
    ∃ ε > 0, ∀ x ∈ tsupport l, ∀ y ∈ tsupport r, x^2+y^2+ε < M := by
  have ho : IsOpen {z : ℝ × ℝ × ℝ | z.2.1^2 + z.2.2^2 + z.1 < M} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U,V,hu,_,h0,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (hl.isCompact.prod hr.isCompact) ho (by
      rintro ⟨s,x,y⟩ ⟨hs,hx,hy⟩
      change s = 0 at hs
      change x^2+y^2+s < M
      rw [hs,add_zero]; exact hd x hx y hy)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu 0 (h0 (Set.mem_singleton _))
  have hm : δ/2 ∈ U := hsub (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  exact ⟨δ/2,half_pos hδ,fun x hx y hy => @h (δ/2,x,y) ⟨hm,hv ⟨hx,hy⟩⟩⟩

theorem orthogonal_test {X : Config} {a u : Pair} {l r g h : Test} (hg : X.UnitGap)
    (ha : Orthonormal ℝ a) (hu : Axes a u) (hl : HasCompactSupport l)
    (hr : HasCompactSupport r) (hgc : HasCompactSupport g) (hh : HasCompactSupport h)
    (hd : ∀ s ∈ tsupport l, ∀ t ∈ tsupport r, ∀ x ∈ tsupport g, ∀ y ∈ tsupport h,
      s^2+t^2+x^2+y^2 < 1) :
    HasSum (fun i => planarValue a l r (X.pos i) * planarValue u g h (X.pos i))
      ((1/2:ℂ) * (l 0 * r 0 * g 0 * h 0)) := by
  obtain ⟨hi,hv⟩ := pair_volume ha.linearIndependent hu.1.linearIndependent hu.2
  have harea : area a = 1 := by
    simp [area,ha.norm_eq_one,ha.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)]
  rw [harea,hu.area_eq_one,one_mul] at hv
  let H : Fin 4 → Test := ![l,r,g,h]
  have hc : ∀ j, HasCompactSupport (H j) := by
    intro j; fin_cases j
    · exact hl
    · exact hr
    · exact hgc
    · exact hh
  obtain ⟨F,hFc,he,hF⟩ := tensor_in_basis hi H hc
  let e := latticeLinearEquiv (pairFrame a u) hi
  have hs (k : Fin 4) : tsupport F ⊆ (fun x => e.symm x k) ⁻¹' tsupport (H k) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by fun_prop))
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    change F (e y) ≠ 0 at hx
    rw [show F (e y) = _ from he y] at hx
    change e.symm (e y) k ∈ tsupport (H k)
    rw [e.symm_apply_apply]
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx k (Finset.mem_univ _))
  have hball : tsupport F ⊆ Metric.ball 0 1 := by
    intro w hw
    let y := e.symm w
    have ht := hd (y 0) (hs 0 hw) (y 1) (hs 1 hw) (y 2) (hs 2 hw) (y 3) (hs 3 hw)
    rw [Metric.mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    have heq : w = y 0 • a 0 + y 1 • a 1 + y 2 • u 0 + y 3 • u 1 := by
      calc
        w = e y := (e.apply_symm_apply w).symm
        _ = _ := by rw [show e y = _ from latticeLinearEquiv_apply _ hi y, Fin.sum_univ_four]; rfl
    rw [heq,one_pow]
    have hnorm := hu.split_norm (y 0) (y 1) (y 2) (y 3) (0,0)
    simp only [shift₂,Int.cast_zero,zero_smul,add_zero,sub_zero] at hnorm
    rw [hnorm,norm_add_sq_real]
    simpa [norm_smul,ha.norm_eq_one,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
      ha.inner_eq_zero (show (0:Fin 2) ≠ 1 by decide)] using ht
  have h0 := he 0
  rw [map_zero,Fin.prod_univ_four] at h0
  change F 0 = l 0 * r 0 * g 0 * h 0 at h0
  have H' := hg F hFc hball
  rw [h0] at H'
  refine H'.congr_fun ?_
  intro i
  have hf := hF (X.pos i)
  rw [hv,Complex.ofReal_one,inv_one,one_mul,Fin.prod_univ_four] at hf
  rw [hf]
  exact (mul_assoc _ _ _).symm

theorem uniform_atom {X : Config} (ht : X.TranslationBounded) {a u : Pair}
    (ha : Orthonormal ℝ a) (hu : Axes a u) (D : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ g h : Test, HasCompactSupport g ∧ HasCompactSupport h ∧ InDisk g h R ∧
      g 0 = 1 ∧ h 0 = 1 ∧
      ∀ S : Set X.Site, ∀ b, Coset X S a b → area b = D →
        HasSum (fun i : S => planarValue u g h (X.pos i.val)) ((D⁻¹:ℝ):ℂ) := by
  obtain ⟨K,hK,hb⟩ := uniform_pair ht D
  obtain ⟨g,h,hP⟩ := packet_exists (y := 0) (ε := 1/K) ha.linearIndependent hu
    (fun _ => inner_zero_right _) (by simpa using hR) (by positivity)
  refine ⟨g,h,hP.compact₁,hP.compact₂,hP.disk,by simpa [hcoords] using hP.value₁,
    by simpa [hcoords] using hP.value₂,?_⟩
  intro S b hcos hv
  obtain ⟨c,hi,hr,hk⟩ := hb hcos hv.le
  have hsep (w : E4) (hw : w ∈ planeDual a b) (h : ‖w-0‖ < 1/K) : w = 0 := by
    rw [sub_zero] at h
    exact small_dual_zero ha.linearIndependent hi hr hk hw ((lt_div_iff₀ hK).mp h)
  obtain ⟨p,e,he⟩ := hcos.2.2
  have hz : (0:E4) ∈ planeDual a b := ⟨fun _ => inner_zero_right _,fun k => ⟨0,by simp⟩⟩
  have hh := coset_sum hcos hu ha.linearIndependent (e 0) g h
  rw [hv,transform_isolated hP hsep,ite_eq_left hz] at hh
  simpa only [neg_zero,phase4,inner_zero_left,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,mul_one] using hh

end Projected
