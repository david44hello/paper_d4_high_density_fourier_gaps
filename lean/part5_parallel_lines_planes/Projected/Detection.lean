-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.AllFibers
public import Projected.Recover
public import Projected.DiskShift
public import Projected.ProductPoisson

/-!
# Localizing the common normal
Version 1.00. Use two arbitrary nearby-frequency probes to select a fiber. The tests of the normal may use any horizontal axes.
-/
@[expose] public section
noncomputable section
namespace Projected
open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace Matrix Classical

def synth (u : Pair) (s t : ℝ) := s • u 0 + t • u 1

def NearTest (u : Pair) (ν : E4) (ε : ℝ) (g h : Test) : Prop :=
  HasCompactSupport g ∧ HasCompactSupport h ∧
    ∀ s ∈ tsupport g, ∀ t ∈ tsupport h, dist (synth u s t) ν < ε

def Saturated (X : Config) (S : Set X.Site) (a : Pair) (w : E4) : Prop :=
  horizontal a w ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i : S, phase4 (-w) (X.pos i.val) = c

def Detects {X : Config} (D : Mixed X) (ν : E4) : Prop :=
  ∀ δ > 0, ∃ A B : Label → ℂ,
    SliceArcs 0.17 A ∧ SliceArcs 0.17 B ∧ (∃ z, A z ≠ 0) ∧ (∃ z, B z ≠ 0) ∧
    ∀ z, A z ≠ 0 → B z ≠ 0 →
      ∃ w, dist w ν < δ ∧ Saturated X (D.fiber z) D.a w

variable {X : Config} {a u : Pair} {ν : E4} {ε : ℝ} {g h : Test}

theorem Axes.synth_horizontal (hu : Axes a u) (s t : ℝ) : horizontal a (synth u s t) := by
  intro i
  simp [synth,inner_add_right,real_inner_smul_right,hu.2 0 i,hu.2 1 i]

theorem Axes.synth_sq (hu : Axes a u) (s t : ℝ) : ‖synth u s t‖^2 = s^2+t^2 := by
  simp [synth,norm_add_sq_real,norm_smul,Real.norm_eq_abs,hu.1.norm_eq_one,
    real_inner_smul_left,real_inner_smul_right,hu.1.inner_eq_zero (by decide : (0:Fin 2) ≠ 1)]

theorem Axes.synth_coords (hu : Axes a u) (s t : ℝ) :
    hcoords u (synth u s t) 0 = s ∧ hcoords u (synth u s t) 1 = t := by
  simp [hcoords,synth,inner_add_right,real_inner_smul_right,hu.1.norm_eq_one,
    orthonormal_iff_ite.mp hu.1]

theorem Axes.coords_synth (hu : Axes a u) (ha : LinearIndependent ℝ a) (hν : horizontal a ν) :
    synth u (hcoords u ν 0) (hcoords u ν 1) = ν := by
  simpa only [Fin.sum_univ_two, synth] using (hu.eq_sum_hcoords ha hν).symm

theorem NearTest.disk (H : NearTest u ν ε g h) (hu : Axes a u) {R : ℝ}
    (hR : ‖ν‖+ε ≤ Real.sqrt R) : InDisk g h R := by
  intro s hs t ht
  have hl := H.2.2 s hs t ht
  have hlt : ‖synth u s t‖ < Real.sqrt R := by
    linarith [dist_zero_right (synth u s t),dist_triangle (synth u s t) ν 0,dist_zero_right ν]
  rw [← hu.synth_sq]
  exact (Real.lt_sqrt (norm_nonneg _)).mp hlt

theorem NearTest.zero (H : NearTest u ν ε g h) (he : ε ≤ ‖ν‖) : g 0*h 0 = 0 := by
  by_contra hn
  have hd := H.2.2 0 (subset_tsupport g (left_ne_zero_of_mul hn)) 0
    (subset_tsupport h (right_ne_zero_of_mul hn))
  simp [synth] at hd
  exact he.not_gt hd

theorem NearTest.recenter (H : NearTest u ν ε g h) (hu : Axes a u)
    (ha : LinearIndependent ℝ a) {w : E4} (hw : horizontal a w)
    (hd : dist w ν < ε) {M : ℝ} (hm : (2*ε)^2 ≤ M) :
    ∀ s ∈ tsupport g, ∀ t ∈ tsupport h,
      (s - hcoords u w 0)^2 + (t - hcoords u w 1)^2 < M := by
  intro s hs t ht
  have hnear : dist (synth u s t) w < 2*ε := by
    linarith [H.2.2 s hs t ht, dist_triangle_right (synth u s t) w ν]
  have he : synth u (s - hcoords u w 0) (t - hcoords u w 1) = synth u s t - w := by
    have heq := hu.coords_synth ha hw
    unfold synth at *
    rw [sub_smul, sub_smul, sub_add_sub_comm, heq]
  rw [← hu.synth_sq, he, ← dist_eq_norm]
  exact (pow_lt_pow_left₀ hnear dist_nonneg (by decide : 2 ≠ 0)).trans_le hm

namespace Mixed
variable (D : Mixed X)

theorem eval_at (hu : Axes D.a u) (hn : NearTest u ν ε g h)
    {z : Label} {w : E4} (hw : horizontal D.a w) (hd : dist w ν < ε)
    (hm : (2*ε)^2 ≤ D.M) {c : ℂ} (hp : ∀ i : D.fiber z, phase4 (-w) (X.pos i.val) = c) :
    D.eval u 0 g h z = dualSample u g h w * c := by
  have H := (D.disk z).shift D.ha (D.flat z) hu hw hp 0 hn.1 hn.2.1
    (hn.recenter hu D.ha hw hd hm)
  have hh := (D.eval_sum hu 0 g h z).unique H
  have he : phase4 w 0 = 1 := by simp [phase4]
  rw [he,mul_one] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.data.pos.ne')
  rw [hh,dualSample]
  ring

end Mixed
end Projected
