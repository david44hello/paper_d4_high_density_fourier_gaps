-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.JointProbe

/-!
# Local identities for test sums
Version 1.00. A signal records how a test sum evaluates whenever there is a
saturated frequency near the normal. The two wider tests propagate local
product identities to every plane. No representation theorem for distributions
supported at a point is needed.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps Filter
open scoped InnerProductSpace Classical Topology

set_option autoImplicit false

variable {X : Config} {D : Mixed X} {ν : E4}
  {A B C H : Label → ℂ} {F G J K : E4 → ℂ}

structure LocalSignal (D : Mixed X) (ν : E4) (F : E4 → ℂ) (A : Label → ℂ) : Prop where
  bound : ∃ R : ℝ, ∀ z, ‖A z‖ ≤ R
  gap : BoxGap₂ A (D.a 0) (D.a 1) (1-0.537)
  sample : ∀ᶠ w in 𝓝 ν, ∀ z c, horizontal D.a w →
    (∀ i : D.fiber z, phase4 (-w) (X.pos i.val) = c) → A z = F w * c

namespace LocalSignal

theorem arcs (h : LocalSignal D ν F A) (hs : D.Short) :
    SliceArcsAt (1/2) 0.045 A ∧ ArcBox A :=
  h.gap.aperture_537 h.bound D.ha D.hu hs.1 hs.2

theorem congr (h : LocalSignal D ν F A) (he : ∀ᶠ w in 𝓝 ν, F w = G w) :
    LocalSignal D ν G A := by
  refine ⟨h.bound,h.gap,?_⟩
  filter_upwards [h.sample,he] with w hw h'
  intro z c ha hp
  rw [hw z c ha hp,h']

theorem sub_scaled (h : LocalSignal D ν F A) (h' : LocalSignal D ν G B) (b : ℂ) :
    LocalSignal D ν (fun w => F w - b * G w) (fun z => A z - b * B z) := by
  constructor
  · obtain ⟨R,hR⟩ := h.bound
    obtain ⟨S,hS⟩ := h'.bound
    refine ⟨R + ‖b‖ * S,fun z => (norm_sub_le _ _).trans ?_⟩
    rw [norm_mul]
    exact add_le_add (hR z) (mul_le_mul_of_nonneg_left (hS z) (norm_nonneg _))
  · intro f g hf hg hn
    have ht := (h.gap f g hf hg hn).sub ((h'.gap f g hf hg hn).mul_left b)
    simpa only [mul_zero,sub_zero,sub_mul,mul_assoc] using ht
  · filter_upwards [h.sample,h'.sample] with w hw hw'
    intro z c ha hp
    rw [hw z c ha hp,hw' z c ha hp,sub_mul,mul_assoc]

theorem unit (h : LocalSignal D ν (fun _ => 1) A) (hs : D.Short) (hd : Detects D ν) :
    ∀ z, ‖A z‖ = 1 := by
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff.mp h.sample
  obtain ⟨a,b,ha,hb,ha',hb',hab⟩ := hd δ hδ
  apply ha.two_tests_modulus hb (h.arcs hs).1.forget ha' hb'
  intro z hz hz'
  obtain ⟨w,hw,hh,c,hc,hp⟩ := hab z hz hz'
  rw [hm hw z c hh hp,one_mul,hc]

theorem product (h : LocalSignal D ν F A) (h' : LocalSignal D ν G B)
    (k : LocalSignal D ν J C) (k' : LocalSignal D ν K H)
    (hs : D.Short) (hd : Detects D ν)
    (he : ∀ᶠ w in 𝓝 ν, F w * G w = J w * K w) :
    ∀ z, A z * B z = C z * H z := by
  have hlocal := (((h.sample.and h'.sample).and (k.sample.and k'.sample)).and he)
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff.mp hlocal
  obtain ⟨a,b,ha,hb,ha',hb',hab⟩ := hd δ hδ
  apply ha.two_tests_product hb (h.arcs hs).1 (h'.arcs hs).1 (k.arcs hs).1 (k'.arcs hs).1 ha' hb'
  intro z hz hz'
  obtain ⟨w,hw,hh,c,_,hp⟩ := hab z hz hz'
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,he'⟩ := hm hw
  rw [h₁ z c hh hp,h₂ z c hh hp,h₃ z c hh hp,h₄ z c hh hp,
    mul_mul_mul_comm,he',mul_mul_mul_comm]

/-- For a one-variable factor, inversion after subtracting a constant shows
that the normalized evaluation can only equal the value at the center. -/
theorem value (h : LocalSignal D ν F A) (k : LocalSignal D ν (fun _ => 1) C)
    (hs : D.Short) (hd : Detects D ν)
    (hinv : ∀ b : ℂ, F ν ≠ b → ∃ G B, LocalSignal D ν G B ∧
      ∀ᶠ w in 𝓝 ν, (F w - b)*G w = 1) :
    ∀ z, A z = F ν * C z := by
  intro z
  have hc : C z ≠ 0 := norm_ne_zero_iff.mp (by rw [k.unit hs hd z]; norm_num)
  let b := A z / C z
  have he : b * C z = A z := div_mul_cancel₀ _ hc
  suffices F ν = b by rw [this,he]
  by_contra hn
  obtain ⟨g,B,hg,hinv'⟩ := hinv b hn
  have hp := (h.sub_scaled k b).product hg k k hs hd (by simpa only [mul_one] using hinv') z
  rw [he,sub_self,zero_mul] at hp
  exact (mul_ne_zero hc hc) hp.symm

end LocalSignal

end Projected
