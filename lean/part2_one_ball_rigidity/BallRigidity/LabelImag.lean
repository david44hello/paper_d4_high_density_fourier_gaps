-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

private theorem label_hasSum_im {ι : Type} {f : ι → ℂ} {z : ℂ}
    (h : HasSum f z) :
    HasSum (fun i => (f i).im) z.im := by
  have ht : Tendsto (fun F : Finset ι => ∑ i ∈ F, f i)
      atTop (𝓝 z) := h
  have hfin (F : Finset ι) :
      (∑ i ∈ F, f i).im = ∑ i ∈ F, (f i).im :=
    map_sum Complex.imCLM f F
  change Tendsto (fun F : Finset ι => ∑ i ∈ F, (f i).im)
    atTop (𝓝 z.im)
  simpa only [Function.comp_def, hfin] using
    (Complex.continuous_im.tendsto z).comp ht

theorem Fixed.imag_label {X : Config} {n : E4} (D : Fixed X n)
    (T : TimeProfile) (Q : Screen) :
    ∀ᶠ P : ℝ in atTop, ∀ R : ℝ, P^64 ≤ R → ∀ y : E4, 0 ≤ ⟪y,n⟫_ℝ →
    Summable (fun x : D4 => packet n T.A Q.K P R (x.val-y)) →
    HasSum (fun i => (packet n T.A Q.K P R ((D.label i).val-y)).im)
      (∑' x : D4, packet n T.A Q.K P R (x.val-y)).im := by
  obtain ⟨H, huniq⟩ := D.unique
  obtain ⟨K, hcover⟩ := D.covers
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (H + 1),
    eventually_ge_atTop K] with P hP hH hK
  intro R hR y hy hs
  have hPR : P ≤ R :=
    (le_self_pow₀ hP (by decide : 64 ≠ 0)).trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le (hP.trans hPR)
  let f (x : D4) := packet n T.A Q.K P R (x.val-y)
  let g (x : D4) := (f x).im
  have him : HasSum g (∑' x, f x).im := label_hasSum_im hs.hasSum
  -- Shallow labels have zero imaginary contribution.
  have hzero (x : D4) (hx : ¬ R ≤ ⟪x.val,n⟫_ℝ) : g x = 0 := by
    have ht : coord n R (x.val-y) ≤ 3/2 := by
      rw [coord, real_inner_comm, inner_sub_left, div_le_iff₀ hR0]
      linarith only [lt_of_not_ge hx, hy, hR0]
    simp only [g, f, packet, Complex.mul_im, Complex.ofReal_im,
      (T.late _ ht).1, mul_zero, zero_mul, add_zero]
  -- Choose a site above each deep lattice label.
  let S := {x : D4 // R ≤ ⟪x.val,n⟫_ℝ}
  have hpre (x : S) : ∃ i : X.Site, D.label i = x.val :=
    hcover x.val (hK.trans (hPR.trans x.property))
  choose pick hpick using hpre
  have hinj : Function.Injective pick := by
    intro x z h
    exact Subtype.ext ((hpick x).symm.trans
      ((congrArg D.label h).trans (hpick z)))
  -- Every site with a deep label lies above the uniqueness threshold.
  have hsite (i : X.Site) (hi : i ∉ Set.range pick) :
      (g ∘ D.label) i = 0 := by
    apply hzero (D.label i)
    intro hd
    have hb := abs_real_inner_le_norm (D.u i) n
    rw [D.unit, mul_one] at hb
    have hlo := (abs_le.mp (hb.trans (D.u_le i))).1
    rw [Fixed.u, inner_sub_left] at hlo
    have hpos : H ≤ ⟪X.pos i,n⟫_ℝ := by
      linarith only [hH, hPR, hd, hlo]
    let x : S := ⟨D.label i, hd⟩
    exact hi ⟨x, huniq i hpos (pick x) (hpick x)⟩
  -- Restrict the lattice sum to deep labels and reindex by their sites.
  have hval : Function.Injective (Subtype.val : S → D4) :=
    Subtype.val_injective
  have hoff (x : D4) (hx : x ∉ Set.range (Subtype.val : S → D4)) :
      g x = 0 :=
    hzero x (fun h => hx ⟨⟨x, h⟩, rfl⟩)
  have hdeep : HasSum (fun x : S => g x.val) (∑' x, f x).im :=
    (hval.hasSum_iff hoff).mpr him
  change HasSum (g ∘ D.label) (∑' x, f x).im
  apply (hinj.hasSum_iff hsite).mp
  refine hdeep.congr_fun ?_
  intro x
  exact congrArg g (hpick x)

end BallRigidity

end

end
