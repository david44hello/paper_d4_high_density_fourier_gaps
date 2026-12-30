-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.HarmonicTest
public import Projected.CombSampling
public import Projected.SmallLines

/-!
# The transverse spectrum of an axial harmonic
Version 1.00. Sum the four-dimensional test over the occurrences in each fiber before summing over transverse labels.
-/

@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps FourierGaps.Line FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Classical

variable {X : Config} {v p : E4} {b : Frame} {q : ℝ} {k : ℤ}

def harmonic (q : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) * (q : ℂ))

theorem harmonic_unit (q : ℝ) (k : ℤ) (t : ℝ) : ‖harmonic q k t‖ = 1 := by
  simp [harmonic, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Each axial test probes one harmonic, with no constraint on the shifts of other fibers. -/
def FiberSample (X : Config) (b : Frame) (v p : E4) (q : ℝ) (k : ℤ) (A : Triple → ℂ) : Prop :=
  ∀ (m : Fin 3 → ℤ) (φ : Test), φ (k*q) = 1 →
    (∀ j : ℤ, j ≠ k → φ (j*q) = 0) →
    HasSum (fun i : lineSites X b p m => (𝓕 φ) ⟪v, X.pos i.val - p⟫_ℝ) (A (labels.symm m))

private theorem line_equiv (f : X.Site → Fin 3 → ℤ)
    (hf : ∀ x i, ⟪b i, X.pos x - p⟫_ℝ = (f x i : ℝ)) :
    ∃ e : (Σ m, lineSites X b p m) ≃ X.Site, ∀ m i, e ⟨m,i⟩ = i.val := by
  have hm (x : X.Site) : x ∈ lineSites X b p (f x) := hf x
  have he (m) (i : lineSites X b p m) : f i.val = m :=
    funext fun k => Int.cast_injective (α := ℝ) ((hf i.val k).symm.trans (i.property k))
  refine ⟨{
    toFun := fun z => z.2.val
    invFun := fun x => ⟨f x, ⟨x, hm x⟩⟩
    left_inv := ?_
    right_inv := fun _ => rfl }, fun _ _ => rfl⟩
  rintro ⟨m,i⟩
  apply Sigma.ext (he m i)
  apply (Subtype.heq_iff_coe_eq ?_).mpr
  · rfl
  · change ∀ x, x ∈ lineSites X b p (f i.val) ↔ x ∈ lineSites X b p m
    simp only [he m i, iff_self, implies_true]

theorem sample_boxGap (hg : X.UnitGap) (hn : NormalFrame v b)
    (hf : ∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - p⟫_ℝ = (n:ℝ))
    (hq : 0 < q) (hk : k ≠ 0) {A : Triple → ℂ} (hs : FiberSample X b v p q k A) :
    BoxGap₃ A (b 0) (b 1) (b 2) (1-((k:ℝ)*q)^2) := by
  intro f g h hfc hgc hhc ht
  obtain ⟨φ,F,hφ,hz,hFc,hF0,hFs,hF⟩ := harmonic_test hn hq hk f g h hfc hgc hhc ht
  choose n he using hf
  have ha (j : Fin 3) : IntegralOn X (b j) := by
    intro i l
    refine ⟨n i j - n l j, ?_⟩
    rw [Int.cast_sub, ← he, ← he, ← inner_sub_right, sub_sub_sub_cancel_right]
  have hsum := gap_extension (gap_recenter hg p) (Set.range (shift b))
    (by rintro _ ⟨l,rfl⟩; exact (IntegralOn.shift ha l).translate _) F hFc
    (by intro x hx; obtain ⟨l, hl⟩ := hFs x hx; exact ⟨_, ⟨l,rfl⟩, hl⟩)
    (by rintro _ ⟨l,rfl⟩ _; exact hF0 l)
  have hz0 : F 0 = 0 := by simpa [shift] using hF0 0
  rw [hz0,mul_zero] at hsum
  have hscaled := hsum.mul_left (covol b : ℂ)⁻¹
  rw [mul_zero] at hscaled
  obtain ⟨e,hE⟩ := line_equiv n he
  let w (m : Fin 3 → ℤ) := atInt f (m 0) * atInt g (m 1) * atInt h (m 2)
  have H : HasSum (fun m : Fin 3 → ℤ => A (labels.symm m) * w m) 0 := by
    refine (e.hasSum_iff.mpr hscaled).sigma ?_
    intro m
    refine ((hs m φ hφ hz).mul_right (w m)).congr_fun ?_
    intro i
    change (covol b : ℂ)⁻¹ * (𝓕 F) (X.pos (e ⟨m,i⟩) + -p) =
      (𝓕 φ) ⟪v, X.pos i.val - p⟫_ℝ * w m
    rw [hE, ← sub_eq_add_neg, hF, i.property 0, i.property 1, i.property 2]
    rfl
  refine (labels.hasSum_iff.mpr H).congr_fun ?_
  intro z
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rfl

theorem comb_boxGap (hg : X.UnitGap) (hn : NormalFrame v b)
    (hf : ∀ i j, ∃ n : ℤ, ⟪b j, X.pos i - p⟫_ℝ = (n:ℝ))
    (hq : 0 < q) (hk : k ≠ 0) (s : (Fin 3 → ℤ) → ℝ)
    (hcomb : ∀ m, ∃ e : ℤ ≃ lineSites X b p m, ∀ j,
      ⟪v, X.pos (e j).val - p⟫_ℝ = s m + (j : ℝ) / q) :
    BoxGap₃ (fun z => harmonic q k (s (labels z))) (b 0) (b 1) (b 2) (1-((k:ℝ)*q)^2) := by
  have hs : FiberSample X b v p q k (fun z => (q:ℂ) * harmonic q k (s (labels z))) := by
    intro m φ hφ hz
    obtain ⟨e,he⟩ := hcomb m
    have hh := comb_sampling_equiv (p := fun i : lineSites X b p m => ⟪v, X.pos i.val - p⟫_ℝ)
      hq e he k φ hz
    rw [hφ, mul_one] at hh
    simp only [Equiv.apply_symm_apply]
    exact hh
  intro f g h hfc hgc hhc ht
  have hs' := (sample_boxGap hg hn hf hq hk hs f g h hfc hgc hhc ht).mul_left (q:ℂ)⁻¹
  rw [mul_zero] at hs'
  refine hs'.congr_fun ?_
  intro z
  rw [mul_assoc (q:ℂ), inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq.ne')]

end Projected
