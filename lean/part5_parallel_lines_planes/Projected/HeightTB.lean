-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Uniform
import all FourierGaps.HeightCount

/-!
# Translation boundedness of row heights
Version 1.00. Column zero supplies a nearby site for each live row in a unit window.
-/

@[expose] public section
noncomputable section
namespace Projected.RowArray
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

variable {N : ℕ → ℕ} {C δ d : ℝ} {a : Pair} {F : Family} {X : Config}

private theorem Valid.zero_coset (h : Valid N C δ d a F)
    (e : Live F × ℤ × Label ≃ X.Site)
    (he : ∀ i m z, X.pos (e (i,m,z)) = site F i.val m z) (i : Live F) :
    Coset X (Set.range fun z => e (i,0,z)) a (basis F i.val 0) := by
  have hinj : Function.Injective (fun z : Label => e (i,0,z)) := by
    intro z w hzw
    exact congrArg (fun u => u.2.2) (e.injective hzw)
  exact ⟨h.indep i.property 0, h.hor _ i.property 0, point F i.val 0,
    Equiv.ofInjective _ hinj, he i 0⟩

private theorem Valid.zero_site_near (h : Valid N C δ d a F) (i : Live F)
    {c : Pair} {K x : ℝ} (hc : InPlane a c)
    (hr : Set.range (shift₂ c) = Set.range (shift₂ (basis F i.val 0)))
    (hk : ‖c‖ ≤ K) (hi : |height F i.val - x| ≤ 1) :
    ∃ z, ‖site F i.val 0 z - x • a 1‖ ≤ 2 * K + d + 1 := by
  let y := offset F i.val • a 0 + height F i.val • a 1 - point F i.val 0
  have hy : horizontal a y := by
    intro k
    fin_cases k <;>
      simp [y, inner_sub_right, inner_add_right, real_inner_smul_right,
        orthonormal_iff_ite.mp h.ortho, h.ortho.norm_eq_one,
        h.across _ i.property, h.along _ i.property]
  obtain ⟨z, hz⟩ := cover_pair h.ortho.linearIndependent hc hr hk hy
  have heq : site F i.val 0 z - x • a 1 =
      -(y - shift₂ (basis F i.val 0) z) + offset F i.val • a 0 +
        (height F i.val - x) • a 1 := by
    simp only [site, y, sub_smul]
    abel
  refine ⟨z, ?_⟩
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rwa [norm_neg]
  · rw [norm_smul, Real.norm_eq_abs, h.ortho.norm_eq_one, mul_one]
    exact h.shift _ i.property
  · rwa [norm_smul, Real.norm_eq_abs, h.ortho.norm_eq_one, mul_one]

/-- The height list is translation bounded, counting each live row separately. -/
theorem Valid.height_tb (h : Valid N C δ d a F) (he : Represents F X)
    (ht : X.TranslationBounded) : LineTB (fun i : Live F => height F i.val) := by
  obtain ⟨e, he⟩ := he
  obtain ⟨K, _, hK⟩ := uniform_pair ht (2 * δ)
  obtain ⟨M, hM⟩ := height_ball_sites ht (2 * K + d + 1)
  refine ⟨M, fun x => ?_⟩
  obtain ⟨s, hs, hmem⟩ := hM (x • a 1)
  refine ⟨s.image (fun p => (e.symm p).1), Finset.card_image_le.trans hs, ?_⟩
  intro i hi
  obtain ⟨c, hc, hr, hk⟩ := hK (h.zero_coset e he i) (h.covol _ i.property 0).le
  obtain ⟨z, hz⟩ := h.zero_site_near i hc hr hk hi
  refine Finset.mem_image.mpr ⟨e (i,0,z), hmem _ ?_, by simp⟩
  rwa [he]

end Projected.RowArray
