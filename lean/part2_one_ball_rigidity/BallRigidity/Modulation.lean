-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.BandData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem make_modified {θ : Probe4} (hc : HasCompactSupport θ) (φ : Probe4) (t : ℝ) :
    ∃ ψ : Probe4, modified θ φ ψ t := by
  let f := fun k : E4 => θ k * (1 - φ (t • k))
  have hs : tsupport f ⊆ tsupport θ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    exact fun x hx => subset_tsupport _ (left_ne_zero_of_mul hx)
  have hfc : HasCompactSupport f :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport _) hs
  have hd : ContDiff ℝ ∞ f := by
    have hm : ContDiff ℝ ∞ (fun k : E4 => t • k) := by fun_prop
    exact (θ.smooth ⊤).mul (contDiff_const.sub ((φ.smooth ⊤).comp hm))
  exact ⟨HasCompactSupport.toSchwartzMap hfc hd, fun _ => rfl⟩

theorem modified.subset {θ φ ψ : Probe4} {t : ℝ} (hm : modified θ φ ψ t) :
    tsupport ψ ⊆ tsupport θ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro k hk
  change ψ k ≠ 0 at hk
  rw [hm] at hk
  exact subset_tsupport _ (left_ne_zero_of_mul hk)

theorem modified.add {θ₁ θ₂ φ ψ₁ ψ₂ : Probe4} {t : ℝ}
    (h₁ : modified θ₁ φ ψ₁ t) (h₂ : modified θ₂ φ ψ₂ t) :
    modified (θ₁+θ₂) φ (ψ₁+ψ₂) t := by
  intro k
  change ψ₁ k + ψ₂ k = (θ₁ k + θ₂ k) * _
  rw [h₁, h₂, add_mul]

theorem modified.unique {θ φ ψ₁ ψ₂ : Probe4} {t : ℝ}
    (h₁ : modified θ φ ψ₁ t) (h₂ : modified θ φ ψ₂ t) : ψ₁ = ψ₂ := by
  ext1 k
  exact (h₁ k).trans (h₂ k).symm

theorem delta_add (ψ₁ ψ₂ : Probe4) (S : ℝ) (r x : E4) :
    deltaAt (ψ₁+ψ₂) S r x = deltaAt ψ₁ S r x + deltaAt ψ₂ S r x := by
  simp only [deltaAt, scaledDiff, FourierTransform.fourier_add, SchwartzMap.add_apply,
    add_sub_add_comm, mul_add, Complex.add_re]

theorem control_add {φ θ₁ θ₂ : Probe4} {a : ℝ} {v : E4}
    (hc : HasCompactSupport θ₁) (hc' : HasCompactSupport θ₂)
    (h₁ : PieceControl a φ θ₁ v) (h₂ : PieceControl a φ θ₂ v) :
    PieceControl a φ (θ₁ + θ₂) v := by
  obtain ⟨C, hC, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  refine ⟨C+B, add_pos hC hB, ?_⟩
  intro e δ f N D j t r ψ S he he1 hδ hg hj ht ht1 hr hm
  obtain ⟨p, hp⟩ := make_modified hc φ t
  obtain ⟨q, hq⟩ := make_modified hc' φ t
  obtain ⟨sp, bp⟩ := h₁ D j t r p he he1 hδ hg hj ht ht1 hr hp
  obtain ⟨sq, bq⟩ := h₂ D j t r q he he1 hδ hg hj ht ht1 hr hq
  have hid : sumTerm D v ψ S r = (fun x => sumTerm D v p S r x + sumTerm D v q S r x) := by
    rw [hm.unique (hp.add hq)]
    funext x
    rw [sumTerm, delta_add, mul_add]
    rfl
  rw [hid]
  refine ⟨sp.add sq, ?_⟩
  rw [sp.tsum_add sq]
  refine (abs_add_le _ _).trans ((add_le_add bp bq).trans_eq ?_)
  dsimp only [S]
  ring

theorem all_controls {a : ℝ} (θ φ : Probe4) (v w : E4)
    (hv : PieceControl a φ θ v) (hw : PieceControl a φ θ w) :
    PieceControl a φ θ (v+w) := by
  obtain ⟨C, hC, hu⟩ := hv
  obtain ⟨B, hB, hw'⟩ := hw
  refine ⟨C+B, add_pos hC hB, ?_⟩
  intro e δ f N D j t r ψ S he he1 hδ hg hj ht ht1 hr hm
  obtain ⟨sp, bp⟩ := hu D j t r ψ he he1 hδ hg hj ht ht1 hr hm
  obtain ⟨sq, bq⟩ := hw' D j t r ψ he he1 hδ hg hj ht ht1 hr hm
  have hid : sumTerm D (v+w) ψ S r =
      (fun x => sumTerm D v ψ S r x + sumTerm D w ψ S r x) := by
    funext x
    simp only [sumTerm, inner_add_left, add_mul]
  rw [hid]
  refine ⟨sp.add sq, ?_⟩
  rw [sp.tsum_add sq]
  refine (abs_add_le _ _).trans ((add_le_add bp bq).trans_eq ?_)
  dsimp only [S]
  ring

end BallRigidity
