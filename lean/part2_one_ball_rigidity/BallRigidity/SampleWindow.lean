-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.SampleData

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

namespace MatchedWindow
variable {X : Config} {c : E4} {R η : ℝ} (W : MatchedWindow X c R η)

def atLabel (a : D4) : Sample D4 where
  F := W.labels
  z x := W.z x - a.val
  l x := ⟨x.val - a.val, d4_sub_mem x.property a.property⟩

theorem atLabel_u (a x : D4) : (W.atLabel a).u x = W.u x := by
  change W.z x - a.val - (x.val - a.val) = W.z x - x.val
  abel

theorem atLabel_field (a : D4) {φ θ : Probe4} {s : ℝ} (hs : 0 < s)
    (ht : scaledTest φ θ s) (w : E4) :
    2 * (W.atLabel a).eval φ s w = W.field θ a.val w := by
  unfold Sample.eval field
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [atLabel_u]
  simp only [atLabel, kernel, band_fourier_scale hs ht, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end MatchedWindow

def Recovery (φ : Probe4) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (P : Sample ι) (o : ι), o ∈ P.F →
    (∀ x ∈ P.F, (P.l x).val = 0 ↔ x = o) → (∀ x ∈ P.F, ‖P.u x‖ ≤ 1) →
    ∀ (N J : ℕ), N ≤ J → ∀ E : ℝ, 0 ≤ E →
      (∀ j ≤ J, P.Good ((2:ℝ)^j) E) →
      ∀ w : E4, ‖w‖ ≤ 1 →
      |⟪w,P.u o⟫_ℝ - 2 * P.eval φ ((2:ℝ)^N) w| ≤
        C * (((J:ℝ)+1)*E + ratio N J * P.firstMoment ((2:ℝ)^J))

def WindowRecovery (φ : Probe4) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {X : Config} {c : E4}
    (W : MatchedWindow X c (spatial k) (tolerance k)), X.UnitGap →
    ∀ θ : Probe4, scaledTest φ θ ((2:ℝ)^(13*k)) →
    ∀ a : D4, dist a.val c < spatial k / 2 →
    ∀ w : E4, ‖w‖ ≤ spatial k →
      |⟪w,W.u a⟫_ℝ - W.field θ a.val w| ≤ C * (2:ℝ)^(11*k)

end BallRigidity
