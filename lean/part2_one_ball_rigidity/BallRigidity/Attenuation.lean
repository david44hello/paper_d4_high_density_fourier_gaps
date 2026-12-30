-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PacketData

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ContDiff

theorem atten_eq (P R : ℝ) (hp : 0 < P) (hr : 0 < R) (x : E4) :
    atten P R x = (P*R)^4 * spatialWeight (P*R) x := by
  have hs : 0 < P * R := mul_pos hp hr
  rw [spatialWeight, mul_inv_cancel_left₀ (pow_ne_zero 4 hs.ne')]
  unfold atten loc decay
  rw [div_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ← div_eq_inv_mul]

theorem atten_sum : ∃ C : ℝ, 0 < C ∧ ∀ X : Config, X.UnitGap → ∀ y : E4,
    ∀ P R : ℝ, 1 ≤ P → 1 ≤ R →
      Summable (fun i => atten P R (X.pos i-y)) ∧
      (∑' i, atten P R (X.pos i-y)) ≤ C*(P*R)^4 := by
  obtain ⟨C, hC, htails⟩ := uniform_tails
  refine ⟨C, hC, ?_⟩
  intro X hX y P R hp hr
  have hp0 : 0 < P := zero_lt_one.trans_le hp
  have hr0 : 0 < R := zero_lt_one.trans_le hr
  have hs : 1 ≤ P * R := one_le_mul_of_one_le_of_one_le hp hr
  obtain ⟨hsum, hbound, _⟩ := htails X hX y (P*R) hs
  simp only [atten_eq P R hp0 hr0]
  refine ⟨hsum.mul_left ((P*R)^4), ?_⟩
  rw [tsum_mul_left, mul_comm C]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

theorem decays_sum {Q : E4 → ℝ} (hq : Decays Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Config, X.UnitGap → ∀ y : E4,
    ∀ P R : ℝ, 1 ≤ P → 1 ≤ R → ∀ b : X.Site → ℂ, (∀ i, ‖b i‖ ≤ 2) →
      Summable (fun i => ‖b i‖ * |Q (loc P R (X.pos i-y))|) ∧
      (∑' i, ‖b i‖ * |Q (loc P R (X.pos i-y))|) ≤ C*(P*R)^4 := by
  obtain ⟨A, hA, hQ⟩ := hq
  obtain ⟨B, hB, hatt⟩ := atten_sum
  refine ⟨2 * A * B, by positivity, ?_⟩
  intro X hX y P R hp hr b hb
  obtain ⟨hsum, hbound⟩ := hatt X hX y P R hp hr
  have hpoint (i : X.Site) :
      ‖b i‖ * |Q (loc P R (X.pos i-y))| ≤
        2 * A * atten P R (X.pos i-y) := by
    rw [mul_assoc (2 : ℝ) A, atten]
    exact mul_le_mul (hb i) (hQ _) (abs_nonneg _) (by norm_num)
  have hs : Summable (fun i => ‖b i‖ * |Q (loc P R (X.pos i-y))|) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (norm_nonneg _) (abs_nonneg _))
      hpoint (hsum.mul_left (2 * A))
  refine ⟨hs, ?_⟩
  calc
    (∑' i, ‖b i‖ * |Q (loc P R (X.pos i-y))|) ≤
        ∑' i, 2 * A * atten P R (X.pos i-y) :=
      hs.tsum_le_tsum hpoint (hsum.mul_left (2 * A))
    _ = 2 * A * (∑' i, atten P R (X.pos i-y)) := tsum_mul_left
    _ ≤ 2 * A * (B * (P*R)^4) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * A * B * (P*R)^4 := (mul_assoc _ _ _).symm

end BallRigidity

end

end
