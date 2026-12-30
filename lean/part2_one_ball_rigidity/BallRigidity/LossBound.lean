-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.KernelData
public import BallRigidity.TaylorPhase

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

theorem norm_at_image {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (x : D4) : ‖x.val‖ ≤ 2*‖D.X.pos (D.label x)‖ := by
  let z : D4 := ⟨0, d4_zero_mem⟩
  have h := (abs_le.mp (D.metric x z)).1
  rw [D.base z rfl, show z.val = 0 from rfl, sub_zero, sub_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_right he (norm_nonneg x.val), norm_nonneg x.val]

theorem decay_at_image {e δ f S : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (hs : 1 ≤ S) (x : D4) :
    decay S (D.X.pos (D.label x)) 12 ≤ 4096 * decay S x.val 12 := by
  have hp : 0 < S := by linarith
  have h : 1 + ‖x.val‖/S ≤ 2 * (1 + ‖D.X.pos (D.label x)‖ / S) := by
    have hu := div_le_div_of_nonneg_right (norm_at_image D he x) hp.le
    rw [mul_div_assoc] at hu
    linarith
  have h' := pow_le_pow_left₀ (by positivity) h 12
  rw [mul_pow] at h'
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at h' ⊢
  exact h'

theorem probe_real (θ : Probe4) (hp : ∀ x, ‖(𝓕 θ) x‖ = ((𝓕 θ) x).re) (x : E4) :
    ((𝓕 θ) x).im = 0 := by
  let z : ℂ := (𝓕 θ) x
  have he : ‖z‖ = z.re := hp x
  have hn : z.re*z.re + z.im*z.im = ‖z‖^2 := Complex.normSq_eq_norm_sq z
  change z.im = 0
  rw [he] at hn
  nlinarith [sq_nonneg z.im]

theorem probe_sum {X : Config} {δ : ℝ} (hg : Gap X δ) {S : ℝ}
    (hs : 10 ≤ S) (hd : δ ≤ S⁻¹) {θ : Probe4} (hp : ProbeAt S⁻¹ θ) :
    HasSum (fun i : X.Site => kernel θ (X.pos i)) (1/2) := by
  have h1 : S⁻¹ ≤ 1/10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hs
  have h := hg θ hp.1 (hp.2.1.trans (Metric.closedBall_subset_ball (by linarith)))
  rw [hp.2.2.1, mul_one] at h
  have ht : Tendsto (fun F : Finset X.Site => ∑ i ∈ F, (𝓕 θ) (X.pos i))
      atTop (𝓝 (1/2:ℂ)) := h
  have h' := (Complex.continuous_re.tendsto (1/2)).comp ht
  have he (u : X.Site → ℂ) (F : Finset X.Site) :
      (∑ i ∈ F, u i).re = ∑ i ∈ F, (u i).re := map_sum Complex.reCLM u F
  unfold HasSum
  norm_num [Function.comp_def, he, kernel] at h' ⊢
  exact h'

theorem phase_loss {S C e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N)
    (he : e ≤ 1/1000) (hs : 10 ≤ S) (hd : δ ≤ S⁻¹) (hc : 0 < C)
    {θ : Probe4} (hp : ProbeAt S⁻¹ θ) (hk : SmoothDecay S C (kernel θ))
    (hE : Summable (pointError D S)) {v : E4} (hv : frequency v) :
    loss D.X v θ ≤ 4096000*C / S^4 * (∑' x, pointError D S x) := by
  have hs0 : 0 < S := by linarith
  let z (x : D4) := D.X.pos (D.label x)
  let a (x : D4) := phase v (z x) * (𝓕 θ) (z x)
  have h1 : S⁻¹ ≤ 1/10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hs
  obtain ⟨ha, _⟩ := phase_mass D.gap v θ hp.1
    (hp.2.1.trans (Metric.closedBall_subset_ball (by linarith))) hp.2.2.1 hp.2.2.2
  have hsum : HasSum a (∑' i : D.X.Site, phase v (D.X.pos i) * (𝓕 θ) (D.X.pos i)) :=
    D.label.hasSum_iff.mpr ha.hasSum
  have hsum' := (Complex.continuous_re.tendsto _).comp
    (show Tendsto (fun F : Finset D4 => ∑ x ∈ F, a x) atTop _ from hsum)
  have hmass : HasSum (fun x : D4 => kernel θ (z x)) (1/2) :=
    D.label.hasSum_iff.mpr (probe_sum D.gap hs hd hp)
  have hh : Tendsto (fun F : Finset D4 => ∑ x ∈ F, kernel θ (z x))
      atTop (𝓝 (1/2 : ℝ)) := hmass
  apply le_of_tendsto_of_tendsto (hh.sub hsum') (hE.hasSum.mul_left _)
  filter_upwards with F
  change (∑ x ∈ F, kernel θ (z x)) - (∑ x ∈ F, a x).re ≤
    ∑ x ∈ F, 4096000*C / S^4 * pointError D S x
  have hf : (∑ x ∈ F, a x).re = ∑ x ∈ F, (a x).re := map_sum Complex.reCLM a F
  rw [hf, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  dsimp only [a, kernel]
  rw [Complex.mul_re, probe_real θ hp.2.2.2, mul_zero, sub_zero, ← one_sub_mul]
  have hle := (le_abs_self _).trans (phase_error D hv x).1
  have hu := (hk.2 (z x)).1.trans (mul_le_mul_of_nonneg_left
    (decay_at_image D he (by linarith) x) (by positivity))
  have hnn : 0 ≤ ((𝓕 θ) (z x)).re := (hp.2.2.2 _).symm ▸ norm_nonneg _
  refine (mul_le_mul hle ((le_abs_self _).trans hu) hnn (by positivity)).trans ?_
  unfold pointError
  exact le_of_eq (by ring)

end BallRigidity
