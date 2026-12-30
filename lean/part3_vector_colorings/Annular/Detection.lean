-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Annular.Anchor
public import Annular.ProbeMean
public import Annular.LocalMean
public import Annular.DetectionCore
public import Annular.Determines

/-! # The uniform bad-cube estimate (4) -/
@[expose] public section
noncomputable section
namespace Annular
open FourierGaps D4GaussianOptimality MeasureTheory

theorem Anchor.instrument {p : Probe} (hp : Anchor p) : Instrument p := by
  obtain ⟨A, ha, hA⟩ := hp.window_bound_of_average_le 1
  obtain ⟨B, hb, hB⟩ := hp.population_sq_bound
  refine ⟨max A (B + 1), lt_of_lt_of_le ha (le_max_left _ _), fun Y hy => ⟨?_, ?_⟩⟩
  · have hn := p.average_nonneg Y
    exact le_trans (by linarith [hB Y hy] :
      1 + (Y.population : ℝ)^2 ≤ (B + 1) * (1 + p.average Y))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact fun h t => (hA Y hy h t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma mean_add {X : Config} (P : Presentation X) (f g : Config → ℝ)
    (hf : IntegrableOn (fun t => f (X.translate t)) (latticeFundDomain P.basis) volume)
    (hg : IntegrableOn (fun t => g (X.translate t)) (latticeFundDomain P.basis) volume) :
    P.mean (fun Y => f Y + g Y) = P.mean f + P.mean g := by
  unfold Presentation.mean
  rw [integral_add hf hg, mul_add]

theorem ObservationMean.add {f g : Config → ℝ} (hf : ObservationMean f)
    (hg : ObservationMean g) : ObservationMean (fun Y => f Y + g Y) := by
  obtain ⟨r, M, hr, hm, h₁⟩ := hf
  obtain ⟨s, N, hs, hn, h₂⟩ := hg
  refine ⟨max r s, M + N, max_lt hr hs, add_pos hm hn, fun X P hd => ?_⟩
  let := diffraction_locally_finite P
  obtain ⟨hf', hmf⟩ := h₁ X P hd
  obtain ⟨hg', hmg⟩ := h₂ X P hd
  refine ⟨hf'.add hg', ?_⟩
  rw [mean_add P f g hf' hg', add_mul]
  exact add_le_add (hmf.trans (mul_le_mul_of_nonneg_left (low_mono (le_max_left _ _)) hm.le))
    (hmg.trans (mul_le_mul_of_nonneg_left (low_mono (le_max_right _ _)) hn.le))

theorem observed_mean (p : ℕ → Probe) (n : ℕ) : ObservationMean (Observed p n) := by
  induction n with
  | zero =>
    have he : Observed p 0 = (p 0).observation := by funext Y; simp [Observed]
    rw [he]
    exact observation_mean _
  | succ n ih =>
    have he : Observed p (n+1) = fun Y => Observed p n Y + (p (n+1)).observation Y := by
      funext Y
      simp only [Observed, Finset.sum_range_succ]
    rw [he]
    exact ih.add (observation_mean _)

lemma translate_bounded {X : Config} (h : X.TranslationBounded) (t : V) :
    (X.translate t).TranslationBounded := by
  obtain ⟨N, hn⟩ := h
  refine ⟨N, fun v => ?_⟩
  refine le_trans ?_ (hn (t + v))
  apply Finset.card_le_card_of_injOn (fun i => i)
  · intro i hi
    have he : ‖X.pos i + t + v‖ < 1 :=
      (Config.mem_window (X := (X.translate t).translate v) (r := 1) (i := i)).mp hi
    rw [add_assoc] at he
    exact (Config.mem_window (X := X.translate (t + v)) (i := i)).mpr he
  · exact Function.injective_id.injOn

theorem detection {g : Profiles} (hg : Magic g) (hG : HermiteFour)
    {θ : ℝ} (hθ : 0 < θ) : Detection g θ := by
  obtain ⟨p, hp⟩ := exists_determining_probes_of_polynomial_growth
  obtain ⟨q, hq⟩ := exists_anchor
  obtain ⟨n, D, hD, hd⟩ := detection_local hg hG hθ (p := p) hp hq.instrument
  obtain ⟨r, M, hr, hM, hm⟩ := (average_mean q).add (observed_mean p n)
  obtain ⟨L, hL, hl⟩ := localCost_mean g hg n
  refine ⟨r, D * max M L, hr, mul_pos hD (hM.trans_le (le_max_left _ _)), fun X P hx => ?_⟩
  obtain ⟨hi, hb⟩ := hm X P hx
  obtain ⟨hj, hc⟩ := hl X P hx
  have hsum : P.mean (diagnostic g q p n) ≤
      max M L * (lowMass (diffraction P) r + penalty g (rows P)) := by
    unfold diagnostic
    rw [mean_add P (fun Y => q.average Y + Observed p n Y)
      (fun Y => localCost g Y n) hi hj, mul_add]
    exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg))
      (hc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (periodic_penalty hg X P hx)))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hD.le)
  unfold Presentation.badMass Presentation.mean
  rw [mul_left_comm D, ← integral_const_mul D]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  refine integral_mono (defect_integrable X θ P.basis)
    ((hi.add hj).const_mul D) (fun t => hd _ (translate_bounded ?_ t))
  exact Periodic.translationBounded P

end Annular
