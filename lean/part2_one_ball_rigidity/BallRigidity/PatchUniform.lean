-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.PatchControl
public import BallRigidity.CarrierEstimate
public import BallRigidity.UniformDecay
public import BallRigidity.MultiplierBounds
public import BallRigidity.StopScale

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

theorem modified_decay {θ φ : Probe4} (h0 : φ 0 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : Probe4) (t : ℝ), 0 < t → t ≤ 1 →
      modified θ φ ψ t → ScaledDecay ψ (C*t) := by
  let I := {i : Probe4 × ℝ // 0 < i.2 ∧ i.2 ≤ 1 ∧ modified θ φ i.1 i.2}
  have hmn (m n : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ i : I, SchwartzMap.seminorm ℝ m n i.val.1 ≤ C * i.val.2 := by
    obtain ⟨C, hc, h⟩ := modified_seminorm θ φ h0 m n
    exact ⟨C, hc, fun i => h i.val.1 i.val.2 i.property.1 i.property.2.1 i.property.2.2⟩
  obtain ⟨C, hc, h⟩ := seminorm_decay (fun i : I => i.val.1) (fun i => i.val.2)
    (fun i => i.property.1) hmn
  exact ⟨C, hc, fun ψ t ht ht1 hm => h ⟨(ψ,t),ht,ht1,hm⟩⟩

theorem annular_bounds {χ η φ : Probe4} {a : ℝ} (ha : 0 < a) (hc : CutData χ η φ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {e δ f : ℝ} {N : ℕ} (D : Normalized e δ f N) (j : ℕ) (ψ : Probe4),
      0 ≤ e → e ≤ 1/1000 → 0 ≤ δ → δ*(2:ℝ)^j < a/300 → j ≤ 2*N →
      modified η φ ψ (bandFactor N j) →
      Summable (sumTerm D D.root.val ψ ((2:ℝ)^j) D.root.val) ∧
        |∑' x : D4, sumTerm D D.root.val ψ ((2:ℝ)^j) D.root.val x| ≤
          K * e^2 * ((N:ℝ)+1)^2 * (2:ℝ)^N := by
  have h0 := hc.2.2.2.1.2.2.1
  have hcontrol (v : ↥(d4Shell 1)) : PieceControl a φ η v.val :=
    patch_control ha φ η hc.2.2.1
      (fun _ _ hin => carrier_estimate ha hin (modified_decay h0)) _
  unfold PieceControl at hcontrol
  choose C hC h using hcontrol
  let K := (∑ v, C v) + 1
  have hsum : 0 ≤ ∑ v, C v := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨K, by unfold K; linarith, ?_⟩
  intro e δ f N D j ψ he he' hδ hd hj hm
  obtain ⟨ht, ht', htS⟩ := bandFactor_bound N j
  have hr : ‖D.root.val‖ ≤ 2 := by
    have hsq : ‖D.root.val‖^2 = 2 := by simpa using (mem_d4Shell_iff.mp D.root.property).2
    nlinarith
  obtain ⟨hs, hb⟩ := h D.root D j _ _ ψ he he' hδ hd hj ht ht' hr hm
  refine ⟨hs, hb.trans ?_⟩
  have hle : C D.root ≤ K :=
    (Finset.single_le_sum (f := C) (fun i _ => (hC i).le)
      (Finset.mem_univ D.root)).trans (le_add_of_nonneg_right zero_le_one)
  rw [mul_assoc _ ((2:ℝ)^j)]
  have hpos := hC D.root
  gcongr

end BallRigidity
