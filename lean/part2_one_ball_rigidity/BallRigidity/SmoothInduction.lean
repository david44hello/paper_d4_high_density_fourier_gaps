-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Bands

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical SchwartzMap ContDiff

/-- Cutting by a smooth bump cannot enlarge the support.
The remainder vanishes on the inner open ball. -/
private theorem probe_cut_split {x : E4} (b : ContDiffBump x)
    (ψ : Probe4) (hc : HasCompactSupport ψ) :
    ∃ ψ₁ : Probe4,
      tsupport ψ₁ ⊆ tsupport ψ ∩ tsupport (b : E4 → ℝ) ∧
      tsupport (ψ - ψ₁ : Probe4) ⊆
        tsupport ψ ∩ (Metric.ball x b.rIn)ᶜ := by
  let m : E4 → ℂ := fun y => ((b y : ℝ) : ℂ)
  have hm : ContDiff ℝ ∞ m :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hk : HasCompactSupport (m * (ψ : E4 → ℂ)) := hc.mul_left
  let ψ₁ : Probe4 :=
    HasCompactSupport.toSchwartzMap hk (hm.mul (ψ.smooth ⊤))
  refine ⟨ψ₁, ?_, ?_⟩
  · refine closure_minimal ?_
      ((isClosed_tsupport ψ).inter (isClosed_tsupport (b : E4 → ℝ)))
    intro y hy
    change ((b y : ℝ) : ℂ) * ψ y ≠ 0 at hy
    refine ⟨subset_tsupport ψ (right_ne_zero_of_mul hy), ?_⟩
    apply subset_tsupport (b : E4 → ℝ)
    change b y ≠ 0
    intro he
    apply hy
    rw [he, Complex.ofReal_zero, zero_mul]
  · refine closure_minimal ?_
      ((isClosed_tsupport ψ).inter Metric.isOpen_ball.isClosed_compl)
    intro y hy
    change ψ y - ((b y : ℝ) : ℂ) * ψ y ≠ 0 at hy
    constructor
    · apply subset_tsupport ψ
      change ψ y ≠ 0
      intro he
      apply hy
      rw [he, mul_zero, sub_self]
    · intro hin
      have hb : b y = 1 :=
        b.one_of_mem_closedBall
          (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hin).le)
      apply hy
      rw [hb, Complex.ofReal_one, one_mul, sub_self]

/-- A property true at the zero probe and closed under addition extends
to a compactly supported probe from the given local hypotheses. -/
theorem probe_induction (P : Probe4 → Prop) (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (θ : Probe4) (hc : HasCompactSupport θ)
    (h : ∀ x ∈ tsupport θ, ∃ U : Set E4, IsOpen U ∧ x ∈ U ∧
      ∀ ψ : Probe4, tsupport ψ ⊆ tsupport θ → tsupport ψ ⊆ U → P ψ) : P θ := by
  have hloc (i : tsupport θ) :
      ∃ b : ContDiffBump i.val, ∀ ψ : Probe4,
        tsupport ψ ⊆ tsupport θ → tsupport ψ ⊆ tsupport (b : E4 → ℝ) → P ψ := by
    obtain ⟨U, hopen, hi, hU⟩ := h i.val i.property
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen i.val hi
    let b : ContDiffBump i.val :=
      { rIn := r / 2 / 2
        rOut := r / 2
        rIn_pos := half_pos (half_pos hr)
        rIn_lt_rOut := half_lt_self (half_pos hr) }
    have hb : tsupport (b : E4 → ℝ) ⊆ Metric.closedBall i.val (r / 2) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      change b y ≠ 0 at hy
      rw [Metric.mem_closedBall]
      apply le_of_not_gt
      intro hlt
      exact hy (b.zero_of_le_dist hlt.le)
    have hbU : tsupport (b : E4 → ℝ) ⊆ U :=
      (hb.trans (Metric.closedBall_subset_ball (half_lt_self hr))).trans hball
    exact ⟨b, fun ψ hs ht => hU ψ hs (ht.trans hbU)⟩
  choose b hb using hloc
  let B : tsupport θ → Set E4 := fun i => Metric.ball i.val (b i).rIn
  have hopen (i : tsupport θ) : IsOpen (B i) := Metric.isOpen_ball
  have hcover : tsupport θ ⊆ ⋃ i, B i := by
    intro x hx
    let i : tsupport θ := ⟨x, hx⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change x ∈ Metric.ball x (b i).rIn
    exact Metric.mem_ball_self (b i).rIn_pos
  obtain ⟨s, hsub⟩ :=
    hc.isCompact.elim_finite_subcover B hopen hcover
  have hfinite (t : Finset (tsupport θ)) :
      ∀ ψ : Probe4, tsupport ψ ⊆ tsupport θ →
        tsupport ψ ⊆ (⋃ i ∈ t, B i) → P ψ := by
    induction t using Finset.induction_on with
    | empty =>
        intro ψ _ hcov
        have hzero : ψ = 0 := by
          refine DFunLike.ext _ _ fun y => ?_
          change ψ y = 0
          apply image_eq_zero_of_notMem_tsupport
          intro hy
          obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hcov hy)
          simp at hi
        rw [hzero]
        exact hz
    | insert i t _ ih =>
        intro ψ hs hcov
        have hψc : HasCompactSupport ψ :=
          IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport ψ) hs
        obtain ⟨ψ₁, h₁, h₂⟩ := probe_cut_split (b i) ψ hψc
        have hp₁ : P ψ₁ :=
          hb i ψ₁ (fun _ hy => hs (h₁ hy).1) (fun _ hy => (h₁ hy).2)
        have hp₂ : P (ψ - ψ₁) := by
          refine ih (ψ - ψ₁) (fun _ hy => hs (h₂ hy).1) ?_
          intro y hy
          have hyψ : y ∈ tsupport ψ := (h₂ hy).1
          have hyout : y ∉ B i := (h₂ hy).2
          obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp (hcov hyψ)
          rcases Finset.mem_insert.mp hj with he | hjt
          · subst j
            exact (hyout hyj).elim
          · exact Set.mem_iUnion₂.mpr ⟨j, hjt, hyj⟩
        simpa only [sub_add_cancel] using ha (ψ - ψ₁) ψ₁ hp₂ hp₁
  exact hfinite s θ (fun _ hx => hx) hsub

end BallRigidity

end

end
