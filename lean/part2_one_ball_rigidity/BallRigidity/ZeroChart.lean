-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.LocalStar
public import FourierGaps.Rigidity

@[expose] public section
noncomputable section
namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem zero_rigid (hk : Kissing) {X : Config} (hd : X.HalfDensity)
    (h : Regular X 0) : X.Rigid := by
  obtain ⟨a, ha, _, hstar⟩ :=
    star_tolerance hk (δ := 1 / 1000000) (by norm_num)
  apply rigid_from_matched_stars hd
  intro i
  refine ⟨?_, hstar 0 le_rfl ha.le X h i⟩
  intro j hji
  apply Real.sqrt_le_iff.mpr
  exact ⟨dist_nonneg, by simpa only [sub_zero] using (h i).1 j hji⟩

theorem global_chart (hk : Kissing) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ a < 1/10 ∧ ∀ e : ℝ, 0 ≤ e → e ≤ a →
      ∀ X : Config, Nonempty X.Site → Regular X e →
        ∃ ch : ConcreteChart e η (Set.range X.pos),
          Function.Surjective ch.map ∧ ∃ f, ch.map = interpD4 f := by
  let δ : ℝ := min (1 / 1000000) (η / 200)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hsmall : δ ≤ 1 / 1000000 := min_le_left _ _
  have hδ1000 : δ ≤ 1 / 1000 := hsmall.trans (by norm_num)
  have hδη : δ ≤ η / 200 := min_le_right _ _
  have hbound : 200 * δ ≤ η := by linarith only [hδη]
  obtain ⟨a, ha, ha10, hstar⟩ := star_tolerance hk hδ
  let ks : StarScale δ := ⟨a, hδ, ha10⟩
  refine ⟨a, ha, ha10, ?_⟩
  rintro e he hea X ⟨i⟩ hreg
  have he' : e ≤ ks.ε₀ := hea
  have hstars : ∀ p ∈ Set.range X.pos, MatchedStar δ e (Set.range X.pos) p := by
    rintro _ ⟨j, rfl⟩
    exact hstar e he hea X hreg j
  have hp : X.pos i ∈ Set.range X.pos := Set.mem_range_self i
  obtain ⟨_, ⟨φ, hφ⟩, _⟩ :=
    regular_star_properties hδ hδ1000 ks he' hstars hp
  obtain ⟨ch, hmap, _, honto⟩ :=
    exists_canonicalChart hδ hsmall hbound ks he' hstars hp hφ
  exact ⟨ch, honto, _, hmap⟩

end BallRigidity
