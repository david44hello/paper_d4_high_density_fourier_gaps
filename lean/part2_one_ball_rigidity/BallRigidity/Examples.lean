-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BallRigidity.Results

@[expose] public section
noncomputable section
namespace BallRigidity
open D4GaussianOptimality FourierGaps Filter Real MeasureTheory FourierTransform
open scoped Topology Classical SchwartzMap InnerProductSpace ENNReal

/-- Both the sharpness and the small-cell conditions allow a one-site period. -/
theorem checkerboard_bravais : Bravais checkerboard := by
  have h := isPeriodicWith_D4.2.2.2
  have hmem (n : Fin 4 → ℤ) : latticeShift d4BasisVec n ∈ D4 := by
    rw [h]
    exact ⟨0, by simp, n, by simp⟩
  let f : Fin 1 × (Fin 4 → ℤ) → D4 := fun v => ⟨_, hmem v.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, n⟩ ⟨j, m⟩ he
      have eq : latticeShift d4BasisVec n = latticeShift d4BasisVec m :=
        congrArg Subtype.val he
      have hz : (0 : E4) + latticeShift d4BasisVec (n - m) = 0 := by
        simp [latticeShift, sub_smul, Finset.sum_sub_distrib,
          sub_eq_zero.mpr (show (∑ i, (n i : ℝ) • d4BasisVec i) =
            (∑ i, (m i : ℝ) • d4BasisVec i) from eq)]
      exact Prod.ext (Subsingleton.elim i j)
        (sub_eq_zero.mp (isPeriodicWith_D4.2.2.1 0 (by simp) 0 (by simp) _ hz).2)
    · intro v
      have hv := (Set.ext_iff.mp h (v : E4)).mp v.property
      obtain ⟨p, hp, n, hn⟩ := hv
      simp only [Finset.mem_singleton] at hp
      rw [hp, zero_add] at hn
      exact ⟨(0, n), Subtype.ext hn.symm⟩
  exact ⟨⟨d4BasisVec, 1, fun _ => 0, Equiv.ofBijective f hf,
    linearIndependent_d4BasisVec, fun _ n => (zero_add (latticeShift d4BasisVec n)).symm⟩, rfl⟩


/-- The exact reference configuration satisfies both window tests at every
center and every positive radius. It also realizes both recurrence alternatives
as soon as the larger radius permits them. -/
theorem reference_windows {e r b R : ℝ} (he : 0 < e) (hr : 0 < r)
    (hb : 0 < b) (hR : 0 < R) :
    checkerboard.HalfDensity ∧ checkerboard.TranslationBounded ∧
    checkerboard.UnitGap ∧ Regular checkerboard e ∧ Separated checkerboard b ∧
    (∀ x, Window checkerboard (e/4) (radius r R) x ∧
      SepWindow checkerboard (b/4) (radius r R) x) ∧
    ∀ S, radius r R ≤ S → SmallCell checkerboard S ∧
      Recurs S (radius r R) (Tested checkerboard e r b R) := by
  have hreg := rigid_regular checkerboard_rigid
  have hsep (i j : checkerboard.Site) (hij : i ≠ j) :
      √2 ≤ dist (checkerboard.pos i) (checkerboard.pos j) := by
    rw [Real.sqrt_le_iff]
    exact ⟨dist_nonneg, by simpa using (hreg i).1 j hij.symm⟩
  refine ⟨checkerboard_density,checkerboard_bounded,checkerboard_gap,hreg.mono he.le,
    fun i j hij => (sub_le_self _ hb.le).trans (hsep i j hij), ?_,?_⟩
  · intro x
    exact ⟨fun i _ => (hreg i).mono (by positivity), fun i j hij _ _ =>
      (sub_le_self _ (by positivity)).trans (hsep i j hij)⟩
  · intro S hs
    obtain ⟨p,hp⟩ := checkerboard_bravais
    refine ⟨⟨p,?_⟩, fun z => ⟨z, by simpa using hs, Or.inl (fun i _ =>
      (hreg i).mono (by positivity))⟩⟩
    rw [hp,Nat.cast_one]
    unfold radius at hs
    linarith [le_max_left r R, le_max_right r R]

/-- Both reference rows in the statement and the cited comparison converge
for every positive Gaussian parameter. -/
theorem reference_rows {a : ℝ} (ha : 0 < a) :
    Summable (fun v : D4Nonzero => Real.exp (-a * ‖(v:E4)‖^2)) ∧
    Summable (fun v : D4Nonzero => Real.exp (-a * ‖√2 • (v:E4)‖^2)) := by
  refine ⟨summable_D4Nonzero_exp a ha, (summable_D4Nonzero_exp (2*a) (by positivity)).congr ?_⟩
  intro v
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  congr 1
  ring

end BallRigidity
