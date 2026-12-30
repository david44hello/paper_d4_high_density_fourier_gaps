-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Statement
public import Annular.Foundation.Reference
public import Annular.Lift
public import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# The shortest reciprocal vectors and a summable weight

The scaled block Hadamard map sends the first checkerboard shell bijectively
onto the unit shell of the reciprocal lattice. Doubling the reciprocal lattice
puts it inside the integer grid, where inverse powers above dimension four
are summable.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality Real
open scoped Matrix

private lemma hadamard_involutive (v : V) :
    Q0Mat.toEuclideanLin (Q0Mat.toEuclideanLin v) = v := by
  have h := Q0Mat_orth
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm] at h
  change ((Q0Mat.toLpLin 2 2) ∘ₗ (Q0Mat.toLpLin 2 2)) v = v
  rw [← Matrix.toLpLin_mul, h]
  simp

private lemma scaled_hadamard_mem {v : V} (hv : v ∈ dualD4) :
    √2 • Q0Mat.toEuclideanLin v ∈ D4 := by
  have hc : (√2 • Q0Mat.toEuclideanLin v) 0 = v 0 + v 1 ∧
      (√2 • Q0Mat.toEuclideanLin v) 1 = v 0 - v 1 ∧
      (√2 • Q0Mat.toEuclideanLin v) 2 = v 2 + v 3 ∧
      (√2 • Q0Mat.toEuclideanLin v) 3 = v 2 - v 3 := by
    have hne : √2 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Q0Mat,
        Fin.sum_univ_four] <;> field_simp <;> ring
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨![z 0 + z 1, z 0 - z 1, z 2 + z 3, z 2 - z 3], ?_, z 0 + z 2, ?_⟩
    · intro i
      fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hz]
    · simp [Fin.sum_univ_four]
      ring
  · refine ⟨![z 0 + z 1 + 1, z 0 - z 1, z 2 + z 3 + 1, z 2 - z 3],
      ?_, z 0 + z 2 + 1, ?_⟩
    · intro i
      fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hz] <;> ring
    · simp [Fin.sum_univ_four]
      ring

/-- Exactly twenty-four vectors in the three nontrivial classes have length one. -/
theorem exists_other_unit_shell :
    ∃ s : Finset other, s.card = 24 ∧ ∀ v : other, v ∈ s ↔ ‖(v : V)‖ ^ 2 = 1 := by
  let p (x : V) := (1 / √2 : ℝ) • Q0Mat.toEuclideanLin x
  let q (x : V) := √2 • Q0Mat.toEuclideanLin x
  have hne : √2 ≠ 0 := by positivity
  have hpq (x : V) : p (q x) = x := by
    simp only [p, q, map_smul, hadamard_involutive, smul_smul, one_div_mul_cancel hne, one_smul]
  have hqp (x : V) : q (p x) = x := by
    simp only [p, q, map_smul, hadamard_involutive, smul_smul, one_div,
      mul_inv_cancel₀ hne, one_smul]
  have hroot (x : ↥(d4Shell 1)) : (x : V) ∈ D4Roots := by
    rw [← coe_d4Shell_one_eq_D4Roots]
    exact x.property
  have hnorm (x : ↥(d4Shell 1)) : ‖p x‖ ^ 2 = 1 := by
    unfold p
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      one_div, inv_pow, Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q, (hroot x).2]
    norm_num
  have hother (x : ↥(d4Shell 1)) : p x ∈ other := by
    refine ⟨poissonPoint_mem_dualD4 (hroot x).1, fun h => ?_⟩
    obtain ⟨m, hm⟩ := d4_norm_sq_even _ h
    rw [hnorm] at hm
    have : 1 = 2 * m := by exact_mod_cast hm
    omega
  let e : ↥(d4Shell 1) ↪ other :=
    ⟨fun x => ⟨p x, hother x⟩, fun x y he =>
      Subtype.ext ((Function.LeftInverse.injective hqp) (congrArg Subtype.val he))⟩
  refine ⟨(d4Shell 1).attach.map e, by simp [card_d4Shell_one], fun v => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact hnorm x
  · intro hv
    have hx : q v ∈ (d4Shell 1 : Set V) := by
      rw [coe_d4Shell_one_eq_D4Roots]
      refine ⟨scaled_hadamard_mem v.property.1, ?_⟩
      simp only [q, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Q0Mat_norm_sq_q, hv, mul_one]
    exact ⟨⟨q v, hx⟩, Finset.mem_attach _ _, Subtype.ext (hpq v)⟩

/-- The odd squared lengths skip the entire interval between one and three. -/
theorem other_sq_ge_three {v : other} (hv : ‖(v : V)‖ ^ 2 ≠ 1) :
    3 ≤ ‖(v : V)‖ ^ 2 := by
  obtain ⟨k, hk⟩ := other_odd v
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hv
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  linarith

/-- Absolute summability of inverse powers on the nontrivial classes. -/
theorem summable_other_inv_pow (n : ℕ) (hn : 4 < n) :
    Summable fun v : other => ‖(v : V)‖⁻¹ ^ n := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  have hr : Module.finrank ℤ L < n := by
    rw [ZLattice.rank ℝ L]
    simpa [V] using hn
  have hm (v : other) : (2 : ℝ) • (v : V) ∈ L := by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    rcases v.property.1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨2 * z i, by simp [b, hz]⟩
    · exact ⟨2 * z i + 1, by simp [b, hz]; ring⟩
  let e (v : other) : L := ⟨_, hm v⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0) (congrArg Subtype.val h))
  have hs := (ZLattice.summable_norm_pow_inv L n hr).comp_injective he
  refine (hs.mul_left ((2 : ℝ) ^ n)).congr fun v => ?_
  change 2 ^ n * ‖(2 : ℝ) • (v : V)‖⁻¹ ^ n = _
  rw [← mul_pow, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

end Annular
