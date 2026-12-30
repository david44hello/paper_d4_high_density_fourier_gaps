-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Projected.Array
public import Projected.FixedCompact
public import Projected.PlaneTransport
public import Projected.PairDual
import all FourierGaps.HeightCount

/-!
# Uniform bounds on horizontal lattices
Version 1.00. A translation bound and a common area bound all reduced bases, even at repeated heights.
-/
@[expose] public section
noncomputable section
namespace Projected
open D4GaussianOptimality FourierGaps
open scoped InnerProductSpace Classical

theorem uniform_pair {X : Config} (ht : X.TranslationBounded) (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : Set X.Site} {a b : Pair}, Coset X S a b → area b ≤ D →
      ∃ c, InPlane a c ∧ Set.range (shift₂ c) = Set.range (shift₂ b) ∧ ‖c‖ ≤ K := by
  obtain ⟨N,hN⟩ := ht
  let d := 1 / ((N+1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  let L := Real.sqrt (D^2/(3/4*d^2))
  refine ⟨L+1, by unfold L; positivity, ?_⟩
  intro S a b h hb
  obtain ⟨hi,ho,p,e,he⟩ := h
  let o := X.pos (e 0).val
  have hc : Coset (X.translate (-o)) S a b := by
    refine ⟨hi,ho,p + -o,e,fun z => ?_⟩
    change X.pos (e z).val + -o = _
    rw [he,add_right_comm]
  have hm : ∀ m : Label, m ≠ 0 → d ≤ ‖shift₂ b m‖ :=
    hc.minimum_of_window (e 0) (r := 1) (M := N+1)
      (by change ‖o + -o‖ + 1 ≤ 1; simp) (Nat.lt_succ_of_le (hN _))
  obtain ⟨c,ha,hr,hl,h₀,h₁⟩ := exists_reduced_pair hi hd hm
  have hred : PlanePair.Reduced c := by
    intro i; fin_cases i
    · exact h₀
    · exact h₁
  have hi' := area_pos_iff.mp (ha.symm ▸ area_pos_iff.mpr hi : 0 < area c)
  refine ⟨c,⟨hi',?_⟩,hr,(hred.norm_le hd hl (ha.trans_le hb)).trans
    (le_add_of_nonneg_right zero_le_one)⟩
  intro k j
  obtain ⟨m,he⟩ := hr.subset (mem_range_shift₂ c k)
  rw [← he]
  simp [shift₂, inner_add_right, real_inner_smul_right,ho 0 j,ho 1 j]

theorem small_dual_zero {a b c : Pair} {K : ℝ} {y : E4}
    (ha : LinearIndependent ℝ a) (hc : InPlane a c)
    (hr : Set.range (shift₂ c) = Set.range (shift₂ b)) (hk : ‖c‖ ≤ K)
    (hy : y ∈ planeDual a b) (hs : ‖y‖ * K < 1) : y = 0 := by
  have he (j : Fin 2) : ⟪y,c j⟫_ℝ = 0 := by
    obtain ⟨m,hm⟩ := hr.subset (mem_range_shift₂ c j)
    obtain ⟨r,hr₀⟩ := hy.2 0
    obtain ⟨s,hr₁⟩ := hy.2 1
    have hInt : ⟪y,c j⟫_ℝ = ((m.1*r+m.2*s:ℤ):ℝ) := by
      rw [← hm]
      simp [shift₂,inner_add_right,real_inner_smul_right,hr₀,hr₁]
    have hlt := (abs_real_inner_le_norm y (c j)).trans_lt
      ((mul_le_mul_of_nonneg_left ((norm_le_pi_norm c j).trans hk) (norm_nonneg y)).trans_lt hs)
    rw [hInt] at hlt ⊢
    have hsmall : |m.1*r+m.2*s| < (1:ℤ) := by exact_mod_cast hlt
    have hz : m.1*r+m.2*s = 0 := by
      by_contra hn
      have := abs_pos.mpr hn
      omega
    rw [hz,Int.cast_zero]
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((horizontal_span ha hc.1 hc.2 y).mp hy.1)
  have hh : ⟪y,y⟫_ℝ = 0 := by
    calc
      _ = ⟪y, ∑ j, t j • c j⟫_ℝ := by rw [ht]
      _ = 0 := by simp only [inner_sum,real_inner_smul_right,he,mul_zero,Finset.sum_const_zero]
  exact inner_self_eq_zero.mp hh

theorem cover_pair {a b c : Pair} {K : ℝ} {y : E4}
    (ha : LinearIndependent ℝ a) (hc : InPlane a c)
    (hr : Set.range (shift₂ c) = Set.range (shift₂ b)) (hk : ‖c‖ ≤ K)
    (hy : horizontal a y) : ∃ z, ‖y - shift₂ b z‖ ≤ 2*K := by
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    ((horizontal_span ha hc.1 hc.2 y).mp hy)
  obtain ⟨z,hz⟩ := hr.subset (Set.mem_range_self (f := shift₂ c) (⌊t 0⌋,⌊t 1⌋))
  have hle (i : Fin 2) : ‖Int.fract (t i) • c i‖ ≤ K := by
    rw [norm_smul,Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans
      ((norm_le_pi_norm c i).trans hk)
  refine ⟨z,?_⟩
  rw [hz,← ht, Fin.sum_univ_two,show (2:ℝ)*K=K+K by ring]
  have he : t 0 • c 0 + t 1 • c 1 - shift₂ c (⌊t 0⌋,⌊t 1⌋) =
      Int.fract (t 0) • c 0 + Int.fract (t 1) • c 1 := by
    simp only [Int.fract,sub_smul,shift₂]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hle 0) (hle 1))

end Projected
