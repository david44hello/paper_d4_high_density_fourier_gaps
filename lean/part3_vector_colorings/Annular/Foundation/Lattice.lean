-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Foundation.LatticeDefs
public import Annular.Foundation.Basis
public import Mathlib.Tactic
/-! # Even squared norms, Gaussian summability and volume -/
@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix

/-- Orthogonal block-Hadamard matrix `O = diag(H₂, H₂) / √2` satisfying `√2 O L* = D₄`. -/
def Q0Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 2 : ℝ) • !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

theorem toEuclideanLin_apply_coord (M : Matrix (Fin 4) (Fin 4) ℝ) (v : E4) (i : Fin 4) :
    (M.toEuclideanLin v) i = ∑ j : Fin 4, M i j * v j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]

theorem Q0Mat_symm : Q0Matᵀ = Q0Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q0Mat]

/-- `Q0Mat` is orthogonal and symmetric (`Q0Matᵀ = Q0Mat`, `Q0Mat * Q0Mat = 1`). -/
theorem Q0Mat_orth : Q0Mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0Mat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    norm_num

/-- Every vector of `D₄` has even integer squared norm `2m`. -/
theorem d4_norm_sq_even (v : E4) (hv : v ∈ D4) : ∃ m : ℕ, ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rcases hv with ⟨z, hz, ⟨k, hk⟩⟩
  have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
    rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨2 * q ^ 2 - q, by ring⟩
    · exact ⟨2 * q ^ 2 + q, by ring⟩
  have hdiff : Even (∑ i : Fin 4, (z i ^ 2 - z i)) :=
    Finset.even_sum _ fun i _ => hpar (z i)
  rw [Finset.sum_sub_distrib] at hdiff
  have hev : Even (∑ i : Fin 4, z i ^ 2) := by
    have : (∑ i : Fin 4, z i ^ 2) = (∑ i : Fin 4, z i ^ 2 - ∑ i : Fin 4, z i) + ∑ i : Fin 4, z i := by ring
    rw [this]
    exact hdiff.add ⟨k, hk⟩
  rcases hev with ⟨m, hm⟩
  have hnn : 0 ≤ ∑ i : Fin 4, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm0 : 0 ≤ m := by omega
  refine ⟨m.toNat, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 2 * (m.toNat : ℝ) := by
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have : ∑ i : Fin 4, z i ^ 2 = 2 * (m.toNat : ℤ) := by omega
    exact_mod_cast this
  simpa [hz, Real.norm_eq_abs, sq_abs] using hcast

private theorem int_abs_le_of_sq_le_two_mul {z : ℤ} {m : ℕ} (h : z ^ 2 ≤ (2 * m : ℤ)) :
    -(m : ℤ) ≤ z ∧ z ≤ (m : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero] at h
    have hz0 : z = 0 := by nlinarith
    omega
  · constructor
    · by_contra hlt
      have h1 : z ≤ -(m : ℤ) - 1 := by omega
      have h2 : (m : ℤ) + 1 ≤ -z := by omega
      have h3 : ((m : ℤ) + 1) ^ 2 ≤ z ^ 2 := by nlinarith
      nlinarith
    · by_contra hlt
      have h1 : (m : ℤ) + 1 ≤ z := by omega
      have h3 : ((m : ℤ) + 1) ^ 2 ≤ z ^ 2 := by nlinarith
      nlinarith

/-- `d4Shell m` is precisely `{v ∈ D₄ : ‖v‖² = 2m}`. -/
theorem coe_d4Shell_eq (m : ℕ) : (d4Shell m : Set E4) = {v : E4 | v ∈ D4 ∧ ‖v‖ ^ 2 = 2 * (m : ℝ)} := by
  ext v
  simp only [Finset.mem_coe, d4Shell, Finset.mem_image, Finset.mem_filter, d4IntBox,
    Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨_, hev⟩, hsq⟩, rfl⟩
    refine ⟨⟨z, fun _ => rfl, Int.even_iff.mpr hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast hsq
    simpa [intVec, Real.norm_eq_abs, sq_abs] using hcast
  · rintro ⟨⟨z, hz, hev⟩, hnorm⟩
    have hv : v = intVec z := by ext i; exact hz i
    have hsq_r : ∑ j : Fin 4, (z j : ℝ) ^ 2 = 2 * (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
    have hsq_z : ∑ j : Fin 4, z j ^ 2 = (2 * m : ℤ) := by exact_mod_cast hsq_r
    refine ⟨z, ⟨⟨fun i => ?_, Int.even_iff.mp hev⟩, hsq_z⟩, hv.symm⟩
    have hi_le : z i ^ 2 ≤ (2 * m : ℤ) := by
      have h1 : z i ^ 2 ≤ ∑ j : Fin 4, z j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      omega
    exact int_abs_le_of_sq_le_two_mul hi_le

private theorem card_d4Shell_poly_le (m : ℕ) : ((d4Shell m).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 4 := by
  have hcard : (d4Shell m).card ≤ (2 * m + 1) ^ 4 := by
    rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
    calc (((d4IntBox m).filter _).card)
        ≤ (d4IntBox m).card := Finset.card_filter_le _ _
      _ ≤ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
          Finset.card_filter_le _ _
      _ = (2 * m + 1) ^ 4 := by
          rw [Fintype.card_piFinset]
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          omega
  exact_mod_cast hcard

theorem summable_nat_pow_mul_exp {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ p * Real.exp (-c * (m : ℝ)) := by
  let q : ℕ := p + 2
  have hdom : Summable fun m : ℕ =>
      (Real.exp c * ((Nat.factorial q : ℝ) / c ^ q)) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    refine Summable.mul_left _ ?_
    refine summable_of_sum_le (fun m => by positivity) (c := (2 : ℝ)) fun s => ?_
    let N : ℕ := s.sup id + 1
    have hs_sub : s ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hbound : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
      intro M
      cases M with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ k =>
          have hstep : ∀ m : ℕ, 1 ≤ m → ((m : ℝ) + 1)⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ := by
            intro m hm
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
            have hpos1 : (0 : ℝ) < m := by linarith
            have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
            rw [inv_pow, ← one_div, ← one_div, ← one_div,
              div_sub_div _ _ hpos1.ne' hpos2.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hsum : ∑ m ∈ Finset.range (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 =
              1 + ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 := by
            rw [show Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) by
              ext x; simp [Finset.mem_Ico]; omega,
              Finset.sum_insert (by simp)]
            norm_num
          rw [hsum]
          have htele : ∀ t : ℕ, ∑ m ∈ Finset.Ico 1 (t + 2), ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) =
              1 - ((t + 2 : ℕ) : ℝ)⁻¹ := by
            intro t
            induction t with
            | zero => simp; norm_num
            | succ j ihj =>
              rw [Finset.sum_Ico_succ_top (by omega), ihj]
              push_cast
              ring
          have hle : ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 ≤
              ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) :=
            Finset.sum_le_sum fun m hm => hstep m (Finset.mem_Ico.mp hm).1
          have hnn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
          linarith [htele k]
    calc ∑ m ∈ s, ((m : ℝ) + 1)⁻¹ ^ 2
        ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by positivity)
      _ ≤ 2 := hbound N
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have harg : 0 ≤ c * ((m : ℝ) + 1) := by positivity
  have hfact : (c * ((m : ℝ) + 1)) ^ q / (Nat.factorial q : ℝ) ≤ Real.exp (c * ((m : ℝ) + 1)) :=
    Real.pow_div_factorial_le_exp _ harg q
  have hpos_m : 0 < (m : ℝ) + 1 := by positivity
  have hpos_exp : 0 < Real.exp (c * ((m : ℝ) + 1)) := Real.exp_pos _
  have hpos_fac : (0 : ℝ) < Nat.factorial q := by positivity
  have hpos_cq : (0 : ℝ) < c ^ q := by positivity
  have hinv_exp : Real.exp (-c * (m : ℝ)) = Real.exp c / Real.exp (c * ((m : ℝ) + 1)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hinv_exp]
  have h1 : ((m : ℝ) + 1) ^ q / Real.exp (c * ((m : ℝ) + 1)) ≤ (Nat.factorial q : ℝ) / c ^ q := by
    rw [div_le_div_iff₀ hpos_exp hpos_cq]
    have h2 : c ^ q * ((m : ℝ) + 1) ^ q ≤ (Nat.factorial q : ℝ) * Real.exp (c * ((m : ℝ) + 1)) := by
      rw [← mul_pow, mul_comm (Nat.factorial q : ℝ)]
      exact (div_le_iff₀ hpos_fac).mp hfact
    linarith
  have hsplit : ((m : ℝ) + 1) ^ p = ((m : ℝ) + 1) ^ q * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    have : q = p + 2 := rfl
    rw [this, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos_m.ne', one_pow, mul_one]
  calc ((m : ℝ) + 1) ^ p * (Real.exp c / Real.exp (c * ((m : ℝ) + 1)))
      = Real.exp c * (((m : ℝ) + 1) ^ q / Real.exp (c * ((m : ℝ) + 1))) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
        rw [hsplit]; ring
    _ ≤ Real.exp c * ((Nat.factorial q : ℝ) / c ^ q) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
        gcongr

private def d4ShellIndex (v : D4) : ℕ :=
  (d4_norm_sq_even v.1 v.2).choose

private theorem d4ShellIndex_spec (v : D4) : ‖(v : E4)‖ ^ 2 = 2 * (d4ShellIndex v : ℝ) :=
  (d4_norm_sq_even v.1 v.2).choose_spec

private theorem mem_d4Shell_index (v : D4) : (v : E4) ∈ d4Shell (d4ShellIndex v) := by
  rw [← Finset.mem_coe, coe_d4Shell_eq]
  exact ⟨v.2, d4ShellIndex_spec v⟩

/-- Gaussian summability on `D₄` (with arbitrary shift `w` and polynomial weight `‖v + w‖^k`). -/
theorem summable_D4_poly_exp (a : ℝ) (ha : 0 < a) (w : E4) (k : ℕ) :
    Summable fun v : D4 => ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2) := by
  let C : ℝ := Real.exp (a * ‖w‖ ^ 2) * (2 ^ k * (1 + ‖w‖) ^ k)
  have hC : 0 ≤ C := by positivity
  -- Bound each term by a function of `d4ShellIndex v` alone
  have hpt : ∀ v : D4,
      ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2) ≤
        C * ((d4ShellIndex v : ℝ) + 1) ^ k * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
    intro v
    have htri : ‖(v : E4)‖ ≤ ‖(v : E4) + w‖ + ‖w‖ := by
      simpa using norm_sub_le ((v : E4) + w) w
    have hsq : (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2 - ‖w‖ ^ 2 ≤ ‖(v : E4) + w‖ ^ 2 := by
      have h2 : ‖(v : E4)‖ ^ 2 ≤ (‖(v : E4) + w‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(v : E4) + w‖ - ‖w‖)]
    have hexp : Real.exp (-a * ‖(v : E4) + w‖ ^ 2) ≤
        Real.exp (a * ‖w‖ ^ 2) * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hidx := d4ShellIndex_spec v
      nlinarith
    have hnorm : ‖(v : E4) + w‖ ≤ 2 * (1 + ‖w‖) * ((d4ShellIndex v : ℝ) + 1) := by
      have h1 : ‖(v : E4) + w‖ ≤ ‖(v : E4)‖ + ‖w‖ := norm_add_le _ _
      have h2 : ‖(v : E4)‖ ≤ (d4ShellIndex v : ℝ) + 1 := by
        have hidx := d4ShellIndex_spec v
        nlinarith [norm_nonneg (v : E4), sq_nonneg ((d4ShellIndex v : ℝ) - 1)]
      nlinarith [norm_nonneg w]
    have hpow : ‖(v : E4) + w‖ ^ k ≤ (2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k := by
      calc ‖(v : E4) + w‖ ^ k
          ≤ (2 * (1 + ‖w‖) * ((d4ShellIndex v : ℝ) + 1)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm k
        _ = (2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k := by
            rw [mul_pow, mul_pow]
    calc ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2)
        ≤ ((2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k) *
            (Real.exp (a * ‖w‖ ^ 2) * Real.exp (-a * (d4ShellIndex v : ℝ))) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
      _ = C * ((d4ShellIndex v : ℝ) + 1) ^ k * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
          simp only [C]; ring
  -- Summability of the fiberwise majorant via the sigma decomposition `v ↦ ⟨d4ShellIndex v, v⟩`
  let g : ℕ → ℝ := fun m => C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))
  have hg_nn : ∀ m, 0 ≤ g m := fun m => by dsimp [g]; positivity
  have hg_sum : Summable fun m : ℕ => ((d4Shell m).card : ℝ) * g m := by
    have hmaj : Summable fun m : ℕ =>
        (C * 2 ^ 4) * (((m : ℝ) + 1) ^ (k + 4) * Real.exp (-a * (m : ℝ))) :=
      (summable_nat_pow_mul_exp ha (k + 4)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hmaj
    have hc := card_d4Shell_poly_le m
    have h2m : (2 * (m : ℝ) + 1) ^ 4 ≤ 2 ^ 4 * ((m : ℝ) + 1) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hcard' : ((d4Shell m).card : ℝ) ≤ 2 ^ 4 * ((m : ℝ) + 1) ^ 4 := le_trans hc h2m
    dsimp [g]
    have hexp_nn : 0 ≤ Real.exp (-a * (m : ℝ)) := Real.exp_nonneg _
    have hpow_eq : ((m : ℝ) + 1) ^ (k + 4) = ((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ k := by
      rw [pow_add, mul_comm]
    rw [hpow_eq]
    calc ((d4Shell m).card : ℝ) * (C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ)))
        ≤ (2 ^ 4 * ((m : ℝ) + 1) ^ 4) * (C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))) := by
          gcongr
      _ = C * 2 ^ 4 * (((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))) := by
          ring
  -- Summability of `v ↦ g (d4ShellIndex v)` over `D4`
  have hsum_maj : Summable fun v : D4 => g (d4ShellIndex v) := by
    refine summable_of_sum_le (fun v => hg_nn _) (c := ∑' m : ℕ, ((d4Shell m).card : ℝ) * g m) ?_
    intro s
    let M : Finset ℕ := s.image d4ShellIndex
    have hdecomp : ∑ v ∈ s, g (d4ShellIndex v) =
        ∑ m ∈ M, ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := d4ShellIndex) (fun v hv => Finset.mem_image_of_mem _ hv)]
    rw [hdecomp]
    calc ∑ m ∈ M, ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v)
        ≤ ∑ m ∈ M, ((d4Shell m).card : ℝ) * g m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hconst : ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v) =
              ((s.filter (fun v => d4ShellIndex v = m)).card : ℝ) * g m := by
            rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
            simp [nsmul_eq_mul]
          rw [hconst]
          gcongr
          have hcard : (s.filter (fun v => d4ShellIndex v = m)).card ≤ (d4Shell m).card := by
            have hinj : Function.Injective (fun v : D4 => (v : E4)) := Subtype.val_injective
            rw [← Finset.card_image_of_injective _ hinj]
            refine Finset.card_le_card fun x hx => ?_
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            have hidx := (Finset.mem_filter.mp hv).2
            rw [← hidx]
            exact mem_d4Shell_index v
          exact_mod_cast hcard
      _ ≤ ∑' m : ℕ, ((d4Shell m).card : ℝ) * g m :=
          hg_sum.sum_le_tsum M (fun m _ => by positivity)
  exact Summable.of_nonneg_of_le (fun v => by positivity) hpt hsum_maj

theorem summable_D4Nonzero_exp (a : ℝ) (ha : 0 < a) :
    Summable fun v : D4Nonzero => Real.exp (-a * ‖(v : E4)‖ ^ 2) := by
  have hD4 := summable_D4_poly_exp a ha 0 0
  let emb : D4Nonzero → D4 := fun v => ⟨v.1, v.2.1⟩
  have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun a : D4 => a.1) h)
  have hcomp := hD4.comp_injective hinj
  refine hcomp.congr fun v => ?_
  simp [emb]

theorem mem_d4Shell_iff {m : ℕ} {v : E4} :
    v ∈ d4Shell m ↔ v ∈ D4 ∧ ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rw [← Finset.mem_coe, coe_d4Shell_eq]
  rfl

/-- Volume of the reference fundamental parallelepiped of `D₄` equals `2`. -/
theorem volume_d4FundDomain : volume d4FundDomain = 2 := by
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1, 0, 0;
       1, -1, 1, 0;
       0, 0, 1, 1;
       0, 0, 0, 1]
  have hBdet : B.det = -2 := by
    rw [Matrix.det_succ_row_zero]
    simp [B, Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  let cube : Set E4 := {t : E4 | ∀ i : Fin 4, 0 ≤ t i ∧ t i < 1}
  have himg : d4FundDomain = B.toEuclideanLin '' cube := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨WithLp.toLp 2 t, fun i => by simpa using ht i, ?_⟩
      ext i
      rw [toEuclideanLin_apply_coord]
      fin_cases i <;>
        simp [B, d4BasisVec, Fin.sum_univ_four]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun i => t i, fun i => ht i, ?_⟩
      ext i
      rw [toEuclideanLin_apply_coord]
      fin_cases i <;>
        simp [B, d4BasisVec, Fin.sum_univ_four]
  have hcube_vol : volume cube = 1 := by
    have heq : cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext t
      simp [cube, Set.mem_pi, Set.mem_Ico]
    have hmp := PiLp.volume_preserving_ofLp (Fin 4)
    have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hvol_pi : volume (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) = 1 := by
      rw [Real.volume_pi_Ico]
      simp
    rw [heq, hmp.measure_preimage hmeas.nullMeasurableSet, hvol_pi]
  have hlin_det : LinearMap.det B.toEuclideanLin = -2 := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
    have hconj : B.toEuclideanLin = e.toLinearMap.comp (B.mulVecLin.comp e.symm.toLinearMap) := by
      ext v i
      simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin, hBdet]
  rw [himg, Measure.addHaar_image_linearMap volume B.toEuclideanLin cube, hlin_det, hcube_vol]
  norm_num

end D4GaussianOptimality
