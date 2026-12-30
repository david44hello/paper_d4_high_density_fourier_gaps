-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Annular.Scaling
public import Annular.JetsLattice
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Shell zeros and the first derivative from checkerboard summation

At unit scale a nonzero term away from the origin on either side would
contradict the identity. Near unit scale we retain the direct origin and
all pairs of squared length two, and only the origin on the dual side.
-/

@[expose] public section
noncomputable section
namespace Annular
open D4GaussianOptimality Real Filter
open scoped Classical Topology

variable {g : Profiles}

/-- Pairing sums and differences doubles the squared length and makes
the coordinate sum even. -/
theorem exists_d4_sq_eq_two_mul (n : ℕ) : ∃ x : D4, ‖x.val‖ ^ 2 = 2 * (n : ℝ) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let z : Fin 4 → ℤ := ![(a : ℤ) + b, (a : ℤ) - b, (c : ℤ) + d, (c : ℤ) - d]
  have hz : Even (∑ i, z i) := by
    refine ⟨(a : ℤ) + c, ?_⟩
    simp [z, Fin.sum_univ_four]
    ring
  refine ⟨⟨intVec z, z, fun _ => rfl, hz⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, ← habcd]
  simp [intVec, z, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  ring

private def d4Origin : D4 := ⟨0, d4_zero_mem⟩

private lemma d4_sq_ge_two {x : D4} (hx : x ≠ d4Origin) : 2 ≤ ‖x.val‖ ^ 2 := by
  obtain ⟨n, hn⟩ := d4_norm_sq_even _ x.property
  have hne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hp : 0 < (n : ℝ) := by nlinarith [norm_pos_iff.mpr hne]
  have h1 : 1 ≤ n := by exact_mod_cast hp
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  linarith

private lemma other_sq_ge_one (x : other) : 1 ≤ ‖x.val‖ ^ 2 := by
  obtain ⟨n, hn⟩ := other_odd x
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tsum_le_finite {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (a : Finset ι) (ha : ∀ i, i ∉ a → f i ≤ 0) :
    ∑' i, f i ≤ ∑ i ∈ a, f i := by
  have h := hf.neg.sum_le_tsum a fun i hi => neg_nonneg.mpr (ha i hi)
  simpa only [Finset.sum_neg_distrib, tsum_neg, neg_le_neg_iff] using h

private lemma tsum_le_term {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (i : ι) (hi : ∀ j, j ≠ i → f j ≤ 0) :
    ∑' j, f j ≤ f i := by
  simpa using tsum_le_finite hf {i} (by simpa using hi)

/-- At scale one, keep an arbitrary term along the vertical axis as well
as the origin. The sign bounds squeeze the two retained values to zero. -/
theorem ShellSums.vanishesOnShells (hg : Magic g) (h : ShellSums g) :
    VanishesOnShells g := by
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨x, hx⟩ := exists_d4_sq_eq_two_mul n
  have hne : d4Origin ≠ x := by
    intro he
    rw [← he] at hx
    simp [d4Origin, hn.ne'] at hx
  have hF := tsum_le_term h.f_sum d4Origin fun _ hv => F_nonpos hg (d4_sq_ge_two hv)
  have hJ : (∑' v : other, J g (‖v.val‖ ^ 2)) ≤ 0 :=
    tsum_nonpos fun v => J_nonpos hg (other_sq_ge_one v)
  have hV := h.v_sum.le_tsum d4Origin fun v _ =>
    tsum_nonneg fun w => hg.dual_sign _ (by positivity)
  have hR : 0 ≤ (∑' v : other, remaining g v.val) / 3 :=
    div_nonneg (tsum_nonneg fun _ => tsum_nonneg fun _ => hg.dual_sign _ (by positivity))
      (by norm_num)
  have hdir := tsum_le_finite (h.f_row d4Origin) {d4Origin, x} fun v hv =>
    hg.direct_sign _ (by
      have hv0 : v ≠ d4Origin := fun he => hv (Finset.mem_insert.mpr (.inl he))
      exact le_add_of_nonneg_of_le (sq_nonneg _) (d4_sq_ge_two hv0))
  have hdual := (h.v_row d4Origin).sum_le_tsum {d4Origin, x} fun _ _ =>
    hg.dual_sign _ (by positivity)
  rw [Finset.sum_pair hne] at hdir hdual
  change F g (‖d4Origin.val‖ ^ 2) ≤ _ at hdir
  change _ ≤ vertical g d4Origin.val at hdual
  have hcmp : g.dual (‖x.val‖ ^ 2) ≤ g.direct (‖x.val‖ ^ 2) := by
    have hrow : vertical g d4Origin.val ≤ F g (‖d4Origin.val‖ ^ 2) := calc
      _ ≤ ∑' v : D4, vertical g v.val := hV
      _ ≤ _ := le_add_of_nonneg_right hR
      _ = _ := h.identity.symm
      _ ≤ _ := add_le_of_nonpos_right hJ
      _ ≤ _ := hF
    simpa [d4Origin, hg.norm.1, hg.norm.2] using hdual.trans (hrow.trans hdir)
  have hd := hg.direct_sign _ (d4_sq_ge_two (Ne.symm hne))
  have hu := hg.dual_sign _ (sq_nonneg ‖x.val‖)
  rw [← hx]
  exact ⟨le_antisymm hd (hu.trans hcmp), le_antisymm (hcmp.trans hd) hu⟩

/-- Both profiles vanish at every positive even squared length. -/
theorem DilatedShellSums.vanishesOnShells (hg : Magic g) (hs : DilatedShellSums g) :
    VanishesOnShells g := by
  apply ShellSums.vanishesOnShells hg
  simpa only [dilate_one] using hs 1 one_pos

/-- The first checkerboard shell, indexed by the lattice itself. -/
private lemma exists_d4_first_shell :
    ∃ a : Finset D4, a.card = 24 ∧ ∀ x : D4, x ∈ a ↔ ‖x.val‖ ^ 2 = 2 := by
  have hroot (x : ↥(d4Shell 1)) : x.val ∈ D4Roots := by
    rw [← coe_d4Shell_one_eq_D4Roots]
    exact x.property
  let e : ↥(d4Shell 1) ↪ D4 :=
    ⟨fun x => ⟨x.val, (hroot x).1⟩,
      fun _ _ he => Subtype.ext (congrArg (fun v : D4 => v.val) he)⟩
  refine ⟨(d4Shell 1).attach.map e, by simp [card_d4Shell_one], fun x => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, _, rfl⟩
    exact (hroot y).2
  · intro hx
    have hy : x.val ∈ (d4Shell 1 : Set V) := by
      rw [coe_d4Shell_one_eq_D4Roots]
      exact ⟨x.property, hx⟩
    exact ⟨⟨x.val, hy⟩, Finset.mem_attach _ _, rfl⟩

private lemma d4_sq_ge_four {x : D4} (hx : x ≠ d4Origin) (hx' : ‖x.val‖ ^ 2 ≠ 2) :
    4 ≤ ‖x.val‖ ^ 2 := by
  obtain ⟨n, hn⟩ := d4_norm_sq_even _ x.property
  have h1 : (1 : ℝ) < n := by linarith [(d4_sq_ge_two hx).lt_of_ne hx'.symm]
  have h2 : 2 ≤ n := by exact_mod_cast h1
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  linarith

/-- A finite shell contributes at most its cardinality times a common bound.
Only the terms outside that shell must have a prescribed sign. -/
private lemma tsum_le_shell {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (a : Finset ι) {b : ℝ} (hin : ∀ i ∈ a, f i ≤ b) (hout : ∀ i ∉ a, f i ≤ 0) :
    ∑' i, f i ≤ a.card * b := by
  refine (tsum_le_finite hf a hout).trans ?_
  simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := a) (g := fun _ => b) hin)

/-- Keep the origin separately from the first shell. -/
private lemma tsum_le_origin_shell {f : D4 → ℝ} (hf : Summable f)
    (a : Finset D4) (ha : d4Origin ∉ a) {b : ℝ} (hin : ∀ i ∈ a, f i ≤ b)
    (hout : ∀ i, i ≠ d4Origin → i ∉ a → f i ≤ 0) :
    ∑' i, f i ≤ f d4Origin + a.card * b := by
  refine (tsum_le_finite hf (insert d4Origin a) ?_).trans ?_
  · simpa [not_or] using fun i (hi : i ≠ d4Origin ∧ i ∉ a) => hout i hi.1 hi.2
  · rw [Finset.sum_insert ha]
    exact add_le_add_right (by
      simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := a) (g := fun _ => b) hin)) _

/-- On the checkerboard product, each of the two axes contains twenty-four
root pairs. All pairs with both entries nonzero have squared length at least four. -/
private lemma direct_d4_le (h : ShellSums g) (hsgn : ∀ t, 4 ≤ t → g.direct t ≤ 0) :
    (∑' x : D4, F g (‖x.val‖ ^ 2)) ≤ g.direct 0 + 48 * g.direct 2 := by
  obtain ⟨a, hc, ha⟩ := exists_d4_first_shell
  have h0 : d4Origin ∉ a := by simp [ha, d4Origin]
  have hlong (v : D4) (hv : v ≠ d4Origin) (hv' : v ∉ a) : 4 ≤ ‖v.val‖ ^ 2 :=
    d4_sq_ge_four hv (mt (ha v).mpr hv')
  have horigin : F g (‖d4Origin.val‖ ^ 2) ≤ g.direct 0 + 24 * g.direct 2 := by
    have hrow := tsum_le_origin_shell (h.f_row d4Origin) a h0 (b := g.direct 2)
      (fun v hv => by simp [d4Origin, (ha v).mp hv])
      (fun v hv hv' => hsgn _ (le_add_of_nonneg_of_le (sq_nonneg _) (hlong v hv hv')))
    simpa [F, d4Origin, hc] using hrow
  have hroot (x : D4) (hx : x ∈ a) : F g (‖x.val‖ ^ 2) ≤ g.direct 2 := by
    have hrow := tsum_le_term (h.f_row x) d4Origin fun v hv =>
      hsgn _ (by linarith [(ha x).mp hx, d4_sq_ge_two hv])
    simpa [F, d4Origin, (ha x).mp hx] using hrow
  have htotal := tsum_le_origin_shell h.f_sum a h0 hroot fun x hx hx' =>
    tsum_nonpos fun v => hsgn _ (le_add_of_le_of_nonneg (hlong x hx hx') (sq_nonneg _))
  rw [hc] at htotal
  norm_num at htotal
  linarith only [htotal, horigin]

/-- The nontrivial classes give twenty-four choices on each side, with
weight one third on each pair. -/
private lemma direct_other_le (h : ShellSums g) (hsgn : ∀ t, 4 ≤ t → g.direct t ≤ 0) :
    (∑' x : other, J g (‖x.val‖ ^ 2)) ≤ 192 * g.direct 2 := by
  obtain ⟨a, hc, ha⟩ := exists_other_unit_shell
  have hlong (x : other) (hx : x ∉ a) : 3 ≤ ‖x.val‖ ^ 2 :=
    other_sq_ge_three (mt (ha x).mpr hx)
  have hroot (x : other) (hx : x ∈ a) : J g (‖x.val‖ ^ 2) ≤ 8 * g.direct 2 := by
    have hrow := tsum_le_shell (h.j_row x) a (b := g.direct 2)
      (fun v hv => by rw [(ha x).mp hx, (ha v).mp hv, one_add_one_eq_two])
      (fun v hv => hsgn _ (by linarith [(ha x).mp hx, hlong v hv]))
    rw [hc] at hrow
    norm_num at hrow
    unfold J
    linarith only [hrow]
  have htotal := tsum_le_shell h.j_sum a hroot fun x hx =>
    div_nonpos_of_nonpos_of_nonneg
      (tsum_nonpos fun v => hsgn _ (by linarith [hlong x hx, other_sq_ge_one v]))
      (by norm_num)
  rw [hc] at htotal
  norm_num at htotal
  linarith only [htotal]

/-- The direct series is bounded by the origin and the weighted root count. -/
theorem ShellSums.direct_le (h : ShellSums g) (hsgn : ∀ t, 4 ≤ t → g.direct t ≤ 0) :
    (∑' x : D4, F g (‖x.val‖ ^ 2)) + (∑' x : other, J g (‖x.val‖ ^ 2)) ≤
      g.direct 0 + 240 * g.direct 2 := by
  linarith only [direct_d4_le h hsgn, direct_other_le h hsgn]

/-- Nonnegativity leaves the dual origin as a lower bound at every scale. -/
theorem ShellSums.dual_ge (h : ShellSums g) (hsgn : ∀ t, 0 ≤ t → 0 ≤ g.dual t) :
    g.dual 0 ≤ (∑' x : D4, vertical g x.val) + (∑' x : other, remaining g x.val) / 3 := by
  have hrow := (h.v_row d4Origin).le_tsum d4Origin fun v _ => hsgn _ (by positivity)
  have h0 : g.dual 0 ≤ vertical g d4Origin.val := by
    simpa [vertical, d4Origin] using hrow
  refine h0.trans ((h.v_sum.le_tsum d4Origin ?_).trans (le_add_of_nonneg_right ?_))
  · exact fun _ _ => tsum_nonneg fun _ => hsgn _ (by positivity)
  · exact div_nonneg (tsum_nonneg fun _ => tsum_nonneg fun _ => hsgn _ (by positivity))
      (by norm_num)

/-- For a dilation above one half, the sign condition controls every
direct term except the origin and the roots. -/
theorem DilatedShellSums.direct_le (hg : Magic g) (hs : DilatedShellSums g)
    {s : ℝ} (hs' : 1 / 2 < s) :
    (∑' x : D4, F (dilate g s) (‖x.val‖ ^ 2)) +
      (∑' x : other, J (dilate g s) (‖x.val‖ ^ 2)) ≤ 1 + 240 * g.direct (2 * s) := by
  have hp : 0 < s := by linarith
  have hd := (hs s hp).direct_le fun t ht => hg.direct_sign _ (by nlinarith)
  simpa [dilate, hg.norm.1, mul_comm s 2] using hd

/-- The dual origin contributes the full density factor. -/
theorem DilatedShellSums.dual_ge (hg : Magic g) (hs : DilatedShellSums g)
    {s : ℝ} (hp : 0 < s) :
    s ^ (-4 : ℤ) ≤ (∑' x : D4, vertical (dilate g s) x.val) +
      (∑' x : other, remaining (dilate g s) x.val) / 3 := by
  have hu := (hs s hp).dual_ge fun t ht =>
    mul_nonneg (by positivity) (hg.dual_sign _ (div_nonneg ht hp.le))
  simpa [dilate, hg.norm.2] using hu

/-- The density factor is bounded by the direct origin and root contributions. -/
theorem DilatedShellSums.pressure (hg : Magic g) (hs : DilatedShellSums g)
    {s : ℝ} (hs' : 1 / 2 < s) :
    s ^ (-4 : ℤ) ≤ 1 + 240 * g.direct (2 * s) := by
  have hp : 0 < s := by linarith
  exact (hs.dual_ge hg hp).trans ((hs s hp).identity.ge.trans (hs.direct_le hg hs'))

/-- Restrict the Schwartz witness to a ray, using squared length as
the parameter. Only a neighborhood of a positive length is needed. -/
theorem Magic.differentiableAt_direct (hg : Magic g) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ g.direct t := by
  obtain ⟨f, hf, _⟩ := hg.schwartz
  let e : W := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hray := (Real.hasDerivAt_sqrt ht.ne').differentiableAt.smul_const e
  have hd : DifferentiableAt ℝ (fun u : ℝ => (f (√u • e)).re) t :=
    Complex.reCLM.differentiableAt.comp t (f.differentiableAt.comp t hray)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  simp [hf, norm_smul, he, Real.sq_sqrt (le_of_lt hu)]

/-- The scalar pressure inequality is sharp at one. Its two sides
therefore have equal derivatives there, without differentiating a series. -/
theorem DilatedShellSums.hasDerivAt_direct_two (hg : Magic g) (hs : DilatedShellSums g) :
    HasDerivAt g.direct (-(1 / 120 : ℝ)) 2 := by
  have hzero : g.direct 2 = 0 :=
    (hs.vanishesOnShells hg 2 ⟨1, by norm_num, by norm_num⟩).1
  have hmin : IsLocalMin (fun s : ℝ => 1 + 240 * g.direct (2 * s) - s ^ (-4 : ℤ)) 1 := by
    filter_upwards [Ioi_mem_nhds (show 1 / 2 < (1 : ℝ) by norm_num)] with s h
    simpa [hzero] using sub_nonneg.mpr (hs.pressure hg h)
  have hd := (hg.differentiableAt_direct (show (0 : ℝ) < 2 by norm_num)).hasDerivAt
  have hd' : HasDerivAt g.direct (deriv g.direct 2) (2 * 1) := by simpa using hd
  have hc := hd'.comp 1 ((hasDerivAt_id' (1 : ℝ)).const_mul 2)
  have hp := hasDerivAt_zpow (-4) (1 : ℝ) (Or.inl one_ne_zero)
  have he := hmin.hasDerivAt_eq_zero (((hc.const_mul 240).const_add 1).sub hp)
  norm_num at he
  rwa [show -(1 / 120 : ℝ) = deriv g.direct 2 by linarith]

end Annular
