-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Vague

@[expose] public section
noncomputable section

namespace BallRigidity

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

private theorem window_norm_le (x y : E4) :
    ‖x‖ ≤ dist x y + ‖y‖ := by
  simpa only [dist_zero_right] using dist_triangle x y (0 : E4)

/-- A continuous cutoff counts every occurrence in the inner closed ball
and is bounded above by the number of occurrences in the outer open ball. -/
private theorem window_cutoff (p : E4) (a b : ℝ) (hab : a < b) :
    ∃ f : E4 → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ (W : Config) (s : Finset W.Site),
        (∀ i ∈ s, dist (W.pos i) p ≤ a) →
          (s.card : ℝ) ≤ ∑' i : W.Site, f (W.pos i)) ∧
      (∀ (W : Config) (s : Finset W.Site),
        (∀ i, dist (W.pos i) p < b → i ∈ s) →
          (∑' i : W.Site, f (W.pos i)) ≤ (s.card : ℝ)) := by
  let f : E4 → ℝ := fun x => max 0 (min 1 ((b - dist x p) / (b - a)))
  have hd : 0 < b - a := sub_pos.mpr hab
  have hf : Continuous f := by
    have hc : Continuous (fun x : E4 => dist x p) :=
      continuous_id.dist continuous_const
    unfold f
    exact continuous_const.max
      (continuous_const.min ((continuous_const.sub hc).div_const (b - a)))
  have hf0 (x : E4) (hx : b ≤ dist x p) : f x = 0 := by
    have h : (b - dist x p) / (b - a) ≤ 0 := by
      apply (div_le_iff₀ hd).mpr
      rw [zero_mul]
      exact sub_nonpos.mpr hx
    unfold f
    exact max_eq_left
      ((min_le_right (1 : ℝ) ((b - dist x p) / (b - a))).trans h)
  have hf1 (x : E4) (hx : dist x p ≤ a) : f x = 1 := by
    have h : (1 : ℝ) ≤ (b - dist x p) / (b - a) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [hx]
    unfold f
    rw [min_eq_left h, max_eq_right zero_le_one]
  have hfn (x : E4) : 0 ≤ f x :=
    le_max_left 0 (min 1 ((b - dist x p) / (b - a)))
  have hfu (x : E4) : f x ≤ 1 :=
    max_le zero_le_one (min_le_left (1 : ℝ) ((b - dist x p) / (b - a)))
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall p b) ?_
    intro x hx
    rw [Metric.mem_closedBall] at hx
    exact hf0 x (lt_of_not_ge hx).le
  have hsum (W : Config) (s : Finset W.Site)
      (hs : ∀ i, dist (W.pos i) p < b → i ∈ s) :
      (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ s, f (W.pos i) := by
    refine tsum_eq_sum ?_
    intro i hi
    exact hf0 (W.pos i) (le_of_not_gt fun h => hi (hs i h))
  refine ⟨f, hf, hfc, ?_, ?_⟩
  · intro W s hs
    have hw (i : W.Site) (hi : dist (W.pos i) p < b) :
        i ∈ W.window (b + ‖p‖) := by
      apply Config.mem_window.mpr
      linarith only [window_norm_le (W.pos i) p, hi]
    have hsub : s ⊆ W.window (b + ‖p‖) := by
      intro i hi
      exact hw i ((hs i hi).trans_lt hab)
    rw [hsum W (W.window (b + ‖p‖)) hw]
    calc
      (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ s, f (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hf1 (W.pos i) (hs i hi)).symm
      _ ≤ ∑ i ∈ W.window (b + ‖p‖), f (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hfn (W.pos i)
  · intro W s hs
    rw [hsum W s hs]
    calc
      (∑ i ∈ s, f (W.pos i)) ≤ ∑ _i ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact hfu (W.pos i)
      _ = (s.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem window_nat_le {m n : ℕ}
    (h : (m : ℝ) < (n : ℝ) + 1) : m ≤ n := by
  have hnat : m < n + 1 := by
    exact_mod_cast h
  exact Nat.le_of_lt_succ hnat

/-- The radial cutoff bounds the total population of the smaller window. -/
private theorem window_card_upper {X : ℕ → Config} {Y : Config}
    (h : Config.Vague X Y) (S : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ((X n).window (S - r)).card ≤ (Y.window S).card := by
  obtain ⟨f, hf, hfc, hlo, hup⟩ :=
    window_cutoff (0 : E4) (S - r) S (sub_lt_self S hr)
  have hY : (∑' i : Y.Site, f (Y.pos i)) ≤ ((Y.window S).card : ℝ) := by
    apply hup Y (Y.window S)
    intro i hi
    rw [dist_zero_right] at hi
    exact Config.mem_window.mpr hi
  have hev : ∀ᶠ n in atTop,
      (∑' j : (X n).Site, f ((X n).pos j)) < ((Y.window S).card : ℝ) + 1 :=
    (h f hf hfc).eventually_lt tendsto_const_nhds
      (lt_add_of_le_of_pos hY zero_lt_one)
  filter_upwards [hev] with n hn
  have hX : (((X n).window (S - r)).card : ℝ) ≤
      ∑' j : (X n).Site, f ((X n).pos j) := by
    apply hlo (X n) ((X n).window (S - r))
    intro j hj
    rw [dist_zero_right]
    exact (Config.mem_window.mp hj).le
  exact window_nat_le (hX.trans_lt hn)

/-- A tent centered at a limit position detects its full multiplicity. -/
private theorem window_card_near {X : ℕ → Config} {Y : Config}
    (h : Config.Vague X Y) (S : ℝ) {r : ℝ} (hr : 0 < r)
    (p : E4) (hp : ‖p‖ + r ≤ S - r) :
    ∀ᶠ n in atTop,
      ((Y.window S).filter (fun i => Y.pos i = p)).card ≤
        (((X n).window (S - r)).filter
          (fun j => dist ((X n).pos j) p < r)).card := by
  obtain ⟨f, hf, hfc, hlo, hup⟩ := window_cutoff p 0 r hr
  let s := (Y.window S).filter (fun i => Y.pos i = p)
  have hY : (s.card : ℝ) ≤ ∑' i : Y.Site, f (Y.pos i) := by
    apply hlo Y s
    intro i hi
    have heq : Y.pos i = p := (Finset.mem_filter.mp hi).2
    exact le_of_eq (by rw [heq, dist_self])
  have hev : ∀ᶠ n in atTop, (s.card : ℝ) <
      (∑' j : (X n).Site, f ((X n).pos j)) + 1 :=
    tendsto_const_nhds.eventually_lt ((h f hf hfc).add_const 1)
      (lt_add_of_le_of_pos hY zero_lt_one)
  filter_upwards [hev] with n hn
  let t := ((X n).window (S - r)).filter
    (fun j => dist ((X n).pos j) p < r)
  have hX : (∑' j : (X n).Site, f ((X n).pos j)) ≤ (t.card : ℝ) := by
    apply hup (X n) t
    intro j hj
    have hjmem : j ∈ (X n).window (S - r) := by
      apply Config.mem_window.mpr
      linarith only [window_norm_le ((X n).pos j) p, hj, hp]
    exact Finset.mem_filter.mpr ⟨hjmem, hj⟩
  exact window_nat_le (hn.trans_le (add_le_add hX (le_refl (1 : ℝ))))

/-- Separate the finitely many distinct limit positions, leaving enough
room around each of them for its ball to lie in the smaller window. -/
private theorem window_radius (Y : Config) (S ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < ε ∧
      (∀ p : ↥((Y.window S).image Y.pos), ‖p.val‖ + r ≤ S - r) ∧
      ∀ p q : ↥((Y.window S).image Y.pos),
        dist p.val q.val < r + r → p = q := by
  let P := (Y.window S).image Y.pos
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r :=
    self_mem_nhdsWithin
  have hsmall (a : ℝ) (ha : 0 < a) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  have hmargin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ p : ↥P, ‖p.val‖ + r ≤ S - r := by
    refine Filter.eventually_all.mpr fun p => ?_
    have hp : ‖p.val‖ < S := by
      obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp p.property
      rw [← hip]
      exact Config.mem_window.mp hi
    filter_upwards [hsmall ((S - ‖p.val‖) / 2)
      (half_pos (sub_pos.mpr hp))] with r hr
    linarith only [hr]
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ p q : ↥P, dist p.val q.val < r + r → p = q := by
    refine Filter.eventually_all.mpr fun p => ?_
    refine Filter.eventually_all.mpr fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall (fun _ _ => hpq)
    have hd : 0 < dist p.val q.val :=
      dist_pos.mpr (fun heq => hpq (Subtype.ext heq))
    filter_upwards [hsmall (dist p.val q.val / 2)
      (half_pos hd)] with r hr
    intro h
    exfalso
    linarith only [hr, h]
  exact (hpos.and ((hsmall 1 zero_lt_one).and
    ((hsmall ε he).and (hmargin.and hsep)))).exists

/-- Embed each fiber of occurrences into its nearby ball. Separation makes
the combined map injective, and the total count makes it surjective. -/
private theorem window_equiv {I J : Type} (s : Finset I) (t : Finset J)
    (u : I → E4) (v : J → E4) (r : ℝ)
    (hsep : ∀ p q : ↥(s.image u), dist p.val q.val < r + r → p = q)
    (hcount : ∀ p : ↥(s.image u),
      (s.filter (fun i => u i = p.val)).card ≤
        (t.filter (fun j => dist (v j) p.val < r)).card)
    (ht : t.card ≤ s.card) :
    ∃ e : ↥s ≃ ↥t, ∀ i : ↥s, dist (u i.val) (v (e i).val) < r := by
  let P := s.image u
  let F (p : ↥P) : Finset I := s.filter (fun i => u i = p.val)
  let G (p : ↥P) : Finset J := t.filter (fun j => dist (v j) p.val < r)
  have hemb (p : ↥P) : Nonempty (↥(F p) ↪ ↥(G p)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcount p
  let g (p : ↥P) : ↥(F p) ↪ ↥(G p) := Classical.choice (hemb p)
  let c (i : ↥s) : ↥P :=
    ⟨u i.val, Finset.mem_image_of_mem u i.property⟩
  let a (i : ↥s) : ↥(F (c i)) :=
    ⟨i.val, Finset.mem_filter.mpr ⟨i.property, rfl⟩⟩
  let b (i : ↥s) : ↥(G (c i)) := g (c i) (a i)
  have hb (i : ↥s) :
      (b i).val ∈ t ∧ dist (v (b i).val) (c i).val < r :=
    Finset.mem_filter.mp (b i).property
  let f (i : ↥s) : ↥t := ⟨(b i).val, (hb i).1⟩
  have hnear (i : ↥s) : dist (v (f i).val) (c i).val < r :=
    (hb i).2
  have hsame (p q : ↥P) (hpq : p = q) :
      ∀ (k : ↥(F p)) (l : ↥(F q)),
        (g p k).val = (g q l).val → k.val = l.val := by
    subst q
    intro k l hkl
    have heq : g p k = g p l := Subtype.ext hkl
    exact congrArg Subtype.val ((g p).injective heq)
  have hinj : Function.Injective f := by
    intro i j hij
    have hc : c i = c j := by
      apply hsep (c i) (c j)
      have hi := hnear i
      rw [hij, dist_comm] at hi
      exact (dist_triangle (c i).val (v (f j).val) (c j).val).trans_lt
        (add_lt_add hi (hnear j))
    have hval : (f i).val = (f j).val := congrArg Subtype.val hij
    apply Subtype.ext
    exact hsame (c i) (c j) hc (a i) (a j) hval
  have hcard : Fintype.card ↥t ≤ Fintype.card ↥s := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact ht
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i
  rw [dist_comm]
  exact hnear i

/-- Vague convergence of locally finite counting configurations gives an
eventual matching on every bounded window, respecting multiplicities. -/
theorem window_match {X : ℕ → Config} {Y : Config} (h : Config.Vague X Y)
    (R ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
    ∃ (A : Set Y.Site) (B : Set (X n).Site) (e : A ≃ B),
      (∀ i, ‖Y.pos i‖ < R → i ∈ A) ∧
      (∀ j, ‖(X n).pos j‖ < R → j ∈ B) ∧
      ∀ i : A, dist (Y.pos i.val) ((X n).pos (e i).val) < ε := by
  -- The radial cutoff vanishes on the outer sphere, so sites on that
  -- sphere do not require any additional boundary assumption.
  let S := R + 1
  obtain ⟨r, hr, hr1, hre, hmargin, hsep⟩ := window_radius Y S ε he
  have hnear : ∀ᶠ n in atTop, ∀ p : ↥((Y.window S).image Y.pos),
      ((Y.window S).filter (fun i => Y.pos i = p.val)).card ≤
        (((X n).window (S - r)).filter
          (fun j => dist ((X n).pos j) p.val < r)).card := by
    refine Filter.eventually_all.mpr fun p => ?_
    exact window_card_near h S hr p.val (hmargin p)
  filter_upwards [hnear, window_card_upper h S hr] with n hn ht
  obtain ⟨e, hclose⟩ := window_equiv (Y.window S) ((X n).window (S - r))
    Y.pos (X n).pos r hsep hn ht
  refine ⟨{i : Y.Site | i ∈ Y.window S},
    {j : (X n).Site | j ∈ (X n).window (S - r)}, e, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ Y.window S
    exact Config.mem_window.mpr (lt_add_of_lt_of_nonneg hi zero_le_one)
  · intro j hj
    change j ∈ (X n).window (S - r)
    apply Config.mem_window.mpr
    dsimp only [S]
    linarith only [hj, hr1]
  · intro i
    exact (hclose i).trans hre

end BallRigidity
