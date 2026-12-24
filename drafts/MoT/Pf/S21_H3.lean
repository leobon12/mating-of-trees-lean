import MoT.Sec21H1
import MoT.Pf.S21_F4
import MoT.Pf.S21_F1b
import MoT.Pf.S17_N17_3

/-!
# 21.H3: in a half, equal intrinsic points are finite chains of links on that side

Text: paper, Theorem t:fibers, last sentence; `docs/reading/sections-21-22.md`, node H3. A reduction: it rests on
`MoT.Sec21H.h21_1` (node H1), `MoT.Sfc.n21_F3` (the graph of cells at a point) and `MoT.Pf.S21_F4.n21_F4` (of which only
the finiteness of the fibres and the continuity of the lengths are used). The facts of section 17 about the
quantum clock and about almost every time bring in the open literature inputs of the tree.

The direction from the chart to the chains: let `w` be a point of the closed half-plane of a block at which two times
land, `p` its image. Cut time at rationals which separate the finitely many visits of `p`. In a small neighbourhood of `w`
in the half-plane, which is preconnected, the cells meet, so there is a point there on two cells of different groups. F3
at that point gives a link between them, and the links pass to the limit as the neighbourhood shrinks to `w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Pf.S21_H3

open MoT MoT.Sfc MoT.Pf.S21_H4 MoT.Sec21H MoT.Pf.S21_F1

/-! ### Neighbourhoods in the half-plane -/

/-- Every neighbourhood of a point of the sphere holds a preconnected neighbourhood of it within the half-plane. -/
theorem half_nbhd (w : Sph) (N : Set Sph) (hN : N ∈ 𝓝 w) :
    ∃ D ⊆ half, IsPreconnected D ∧ D ⊆ N ∧ D ∈ 𝓝[half] w := by
  have hH : Convex ℝ H := convex_halfSpace_im_gt 0
  induction w using OnePoint.rec with
  | coe c =>
    have hc : (fun z : ℂ => pt z) ⁻¹' N ∈ 𝓝 c := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hN
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hc
    refine ⟨pt '' (H ∩ ball c r), image_mono inter_subset_left,
      (hH.inter (convex_ball c r)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn,
      image_subset_iff.2 fun z hz => hrN hz.2, ?_⟩
    have hb : (fun z : ℂ => pt z) '' ball c r ∈ 𝓝 (pt c) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds c hr)
    refine mem_of_superset (inter_mem_nhdsWithin half hb) ?_
    rintro y ⟨⟨z, hz, rfl⟩, z', hz', e⟩
    rw [OnePoint.coe_injective e] at hz'
    exact ⟨z, ⟨hz, hz'⟩, rfl⟩
  | infty =>
    obtain ⟨K, ⟨-, hK⟩, hKN⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hN
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
    have inv_mem : ∀ z ∈ H, -z⁻¹ ∈ H := fun z hz => by
      have h0 : z ≠ 0 := fun e => by
        rw [e] at hz
        exact lt_irrefl (0 : ℝ) hz
      show 0 < (-z⁻¹).im
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hz (Complex.normSq_pos.2 h0)
    have inv_inv : ∀ z : ℂ, -(-z⁻¹)⁻¹ = z := fun z => by rw [inv_neg, neg_neg, _root_.inv_inv]
    have img : (fun z : ℂ => -z⁻¹) '' (H ∩ ball 0 R⁻¹) = H ∩ {z | R < ‖z‖} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hy, hyr⟩, rfl⟩
        refine ⟨inv_mem y hy, ?_⟩
        have h0 : 0 < ‖y‖ := norm_pos_iff.2 fun e => by
          rw [e] at hy
          exact lt_irrefl (0 : ℝ) hy
        rw [mem_ball_zero_iff] at hyr
        show R < ‖-y⁻¹‖
        rw [norm_neg, norm_inv]
        exact (lt_inv_comm₀ hR h0).2 hyr
      · rintro ⟨hz, hzr⟩
        refine ⟨-z⁻¹, ⟨inv_mem z hz, ?_⟩, inv_inv z⟩
        rw [mem_ball_zero_iff, norm_neg, norm_inv]
        exact inv_strictAnti₀ hR hzr
    have hpre : IsPreconnected (H ∩ {z : ℂ | R < ‖z‖}) := by
      rw [← img]
      refine (hH.inter (convex_ball _ _)).isPreconnected.image _ ?_
      refine (continuousOn_inv₀.mono fun z hz => ?_).neg
      have h1 : 0 < z.im := hz.1
      intro e
      rw [e] at h1
      exact lt_irrefl (0 : ℝ) h1
    refine ⟨pt '' (H ∩ {z | R < ‖z‖}), image_mono inter_subset_left,
      hpre.image _ OnePoint.continuous_coe.continuousOn, image_subset_iff.2 fun z hz => ?_, ?_⟩
    · refine hKN (Or.inl ⟨z, fun hzK => ?_, rfl⟩)
      have := mem_ball_zero_iff.1 (hKR hzK)
      exact lt_irrefl R (lt_trans hz.2 this)
    · have hb : (OnePoint.some '' (closedBall (0 : ℂ) R)ᶜ ∪ {OnePoint.infty} : Set Sph) ∈ 𝓝 (OnePoint.infty : Sph) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem (i := closedBall (0 : ℂ) R)
          ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
      refine mem_of_superset (inter_mem_nhdsWithin half hb) ?_
      rintro y ⟨⟨z, hz, rfl⟩, h | h⟩
      · obtain ⟨z', hz', e⟩ := h
        rw [OnePoint.coe_injective e] at hz'
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        simpa [mem_closedBall_zero_iff] using hz'
      · exact absurd h (OnePoint.coe_ne_infty z)

/-! ### Chains -/

section Chains

variable {z : C(ℝ, ℝ × ℝ)} {I : Set ℝ}

theorem link_symm {s t : ℝ} (h : (s, t) ∈ link z I) : (t, s) ∈ link z I := by
  obtain ⟨hs, ht, i, h1, h2⟩ := h
  refine ⟨ht, hs, i, h1.symm, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  exact h1 ▸ h2 u hu

theorem chain_mem (n : ℕ) : ∀ {s t : ℝ}, (s, t) ∈ chain z I n → s ∈ I ∧ t ∈ I := by
  induction n with
  | zero =>
    rintro s t ⟨hs, e⟩
    have e' : s = t := e
    exact ⟨hs, e' ▸ hs⟩
  | succ n ih =>
    rintro s t (h | ⟨u, h1, h2⟩)
    · exact ih h
    · exact ⟨(ih h1).1, h2.2.1⟩

theorem linkRel_refl {s : ℝ} (hs : s ∈ I) : (s, s) ∈ linkRel z I := mem_iUnion.2 ⟨0, hs, rfl⟩

theorem linkRel_tail {s t u : ℝ} (h : (s, t) ∈ linkRel z I) (hl : (t, u) ∈ link z I) : (s, u) ∈ linkRel z I := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨n + 1, Or.inr ⟨t, hn, hl⟩⟩

theorem linkRel_trans {s t u : ℝ} (h : (s, t) ∈ linkRel z I) (h' : (t, u) ∈ linkRel z I) : (s, u) ∈ linkRel z I := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h'
  induction n generalizing u with
  | zero =>
    have e : t = u := hn.2
    exact e ▸ h
  | succ n ih =>
    rcases hn with hn | ⟨v, h1, h2⟩
    · exact ih (mem_iUnion.2 ⟨n, hn⟩) hn
    · exact linkRel_tail (ih (mem_iUnion.2 ⟨n, h1⟩) h1) h2

theorem linkRel_symm {s t : ℝ} (h : (s, t) ∈ linkRel z I) : (t, s) ∈ linkRel z I := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  induction n generalizing t with
  | zero =>
    have e : s = t := hn.2
    exact e ▸ linkRel_refl hn.1
  | succ n ih =>
    rcases hn with hn | ⟨v, h1, h2⟩
    · exact ih (mem_iUnion.2 ⟨n, hn⟩) hn
    · have hl : (t, v) ∈ linkRel z I := linkRel_tail (linkRel_refl h2.2.1) (link_symm h2)
      exact linkRel_trans hl (ih (mem_iUnion.2 ⟨n, h1⟩) h1)

end Chains

/-! ### Cuts -/

/-- Rational cut times which separate the points of a finite set and avoid it. -/
theorem exists_cuts {Φ : Set ℝ} (hΦ : Φ.Finite) :
    ∃ (m : ℕ) (t : Fin m → ℝ), StrictMono t ∧ (∀ j, t j ∈ range ((↑) : ℚ → ℝ)) ∧ (∀ j, t j ∉ Φ) ∧
      ∀ x ∈ Φ, ∀ y ∈ Φ, x < y → ∃ j, x < t j ∧ t j < y := by
  have key : ∀ q : ℝ × ℝ, q.1 < q.2 → ∃ r : ℚ, (r : ℝ) ∈ Ioo q.1 q.2 \ Φ := by
    intro q hq
    have hne : (Ioo q.1 q.2 \ Φ).Nonempty := ((Ioo_infinite hq).sdiff hΦ).nonempty
    exact Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.sdiff hΦ.isClosed) hne
  choose! r hr using key
  have hfin : ((fun q => (r q : ℝ)) '' {q : ℝ × ℝ | q ∈ Φ ×ˢ Φ ∧ q.1 < q.2}).Finite :=
    ((hΦ.prod hΦ).subset fun _ h => h.1).image _
  set R := hfin.toFinset with hR
  have mem : ∀ y, y ∈ R ↔ ∃ q : ℝ × ℝ, (q ∈ Φ ×ˢ Φ ∧ q.1 < q.2) ∧ (r q : ℝ) = y := fun y => by
    rw [hR, Finite.mem_toFinset]
    rfl
  have ht : ∀ j, ∃ q : ℝ × ℝ, (q ∈ Φ ×ˢ Φ ∧ q.1 < q.2) ∧ (r q : ℝ) = R.orderEmbOfFin rfl j :=
    fun j => (mem _).1 (R.orderEmbOfFin_mem rfl j)
  refine ⟨R.card, R.orderEmbOfFin rfl, (R.orderEmbOfFin rfl).strictMono, fun j => ?_, fun j => ?_, ?_⟩
  · obtain ⟨q, -, e⟩ := ht j
    exact ⟨r q, e⟩
  · obtain ⟨q, hq, e⟩ := ht j
    rw [← e]
    exact (hr q hq.2).2
  · intro x hx y hy hxy
    have h1 : (r (x, y) : ℝ) ∈ R := (mem _).2 ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    have h2 : (r (x, y) : ℝ) ∈ range (R.orderEmbOfFin rfl) := by
      rw [R.range_orderEmbOfFin rfl]
      exact h1
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, hj ▸ (hr (x, y) hxy).1.1, hj ▸ (hr (x, y) hxy).1.2⟩

variable {m : ℕ} {t : Fin m → ℝ}

theorem cell_separates {Φ : Set ℝ} (hsep : ∀ x ∈ Φ, ∀ y ∈ Φ, x < y → ∃ j, x < t j ∧ t j < y) {α : Fin (m + 1)}
    {x y : ℝ} (hx : x ∈ Φ) (hy : y ∈ Φ) (hxα : x ∈ cellTimes t α) (hyα : y ∈ cellTimes t α) : x = y := by
  have key : ∀ x ∈ Φ, ∀ y ∈ Φ, x ∈ cellTimes t α → y ∈ cellTimes t α → ¬x < y := by
    intro x hx y hy hxα hyα hxy
    obtain ⟨j, h1, h2⟩ := hsep x hx y hy hxy
    rcases lt_or_ge j.castSucc α with h | h
    · exact absurd ((hxα j).1 h) (not_le.2 h1)
    · exact absurd ((hyα j).2 h) (not_le.2 h2)
  exact le_antisymm (not_lt.1 (key y hy x hx hyα hxα)) (not_lt.1 (key x hx y hy hxα hyα))

theorem cell_nhds (ht : Monotone t) {τ : ℝ} (hτ : ∀ j, t j ≠ τ) : ∃ α, τ ∈ cellTimes t α ∧ cellTimes t α ∈ 𝓝 τ := by
  obtain ⟨α, hα, -⟩ := exists_cellTimes ht τ
  refine ⟨α, hα, ?_⟩
  have h : ∀ᶠ s in 𝓝 τ, ∀ j, (t j < τ → t j < s) ∧ (τ < t j → s < t j) := by
    refine eventually_all.2 fun j => ?_
    rcases lt_or_gt_of_ne (hτ j) with h | h
    · filter_upwards [eventually_gt_nhds h] with s hs
      exact ⟨fun _ => hs, fun h' => absurd (h.trans h') (lt_irrefl _)⟩
    · filter_upwards [eventually_lt_nhds h] with s hs
      exact ⟨fun h' => absurd (h'.trans h) (lt_irrefl _), fun _ => hs⟩
  filter_upwards [h] with s hs j
  exact ⟨fun hj => ((hs j).1 (lt_of_le_of_ne ((hα j).1 hj) (hτ j))).le,
    fun hj => ((hs j).2 (lt_of_le_of_ne ((hα j).2 hj) (hτ j).symm)).le⟩

/-! ### From the chart to the chains -/

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by
  cases e <;> simp [Side.sign]

theorem cancel_side (a : ℝ) (e : Side) {s s' : ℝ} (h : a + e.sign * s = a + e.sign * s') : s = s' := by
  have h' : e.sign * s = e.sign * s' := add_left_cancel h
  calc s = (e.sign * e.sign) * s := by rw [sign_sq, one_mul]
    _ = (e.sign * e.sign) * s' := by rw [mul_assoc, h', ← mul_assoc]
    _ = s' := by rw [sign_sq, one_mul]

/-- A time at which the curve is inside the half-image is on that side of the cut. -/
theorem side_of_interior {c : Contour} (hF : MoT.ContourFacts c) (a : ℝ) (e : Side) {τ : ℝ}
    (h : c.η τ ∈ interior (halfImage c a e)) : ∃ s, 0 ≤ s ∧ τ = a + e.sign * s := by
  have key : ∀ A B : Set ℂ, B = closure (interior B) → Disjoint (interior A) (interior B) → c.η τ ∈ interior A →
      c.η τ ∉ B := by
    intro A B hB hd hA hτ
    rw [hB, mem_closure_iff_nhds] at hτ
    obtain ⟨y, hy, hy'⟩ := hτ _ (isOpen_interior.mem_nhds hA)
    exact disjoint_left.1 hd hy hy'
  cases e with
  | left =>
    have h1 : c.η τ ∈ interior (past c a) := h
    have h2 : τ ≤ a := not_lt.1 fun hlt =>
      key _ _ (hF.future_regular a) (hF.disjoint a) h1 ⟨τ, hlt.le, rfl⟩
    exact ⟨a - τ, by linarith, by simp [Side.sign]⟩
  | right =>
    have h1 : c.η τ ∈ interior (future c a) := h
    have h2 : a ≤ τ := not_lt.1 fun hlt =>
      key _ _ (hF.past_regular a) (hF.disjoint a).symm h1 ⟨τ, hlt.le, rfl⟩
    exact ⟨τ - a, by linarith, by simp [Side.sign]⟩

/-- Two times which land at one point of the chart of a block are joined by a chain on their side. -/
theorem chain_of_halfSame {c : Contour} {Z : C(ℝ, ℝ × ℝ)} (hp : c.proper)
    (hs : Function.Surjective c.η) (hF : MoT.ContourFacts c) (hfin : ∀ p, (c.η ⁻¹' {p}).Finite)
    (h3 : ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t → (∀ j, t j ∈ range ((↑) : ℚ → ℝ)) →
      ∀ p : ℂ, (∀ j, p ≠ c.η (t j)) → ∀ G : Set (Fin (m + 1)),
        (∃ a ∈ G, p ∈ cell c t a) → (∃ b ∉ G, p ∈ cell c t b) →
        ∃ a ∈ G, ∃ b ∉ G, ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b,
          (∃ i : Side, (u, v) ∈ treeRel (fun r => coord i (Z r))) ∧ c.η u = p ∧ c.η v = p)
    (a : ℝ) (e : Side) {u v : ℝ} (h : halfSame c a e u v) (huv : u ≠ v) :
    (0 ≤ u ∧ 0 ≤ v) ∧ (a + e.sign * u, a + e.sign * v) ∈ linkRel Z ((fun w : ℝ => a + e.sign * w) '' Ici 0) := by
  set I := (fun w : ℝ => a + e.sign * w) '' Ici (0 : ℝ) with hI
  obtain ⟨V, f, b, hV, ⟨⟨x, y, hchart⟩, -⟩, w, hwu, hwv⟩ := h.resolve_left huv
  have hbij : BijOn f half V := hchart.1.1.2.2.1
  have hcont : ContinuousOn f (closure half) := hchart.1.2
  have hVW : V ⊆ onSphere (win (halfImage c a e)) := by
    obtain ⟨q, -, rfl⟩ := hV
    exact connectedComponentIn_subset _ _
  -- the landing relation
  set S0 : Set (Sph × ℝ) := {q | 0 ≤ q.2 ∧ q.1 ∈ half ∧ f q.1 = pt (c.η (a + e.sign * q.2))} with hS0
  have hland : landing c a e f = closure S0 := rfl
  have hcurve : Continuous fun q : Sph × ℝ => pt (c.η (a + e.sign * q.2)) :=
    OnePoint.continuous_coe.comp (hp.1.comp (by fun_prop))
  have land : ∀ s, (w, s) ∈ closure S0 → w ∈ closure half ∧ 0 ≤ s ∧ f w = pt (c.η (a + e.sign * s)) := by
    intro s hsw
    have hK : IsClosed {q ∈ (closure half ×ˢ Ici (0 : ℝ)) | f q.1 = pt (c.η (a + e.sign * q.2))} :=
      (isClosed_closure.prod isClosed_Ici).isClosed_eq
        (hcont.comp continuousOn_fst fun q hq => hq.1) hcurve.continuousOn
    have hsub : S0 ⊆ {q ∈ (closure half ×ˢ Ici (0 : ℝ)) | f q.1 = pt (c.η (a + e.sign * q.2))} :=
      fun q hq => ⟨⟨subset_closure hq.2.1, hq.1⟩, hq.2.2⟩
    have := closure_minimal hsub hK hsw
    exact ⟨this.1.1, this.1.2, this.2⟩
  rw [hland] at hwu hwv
  obtain ⟨hw, hu, hfu⟩ := land u hwu
  obtain ⟨-, hv, hfv⟩ := land v hwv
  refine ⟨⟨hu, hv⟩, ?_⟩
  set p0 := c.η (a + e.sign * u) with hp0
  set Φ := c.η ⁻¹' {p0} with hΦ
  have fibre : ∀ s, (w, s) ∈ closure S0 → a + e.sign * s ∈ Φ := fun s hsw =>
    OnePoint.coe_injective ((land s hsw).2.2.symm.trans hfu)
  have absmem : ∀ s, 0 ≤ s → a + e.sign * s ∈ I := fun s hs0 => ⟨s, hs0, rfl⟩
  set S := {s | (w, s) ∈ closure S0 ∧ (a + e.sign * u, a + e.sign * s) ∈ linkRel Z I} with hS
  have huS : u ∈ S := ⟨hwu, linkRel_refl (absmem u hu)⟩
  suffices hvS : v ∈ S from hvS.2
  by_contra hvS
  obtain ⟨m, t, ht, htQ, htΦ, hsep⟩ := exists_cuts (hfin p0)
  have H := partA (t := t) hp hs hF ht
  set G : Set (Fin (m + 1)) := {α | ∃ s ∈ S, a + e.sign * s ∈ cellTimes t α} with hG
  have nocut : ∀ τ ∈ Φ, ∀ j, t j ≠ τ := fun τ hτ j ej => htΦ j (ej ▸ hτ)
  obtain ⟨αu, hαu, hnu⟩ := cell_nhds ht.monotone (nocut _ (fibre u hwu))
  obtain ⟨αv, hαv, hnv⟩ := cell_nhds ht.monotone (nocut _ (fibre v hwv))
  have huG : αu ∈ G := ⟨u, huS, hαu⟩
  have hvG : αv ∉ G := by
    rintro ⟨s, hsS, hsc⟩
    have := cell_separates hsep (fibre s hsS.1) (fibre v hwv) hsc hαv
    exact hvS (cancel_side a e this ▸ hsS)
  -- the points of the half-plane which carry a link between two cells
  set Z' : Fin (m + 1) → Fin (m + 1) → Side → Set Sph := fun α β i =>
    {y | y ∈ half ∧ ∃ s r : ℝ, 0 ≤ s ∧ 0 ≤ r ∧ f y = pt (c.η (a + e.sign * s)) ∧ f y = pt (c.η (a + e.sign * r)) ∧
      a + e.sign * s ∈ cellTimes t α ∧ a + e.sign * r ∈ cellTimes t β ∧
      (a + e.sign * s, a + e.sign * r) ∈ treeRel (fun q => coord i (Z q))} with hZ'
  let K := {k : Fin (m + 1) × Fin (m + 1) × Side // k.1 ∈ G ∧ k.2.1 ∉ G}
  have : Finite Side := by
    have : Fintype Side := ⟨{Side.left, Side.right}, fun i => by
      cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact Finite.of_fintype _
  have hclos : w ∈ closure (⋃ k : K, Z' k.1.1 k.1.2.1 k.1.2.2) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    have hN0 : {y | y ∈ closure half → ∀ j, f y ≠ pt (c.η (t j))} ∈ 𝓝 w := by
      have h1 : ∀ᶠ y in 𝓝[closure half] w, ∀ j, f y ≠ pt (c.η (t j)) := by
        refine eventually_all.2 fun j => ?_
        refine (hcont w hw).eventually_ne ?_
        rw [hfu]
        exact fun h => htΦ j (OnePoint.coe_injective h).symm
      exact eventually_nhdsWithin_iff.1 h1
    obtain ⟨D, hDh, hDc, hDN, hDw⟩ := half_nbhd w _ (inter_mem hN hN0)
    obtain ⟨M, hM, hMD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hDw
    let F : Set (Fin (m + 1)) → Set Sph := fun A =>
      closure half ∩ f ⁻¹' (pt '' (⋃ α ∈ A, cell c t α) ∪ {pole})
    have hF' : ∀ A, IsClosed (F A) := by
      intro A
      refine hcont.preimage_isClosed_of_isClosed isClosed_closure ?_
      have hA : IsClosed (⋃ α ∈ A, cell c t α) := (toFinite A).isClosed_biUnion fun α _ => H.closed α
      have e1 : (pt '' (⋃ α ∈ A, cell c t α) ∪ {pole} : Set Sph)ᶜ = pt '' (⋃ α ∈ A, cell c t α)ᶜ := by
        ext q
        induction q using OnePoint.rec with
        | infty => exact ⟨fun h => (h (Or.inr rfl)).elim, fun ⟨z, _, e⟩ => (OnePoint.coe_ne_infty z e).elim⟩
        | coe z =>
          refine ⟨fun h => ⟨z, fun hz => h (Or.inl ⟨z, hz, rfl⟩), rfl⟩, ?_⟩
          rintro ⟨z1, hz1, e2⟩ (⟨z2, hz2, e3⟩ | e3)
          · exact hz1 (OnePoint.coe_injective (e3.trans e2.symm) ▸ hz2)
          · exact OnePoint.coe_ne_infty z e3
      rw [← isOpen_compl_iff, e1]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hA.isOpen_compl
    have inF : ∀ (A : Set (Fin (m + 1))) (y : Sph) (α) (τ : ℝ), y ∈ half → α ∈ A → τ ∈ cellTimes t α →
        f y = pt (c.η τ) → y ∈ F A := fun A y α τ hy hα hτ hfy =>
      ⟨subset_closure hy, Or.inl ⟨c.η τ, mem_biUnion hα ⟨τ, hτ, rfl⟩, hfy.symm⟩⟩
    have near : ∀ (A : Set (Fin (m + 1))) (s : ℝ) (α), α ∈ A → (w, s) ∈ closure S0 →
        cellTimes t α ∈ 𝓝 (a + e.sign * s) → (D ∩ F A).Nonempty := by
      intro A s α hα hsw hn
      have hW : (fun r : ℝ => a + e.sign * r) ⁻¹' cellTimes t α ∈ 𝓝 s :=
        (by fun_prop : Continuous fun r : ℝ => a + e.sign * r).continuousAt.preimage_mem_nhds hn
      obtain ⟨q, ⟨hqM, hqW⟩, hq⟩ := mem_closure_iff_nhds.1 hsw _ (prod_mem_nhds hM hW)
      have hqD : q.1 ∈ D := hMD ⟨hqM, hq.2.1⟩
      exact ⟨q.1, hqD, inF A q.1 α _ hq.2.1 hα hqW hq.2.2⟩
    have cover : D ⊆ F G ∪ F Gᶜ := by
      intro y hy
      obtain ⟨q, -, hq⟩ := hVW (hbij.mapsTo (hDh hy))
      obtain ⟨α, τ, hτ, hτq⟩ := mem_iUnion.1 (H.cover.symm ▸ mem_univ q : q ∈ ⋃ j, cell c t j)
      have hfy : f y = pt (c.η τ) := by rw [hτq, hq]
      by_cases hα : α ∈ G
      · exact Or.inl (inF G y α τ (hDh hy) hα hτ hfy)
      · exact Or.inr (inF Gᶜ y α τ (hDh hy) hα hτ hfy)
    obtain ⟨y, hyD, hyG, hyG'⟩ := isPreconnected_closed_iff.1 hDc _ _ (hF' G) (hF' Gᶜ) cover
      (near G u αu huG hwu hnu) (near Gᶜ v αv hvG hwv hnv)
    obtain ⟨q, hqint, hq⟩ := hVW (hbij.mapsTo (hDh hyD))
    have incell : ∀ A, y ∈ F A → ∃ α ∈ A, q ∈ cell c t α := by
      intro A hA
      rcases hA.2 with ⟨q', hq', e'⟩ | e'
      · have hqq : q' = q := OnePoint.coe_injective (e'.trans hq.symm)
        obtain ⟨α, hα, h⟩ := mem_iUnion₂.1 (hqq ▸ hq')
        exact ⟨α, hα, h⟩
      · have : f y = pole := e'
        exact absurd (hq.trans this) (OnePoint.coe_ne_infty q)
    have hqt : ∀ j, q ≠ c.η (t j) := fun j ej =>
      (hDN hyD).2 (subset_closure (hDh hyD)) j (by rw [← hq, ej])
    obtain ⟨α, hα, β, hβ, τ, hτ, ρ, hρ, ⟨i, hl⟩, hτq, hρq⟩ := h3 m t ht htQ q hqt G (incell G hyG) (incell Gᶜ hyG')
    have hint : q ∈ interior (halfImage c a e) := hqint
    obtain ⟨s, hs0, rfl⟩ := side_of_interior hF a e (τ := τ) (by rw [hτq]; exact hint)
    obtain ⟨r, hr0, rfl⟩ := side_of_interior hF a e (τ := ρ) (by rw [hρq]; exact hint)
    refine ⟨y, (hDN hyD).1, mem_iUnion.2 ⟨⟨(α, β, i), hα, hβ⟩, hDh hyD, s, r, hs0, hr0, ?_, ?_, hτ, hρ, hl⟩⟩
    · rw [hτq, hq]
    · rw [hρq, hq]
  -- pass to the limit
  rw [closure_iUnion_of_finite] at hclos
  obtain ⟨⟨⟨α, β, i⟩, hα, hβ⟩, hk⟩ := mem_iUnion.1 hclos
  have : (𝓝[Z' α β i] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hk
  set U : Ultrafilter Sph := Ultrafilter.of (𝓝[Z' α β i] w) with hU
  have hUle : (U : Filter Sph) ≤ 𝓝[Z' α β i] w := Ultrafilter.of_le _
  have hUZ : ∀ᶠ y in (U : Filter Sph), y ∈ Z' α β i := hUle self_mem_nhdsWithin
  have hUw : Tendsto id (U : Filter Sph) (𝓝 w) := hUle.trans nhdsWithin_le_nhds
  have key : ∀ y, y ∈ Z' α β i → ∃ s r : ℝ, 0 ≤ s ∧ 0 ≤ r ∧ f y = pt (c.η (a + e.sign * s)) ∧
      f y = pt (c.η (a + e.sign * r)) ∧ a + e.sign * s ∈ cellTimes t α ∧ a + e.sign * r ∈ cellTimes t β ∧
      (a + e.sign * s, a + e.sign * r) ∈ treeRel (fun q => coord i (Z q)) := fun y hy => hy.2
  choose! s r hsr using key
  -- the times stay in a compact set
  have hfU : Tendsto f (U : Filter Sph) (𝓝 (pt p0)) := by
    have : Tendsto f (𝓝[closure half] w) (𝓝 (f w)) := hcont w hw
    rw [hfu] at this
    exact this.mono_left (hUle.trans (nhdsWithin_mono w fun y hy => subset_closure hy.1))
  have hC : IsCompact (c.η ⁻¹' closedBall p0 1) := by
    have hprop : IsProperMap c.η := by
      refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hp.1, isClosedMap_eta hp, fun q => ?_⟩
      exact (hfin q).isCompact
    exact hprop.isCompact_preimage (isCompact_closedBall _ _)
  have hball : ∀ᶠ y in (U : Filter Sph), f y ∈ pt '' ball p0 1 :=
    hfU (OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds p0 one_pos))
  have lim : ∀ τ : Sph → ℝ, (∀ᶠ y in (U : Filter Sph), f y = pt (c.η (τ y))) →
      ∃ τ0, Tendsto τ (U : Filter Sph) (𝓝 τ0) := by
    intro τ hτ
    have hm : ↑(Ultrafilter.map τ U) ≤ 𝓟 (c.η ⁻¹' closedBall p0 1) := by
      rw [le_principal_iff]
      show ∀ᶠ y in (U : Filter Sph), c.η (τ y) ∈ closedBall p0 1
      filter_upwards [hτ, hball] with y h1 h2
      obtain ⟨q, hq, e'⟩ := h2
      have : q = c.η (τ y) := OnePoint.coe_injective (e'.trans h1)
      exact ball_subset_closedBall (this ▸ hq)
    obtain ⟨τ0, -, h⟩ := hC.ultrafilter_le_nhds _ hm
    exact ⟨τ0, h⟩
  obtain ⟨τ0, hτ0⟩ := lim (fun y => a + e.sign * s y) (hUZ.mono fun y hy => (hsr y hy).2.2.1)
  obtain ⟨ρ0, hρ0⟩ := lim (fun y => a + e.sign * r y) (hUZ.mono fun y hy => (hsr y hy).2.2.2.1)
  have back : ∀ (g : Sph → ℝ) (g0 : ℝ), Tendsto (fun y => a + e.sign * g y) (U : Filter Sph) (𝓝 g0) →
      (∀ᶠ y in (U : Filter Sph), (y, g y) ∈ S0) → ∃ s0, a + e.sign * s0 = g0 ∧ (w, s0) ∈ closure S0 := by
    intro g g0 hg hmem
    refine ⟨e.sign * (g0 - a), by rw [← mul_assoc, sign_sq]; ring, ?_⟩
    have h1 : Tendsto g (U : Filter Sph) (𝓝 (e.sign * (g0 - a))) := by
      have h2 := (hg.sub_const a).const_mul e.sign
      refine h2.congr fun y => ?_
      rw [add_sub_cancel_left, ← mul_assoc, sign_sq, one_mul]
    exact mem_closure_of_tendsto (hUw.prodMk_nhds h1) hmem
  obtain ⟨s0, es, hws⟩ := back s τ0 hτ0 (hUZ.mono fun y hy => ⟨(hsr y hy).1, hy.1, (hsr y hy).2.2.1⟩)
  obtain ⟨r0, er, hwr⟩ := back r ρ0 hρ0 (hUZ.mono fun y hy => ⟨(hsr y hy).2.1, hy.1, (hsr y hy).2.2.2.1⟩)
  have hτα : τ0 ∈ cellTimes t α :=
    (isClosed_cellTimes α).mem_of_tendsto hτ0 (hUZ.mono fun y hy => (hsr y hy).2.2.2.2.1)
  have hρβ : ρ0 ∈ cellTimes t β :=
    (isClosed_cellTimes β).mem_of_tendsto hρ0 (hUZ.mono fun y hy => (hsr y hy).2.2.2.2.2.1)
  have hlink : (τ0, ρ0) ∈ treeRel (fun q => coord i (Z q)) := by
    have hz : Continuous fun q => coord i (Z q) := by
      cases i
      · exact continuous_fst.comp Z.continuous
      · exact continuous_snd.comp Z.continuous
    exact (isClosed_treeRel hz).mem_of_tendsto (hτ0.prodMk_nhds hρ0) (hUZ.mono fun y hy => (hsr y hy).2.2.2.2.2.2)
  have hs0S : s0 ∈ S := by
    obtain ⟨s1, hs1, hc1⟩ := hα
    have := cell_separates hsep (fibre s0 hws) (fibre s1 hs1.1) (es ▸ hτα) hc1
    exact cancel_side a e this ▸ hs1
  have hr0S : r0 ∈ S := by
    refine ⟨hwr, linkRel_tail hs0S.2 ⟨absmem s0 (land s0 hws).2.1, absmem r0 (land r0 hwr).2.1, i, ?_⟩⟩
    rw [es, er]
    exact hlink
  exact hβ ⟨r0, hr0S, er.symm ▸ hρβ⟩

/-! ### The theorem -/

/-- **21.H3.** Almost surely, for all the cuts of the list and all rational cuts, and both sides: two times of a half
have the same intrinsic point exactly when they are joined by a chain of links on that side. -/
theorem h21_3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∃ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) ∧
      ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (Relation.EqvGen (halfSame (quantumCurve γ (h x) (ξ x)) a e) u v ↔
          (a + e.sign * u, a + e.sign * v) ∈ linkRel z ((fun w : ℝ => a + e.sign * w) '' Ici 0)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  set Q : ℕ → ℝ := fun n => (f n : ℝ) with hQ
  have hQr : ∀ y ∈ range ((↑) : ℚ → ℝ), y ∈ range Q := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨n, hn⟩ := hf q
    exact ⟨n, by simp [hQ, hn]⟩
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]
    exact IsProbabilityMeasure.ne_zero _⟩
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC,
    MoT.Pf.S21_F4.n21_F4 γ hγ P h ξ hC, n21_F3 γ hγ P h ξ hC (fun _ => 0) Q 0, h21_1 γ hγ P h ξ hC T]
    with x hq ha h4 h3 h1
  obtain ⟨z, hz, -, hfib⟩ := h4
  obtain ⟨s0, h3⟩ := h3.exists
  refine ⟨z, hz, fun a haT e u v hu hv => ?_⟩
  set η := quantumCurve γ (h x) (ξ x) with hη
  set I := (fun w : ℝ => a + e.sign * w) '' Ici (0 : ℝ) with hI
  have absmem : ∀ s, 0 ≤ s → a + e.sign * s ∈ I := fun s hs0 => ⟨s, hs0, rfl⟩
  have fwd : ∀ p q, Relation.EqvGen (halfSame η a e) p q →
      (0 ≤ p ↔ 0 ≤ q) ∧ (0 ≤ p → (a + e.sign * p, a + e.sign * q) ∈ linkRel z I) := by
    intro p q hpq
    induction hpq with
    | rel p q hr =>
      by_cases e' : p = q
      · exact e' ▸ ⟨Iff.rfl, fun hp => linkRel_refl (absmem p hp)⟩
      have := chain_of_halfSame (Z := z) hq.2.1 hq.2.2.1 ha.2.1
        (fun p => finite_of_encard_le_coe (hfib p))
        (fun m t ht htQ p hp G hG hG' => by
          rw [hz]
          exact h3 m t ht (fun j => Or.inl (Or.inr (hQr _ (htQ j)))) p hp G hG hG') a e hr e'
      exact ⟨⟨fun _ => this.1.2, fun _ => this.1.1⟩, fun _ => this.2⟩
    | refl p => exact ⟨Iff.rfl, fun hp => linkRel_refl (absmem p hp)⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun hq' => linkRel_symm (ih.2 (ih.1.2 hq'))⟩
    | trans p q r _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hp => linkRel_trans (ih1.2 hp) (ih2.2 (ih1.1.1 hp))⟩
  have bwd : ∀ (n : ℕ) (v : ℝ), 0 ≤ v → (a + e.sign * u, a + e.sign * v) ∈ chain z I n →
      Relation.EqvGen (halfSame η a e) u v := by
    intro n
    induction n with
    | zero =>
      intro v _ h
      have := cancel_side a e h.2
      exact this ▸ Relation.EqvGen.refl u
    | succ n ih =>
      rintro v hv (h | ⟨τ, h2, hl⟩)
      · exact ih v hv h
      · obtain ⟨⟨s, hs0, rfl⟩, -, i, hi⟩ := hl
        have hs0' : (0 : ℝ) ≤ s := hs0
        have hstep := h1 a haT e i s v hs0' hv (by rw [← hz]; exact hi)
        exact (ih s hs0' h2).trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
  refine ⟨fun hrel => (fwd u v hrel).2 hu, fun hrel => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hrel
  exact bwd n v hv hn

end MoT.Pf.S21_H3
