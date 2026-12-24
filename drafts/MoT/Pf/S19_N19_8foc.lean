import MoT.Pf.S19_N19_8fob
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N35_3Fin
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N36_2FinAsm
import IGBlueprint.Lib.N72_7FinKmoHit

/-!
# 19.N19.8 (F): one visit of a fixed boundary point, at parameters below `8`

A boundary point visited twice by the space-filling chord lies on a branch to a rational boundary
point unless it is, for some site and two rational times, the only such point. A fixed point is on
no such branch, so only countably many points can be visited twice with positive probability, and
dilations leave no such point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace MoT.Pf.S19_N19_8fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin

local notation "I" => unitInterval

/-- The cumulative weights of the chord to a boundary target. -/
theorem cum_bare_retarget (K e : ℝ) (s : Side) (r : ℝ) :
    (Word.bare.retarget K e).cum s r = 0 ∨ (Word.bare.retarget K e).cum s r = K - 6 := by
  have hb : Word.bare.balance K = K - 6 := by
    have ht : ∀ s, Word.bare.total s = 0 := fun s => by
      cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    unfold Word.balance
    rw [ht, ht]; ring
  have hl : ∀ e : ℝ, Word.bare.positiveTarget K e = ⟨[(-e, K - 6)], []⟩ := by
    intro e
    unfold Word.positiveTarget
    rw [hb]
    rfl
  have hs : Word.bare.swap = Word.bare := rfl
  unfold Word.retarget
  split_ifs with he
  · rw [hl]
    cases s
    · show (∑ i : Fin 1, if |(-e)| ≤ r then K - 6 else 0) = 0 ∨
        (∑ i : Fin 1, if |(-e)| ≤ r then K - 6 else 0) = K - 6
      rw [Fin.sum_univ_one]
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl]
    · exact Or.inl (Finset.sum_eq_zero fun i _ => Fin.elim0 i)
  · rw [hs, hl]
    cases s
    · exact Or.inl (Finset.sum_eq_zero fun i _ => Fin.elim0 i)
    · show (∑ i : Fin 1, if |(- - -e)| ≤ r then K - 6 else 0) = 0 ∨
        (∑ i : Fin 1, if |(- - -e)| ≤ r then K - 6 else 0) = K - 6
      rw [Fin.sum_univ_one]
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl]

theorem realPt_ne_zero {y : ℝ} (hy : y ≠ 0) : realPt y ≠ pt 0 :=
  fun h => hy (by exact_mod_cast pt_inj h)

theorem realPt_not_half (y : ℝ) : realPt y ∉ half := by
  rintro ⟨w, hw, e⟩
  have h := pt_inj e
  have h0 : (0 : ℝ) < w.im := hw
  rw [h] at h0
  simp at h0

/-- **A fixed point is on no branch to another boundary point.** -/
theorem branch_misses {K : ℝ} (h4 : 4 < K) (h8 : K < 8) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hyx : y ≠ x) :
    ∀ᵐ g ∂Word.bare.field K, realPt x ∉ (targetBranch K .bare (realPt y) g).trace := by
  have h0 : 0 < K := by linarith
  have hb : boundaryGraph K .bare y :=
    (IGBlueprint.Lib.N35_3.n35_3 K .bare h4 (N36_2Fin.bare_branching h4) half (pt 0) pole id
      N17_2Close.stripChart_id).2.2.1 y hy
  set a := Word.bare.retarget K y with ha
  obtain ⟨hleg, hFG, haem, hmap⟩ := hb
  have htf : AEMeasurable (targetField K y) (Word.bare.field K) := haem.snd
  have hlawf : (Word.bare.field K).map (targetField K y) = a.field K := by
    rw [← N4_1.paired_snd' h0 hleg.1, ← hmap, AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable haem]
    rfl
  have hlawg : (a.field K).map (graphPath K a) = chordal K a := by
    rw [← N4_1.paired_snd' h0 hleg.1, ← N15_6.paired_fst h0 hleg.1,
      AEMeasurable.map_map_of_aemeasurable hFG.1.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_congr hFG.2
  have hyx' : y - x ≠ 0 := sub_ne_zero.2 hyx
  set x' : ℝ := x * y / (y - x) with hx'
  have hx'0 : x' ≠ 0 := div_ne_zero (mul_ne_zero hx hy) hyx'
  have hmiss : ∀ᵐ c ∂chordal K a, x' ∉ c.realTrace := by
    have hcum : ∀ s r, crit K < a.cum s r := by
      intro s r
      rcases cum_bare_retarget K y s r with h | h <;> rw [ha, h] <;> unfold crit <;> linarith
    rcases lt_or_gt_of_ne hx'0 with h | h
    · exact IGBlueprint.Lib.N72_7Fin.Kmo.polar_side h0 hleg (s := .left) (by simp [Side.sign]; linarith) (hcum _ _)
    · exact IGBlueprint.Lib.N72_7Fin.Kmo.polar_side h0 hleg (s := .right) (by simp [Side.sign]; linarith) (hcum _ _)
  rw [← hlawg] at hmiss
  have h1 := ae_of_ae_map hFG.1.aemeasurable hmiss
  rw [← hlawf] at h1
  filter_upwards [ae_of_ae_map htf h1] with g hg hmem
  have e : targetBranch K .bare (realPt y) g
      = (graphPath K a (targetField K y g)).map (targetMap y) := by
    unfold targetBranch
    rw [ite_eq_right (realPt_ne_zero hy), ite_eq_right (show realPt y ≠ pole from OnePoint.coe_ne_infty _),
      ite_eq_right (realPt_not_half y)]
    have : (value (realPt y)).re = y := by
      show ((y : ℂ)).re = y
      simp
    rw [this]
    rfl
  rw [e, N6_3Fin.map_trace_of (N33_1Fin.continuous_targetMap hy)] at hmem
  obtain ⟨z, hz, ez⟩ := hmem
  apply hg
  show realPt x' ∈ (graphPath K a (targetField K y g)).trace
  have : z = realPt x' := by
    induction z using OnePoint.rec with
    | infty =>
      have : realPt y = realPt x := ez
      exact absurd (by exact_mod_cast pt_inj this) hyx
    | coe w =>
      have ez' : (if w = -(y : ℂ) then pole else pt ((y : ℂ) * w / ((y : ℂ) + w))) = pt (x : ℂ) := ez
      split_ifs at ez' with hw
      · exact absurd ez' (OnePoint.infty_ne_coe _)
      have e1 := pt_inj ez'
      have hd : (y : ℂ) + w ≠ 0 := fun h => hw (by linear_combination h)
      have hd' : (y : ℂ) - (x : ℂ) ≠ 0 := by exact_mod_cast hyx'
      rw [div_eq_iff hd] at e1
      show pt w = pt (x' : ℂ)
      congr 1
      rw [hx']
      push_cast
      rw [eq_div_iff hd']
      linear_combination e1
  rwa [this] at hz

/-- Visits of the site between two rational times, and of the point before and after. -/
def Twice (v : Sph) (p r : ℚ) (x : ℝ) : Set Curve :=
  {c | (∃ t ∈ Icc (p : ℝ) r, c.run t = v) ∧ (∃ t ∈ Icc (0 : ℝ) p, c.run t = realPt x) ∧
    ∃ t ∈ Icc (r : ℝ) 1, c.run t = realPt x}

theorem measurableSet_visit (z : Sph) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasurableSet {c : Curve | ∃ t ∈ Icc a b, c.run t = z} := by
  have e : {c : Curve | ∃ t ∈ Icc a b, c.run t = z}
      = {c : Curve | ∃ t : unitInterval, a ≤ t ∧ (t : ℝ) ≤ b ∧ c.rep t = z} := by
    ext c
    constructor
    · rintro ⟨t, ht, e⟩
      have htI : t ∈ I := ⟨ha.trans ht.1, ht.2.trans hb⟩
      exact ⟨⟨t, htI⟩, ht.1, ht.2, (IGBlueprint.Lib.N1_2.run_eq_rep c ⟨t, htI⟩).symm.trans e⟩
    · rintro ⟨t, h1, h2, e⟩
      exact ⟨t, ⟨h1, h2⟩, (IGBlueprint.Lib.N1_2.run_eq_rep c t).trans e⟩
  rw [e]
  exact (Fub.meas_at a b).preimage (measurable_id.prodMk (measurable_const (a := z)))

theorem measurableSet_twice (v : Sph) (p r : ℚ) (x : ℝ) (h : (0 : ℝ) ≤ p ∧ (p : ℝ) < r ∧ (r : ℝ) ≤ 1) :
    MeasurableSet (Twice v p r x) :=
  (measurableSet_visit v _ _ h.1 h.2.2).inter
    ((measurableSet_visit _ _ _ le_rfl (h.2.1.le.trans h.2.2)).inter
      (measurableSet_visit _ _ _ (h.1.trans h.2.1.le) le_rfl))

/-- What the proof uses of the chord `a` and its branches. -/
structure GoodAt (K : ℝ) (q : SeedList) (g : HField) : Prop where
  start : (plainFill K g).start = pt 0
  finish : (plainFill K g).finish = pole
  trace : (plainFill K g).trace = closure half
  blocks : (plainFill K g).blocks half
  dense : (plainFill K g).denseVisits q
  proj : ∀ i, (plainFill K g).projectsTo half (pt (q i)) (targetBranch K .bare (pt (q i)) g)
  agree : ∀ (i : ℕ) (y : ℚ), y ≠ 0 →
    (targetBranch K .bare (pt (q i)) g).toSplit half (realPt y) (pt (q i))
      = (targetBranch K .bare (realPt y) g).toSplit half (realPt y) (pt (q i))

theorem site_mem {q : SeedList} (hq : inHalf q) (i : ℕ) : pt (q i) ∈ half :=
  ⟨q i, hq.1.1 (mem_range_self i), rfl⟩

theorem ae_good {K : ℝ} (h4 : 4 < K) {q : SeedList} (hq : inHalf q) :
    ∀ᵐ g ∂Word.bare.field K, GoodAt K q g := by
  obtain ⟨⟨-, -, hbase, hproj, hdense⟩, -⟩ := (IGBlueprint.n36_2 K h4).1
  have h1 : ∀ᵐ g ∂Word.bare.field K, ∀ i,
      (plainFill K g).projectsTo half (pt (q i)) (targetBranch K .bare (pt (q i)) g) :=
    ae_all_iff.2 fun i => hproj _ (subset_closure (site_mem hq i))
  have h2 : ∀ᵐ g ∂Word.bare.field K, ∀ (i : ℕ) (y : ℚ), y ≠ 0 →
      (targetBranch K .bare (pt (q i)) g).toSplit half (realPt y) (pt (q i))
        = (targetBranch K .bare (realPt y) g).toSplit half (realPt y) (pt (q i)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun y => ?_
    by_cases hy : y = 0
    · exact Eventually.of_forall fun _ h => absurd hy h
    have hne : pt (q i) ≠ realPt y := fun e => realPt_not_half y (e ▸ site_mem hq i)
    have h := (IGBlueprint.Lib.N35_3.n35_3 K .bare h4 (N36_2Fin.bare_branching h4) half (pt 0) pole id
      N17_2Close.stripChart_id).2.2.2 (realPt y) (N2_9.realPt_mem_closure_half _) (pt (q i))
      (subset_closure (site_mem hq i)) hne
    filter_upwards [h] with g hg _
    unfold agreeToSplit at hg
    simp only [id_eq, N1_1.map_id] at hg
    exact hg.symm
  filter_upwards [hbase, h1, h2, hdense q hq] with g hb hp ha hd
  exact ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hd, hp, ha⟩

theorem first_site {K : ℝ} {q : SeedList} {g : HField} (G : GoodAt K q g) (i : ℕ) :
    pt (q i) ∈ (plainFill K g).trace ∧
    (plainFill K g).run ((plainFill K g).firstTime {pt (q i)}) = pt (q i) ∧
    ∀ t ∈ I, (plainFill K g).run t = pt (q i) → t = (plainFill K g).firstTime {pt (q i)} := by
  obtain ⟨t, ht, huniq⟩ := G.dense.1 i
  have htr : pt (q i) ∈ (plainFill K g).trace := ⟨t, ht.1, ht.2⟩
  have h := N17_2Step.firstTime_spec htr
  refine ⟨htr, h.2, fun s hs e => ?_⟩
  rw [huniq s ⟨hs, e⟩, huniq _ ⟨h.1, h.2⟩]

theorem dips_good {K : ℝ} {q : SeedList} (hq : inHalf q) {g : HField} (G : GoodAt K q g) :
    Dips (plainFill K g) := by
  intro p r hp hpr hr
  have hm : (p + r) / 2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨_, hmem, i, rfl⟩ := mem_closure_iff.1 (G.dense.2 hm) (Ioo p r) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  exact ⟨_, hmem, by rw [(first_site G i).2.1]; exact site_mem hq i⟩

/-- **A point visited twice** is seen by one of countably many events. -/
theorem twice_of {K : ℝ} {q : SeedList} (hq : inHalf q) {g : HField} (G : GoodAt K q g) {x : ℝ}
    (h : (plainFill K g).visits (realPt x) ≠ 1) :
    ∃ (i : ℕ) (p r : ℚ), ((0 : ℝ) ≤ p ∧ (p : ℝ) < r ∧ (r : ℝ) ≤ 1) ∧
      plainFill K g ∈ Twice (pt (q i)) p r x := by
  set a := plainFill K g with ha
  have htr : realPt x ∈ a.trace := by rw [G.trace]; exact N2_9.realPt_mem_closure_half x
  obtain ⟨u, hu, eu⟩ := htr
  have htwo : ∃ t1 ∈ I, ∃ t2 ∈ I, t1 < t2 ∧ a.run t1 = realPt x ∧ a.run t2 = realPt x := by
    by_contra hc
    refine h (encard_eq_one.2 ⟨u, eq_singleton_iff_unique_mem.2 ⟨⟨hu, eu⟩, fun s hs => ?_⟩⟩)
    rcases lt_trichotomy s u with hlt | e | hlt
    exacts [absurd ⟨s, hs.1, u, hu, hlt, hs.2, eu⟩ hc, e, absurd ⟨u, hu, s, hs.1, hlt, eu, hs.2⟩ hc]
  obtain ⟨t1, ht1, t2, ht2, h12, e1, e2⟩ := htwo
  have hm : (t1 + t2) / 2 ∈ I := ⟨by linarith [ht1.1, ht2.1], by linarith [ht1.2, ht2.2]⟩
  obtain ⟨_, hmem, i, rfl⟩ := mem_closure_iff.1 (G.dense.2 hm) (Ioo t1 t2) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  change a.firstTime {pt (q i)} ∈ Ioo t1 t2 at hmem
  set τ := a.firstTime {pt (q i)} with hτ
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hmem.1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmem.2
  refine ⟨i, p, r, ⟨ht1.1.trans hp1.le, hp2.trans hr1, hr2.le.trans ht2.2⟩,
    ⟨τ, ⟨hp2.le, hr1.le⟩, (first_site G i).2.1⟩, ⟨t1, ⟨ht1.1, hp1.le⟩, e1⟩,
    ⟨t2, ⟨hr2.le, ht2.2⟩, e2⟩⟩

/-- **Two points seen by one event**: one of them is on a branch to another boundary point. -/
theorem twice_two {K : ℝ} {q : SeedList} (hq : inHalf q) {g : HField} (G : GoodAt K q g)
    {i : ℕ} {p r : ℚ} (hpr : (0 : ℝ) ≤ p ∧ (p : ℝ) < r ∧ (r : ℝ) ≤ 1) {x x' : ℝ}
    (hx : x ≠ 0) (hx' : x' ≠ 0) (hxx : x ≠ x')
    (h : plainFill K g ∈ Twice (pt (q i)) p r x) (h' : plainFill K g ∈ Twice (pt (q i)) p r x')
    (miss : ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ x → realPt x ∉ (targetBranch K .bare (realPt y) g).trace)
    (miss' : ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ x' → realPt x' ∉ (targetBranch K .bare (realPt y) g).trace) :
    False := by
  set a := plainFill K g with ha
  have hv := site_mem hq i
  obtain ⟨htr, hat, huniq⟩ := first_site G i
  set τ := a.firstTime {pt (q i)} with hτ
  have hvI : ∀ z : ℝ, realPt z ≠ pt (q i) := fun z e => realPt_not_half z (e ▸ hv)
  have h0 : pt (q i) ≠ a.start := by
    rw [G.start]
    intro e
    have h1 : (0 : ℝ) < (q i).im := hq.1.1 (mem_range_self i)
    rw [pt_inj e] at h1
    simp at h1
  obtain ⟨Q, P⟩ := (projects_iff htr h0).1 (G.proj i)
  obtain ⟨⟨s, hs, es⟩, hbef, haft⟩ := h
  obtain ⟨-, hbef', haft'⟩ := h'
  have hsI : s ∈ I := ⟨hpr.1.trans hs.1, hs.2.trans hpr.2.2⟩
  have esτ : s = τ := huniq s hsI es
  have hτp : (p : ℝ) ≤ τ := esτ ▸ hs.1
  have hτr : τ ≤ r := esτ ▸ hs.2
  -- the first visits, before the site, and the visits after it
  have data : ∀ z : ℝ, (∃ t ∈ Icc (0 : ℝ) p, a.run t = realPt z) →
      (∃ t ∈ Icc (r : ℝ) 1, a.run t = realPt z) →
      ∃ t1 t2 : ℝ, t1 ∈ I ∧ t2 ∈ I ∧ t1 < τ ∧ τ < t2 ∧ a.run t1 = realPt z ∧ a.run t2 = realPt z ∧
        ∀ u, 0 ≤ u → u < t1 → a.run u ≠ realPt z := by
    rintro z ⟨u, hu, eu⟩ ⟨t2, ht2, e2⟩
    have huI : u ∈ I := ⟨hu.1, hu.2.trans (hpr.2.1.le.trans hpr.2.2)⟩
    have h1 := N17_2Step.firstTime_spec (c := a) (z := realPt z) ⟨u, huI, eu⟩
    have hle : a.firstTime {realPt z} ≤ u := N16_1Fin.firstTime_le huI eu
    have h2I : t2 ∈ I := ⟨(hpr.1.trans hpr.2.1.le).trans ht2.1, ht2.2⟩
    refine ⟨a.firstTime {realPt z}, t2, h1.1, h2I, ?_, ?_, h1.2, e2, fun w hw hlt e => ?_⟩
    · refine lt_of_le_of_ne (hle.trans (hu.2.trans hτp)) fun c => hvI z ?_
      rw [← h1.2, c, hat]
    · refine lt_of_le_of_ne (hτr.trans ht2.1) fun c => hvI z ?_
      rw [← e2, ← c, hat]
    · exact absurd (N16_1Fin.firstTime_le ⟨hw, hlt.le.trans h1.1.2⟩ e) (not_le.2 hlt)
  obtain ⟨t1, t2, ht1, ht2, h1τ, hτ2, e1, e2, first⟩ := data x hbef haft
  obtain ⟨t1', t2', ht1', ht2', h1τ', hτ2', e1', e2', first'⟩ := data x' hbef' haft'
  have hne : t1 ≠ t1' := fun c => hxx (by
    have : realPt x = realPt x' := by rw [← e1, c, e1']
    exact_mod_cast pt_inj this)
  have hd := dips_good hq G
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨y, hy0, hyx, hy⟩ := branch_meets P G.blocks hd hv huniq hx' hxx ht1 hlt h1τ' hτ2 hτ2'
      ht2 ht2' e1 e1' e2 e2' first first'
    exact miss y hy0 hyx (hy _ (G.agree i y hy0))
  · obtain ⟨y, hy0, hyx, hy⟩ := branch_meets P G.blocks hd hv huniq hx hxx.symm ht1' hlt h1τ hτ2' hτ2
      ht2' ht2 e1' e1 e2' e2 first' first
    exact miss' y hy0 hyx (hy _ (G.agree i y hy0))

/-- A dilation of a chord from `0` to `∞` keeps the single visits. -/
theorem once_dil {s : ℝ} (hs : 0 < s) {b : Curve} (hne : b.start ≠ b.finish) (x : ℝ)
    (h : (b.map (dilation s)).visits (realPt (s * x)) = 1) : b.visits (realPt x) = 1 := by
  have nc : NC (dilation s ∘ b.run) := fun u hu v hv huv => by
    obtain ⟨t, ht, h4⟩ := rep_nc hne u hu v hv huv
    exact ⟨t, ht, fun h5 => h4 (Scl.inj_dil hs h5)⟩
  obtain ⟨e, he⟩ : ∃ e : unitInterval ≃o unitInterval,
      ∀ t : unitInterval, (b.map (dilation s)).run (e t) = dilation s (b.run t) :=
    run_iso (F := dilation s ∘ b.run) ((Scl.cont_dil hs).comp (cont b)).continuousOn nc
  have z : dilation s (realPt x) = realPt (s * x) := by
    change pt ((s : ℂ) * (x : ℂ)) = pt ((s * x : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  obtain ⟨t, ht⟩ := encard_eq_one.1 h
  have htm : t ∈ (b.map (dilation s)).times (realPt (s * x)) := by rw [ht]; rfl
  set u := e.symm ⟨t, htm.1⟩ with hu
  have heu : ((e u : unitInterval) : ℝ) = t := by rw [hu, e.apply_symm_apply]
  refine encard_eq_one.2 ⟨(u : ℝ), eq_singleton_iff_unique_mem.2 ⟨⟨u.2, ?_⟩, fun w hw => ?_⟩⟩
  · have h1 := htm.2
    rw [← heu, he, ← z] at h1
    exact Scl.inj_dil hs h1
  · have h1 : (e ⟨w, hw.1⟩ : ℝ) ∈ (b.map (dilation s)).times (realPt (s * x)) :=
      ⟨(e ⟨w, hw.1⟩).2, by rw [he, ← z, show b.run w = realPt x from hw.2]⟩
    rw [ht] at h1
    have h2 : e ⟨w, hw.1⟩ = e u := Subtype.ext (h1.trans heu.symm)
    exact congrArg Subtype.val (e.injective h2)

/-- **Parameters below `8`: one visit.** -/
theorem once_narrow (K : ℝ) (h4 : 4 < K) (h8 : K < 8) (x : ℝ) (hx : x ≠ 0) :
    ∀ᵐ g ∂Word.bare.field K, (plainFill K g).visits (realPt x) = 1 := by
  set μ := Word.bare.field K with hμ
  have : IsProbabilityMeasure μ := IGBlueprint.Lib.N7_1F.isProb_word K _
  have P := (IGBlueprint.n36_2 K h4).1
  have hm : Measurable (plainFill K) := P.1.1
  obtain ⟨q, hq⟩ := N36_2Fin.exists_inHalf
  set D : ℝ → Set HField := fun z => {g | (plainFill K g).visits (realPt z) ≠ 1} with hD
  have hDm : ∀ z, MeasurableSet (D z) := fun z =>
    ((N15_3R.measurableSet_visits_one (realPt z)).preimage hm).compl
  have good := ae_good h4 hq
  have miss : ∀ z : ℝ, z ≠ 0 → ∀ᵐ g ∂μ, ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ z →
      realPt z ∉ (targetBranch K .bare (realPt y) g).trace := by
    intro z hz
    refine ae_all_iff.2 fun y => ?_
    by_cases hy : y ≠ 0 ∧ (y : ℝ) ≠ z
    · exact (branch_misses h4 h8 hz (by exact_mod_cast hy.1) hy.2).mono fun g hg _ _ => hg
    · exact Eventually.of_forall fun g h1 h2 => absurd ⟨h1, h2⟩ hy
  -- only countably many points are visited twice with positive probability
  have hcount : {z : ℝ | z ≠ 0 ∧ 0 < μ (D z)}.Countable := by
    set J := {j : ℕ × ℚ × ℚ // (0 : ℝ) ≤ j.2.1 ∧ (j.2.1 : ℝ) < j.2.2 ∧ (j.2.2 : ℝ) ≤ 1}
    set E : J → {z : ℝ // z ≠ 0} → Set HField := fun j z =>
      plainFill K ⁻¹' Twice (pt (q j.1.1)) j.1.2.1 j.1.2.2 z.1 with hE
    have hEc : ∀ j, {z | 0 < μ (E j z)}.Countable := by
      intro j
      refine Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun z => ((measurableSet_twice _ _ _ _ j.2).preimage hm).nullMeasurableSet) fun z z' hzz => ?_
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [good, miss z.1 z.2, miss z'.1 z'.2] with g G m m' hg
      exact twice_two hq G j.2 z.2 z'.2 (fun c => hzz (Subtype.ext c)) hg.1 hg.2 m m'
    refine ((countable_iUnion fun j => (hEc j).image Subtype.val)).mono ?_
    rintro z ⟨hz, hpos⟩
    by_contra hc
    refine hpos.ne' (measure_mono_null_ae (t := ⋃ j, E j ⟨z, hz⟩) ?_ (measure_iUnion_null fun j => ?_))
    · filter_upwards [good] with g G hg
      obtain ⟨i, p, r, hpr, hmem⟩ := twice_of hq G hg
      exact mem_iUnion.2 ⟨⟨(i, p, r), hpr⟩, hmem⟩
    · by_contra h
      exact hc (mem_iUnion.2 ⟨j, ⟨z, hz⟩, pos_iff_ne_zero.2 h, rfl⟩)
  -- dilations
  have hmove : ∀ s : ℝ, 0 < s → μ (D x) ≤ μ (D (s * x)) := by
    intro s hs
    obtain ⟨hsm, hlaw⟩ := Scl.law_scale K hs
    have hsm' : Measurable (scaleField s) := hsm
    have hlaw' : μ.map (scaleField s) = μ := hlaw
    have hgood' : ∀ᵐ g ∂μ, GoodAt K q (scaleField s g) := by
      have g2 : ∀ᵐ g ∂μ.map (scaleField s), GoodAt K q g := by rw [hlaw']; exact good
      exact ae_of_ae_map hsm'.aemeasurable g2
    calc μ (D x) = μ (scaleField s ⁻¹' D x) := by
          rw [← Measure.map_apply hsm' (hDm x), hlaw']
      _ ≤ μ (D (s * x)) := by
          refine measure_mono_ae ?_
          filter_upwards [P.2.2.1 s hs, hgood'] with g e G hg h1
          apply hg
          have hne : (plainFill K (scaleField s g)).start ≠ (plainFill K (scaleField s g)).finish := by
            rw [G.start, G.finish]; exact OnePoint.coe_ne_infty _
          exact once_dil hs hne x (by rw [e]; exact h1)
  show ∀ᵐ g ∂μ, (plainFill K g).visits (realPt x) = 1
  rw [ae_iff]
  change μ (D x) = 0
  by_contra hne
  have hsub : (fun s : ℝ => s * x) '' Ioi 0 ⊆ {z : ℝ | z ≠ 0 ∧ 0 < μ (D z)} := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨mul_ne_zero (ne_of_gt hs) hx, lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (hmove s hs)⟩
  have hc : (Ioi (0 : ℝ)).Countable :=
    countable_of_injective_of_countable_image (fun _ _ _ _ h => mul_right_cancel₀ hx h) (hcount.mono hsub)
  have h := hc.measure_zero (volume : Measure ℝ)
  rw [Real.volume_Ioi] at h
  exact ENNReal.top_ne_zero h

end MoT.Pf.S19_N19_8fo
