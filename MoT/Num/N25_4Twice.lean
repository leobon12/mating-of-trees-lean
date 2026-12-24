import MoT.Num.N25_4Cut
import MoT.Pf.S19_N19_8foc

/-!
# 25.4: boundary points which are visited twice

The argument for the plain filling (`MoT.Pf.S19_N19_8foc`) is repeated for the rooted filling seen from `0`: a boundary point visited twice is on
the branch to a rational boundary point (`twice_of`), or it is the only such point for one of countably many events (`twice_two`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_4

open IGBlueprint.Lib.N36_2Fin (projects_iff run_iso)
open MoT.Pf.S19_N19_8fo (Dips Twice measurableSet_twice branch_meets realPt_not_half realPt_ne_zero)
open IGBlueprint.Lib.N49_2Fin (Mov mov_back mov_map JR)
open IGBlueprint.Lib.N51_3Fin (exchange_eq)

local notation "I" => unitInterval

/-- What the proof uses of a filling `a` from `0`, its sites `v` and its branches `b`. -/
structure Site (v : ℕ → Sph) (a : Curve) (b : Sph → Curve) : Prop where
  mem : ∀ i, v i ∈ half
  start : a.start = pt 0
  trace : a.trace = closure half
  blocks : a.blocks half
  once : ∀ i, ∃! t, t ∈ a.times (v i)
  dense : I ⊆ closure (range fun i => a.firstTime {v i})
  proj : ∀ i, a.projectsTo half (v i) (b (v i))
  agree : ∀ (i : ℕ) (y : ℚ), y ≠ 0 → (b (v i)).toSplit half (realPt y) (v i) = (b (realPt y)).toSplit half (realPt y) (v i)

section Det

variable {v : ℕ → Sph} {a : Curve} {b : Sph → Curve}

theorem first_site (G : Site v a b) (i : ℕ) :
    v i ∈ a.trace ∧
    a.run (a.firstTime {v i}) = v i ∧
    ∀ t ∈ I, a.run t = v i → t = a.firstTime {v i} := by
  obtain ⟨t, ht, huniq⟩ := G.once i
  have htr : v i ∈ a.trace := ⟨t, ht.1, ht.2⟩
  have h := N17_2Step.firstTime_spec htr
  refine ⟨htr, h.2, fun s hs e => ?_⟩
  rw [huniq s ⟨hs, e⟩, huniq _ ⟨h.1, h.2⟩]

theorem dips_good (G : Site v a b) :
    Dips a := by
  intro p r hp hpr hr
  have hm : (p + r) / 2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨_, hmem, i, rfl⟩ := mem_closure_iff.1 (G.dense hm) (Ioo p r) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  exact ⟨_, hmem, by rw [(first_site G i).2.1]; exact G.mem i⟩

/-- **A point visited twice** is seen by one of countably many events. -/
theorem twice_of (G : Site v a b) {x : ℝ}
    (h : a.visits (realPt x) ≠ 1) :
    ∃ (i : ℕ) (p r : ℚ), ((0 : ℝ) ≤ p ∧ (p : ℝ) < r ∧ (r : ℝ) ≤ 1) ∧
      a ∈ Twice (v i) p r x := by
  have htr : realPt x ∈ a.trace := by rw [G.trace]; exact N2_9.realPt_mem_closure_half x
  obtain ⟨u, hu, eu⟩ := htr
  have htwo : ∃ t1 ∈ I, ∃ t2 ∈ I, t1 < t2 ∧ a.run t1 = realPt x ∧ a.run t2 = realPt x := by
    by_contra hc
    refine h (encard_eq_one.2 ⟨u, eq_singleton_iff_unique_mem.2 ⟨⟨hu, eu⟩, fun s hs => ?_⟩⟩)
    rcases lt_trichotomy s u with hlt | e | hlt
    exacts [absurd ⟨s, hs.1, u, hu, hlt, hs.2, eu⟩ hc, e, absurd ⟨u, hu, s, hs.1, hlt, eu, hs.2⟩ hc]
  obtain ⟨t1, ht1, t2, ht2, h12, e1, e2⟩ := htwo
  have hm : (t1 + t2) / 2 ∈ I := ⟨by linarith [ht1.1, ht2.1], by linarith [ht1.2, ht2.2]⟩
  obtain ⟨_, hmem, i, rfl⟩ := mem_closure_iff.1 (G.dense hm) (Ioo t1 t2) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  change a.firstTime {v i} ∈ Ioo t1 t2 at hmem
  set τ := a.firstTime {v i} with hτ
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hmem.1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmem.2
  refine ⟨i, p, r, ⟨ht1.1.trans hp1.le, hp2.trans hr1, hr2.le.trans ht2.2⟩,
    ⟨τ, ⟨hp2.le, hr1.le⟩, (first_site G i).2.1⟩, ⟨t1, ⟨ht1.1, hp1.le⟩, e1⟩,
    ⟨t2, ⟨hr2.le, ht2.2⟩, e2⟩⟩

/-- **Two points seen by one event**: one of them is on a branch to another boundary point. -/
theorem twice_two (G : Site v a b)
    {i : ℕ} {p r : ℚ} (hpr : (0 : ℝ) ≤ p ∧ (p : ℝ) < r ∧ (r : ℝ) ≤ 1) {x x' : ℝ}
    (hx : x ≠ 0) (hx' : x' ≠ 0) (hxx : x ≠ x')
    (h : a ∈ Twice (v i) p r x) (h' : a ∈ Twice (v i) p r x')
    (miss : ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ x → realPt x ∉ (b (realPt y)).trace)
    (miss' : ∀ y : ℚ, y ≠ 0 → (y : ℝ) ≠ x' → realPt x' ∉ (b (realPt y)).trace) :
    False := by
  have hv := G.mem i
  obtain ⟨htr, hat, huniq⟩ := first_site G i
  set τ := a.firstTime {v i} with hτ
  have hvI : ∀ z : ℝ, realPt z ≠ v i := fun z e => realPt_not_half z (e ▸ hv)
  have h0 : v i ≠ a.start := by
    rw [G.start]; exact fun e => N51_3Fin.zero_not_half (e ▸ hv)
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
    exact_mod_cast OnePoint.coe_injective this)
  have hd := dips_good G
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨y, hy0, hyx, hy⟩ := branch_meets P G.blocks hd hv huniq hx' hxx ht1 hlt h1τ' hτ2 hτ2'
      ht2 ht2' e1 e1' e2 e2' first first'
    exact miss y hy0 hyx (hy _ (G.agree i y hy0))
  · obtain ⟨y, hy0, hyx, hy⟩ := branch_meets P G.blocks hd hv huniq hx hxx.symm ht1' hlt h1τ hτ2' hτ2
      ht2' ht2 e1' e1 e2' e2 first' first
    exact miss' y hy0 hyx (hy _ (G.agree i y hy0))

end Det

end MoT.Num.N25_4
