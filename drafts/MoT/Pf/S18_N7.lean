import MoT.Pf.S18_N7a
import MoT.Pf.S18_N7o
import MoT.Pf.S18_N7w
import IGBlueprint.Lib.N33_1FinDetFair
import MoT.Pf.S18_N4
import MoT.Pf.S18_N7t
import MoT.Pf.S18_N6
import MoT.Pf.S17_N17_3

/-!
# 18.N18.7: Lemma 18.1, the conclusions on the walks, from its parts

`goodWalks` is the first conjunct of `MoT.Sfc.lemma18_1`.

The inputs are 18.N18.4, 18.N18.5, 18.N18.6 and `n18_7t` (contacts between deterministic and typical times); the quantum clock
(17.N17.3) is used for the continuity of the curve.

The parts give the conclusions at the marks, at the deterministic times and at almost every further tuple, except the two
contact clauses at the deterministic times against each other and against the marks and the tuple. These are obtained here:
the walk which is visited is approximated by walks at typical times. Its initial piece, up to the merger with the walk at a
nearby time, lies in the image of the curve between the two times, which is small; further on the two walks have a common
tail. The measuring walk is not changed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N7

open MoT MoT.Sfc

/-- An arc lies in a closed set if it does so outside a set of times without length. -/
theorem arc_sub (X : Curve) (ν : Measure ℝ) (hν : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) {Z : Set ℝ} (hZ : ν Z = 0) {K : Set Sph} (hK : IsClosed K)
    (h : ∀ a ∈ Ioo 0 m, a ∉ Z → X.run a ∈ K) : X.run '' Icc 0 m ⊆ K := by
  have cont := IGBlueprint.Lib.N17_2Window.continuous_run X
  have dense : Ioo 0 m ⊆ closure (Ioo 0 m \ Z) := by
    intro a ha
    rw [mem_closure_iff]
    intro o ho hao
    obtain ⟨l, u, hau, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((ho.inter isOpen_Ioo).mem_nhds ⟨hao, ha⟩)
    have hlu : l < u := hau.1.trans hau.2
    have key : max l 0 < min u 1 :=
      max_lt (lt_min hlu (hau.1.trans (ha.2.trans hm.2))) (lt_min (ha.1.trans hau.2) zero_lt_one)
    have hpos := hν _ _ (le_max_right l 0) key (min_le_right u 1)
    have : ¬ Ioo (max l 0) (min u 1) ⊆ Z := fun hs => hpos.ne' (measure_mono_null hs hZ)
    obtain ⟨b, hb, hbZ⟩ := not_subset.1 this
    have hb' := hsub (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hb)
    exact ⟨b, hb'.1, hb'.2, hbZ⟩
  have key : Ioo 0 m \ Z ⊆ X.run ⁻¹' K := fun a ha => h a ha.1 ha.2
  have h1 : closure (Ioo (0 : ℝ) m) ⊆ X.run ⁻¹' K :=
    closure_minimal (dense.trans (closure_minimal key (hK.preimage cont))) (hK.preimage cont)
  rw [closure_Ioo hm.1.ne] at h1
  exact image_subset_iff.2 h1

theorem merger_swap {A B : Curve} (h : IsLeast (A.tailPairs B) (A.merger B))
    (h' : IsLeast (B.tailPairs A) (B.merger A)) : B.merger A = (A.merger B).swap := by
  have sw : ∀ (X Y : Curve) (q : ℝ × ℝ), q ∈ X.tailPairs Y → q.swap ∈ Y.tailPairs X :=
    fun X Y q hq => ⟨hq.2.1, hq.1, hq.2.2.symm⟩
  refine h'.unique ⟨sw _ _ _ h.1, fun q hq => ?_⟩
  have := h.2 (sw _ _ _ hq)
  exact ⟨this.2, this.1⟩

variable {γ : ℝ} {h : PlaneField} {c : Contour}

/-- A point of a walk at a time of `(0, 1)` is finite and lies on the common boundary. -/
theorem walk_point {u : ℝ} {i : Side} (hW : WalkLength γ h c u i)
    (hf : MoT.Sfc.cut c u = (walk (γ ^ 2) c u .left).finiteTrace ∪ (walk (γ ^ 2) c u .right).finiteTrace)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ p : ℂ, (walk (γ ^ 2) c u i).run a = pt p ∧ p ∈ MoT.Sfc.cut c u := by
  have hne : (walk (γ ^ 2) c u i).run a ≠ pole := by
    intro e
    have h1 : a ∈ (walk (γ ^ 2) c u i).times pole := ⟨Ioo_subset_Icc_self ha, e⟩
    rw [hW.1.2.2] at h1
    exact ha.2.ne h1
  obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have htr : p ∈ (walk (γ ^ 2) c u i).finiteTrace := ⟨a, Ioo_subset_Icc_self ha, hp.symm⟩
  refine ⟨p, hp.symm, ?_⟩
  rw [hf]
  cases i
  · exact Or.inl htr
  · exact Or.inr htr

/-- The walks of two times lie in the interval image up to their merger. -/
theorem walk_sub (hc : Continuous c.η) {s t : ℝ} (hst : s < t) (i : Side)
    (hWs : ∀ i, WalkLength γ h c s i) (hWt : ∀ i, WalkLength γ h c t i)
    (hfs : MoT.Sfc.cut c s = (walk (γ ^ 2) c s .left).finiteTrace ∪ (walk (γ ^ 2) c s .right).finiteTrace)
    (hft : MoT.Sfc.cut c t = (walk (γ ^ 2) c t .left).finiteTrace ∪ (walk (γ ^ 2) c t .right).finiteTrace)
    (hm : IsLeast ((walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i))
      ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)))
    (hm' : IsLeast ((walk (γ ^ 2) c t i).tailPairs (walk (γ ^ 2) c s i))
      ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c s i)))
    (hn : PairNull γ h c s t) (hn' : PairNull γ h c t s) :
    let A := walk (γ ^ 2) c s i
    let B := walk (γ ^ 2) c t i
    A.run '' Icc 0 (A.merger B).1 ⊆ pt '' c.interval s t ∧
      B.run '' Icc 0 (A.merger B).2 ⊆ pt '' c.interval s t := by
  intro A B
  have hsw : B.merger A = (A.merger B).swap := merger_swap hm hm'
  have hK : IsClosed (pt '' c.interval s t : Set Sph) :=
    ((isCompact_Icc.image hc).image OnePoint.continuous_coe).isClosed
  have split : ∀ u : ℝ, MoT.Sfc.cut c u = (walk (γ ^ 2) c u .left).finiteTrace ∪ (walk (γ ^ 2) c u .right).finiteTrace →
      ∀ p ∈ MoT.Sfc.cut c u, pt p ∈ (walk (γ ^ 2) c u i).trace ∨ pt p ∈ (walk (γ ^ 2) c u i.opp).trace := by
    intro u hu p hp
    rw [hu] at hp
    cases i
    · exact hp
    · exact hp.symm
  constructor
  · set Z : Set ℝ := {a | a ∈ Ioo 0 (A.merger B).1 ∧ A.run a ∈ B.trace} ∪
      {a | a ∈ Ioo (0 : ℝ) 1 ∧ A.run a ∈ (walk (γ ^ 2) c t i.opp).trace} with hZ
    refine arc_sub A (wallLen γ h A) (hWs i).2.1.2.2.1 hm.1.1 (Z := Z)
      (measure_union_null ((hn i).2 hst.ne) (hn i).1) hK fun a ha haZ => ?_
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hm.1.1.2⟩
    obtain ⟨p, hp, hcut⟩ := walk_point (hWs i) hfs ha1
    have hp' : A.run a = pt p := hp
    have hnt : p ∉ MoT.Sfc.cut c t := by
      intro h1
      rcases split t hft p h1 with h2 | h2
      · exact haZ (Or.inl ⟨ha, hp' ▸ h2⟩)
      · exact haZ (Or.inr ⟨ha1, hp' ▸ h2⟩)
    obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := hcut
    have hr2t : r2 < t := by
      by_contra h2
      exact hnt ⟨⟨r1, le_trans (mem_Iic.1 hr1) hst.le, e1⟩, ⟨r2, not_lt.1 h2, e2⟩⟩
    rw [hp']
    exact mem_image_of_mem _ ⟨r2, ⟨hr2, hr2t.le⟩, e2⟩
  · set Z : Set ℝ := {b | b ∈ Ioo 0 (B.merger A).1 ∧ B.run b ∈ A.trace} ∪
      {b | b ∈ Ioo (0 : ℝ) 1 ∧ B.run b ∈ (walk (γ ^ 2) c s i.opp).trace} with hZ
    refine arc_sub B (wallLen γ h B) (hWt i).2.1.2.2.1 hm.1.2.1 (Z := Z)
      (measure_union_null ((hn' i).2 hst.ne') (hn' i).1) hK fun b hb hbZ => ?_
    have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, hb.2.trans hm.1.2.1.2⟩
    have hb' : b ∈ Ioo 0 (B.merger A).1 := by rw [hsw]; exact hb
    obtain ⟨p, hp, hcut⟩ := walk_point (hWt i) hft hb1
    have hp' : B.run b = pt p := hp
    have hns : p ∉ MoT.Sfc.cut c s := by
      intro h1
      rcases split s hfs p h1 with h2 | h2
      · exact hbZ (Or.inl ⟨hb', hp' ▸ h2⟩)
      · exact hbZ (Or.inr ⟨hb1, hp' ▸ h2⟩)
    obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := hcut
    have hr1s : s < r1 := by
      by_contra h2
      exact hns ⟨⟨r1, not_lt.1 h2, e1⟩, ⟨r2, le_trans hst.le (mem_Ici.1 hr2), e2⟩⟩
    rw [hp']
    exact mem_image_of_mem _ ⟨r1, ⟨hr1s.le, hr1⟩, e1⟩

/-- Times `u n ↓ t` at which everything is good with respect to `S`, as seen from the time `t`. -/
structure Approx (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) (t : ℝ) (u : ℕ → ℝ) : Prop where
  above : ∀ n, t < u n
  below : ∀ n, u n < t + 1 / ((n : ℝ) + 1)
  new : ∀ n, u n ∉ S
  merge : ∀ n, MergeGood γ h c (insert (u n) S)
  len : ∀ n i, WalkLength γ h c (u n) i
  null : ∀ n, ∀ s ∈ S, PairNull γ h c s (u n) ∧ PairNull γ h c (u n) s

variable {S : Set ℝ} {t : ℝ} {u : ℕ → ℝ}

/-- A point other than `η(t)` leaves the image of the curve between `t` and `u n`. -/
theorem eventually_not_mem (hc : Continuous c.η) (hu : Approx γ h c S t u) {p : ℂ} (hp : p ≠ c.η t) :
    ∀ᶠ n in atTop, pt p ∉ pt '' c.interval t (u n) := by
  have h1 : ∀ᶠ v in 𝓝 t, c.η v ≠ p := hc.continuousAt.eventually_ne hp.symm
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rintro ⟨w, ⟨v, hv, rfl⟩, e⟩
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  have h3 : dist v t < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1)]
    linarith [hv.2, hu.below n]
  exact hb h3 (OnePoint.coe_injective e)

/-- The piece of the walk at `t` and of the walk at `u n` up to their merger. -/
theorem approx_sub (hc : Continuous c.η) (hu : Approx γ h c S t u) (ht : t ∈ S)
    (hW : ∀ i, WalkLength γ h c t i) (hn : ℕ) (j : Side) :
    let B := walk (γ ^ 2) c t j
    let C := walk (γ ^ 2) c (u hn) j
    IsLeast (B.tailPairs C) (B.merger C) ∧ B.run '' Icc 0 (B.merger C).1 ⊆ pt '' c.interval t (u hn) ∧
      C.run '' Icc 0 (B.merger C).2 ⊆ pt '' c.interval t (u hn) := by
  intro B C
  have hM := hu.merge hn
  have htS : t ∈ insert (u hn) S := mem_insert_of_mem _ ht
  have huS : u hn ∈ insert (u hn) S := mem_insert _ _
  have hne : t ≠ u hn := (hu.above hn).ne
  have hm : IsLeast (B.tailPairs C) (B.merger C) := hM.merge t htS (u hn) huS hne j
  have := walk_sub (γ := γ) (h := h) hc (hu.above hn) j hW (hu.len hn) (hM.frontier t htS) (hM.frontier _ huS) hm
    (hM.merge (u hn) huS t htS hne.symm j) (hu.null hn t ht).1 (hu.null hn t ht).2
  exact ⟨hm, this.1, this.2⟩

/-- A point of the walk at `t` other than `η(t)` and `∞` is, far enough in the sequence, on the walk at `u n` after the
merger. -/
theorem eventually_on (hc : Continuous c.η) (hu : Approx γ h c S t u) (ht : t ∈ S)
    (hW : ∀ i, WalkLength γ h c t i) (j : Side) {b : ℝ} (hb : b ∈ unitInterval) {p : ℂ}
    (hbp : (walk (γ ^ 2) c t j).run b = pt p) (hp : p ≠ c.η t) :
    ∀ᶠ n in atTop, ∃ d ∈ Ico (0 : ℝ) 1, (walk (γ ^ 2) c (u n) j).run d = pt p ∧
      ((walk (γ ^ 2) c t j).merger (walk (γ ^ 2) c (u n) j)).2 ≤ d ∧
      pt p ∉ (walk (γ ^ 2) c (u n) j).run '' Icc 0 ((walk (γ ^ 2) c t j).merger (walk (γ ^ 2) c (u n) j)).2 := by
  filter_upwards [eventually_not_mem hc hu hp] with n hn
  obtain ⟨hm, hB, hC⟩ := approx_sub hc hu ht hW n j
  set B := walk (γ ^ 2) c t j with hBdef
  set C := walk (γ ^ 2) c (u n) j with hCdef
  have hb1 : b < 1 := by
    refine lt_of_le_of_ne hb.2 fun e => ?_
    have h1 : B.run 1 = pole := (hW j).1.2.1
    rw [e, h1] at hbp
    exact OnePoint.infty_ne_coe p hbp
  have hq : (B.merger C).1 ≤ b := by
    by_contra h1
    exact hn (hB ⟨b, ⟨hb.1, (not_le.1 h1).le⟩, hbp⟩)
  obtain ⟨d, hd, -, hrun⟩ := sub_tail (Ioo_subset_Icc_self hm.1.1) (Ioo_subset_Icc_self hm.1.2.1) hm.1.2.2 hq hb1
  have hCd : C.run d = pt p := hrun.symm.trans hbp
  have hd1 : d < 1 := by
    refine lt_of_le_of_ne hd.2 fun e => ?_
    have h1 : C.run 1 = pole := (hu.len n j).1.2.1
    rw [e, h1] at hCd
    exact OnePoint.infty_ne_coe p hCd
  exact ⟨d, ⟨le_trans hm.1.2.1.1.le hd.1, hd1⟩, hCd, hd.1, fun h1 => hn (hC h1)⟩

/-- A walk at another time of `S` does not visit `η(t)` at the times of `(0, 1)`, and the walk at `t` only at times of
length zero. -/
theorem null_root (hM : MergeGood γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) {i : Side}
    (hW : WalkLength γ h c s i) :
    wallLen γ h (walk (γ ^ 2) c s i) {a ∈ Ioo (0 : ℝ) 1 | (walk (γ ^ 2) c s i).run a = pt (c.η t)} = 0 := by
  rcases eq_or_ne s t with e | hne
  · subst e
    refine measure_mono_null (fun a ha => ?_) hW.2.2
    refine ⟨Ioo_subset_Icc_self ha.1, ?_⟩
    have h0 : (walk (γ ^ 2) c s i).run 0 = pt (c.η s) := hW.1.1
    exact IGBlueprint.Lib.N33_1FinDet.mem_multiple.2
      ⟨a, Ioo_subset_Icc_self ha.1, 0, ⟨le_rfl, zero_le_one⟩, ha.1.1.ne', rfl, h0.trans ha.2.symm⟩
  · have : {a ∈ Ioo (0 : ℝ) 1 | (walk (γ ^ 2) c s i).run a = pt (c.η t)} = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha => hne ?_
      obtain ⟨p, hp, hcut⟩ := walk_point hW (hM.frontier s hs) ha.1
      have hpt : p = c.η t := OnePoint.coe_injective (hp.symm.trans ha.2)
      obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := hcut
      have k : ∀ r, c.η r = p → r = t := by
        intro r hr
        have : r ∈ c.η ⁻¹' {c.η t} := by rw [mem_preimage, mem_singleton_iff, hr, hpt]
        rwa [hM.single t ht] at this
      rw [k r1 e1] at hr1
      rw [k r2 e2] at hr2
      exact le_antisymm (mem_Ici.1 hr2) (mem_Iic.1 hr1)
    rw [this, measure_empty]

/-- Contacts with the walk of the other colour. -/
theorem null_other (hc : Continuous c.η) (hu : Approx γ h c S t u) (hM : MergeGood γ h c S) {s : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) (hWs : ∀ i, WalkLength γ h c s i) (hWt : ∀ i, WalkLength γ h c t i) (i : Side) :
    wallLen γ h (walk (γ ^ 2) c s i)
      {a ∈ Ioo (0 : ℝ) 1 | (walk (γ ^ 2) c s i).run a ∈ (walk (γ ^ 2) c t i.opp).trace} = 0 := by
  set A := walk (γ ^ 2) c s i with hA
  have hsub : {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ (walk (γ ^ 2) c t i.opp).trace} ⊆
      (⋃ n, {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ (walk (γ ^ 2) c (u n) i.opp).trace}) ∪
        {a ∈ Ioo (0 : ℝ) 1 | A.run a = pt (c.η t)} := by
    rintro a ⟨ha, b, hb, hab⟩
    by_cases h1 : A.run a = pt (c.η t)
    · exact Or.inr ⟨ha, h1⟩
    left
    obtain ⟨p, hp, -⟩ := walk_point (hWs i) (hM.frontier s hs) ha
    have hpt : p ≠ c.η t := fun e => h1 (hp.trans (by rw [e]))
    obtain ⟨n, d, hd, hCd, -⟩ := (eventually_on hc hu ht hWt i.opp hb (hab.trans hp) hpt).exists
    exact mem_iUnion.2 ⟨n, ha, d, Ico_subset_Icc_self hd, hCd.trans hp.symm⟩
  exact measure_mono_null hsub (measure_union_null
    (measure_iUnion_null fun n => ((hu.null n s hs).1 i).1) (null_root hM hs ht (hWs i)))

/-- Contacts before the merger with the walk of the same colour. -/
theorem null_same (hc : Continuous c.η) (hu : Approx γ h c S t u) (hM : MergeGood γ h c S) {s : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) (hst : s ≠ t) (hWs : ∀ i, WalkLength γ h c s i) (hWt : ∀ i, WalkLength γ h c t i) (i : Side) :
    wallLen γ h (walk (γ ^ 2) c s i)
      {a ∈ Ioo 0 ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)).1 |
        (walk (γ ^ 2) c s i).run a ∈ (walk (γ ^ 2) c t i).trace} = 0 := by
  set A := walk (γ ^ 2) c s i with hA
  set B := walk (γ ^ 2) c t i with hB
  have hAB : IsLeast (A.tailPairs B) (A.merger B) := hM.merge s hs t ht hst i
  have hsub : {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} ⊆
      (⋃ n, {a ∈ Ioo 0 (A.merger (walk (γ ^ 2) c (u n) i)).1 | A.run a ∈ (walk (γ ^ 2) c (u n) i).trace}) ∪
        {a ∈ Ioo (0 : ℝ) 1 | A.run a = pt (c.η t)} := by
    rintro a ⟨ha, b, hb, hab⟩
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hAB.1.1.2⟩
    by_cases h1 : A.run a = pt (c.η t)
    · exact Or.inr ⟨ha1, h1⟩
    left
    obtain ⟨p, hp, -⟩ := walk_point (hWs i) (hM.frontier s hs) ha1
    have hp' : A.run a = pt p := hp
    have hpt : p ≠ c.η t := fun e => h1 (hp'.trans (by rw [e]))
    obtain ⟨n, d, hd, hCd, hqd, hnot⟩ := (eventually_on hc hu ht hWt i hb (hab.trans hp') hpt).exists
    set C := walk (γ ^ 2) c (u n) i with hC
    have hne : s ≠ u n := fun e => hu.new n (e ▸ hs)
    have hAC : IsLeast (A.tailPairs C) (A.merger C) :=
      (hu.merge n).merge s (mem_insert_of_mem _ hs) (u n) (mem_insert _ _) hne i
    have hBC : IsLeast (B.tailPairs C) (B.merger C) := (approx_sub hc hu ht hWt n i).1
    refine mem_iUnion.2 ⟨n, ⟨ha.1, ?_⟩, d, Ico_subset_Icc_self hd, hCd.trans hp'.symm⟩
    by_contra hle
    obtain ⟨d', hd', heq, hrun⟩ := sub_tail (Ioo_subset_Icc_self hAC.1.1) (Ioo_subset_Icc_self hAC.1.2.1) hAC.1.2.2
      (not_lt.1 hle) ha1.2
    have hCd' : C.run d' = pt p := hrun.symm.trans hp'
    have hqd' : (B.merger C).2 ≤ d' := by
      by_contra h2
      exact hnot ⟨d', ⟨le_trans hAC.1.2.1.1.le hd'.1, (not_le.1 h2).le⟩, hCd'⟩
    have hd'1 : d' < 1 := by
      refine lt_of_le_of_ne hd'.2 fun e => ?_
      have h2 : C.run 1 = pole := (hu.len n i).1.2.1
      rw [e, h2] at hCd'
      exact OnePoint.infty_ne_coe p hCd'
    obtain ⟨b', hb', heq', hrun'⟩ := sub_tail (A := C) (B := B) (Ioo_subset_Icc_self hBC.1.2.1)
      (Ioo_subset_Icc_self hBC.1.1) hBC.1.2.2.symm hqd' hd'1
    have hb'p : B.run b' = pt p := hrun'.symm.trans hCd'
    have hb'1 : b' < 1 := by
      refine lt_of_le_of_ne hb'.2 fun e => ?_
      have h2 : B.run 1 = pole := (hWt i).1.2.1
      rw [e, h2] at hb'p
      exact OnePoint.infty_ne_coe p hb'p
    have hmem : (a, b') ∈ A.tailPairs B := ⟨ha1, ⟨lt_of_lt_of_le hBC.1.1.1 hb'.1, hb'1⟩, heq.trans heq'⟩
    exact absurd (hAB.2 hmem).1 (not_le.2 ha.2)
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun n => ?_) (null_root hM hs ht (hWs i)))
  exact ((hu.null n s hs).1 i).2 fun e => hu.new n (e ▸ hs)

/-- The assembly at one sample: the parts, and typical times which approximate every time of `S`. -/
theorem goodWalks_of (hc : Continuous c.η) (hM : MergeGood γ h c S) (hW : ∀ t ∈ S, ∀ i, WalkLength γ h c t i)
    (happ : ∀ t ∈ S, ∃ u, Approx γ h c S t u) : GoodWalks γ h c S where
  single := hM.single
  ends t ht i := (hW t ht i).1
  frontier := hM.frontier
  merge := hM.merge
  between := hM.between
  common t ht i := (hW t ht i).2.1
  simple t ht i := (hW t ht i).2.2
  other s hs t ht i := by
    obtain ⟨u, hu⟩ := happ t ht
    exact null_other hc hu hM hs ht (hW s hs) (hW t ht) i
  same s hs t ht hst i := by
    obtain ⟨u, hu⟩ := happ t ht
    exact null_same hc hu hM hs ht hst (hW s hs) (hW t ht) i
  tails := hM.tails
  low := hM.low
  lowMerge := hM.lowMerge
  weyl f hf t ht i :=
    weyl_of_common γ h _ f hf _ (hW t ht i).2.1.1 (hW t ht i).2.1.2.2.1 (hW t ht i).1.2.1 (hW t ht i).1.2.2

/-! ### Almost every time -/

/-- Almost every tuple with one more entry: almost every tuple and almost every entry. -/
theorem ae_cons {n : ℕ} {Q : (Fin (n + 1) → ℝ) → Prop} (hQ : ∀ᵐ v, Q v) :
    ∀ᵐ s : Fin n → ℝ, ∀ᵐ a : ℝ, Q (Fin.cons a s) := by
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h1 : ∀ᵐ q ∂(volume.prod volume : Measure (ℝ × (Fin n → ℝ))), Q (Fin.cons q.1 q.2) := by
    have := m.quasiMeasurePreserving.ae hQ
    refine this.mono fun q hq => ?_
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q = Fin.cons q.1 q.2 := by
      show Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) 0 q.1 q.2 = _
      exact Fin.insertNth_zero' _ _
    rwa [e] at hq
  have sw := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure ℝ)))
  have h2 := sw.quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

/-- A set of full measure has points just above any point. -/
theorem exists_seq_of_ae {G : ℝ → Prop} (hG : ∀ᵐ a, G a) (t : ℝ) :
    ∃ u : ℕ → ℝ, ∀ n, t < u n ∧ u n < t + 1 / ((n : ℝ) + 1) ∧ G (u n) := by
  have : ∀ n : ℕ, ∃ a, t < a ∧ a < t + 1 / ((n : ℝ) + 1) ∧ G a := by
    intro n
    by_contra hcon
    push Not at hcon
    have h0 : volume (Ioo t (t + 1 / ((n : ℝ) + 1))) = 0 :=
      measure_mono_null (fun a ha => hcon a ha.1 ha.2) (ae_iff.1 hG)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u hu using this
  exact ⟨u, hu⟩

/-- **18.N18.7, the walks of Lemma 18.1.** -/
theorem goodWalks {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s) := by
  intro η
  have hT : ∀ᵐ x ∂P, ∀ k, ∀ᵐ a : ℝ, PairNull γ (h x) (η x) (T k) a ∧ PairNull γ (h x) (η x) a (T k) :=
    ae_all_iff.2 fun k => MoT.Pf.S18_N7t.n18_7t γ hγ P h ξ hC (T k)
  filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC z T, n18_5 γ hγ P h ξ hC z (n + 1), MoT.Pf.S18_N6.n18_6 γ hγ P h ξ hC z T n,
    MoT.Pf.S18_N6.n18_6 γ hγ P h ξ hC z T (n + 1), hT, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h4 h5 h6 h6' hTx hq
  have hc : Continuous (η x).η := hq.2.1.1
  have hlen : ∀ᵐ s : Fin n → ℝ, ∀ k, ∀ i, WalkLength γ (h x) (η x) (s k) i :=
    ae_all_iff.2 fun k => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) k).ae h4.2
  filter_upwards [h6, ae_cons h5, ae_cons h6', hlen] with s hM h5s h6s hls
  set S := markTimes (η x) z ∪ range T ∪ range s with hS
  have hcount : S.Countable := ((countable_range _).union (countable_range _)).union (countable_range _)
  have hW : ∀ t ∈ S, ∀ i, WalkLength γ (h x) (η x) t i := by
    rintro t (ht | ⟨k, rfl⟩) i
    · exact h4.1 t ht i
    · exact hls k i
  refine goodWalks_of hc hM hW fun t ht => ?_
  have hTa : ∀ᵐ a : ℝ, ∀ k, PairNull γ (h x) (η x) (T k) a ∧ PairNull γ (h x) (η x) a (T k) := ae_all_iff.2 hTx
  have hnew : ∀ᵐ a : ℝ, a ∉ S := measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)
  have good : ∀ᵐ a : ℝ, a ∉ S ∧ MergeGood γ (h x) (η x) (insert a S) ∧ (∀ i, WalkLength γ (h x) (η x) a i) ∧
      ∀ r ∈ S, PairNull γ (h x) (η x) r a ∧ PairNull γ (h x) (η x) a r := by
    filter_upwards [hnew, h5s, h6s, h4.2, hTa] with a a1 a5 a6 a4 aT
    have eS : markTimes (η x) z ∪ range T ∪ range (Fin.cons a s : Fin (n + 1) → ℝ) = insert a S := by
      rw [Fin.range_cons, union_insert]
    rw [eS] at a6
    refine ⟨a1, a6, a4, fun r hr => ?_⟩
    have mem : ∀ r ∈ markTimes (η x) z ∪ range s, r ∈ markTimes (η x) z ∪ range (Fin.cons a s : Fin (n + 1) → ℝ) := by
      rintro r (hr | hr)
      · exact Or.inl hr
      · right; rw [Fin.range_cons]; exact mem_insert_of_mem _ hr
    have ma : a ∈ markTimes (η x) z ∪ range (Fin.cons a s : Fin (n + 1) → ℝ) := Or.inr ⟨0, rfl⟩
    have other : ∀ r ∈ markTimes (η x) z ∪ range s,
        PairNull γ (h x) (η x) r a ∧ PairNull γ (h x) (η x) a r := by
      intro r hr
      have mr := mem r hr
      exact ⟨fun i => ⟨a5.2.1 r mr a ma i, fun hne => a5.2.2 r mr a ma hne i⟩,
        fun i => ⟨a5.2.1 a ma r mr i, fun hne => a5.2.2 a ma r mr hne i⟩⟩
    rcases hr with (hr | ⟨k, rfl⟩) | hr
    · exact other r (Or.inl hr)
    · exact aT k
    · exact other r (Or.inr hr)
  obtain ⟨u, hu⟩ := exists_seq_of_ae good t
  exact ⟨u, fun m => (hu m).1, fun m => (hu m).2.1, fun m => (hu m).2.2.1, fun m => (hu m).2.2.2.1,
    fun m => (hu m).2.2.2.2.1, fun m => (hu m).2.2.2.2.2⟩

end MoT.Pf.S18_N7
