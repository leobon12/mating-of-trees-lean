import MoT.Pf.S02_C0
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-!
# Section 2, piece C4: the ancestor-free set, path by path and in time

`F = ancFree z` is the set of times with no positive ancestor. For a continuous path it is closed, and a time segment `[s,t]`
misses `F` exactly when one positive time before `s` is an ancestor of `t`. This single event is the projection of a Borel set, so
it is measurable for the completed `𝓕 t`; the measurability of `F`, of the start `a(q)` of the component of the complement around
`q` and of its end `b(q)` follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S02_C4

open MoT.Lev

/-- `b(s)`: the first time after `s` at which the path, counted from `z s`, is not in the open quadrant. -/
def exitAfter (z : ℝ≥0 → ℝ × ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (u : ℝ≥0) (_ : s < u ∧ ¬ ((z s).1 < (z u).1 ∧ (z s).2 < (z u).2)), (u : ℝ≥0∞)

/-- `a(q)`: the infimum of the positive ancestors of `q` (junk `0` if there is none). -/
def ancOrigin (z : ℝ≥0 → ℝ × ℝ) (q : ℝ≥0) : ℝ≥0 := sInf {s | 0 < s ∧ IsAnc z s q}

/-! ## Path by path -/

section pathwise
variable {z : ℝ≥0 → ℝ × ℝ}

lemma isAnc_restrict {r t u : ℝ≥0} (h : IsAnc z r t) (hu : r < u) (hut : u ≤ t) : IsAnc z r u :=
  ⟨hu, fun v hv => h.2 v ⟨hv.1, hv.2.trans hut⟩⟩

lemma isAnc_trans {r s t : ℝ≥0} (h1 : IsAnc z r s) (h2 : IsAnc z s t) : IsAnc z r t := by
  refine ⟨h1.1.trans h2.1, fun u hu => ?_⟩
  rcases le_or_gt u s with h | h
  · exact h1.2 u ⟨hu.1, h⟩
  · have a := h1.2 s ⟨h1.1, le_rfl⟩
    have b := h2.2 u ⟨h, hu.2⟩
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem isAnc_iff_lt_exitAfter (hz : Continuous z) (s t : ℝ≥0) : IsAnc z s t ↔ s < t ∧ (t : ℝ≥0∞) < exitAfter z s := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have hopen : IsOpen {w : ℝ × ℝ | (z s).1 < w.1 ∧ (z s).2 < w.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have hn : {u | (z s).1 < (z u).1 ∧ (z s).2 < (z u).2} ∈ 𝓝 t :=
      hz.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h.2 t ⟨h.1, le_rfl⟩))
    obtain ⟨v, htv, hv⟩ := exists_Ico_subset_of_mem_nhds hn ⟨t + 1, lt_add_one t⟩
    refine (ENNReal.coe_lt_coe.2 htv).trans_le (le_iInf₂ fun u hu => ENNReal.coe_le_coe.2 ?_)
    by_contra huv
    rw [not_le] at huv
    rcases le_or_gt u t with h' | h'
    · exact hu.2 (h.2 u ⟨hu.1, h'⟩)
    · exact hu.2 (hv ⟨h'.le, huv⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => ?_⟩
    by_contra h
    exact absurd (h2.trans_le (iInf₂_le u ⟨hu.1, h⟩)) (not_lt.2 (ENNReal.coe_le_coe.2 hu.2))

theorem zero_mem_ancFree : (0 : ℝ≥0) ∈ ancFree z := fun _ _ h => not_lt_zero h.1

theorem isClosed_ancFree (hz : Continuous z) : IsClosed (ancFree z) := by
  rw [← isOpen_compl_iff]
  have : (ancFree z)ᶜ = ⋃ (s : ℝ≥0) (_ : 0 < s), Ioi s ∩ (fun t : ℝ≥0 => (t : ℝ≥0∞)) ⁻¹' Iio (exitAfter z s) := by
    ext t
    simp only [ancFree, isAnc_iff_lt_exitAfter hz, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, exists_prop, mem_iUnion,
      mem_inter_iff, mem_Ioi, mem_preimage, mem_Iio]
  rw [this]
  exact isOpen_biUnion fun s _ => isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_coe)

/-- The intervals `(s, b(s))` are nested or disjoint. -/
theorem exitAfter_le (s s' : ℝ≥0) (h : s < s') (h' : (s' : ℝ≥0∞) < exitAfter z s) : exitAfter z s' ≤ exitAfter z s := by
  have hq : (z s).1 < (z s').1 ∧ (z s).2 < (z s').2 := by
    by_contra hc
    exact absurd h' (not_lt.2 (iInf₂_le s' ⟨h, hc⟩))
  refine le_iInf₂ fun u hu => iInf₂_le u ⟨?_, fun hc => hu.2 ⟨hq.1.trans hc.1, hq.2.trans hc.2⟩⟩
  by_contra hus
  rw [not_lt] at hus
  have : (u : ℝ≥0∞) < exitAfter z s := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hus) h'
  exact absurd this (not_lt.2 (iInf₂_le u hu))

lemma exists_anc_of_notMem {t : ℝ≥0} (h : t ∉ ancFree z) : {s | 0 < s ∧ IsAnc z s t}.Nonempty := by
  simp only [ancFree, mem_ofPred_eq, not_forall, not_not, exists_prop] at h
  exact h

/-- The infimum of the positive ancestors of `t` is an ancestor of `t` (it may be `0`). -/
lemma isAnc_sInf (hz : Continuous z) {t : ℝ≥0} (hne : {s | 0 < s ∧ IsAnc z s t}.Nonempty) :
    IsAnc z (sInf {s | 0 < s ∧ IsAnc z s t}) t := by
  set A := {s | 0 < s ∧ IsAnc z s t} with hA
  have hbdd : BddBelow A := OrderBot.bddBelow A
  obtain ⟨a, ha⟩ := id hne
  refine ⟨(csInf_le hbdd ha).trans_lt ha.2.1, fun u hu => ?_⟩
  obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt hne hu.1
  have hsu' := hs.2.2 u ⟨hsu, hu.2⟩
  have hle : (z (sInf A)).1 ≤ (z s).1 ∧ (z (sInf A)).2 ≤ (z s).2 := by
    rcases (csInf_le hbdd hs).eq_or_lt with h | h
    · rw [h]
      exact ⟨le_rfl, le_rfl⟩
    have hcl : IsClosed {v | (z v).1 ≤ (z s).1 ∧ (z v).2 ≤ (z s).2} :=
      (isClosed_le hz.fst continuous_const).inter (isClosed_le hz.snd continuous_const)
    have hsub : Iio s ∩ A ⊆ {v | (z v).1 ≤ (z s).1 ∧ (z v).2 ≤ (z s).2} := fun v hv =>
      ⟨(hv.2.2.2 s ⟨hv.1, hs.2.1.le⟩).1.le, (hv.2.2.2 s ⟨hv.1, hs.2.1.le⟩).2.le⟩
    exact hcl.closure_subset_iff.2 hsub
      (isOpen_Iio.inter_closure ⟨h, (isGLB_csInf hne hbdd).mem_closure hne⟩)
  exact ⟨hle.1.trans_lt hsu'.1, hle.2.trans_lt hsu'.2⟩

/-- The oldest ancestor belongs to `F`. -/
lemma sInf_mem_ancFree (hz : Continuous z) {t : ℝ≥0} (hne : {s | 0 < s ∧ IsAnc z s t}.Nonempty) :
    sInf {s | 0 < s ∧ IsAnc z s t} ∈ ancFree z := by
  intro r hr h
  have : r ∈ {s | 0 < s ∧ IsAnc z s t} := ⟨hr, isAnc_trans h (isAnc_sInf hz hne)⟩
  exact absurd h.1 (not_lt.2 (csInf_le (OrderBot.bddBelow _) this))

/-- `[s,t]` misses `F` iff one positive time before `s` is an ancestor of `t`. -/
theorem disjoint_Icc_iff (hz : Continuous z) {s t : ℝ≥0} (hst : s ≤ t) :
    Disjoint (ancFree z) (Icc s t) ↔ ∃ r ∈ Ioo 0 s, IsAnc z r t := by
  constructor
  · intro h
    rw [Set.disjoint_left] at h
    have hne := exists_anc_of_notMem (z := z) (t := t) fun ht => h ht ⟨hst, le_rfl⟩
    by_contra hc
    have hs : s ≤ sInf {r | 0 < r ∧ IsAnc z r t} :=
      le_csInf hne fun r hr => le_of_not_gt fun hrs => hc ⟨r, ⟨hr.1, hrs⟩, hr.2⟩
    have hanc := isAnc_sInf hz hne
    exact h (sInf_mem_ancFree hz hne) ⟨hs, hanc.1.le⟩
  · rintro ⟨r, hr, h⟩
    rw [Set.disjoint_left]
    intro u hu hus
    exact hu r hr.1 (isAnc_restrict h (hr.2.trans_le hus.1) hus.2)

/-- In a component of the complement with `a > 0`, `a` is an ancestor and `b = b(a)`. -/
theorem gap_isAnc (hz : Continuous z) {a b : ℝ≥0} (h : IsGap (ancFree z) a b) (ha : 0 < a) :
    (∀ t ∈ Ioo a b, IsAnc z a t) ∧ exitAfter z a = b := by
  have h1 : ∀ t ∈ Ioo a b, IsAnc z a t := by
    intro t ht
    have hne := exists_anc_of_notMem (h.empty t ht)
    have hanc := isAnc_sInf hz hne
    have hge : a ≤ sInf {r | 0 < r ∧ IsAnc z r t} :=
      le_csInf hne fun r hr => le_of_not_gt fun hra => h.left r hr.1 (isAnc_restrict hr.2 hra ht.1.le)
    rcases hge.eq_or_lt with h' | h'
    · rwa [← h'] at hanc
    · exact absurd (sInf_mem_ancFree hz hne) (h.empty _ ⟨h', hanc.1.trans ht.2⟩)
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · by_contra hc
    rw [not_le] at hc
    exact h.right a ha ((isAnc_iff_lt_exitAfter hz a b).2 ⟨h.lt, hc⟩)
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨d, hcd, hdb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨t, hdt, htb⟩ := exists_between (max_lt h.lt (ENNReal.coe_lt_coe.1 hdb))
    have hanc := h1 t ⟨(le_max_left _ _).trans_lt hdt, htb⟩
    exact (hcd.trans_le (ENNReal.coe_le_coe.2 ((le_max_right _ _).trans hdt.le))).trans
      ((isAnc_iff_lt_exitAfter hz a t).1 hanc).2

lemma next_mem (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) (q : ℝ≥0) : next (ancFree z) q ∈ ancFree z ∩ Ici q := by
  have hne : (ancFree z ∩ Ici q).Nonempty := by
    obtain ⟨x, hx, hqx⟩ := not_bddAbove_iff.1 hF q
    exact ⟨x, hx, hqx.le⟩
  exact ((isClosed_ancFree hz).inter isClosed_Ici).csInf_mem hne (OrderBot.bddBelow _)

lemma next_le_iff (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) (q t : ℝ≥0) :
    next (ancFree z) q ≤ t ↔ (ancFree z ∩ Icc q t).Nonempty := by
  have hb := next_mem hz hF q
  refine ⟨fun h => ⟨_, hb.1, hb.2, h⟩, fun ⟨x, hx, hqx, hxt⟩ => ?_⟩
  exact (csInf_le (OrderBot.bddBelow _) (show x ∈ ancFree z ∩ Ici q from ⟨hx, hqx⟩)).trans hxt

/-- For `q ∉ F`, `a(q)` is an ancestor of `q` and `b(a(q))` is the next point of `F`. -/
theorem isAnc_ancOrigin (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) {q : ℝ≥0} (h0 : 0 < ancOrigin z q)
    (hq : q ∉ ancFree z) : IsAnc z (ancOrigin z q) q ∧ exitAfter z (ancOrigin z q) = next (ancFree z) q := by
  have hne := exists_anc_of_notMem hq
  have hanc : IsAnc z (ancOrigin z q) q := isAnc_sInf hz hne
  have haF : ancOrigin z q ∈ ancFree z := sInf_mem_ancFree hz hne
  have hb := next_mem hz hF q
  have hqb : q < next (ancFree z) q := lt_of_le_of_ne hb.2 fun e => hq (by rw [e]; exact hb.1)
  refine ⟨hanc, (gap_isAnc hz ⟨hanc.1.trans hqb, haF, hb.1, fun t ht htF => ?_⟩ h0).2⟩
  rcases le_or_gt q t with h | h
  · exact absurd ht.2 (not_lt.2 (csInf_le (OrderBot.bddBelow _) ⟨htF, h⟩))
  · exact htF _ h0 (isAnc_restrict hanc ht.1 h.le)

/-- A path with unbounded below first coordinate has points of `F` arbitrarily late. -/
lemma unbounded_of_below (hz : Continuous z) (h : ∀ a : ℝ, ∃ t, (z t).1 < a) : ¬ BddAbove (ancFree z) := by
  rintro ⟨M, hM⟩
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).exists_isMinOn ⟨0, le_rfl, bot_le⟩
    hz.fst.continuousOn
  rw [isMinOn_iff] at hm
  obtain ⟨t, ht⟩ := h (z m).1
  have htM : M < t := lt_of_not_ge fun h' => not_le.2 ht (hm t ⟨bot_le, h'⟩)
  have hne := exists_anc_of_notMem (z := z) (t := t) fun hF => not_le.2 htM (hM hF)
  have hanc := isAnc_sInf hz hne
  have hs : sInf {r | 0 < r ∧ IsAnc z r t} ≤ M := hM (sInf_mem_ancFree hz hne)
  exact absurd ((hm _ ⟨bot_le, hs⟩).trans_lt (hanc.2 t ⟨hanc.1, le_rfl⟩).1) (not_lt.2 ht.le)

lemma ancOrigin_lt_iff (z : ℝ≥0 → ℝ × ℝ) (q : ℝ≥0) {x : ℝ≥0} (hx : 0 < x) :
    ancOrigin z q < x ↔ (∃ r ∈ Ioo 0 (min x q), IsAnc z r q) ∨ ¬ ∃ r ∈ Ioo 0 q, IsAnc z r q := by
  unfold ancOrigin
  rcases eq_empty_or_nonempty {s | 0 < s ∧ IsAnc z s q} with h | h
  · rw [h, NNReal.sInf_empty]
    refine iff_of_true hx (Or.inr ?_)
    rintro ⟨r, hr, ha⟩
    exact (eq_empty_iff_forall_notMem.1 h r) ⟨hr.1, ha⟩
  · have hex : ∃ r ∈ Ioo 0 q, IsAnc z r q := by
      obtain ⟨r, hr, ha⟩ := h
      exact ⟨r, ⟨hr, ha.1⟩, ha⟩
    rw [or_iff_left (not_not.2 hex), csInf_lt_iff (OrderBot.bddBelow _) h]
    exact ⟨fun ⟨r, hr, hrx⟩ => ⟨r, ⟨hr.1, lt_min hrx hr.2.1⟩, hr.2⟩,
      fun ⟨r, hr, ha⟩ => ⟨r, ⟨hr.1, ha⟩, hr.2.trans_le (min_le_left _ _)⟩⟩

end pathwise

/-- A number is the infimum of the members of the dense sequence which pass a test that is exact up to equality. -/
lemma iInf_dense {x : ℝ≥0} {p : ℕ → Prop} (h1 : ∀ n, x < TopologicalSpace.denseSeq ℝ≥0 n → p n)
    (h2 : ∀ n, p n → x ≤ TopologicalSpace.denseSeq ℝ≥0 n) :
    (⨅ n, if p n then (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤).toNNReal = x := by
  have : (⨅ n, if p n then (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤) = (x : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_iInf fun n => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨c, hxc, hcy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 hxc))
      refine (iInf_le _ n).trans ?_
      rw [ite_eq_left (h1 n hn.1)]
      exact (ENNReal.coe_le_coe.2 hn.2.le).trans hcy.le
    · split_ifs with h
      · exact ENNReal.coe_le_coe.2 (h2 n h)
      · exact le_top
  rw [this, ENNReal.toNNReal_coe]

/-! ## In time -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

set_option linter.unusedSectionVars false in
theorem ae_unbounded_ancFree (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) : ∀ᵐ ω ∂P, ¬ BddAbove (ancFree (path Z ω)) := by
  filter_upwards [hZ.cont, MoT.Pf.S02_C0.ae_unbounded_below hσ hZ] with ω hc hu
  exact unbounded_of_below hc fun a => (hu a).1

set_option linter.unusedSectionVars false in
theorem ae_no_gap_zero (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) : ∀ᵐ ω ∂P, ∀ b, ¬ IsGap (ancFree (path Z ω)) 0 b := by
  obtain ⟨Z', -, -, h0', hae⟩ := MoT.Pf.S02_C0.exists_cont_version hZ
  filter_upwards [hZ.cont, MoT.Pf.S02_C0.ae_oscillates hσ hZ, hae] with ω hc ho h0 b hg
  obtain ⟨t, ht, hneg⟩ := (ho b hg.lt).2.1
  have hne := exists_anc_of_notMem (hg.empty t ht)
  have hanc := isAnc_sInf hc hne
  have hzero : sInf {r | 0 < r ∧ IsAnc (path Z ω) r t} = 0 := by
    by_contra h
    have h' := pos_iff_ne_zero.2 h
    exact hg.empty _ ⟨h', hanc.1.trans ht.2⟩ (sInf_mem_ancFree hc hne)
  rw [hzero] at hanc
  have hpos : (Z 0 ω).1 < (Z t ω).1 := (hanc.2 t ⟨hanc.1, le_rfl⟩).1
  rw [← h0 0, h0'] at hpos
  exact lt_asymm hpos hneg

omit [IsProbabilityMeasure P] in
/-- A version of `Z` with every path continuous, still adapted to `𝓕`. -/
lemma exists_adapted_cont (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    ∃ W : ℝ≥0 → Ω → ℝ × ℝ, (∀ t, Measurable[𝓕 t] (W t)) ∧ (∀ ω, Continuous fun t => W t ω) ∧
      ∀ᵐ ω ∂P, path Z ω = path W ω := by
  set N := toMeasurable P {ω | ¬ Continuous (path Z ω)} with hNdef
  have hN0 : P N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hZ.cont
  have hN : ∀ t, MeasurableSet[𝓕 t] N := fun t =>
    𝓕.mono (bot_le) _ (h𝓕.null N (measurableSet_toMeasurable _ _) hN0)
  refine ⟨fun t ω => if ω ∈ N then 0 else Z t ω, fun t => Measurable.ite (hN t) measurable_const (h𝓕.adapted t),
    fun ω => ?_, ?_⟩
  · by_cases h : ω ∈ N
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false]
      by_contra hc
      exact h (subset_toMeasurable _ _ hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h
    funext t
    simp [path, h]

omit [IsProbabilityMeasure P] in
/-- The filtration holds the null sets, so a measurable set which is a.e. a set of `𝓕 t` is one. -/
lemma measurableSet_of_ae (h𝓕 : IsIncrFilt 𝓕 Z P) {t : ℝ≥0} {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet[𝓕 t] B) (h : A =ᵐ[P] B) : MeasurableSet[𝓕 t] A := by
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  have hB' : MeasurableSet B := 𝓕.le t _ hB
  have n : ∀ C : Set Ω, MeasurableSet C → P C = 0 → MeasurableSet[𝓕 t] C := fun C hC h0 =>
    𝓕.mono (bot_le) _ (h𝓕.null C hC h0)
  have : A = (B ∪ A \ B) \ (B \ A) := by
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  rw [this]
  exact (hB.union (n _ (hA.diff hB') h1)).diff (n _ (hB'.diff hA) h2)

/-- The pairs (path, ancestor of `t` in `(0,s)`) form a Borel set. -/
lemma measurableSet_anc (s t : ℝ≥0) :
    MeasurableSet {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 s ∧ IsAnc p.1 p.2 t} := by
  set G : ℕ → Set (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) := fun n =>
    {p | ∀ v ∈ Icc 0 t, p.1 (min (p.2 + 1 / (n + 1) + v) t) - p.1 p.2 ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)} with hG
  have hGo : ∀ n, IsOpen (G n) := by
    intro n
    have : CompactSpace (Icc (0 : ℝ≥0) t) := isCompact_iff_compactSpace.1 isCompact_Icc
    set C : Set ((C(ℝ≥0, ℝ × ℝ) × ℝ≥0) × Icc (0 : ℝ≥0) t) :=
      {q | q.1.1 (min (q.1.2 + 1 / (n + 1) + q.2) t) - q.1.1 q.1.2 ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)}ᶜ with hC
    have hCc : IsClosed C := by
      refine ((isOpen_Ioi.prod isOpen_Ioi).preimage ?_).isClosed_compl
      fun_prop
    have : G n = (Prod.fst '' C)ᶜ := by
      ext p
      constructor
      · rintro h ⟨⟨p', v⟩, hq, rfl⟩
        exact hq (h v v.2)
      · intro h v hv
        by_contra hc
        exact h ⟨(p, ⟨v, hv⟩), hc, rfl⟩
    rw [this]
    exact (isClosedMap_fst_of_compactSpace _ hCc).isOpen_compl
  have heq : {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 s ∧ IsAnc p.1 p.2 t} =
      (Prod.snd ⁻¹' Ioo 0 s ∩ Prod.snd ⁻¹' Iio t) ∩ ⋂ n, G n := by
    ext ⟨f, r⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_Iio, hG]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨⟨hr, h.1⟩, fun n v _ => ?_⟩
      have hu : r < min (r + 1 / (n + 1) + v) t :=
        lt_min ((lt_add_of_pos_right r (by positivity)).trans_le (self_le_add_right _ _)) h.1
      have := h.2 _ ⟨hu, min_le_right _ _⟩
      exact ⟨sub_pos.2 this.1, sub_pos.2 this.2⟩
    · rintro ⟨⟨hr, hrt⟩, h⟩
      refine ⟨hr, hrt, fun u hu => ?_⟩
      have htend : Tendsto (fun n : ℕ => (1 : ℝ≥0) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ := (htend.eventually_lt_const (tsub_pos_of_lt hu.1)).exists
      have huv : r + 1 / (n + 1) + (u - r - 1 / (n + 1)) = u := by
        rw [add_assoc, add_tsub_cancel_of_le hn.le, add_tsub_cancel_of_le hu.1.le]
      have := h n (u - r - 1 / (n + 1)) ⟨bot_le, (tsub_le_self.trans tsub_le_self).trans hu.2⟩
      rw [huv, min_eq_left hu.2] at this
      exact ⟨sub_pos.1 this.1, sub_pos.1 this.2⟩
  rw [heq]
  exact ((measurable_snd measurableSet_Ioo).inter (measurable_snd measurableSet_Iio)).inter
    (MeasurableSet.iInter fun n => (hGo n).measurableSet)

/-- "Some time in `(0,s)` is an ancestor of `t`" is observed by time `t`, up to a null set. -/
lemma exists_anc_event {W : ℝ≥0 → Ω → ℝ × ℝ} (hWm : ∀ t, Measurable[𝓕 t] (W t))
    (hWc : ∀ ω, Continuous fun t => W t ω) (s t : ℝ≥0) :
    ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | ∃ r ∈ Ioo 0 s, IsAnc (path W ω) r t} =ᵐ[P] A := by
  set Φ : Ω → C(ℝ≥0, ℝ × ℝ) := fun ω =>
    ⟨fun u => W (min u t) ω, (hWc ω).comp (continuous_id.min continuous_const)⟩ with hΦdef
  have hΦ : Measurable[𝓕 t] Φ := by
    let : MeasurableSpace Ω := 𝓕 t
    exact ContinuousMap.measurable_iff_eval.2 fun u =>
      (hWm (min u t)).mono (𝓕.mono (min_le_right u t)) le_rfl
  set S : Set C(ℝ≥0, ℝ × ℝ) := Prod.fst '' {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 s ∧ IsAnc p.1 p.2 t} with hSdef
  have hS : AnalyticSet S := (measurableSet_anc s t).analyticSet.image_of_continuous continuous_fst
  have hnull := QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hS (P.map Φ)
  refine ⟨Φ ⁻¹' toMeasurable (P.map Φ) S, hΦ (measurableSet_toMeasurable _ _), ?_⟩
  have h1 : ∀ᵐ ω ∂P, (toMeasurable (P.map Φ) S) (Φ ω) = S (Φ ω) :=
    ae_of_ae_map (hΦ.mono (𝓕.le t) le_rfl).aemeasurable hnull.toMeasurable_ae_eq
  have h2 : {ω | ∃ r ∈ Ioo 0 s, IsAnc (path W ω) r t} = Φ ⁻¹' S := by
    have key : ∀ ω r, IsAnc (path W ω) r t ↔ IsAnc (Φ ω) r t := by
      intro ω r
      have e : ∀ u ≤ t, Φ ω u = path W ω u := fun u hu => by simp [hΦdef, path, min_eq_left hu]
      refine and_congr_right fun hrt => forall₂_congr fun u hu => ?_
      rw [e u hu.2, e r hrt.le]
    ext ω
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨(Φ ω, r), ⟨hr, (key ω r).1 h⟩, rfl⟩
    · rintro ⟨⟨f, r⟩, ⟨hr, h⟩, he⟩
      change f = Φ ω at he
      subst he
      exact ⟨r, hr, (key ω r).2 h⟩
  rw [h2]
  filter_upwards [h1] with ω h
  exact h.symm

theorem observed_ancFree (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (s t : ℝ≥0) (hst : s ≤ t) :
    ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | (ancFree (path Z ω) ∩ Icc s t).Nonempty} =ᵐ[P] A := by
  obtain ⟨W, hWm, hWc, hae⟩ := exists_adapted_cont hZ h𝓕
  obtain ⟨A, hA, hE⟩ := exists_anc_event (P := P) hWm hWc s t
  refine ⟨Aᶜ, hA.compl, EventuallyEq.trans ?_ hE.compl⟩
  filter_upwards [hae] with ω h
  refine propext ?_
  change (ancFree (path Z ω) ∩ Icc s t).Nonempty ↔ ¬ ∃ r ∈ Ioo 0 s, IsAnc (path W ω) r t
  rw [h, ← not_disjoint_iff_nonempty_inter, disjoint_Icc_iff (z := path W ω) (hWc ω) hst]

theorem observed_ancOrigin (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (q : ℝ≥0) :
    ∃ g : Ω → ℝ≥0, Measurable[𝓕 q] g ∧ (fun ω => ancOrigin (path Z ω) q) =ᵐ[P] g := by
  obtain ⟨W, hWm, hWc, hae⟩ := exists_adapted_cont hZ h𝓕
  have hlt : ∀ x : ℝ≥0, ∃ A, MeasurableSet[𝓕 q] A ∧ {ω | ancOrigin (path W ω) q < x} =ᵐ[P] A := by
    intro x
    rcases eq_zero_or_pos x with rfl | hx
    · refine ⟨∅, @MeasurableSet.empty Ω (𝓕 q), ?_⟩
      have : {ω | ancOrigin (path W ω) q < 0} = ∅ := eq_empty_of_forall_notMem fun ω (h : ancOrigin (path W ω) q < 0) => not_lt_bot h
      rw [this]
    obtain ⟨A, hA, hE⟩ := exists_anc_event (P := P) hWm hWc (min x q) q
    obtain ⟨B, hB, hF⟩ := exists_anc_event (P := P) hWm hWc q q
    refine ⟨A ∪ Bᶜ, hA.union hB.compl, ?_⟩
    have : {ω | ancOrigin (path W ω) q < x} = {ω | ∃ r ∈ Ioo 0 (min x q), IsAnc (path W ω) r q} ∪
        {ω | ∃ r ∈ Ioo 0 q, IsAnc (path W ω) r q}ᶜ := by
      ext ω
      exact ancOrigin_lt_iff _ _ hx
    rw [this]
    exact hE.union hF.compl
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  choose A hA hE using fun n => hlt (d n)
  refine ⟨fun ω => (⨅ n, if ω ∈ A n then (d n : ℝ≥0∞) else ⊤).toNNReal, ?_, ?_⟩
  · let : MeasurableSpace Ω := 𝓕 q
    exact (Measurable.iInf fun n => Measurable.ite (hA n) measurable_const measurable_const).ennreal_toNNReal
  · filter_upwards [hae, ae_all_iff.2 hE] with ω h hn
    rw [h]
    exact (iInf_dense (x := ancOrigin (path W ω) q) (p := fun n => ω ∈ A n) (fun n hx => (Iff.of_eq (hn n)).1 hx)
      (fun n hx => le_of_lt ((Iff.of_eq (hn n)).2 hx))).symm

/-- `b(q)`, the next point of `F` after `q`, is a stopping time (up to a null set). -/
theorem exists_isStoppingTime_next (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (q : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) ∧ ∀ᵐ ω ∂P, S ω = next (ancFree (path Z ω)) q := by
  have hgood : ∀ᵐ ω ∂P, Continuous (path Z ω) ∧ ¬ BddAbove (ancFree (path Z ω)) :=
    hZ.cont.and (ae_unbounded_ancFree hσ hZ)
  have hle : ∀ t : ℝ≥0, ∃ A, MeasurableSet[𝓕 t] A ∧ {ω | next (ancFree (path Z ω)) q ≤ t} =ᵐ[P] A := by
    intro t
    have e : {ω | next (ancFree (path Z ω)) q ≤ t} =ᵐ[P] {ω | (ancFree (path Z ω) ∩ Icc q t).Nonempty} := by
      filter_upwards [hgood] with ω h
      exact propext (next_le_iff h.1 h.2 q t)
    rcases le_or_gt q t with hqt | hqt
    · obtain ⟨A, hA, hE⟩ := observed_ancFree hZ h𝓕 q t hqt
      exact ⟨A, hA, e.trans hE⟩
    · refine ⟨∅, @MeasurableSet.empty Ω (𝓕 t), e.trans ?_⟩
      have : {ω | (ancFree (path Z ω) ∩ Icc q t).Nonempty} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω h => ?_
        obtain ⟨x, -, hx⟩ := h
        exact not_le.2 hqt (hx.1.trans hx.2)
      rw [this]
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  choose A hA hE using fun n => hle (d n)
  set S : Ω → ℝ≥0 := fun ω => (⨅ n, if ω ∈ A n then (d n : ℝ≥0∞) else ⊤).toNNReal with hSdef
  have hSm : Measurable S :=
    (Measurable.iInf fun n => Measurable.ite (𝓕.le _ _ (hA n)) measurable_const measurable_const).ennreal_toNNReal
  have hS : ∀ᵐ ω ∂P, S ω = next (ancFree (path Z ω)) q := by
    filter_upwards [ae_all_iff.2 hE] with ω hn
    exact iInf_dense (x := next (ancFree (path Z ω)) q) (p := fun n => ω ∈ A n)
      (fun n hx => (Iff.of_eq (hn n)).1 (le_of_lt hx)) (fun n hx => (Iff.of_eq (hn n)).2 hx)
  refine ⟨S, fun t => ?_, hS⟩
  obtain ⟨B, hB, hBE⟩ := hle t
  have : {ω | (S ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | S ω ≤ t} := by
    ext ω
    exact WithTop.coe_le_coe
  change MeasurableSet[𝓕 t] {ω | (S ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
  rw [this]
  refine measurableSet_of_ae h𝓕 (hSm measurableSet_Iic) hB (EventuallyEq.trans ?_ hBE)
  filter_upwards [hS] with ω h
  exact congrArg (fun x => x ≤ t) h

end MoT.Pf.S02_C4
