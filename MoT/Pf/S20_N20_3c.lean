import MoT.Pf.S19_N5a
import MoT.Pf.S20_N1

/-!
# Node 20.N20.3, the walks at fixed visits

Deterministic facts on the event `GoodWalks γ h c S`: the positions on two common tails move together, a walk which
joins
one of two walks early joins it before the two merge, short arcs have small length, and the Weyl rule on short arcs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_3

open MoT MoT.Sfc MoT.Pf.S19_N5a

variable {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} {i : Side}

/-- The walk of colour `i` at the time `t`. -/
abbrev W (γ : ℝ) (c : Contour) (i : Side) (t : ℝ) : Curve := walk (γ ^ 2) c t i

/-- The position on the walk at `s` where it joins the walk at `t` for good. -/
abbrev mp (γ : ℝ) (c : Contour) (i : Side) (s t : ℝ) : ℝ := ((W γ c i s).merger (W γ c i t)).1

theorem merger_mem (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    (mp γ c i s t, mp γ c i t s) ∈ (W γ c i s).tailPairs (W γ c i t) ∧
      ∀ p ∈ (W γ c i s).tailPairs (W γ c i t), mp γ c i s t ≤ p.1 ∧ mp γ c i t s ≤ p.2 := by
  have hm : IsLeast ((W γ c i s).tailPairs (W γ c i t)) ((W γ c i s).merger (W γ c i t)) := G.merge s hs t ht hst i
  have hm' : IsLeast ((W γ c i t).tailPairs (W γ c i s)) ((W γ c i t).merger (W γ c i s)) :=
    G.merge t ht s hs hst.symm i
  have e := MoT.Pf.S20_N1.merger_swap hm hm'
  have e2 : mp γ c i t s = ((W γ c i s).merger (W γ c i t)).2 := by
    show ((W γ c i t).merger (W γ c i s)).1 = _
    rw [e]
    rfl
  refine ⟨?_, fun p hp => ?_⟩
  · rw [e2]
    exact hm.1
  · rw [e2]
    exact hm.2 hp

theorem mp_snd (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    ((W γ c i s).merger (W γ c i t)).2 = mp γ c i t s := by
  have hm : IsLeast ((W γ c i s).tailPairs (W γ c i t)) ((W γ c i s).merger (W γ c i t)) := G.merge s hs t ht hst i
  have hm' : IsLeast ((W γ c i t).tailPairs (W γ c i s)) ((W γ c i t).merger (W γ c i s)) :=
    G.merge t ht s hs hst.symm i
  show _ = ((W γ c i t).merger (W γ c i s)).1
  rw [MoT.Pf.S20_N1.merger_swap hm hm']
  rfl

/-- Later positions on the second walk have partners on the first. -/
theorem fwdR (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) {p q q' : ℝ}
    (hp : (p, q) ∈ (W γ c i s).tailPairs (W γ c i t)) (hq : q ≤ q') (hq' : q' < 1) :
    ∃ p' ∈ Ico p 1, (p', q') ∈ (W γ c i s).tailPairs (W γ c i t) :=
  tail_later (G.ends s hs i).2.1 (G.ends t ht i).2.2 hp hq hq'

/-- Later positions on the first walk have partners on the second. -/
theorem fwdL (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) {p p' q : ℝ}
    (hp : (p, q) ∈ (W γ c i s).tailPairs (W γ c i t)) (hpp : p ≤ p') (hp' : p' < 1) :
    ∃ q' ∈ Ico q 1, (p', q') ∈ (W γ c i s).tailPairs (W γ c i t) := by
  obtain ⟨q', hq', h'⟩ := fwdR G ht hs (tail_swap hp) hpp hp'
  exact ⟨q', hq', tail_swap h'⟩

theorem len_pos (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < wallLen γ h (W γ c i s) (Ioo a b) := (G.common s hs i).2.2.1 a b ha hab hb

theorem len_lt_top (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) {a : ℝ} (ha : a < 1) :
    wallLen γ h (W γ c i s) (Icc 0 a) < ⊤ :=
  lt_of_le_of_lt (measure_mono Icc_subset_Iic_self) ((G.common s hs i).2.2.2.1 a ha)

/-- Positions on the common tail of two walks are ordered in the same way. -/
theorem tail_strict (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) {p q p' q' : ℝ}
    (hp : (p, q) ∈ (W γ c i s).tailPairs (W γ c i t)) (hp' : (p', q') ∈ (W γ c i s).tailPairs (W γ c i t))
    (hlt : p < p') : q < q' := by
  obtain ⟨-, hmin⟩ := merger_mem (i := i) G hs ht hst
  have h1 : wallLen γ h (W γ c i s) (Icc (mp γ c i s t) p) = wallLen γ h (W γ c i t) (Icc (mp γ c i t s) q) := by
    have := G.tails s hs t ht hst i (p, q) hp
    have e2 : mp γ c i t s = ((W γ c i s).merger (W γ c i t)).2 := by
      have hm : IsLeast ((W γ c i s).tailPairs (W γ c i t)) ((W γ c i s).merger (W γ c i t)) := G.merge s hs t ht hst i
      have hm' : IsLeast ((W γ c i t).tailPairs (W γ c i s)) ((W γ c i t).merger (W γ c i s)) :=
        G.merge t ht s hs hst.symm i
      show ((W γ c i t).merger (W γ c i s)).1 = _
      rw [MoT.Pf.S20_N1.merger_swap hm hm']
      rfl
    rw [e2]
    exact this
  have h2 : wallLen γ h (W γ c i s) (Icc (mp γ c i s t) p') = wallLen γ h (W γ c i t) (Icc (mp γ c i t s) q') := by
    have := G.tails s hs t ht hst i (p', q') hp'
    have e2 : mp γ c i t s = ((W γ c i s).merger (W γ c i t)).2 := by
      have hm : IsLeast ((W γ c i s).tailPairs (W γ c i t)) ((W γ c i s).merger (W γ c i t)) := G.merge s hs t ht hst i
      have hm' : IsLeast ((W γ c i t).tailPairs (W γ c i s)) ((W γ c i t).merger (W γ c i s)) :=
        G.merge t ht s hs hst.symm i
      show ((W γ c i t).merger (W γ c i s)).1 = _
      rw [MoT.Pf.S20_N1.merger_swap hm hm']
      rfl
    rw [e2]
    exact this
  by_contra hcon
  have hle : q' ≤ q := not_lt.1 hcon
  have hm0 : 0 < mp γ c i s t := (merger_mem (i := i) G hs ht hst).1.1.1
  have hmp : mp γ c i s t ≤ p := (hmin _ hp).1
  have hfin : wallLen γ h (W γ c i s) (Icc (mp γ c i s t) p) ≠ ⊤ :=
    ((measure_mono (Icc_subset_Icc_left hm0.le)).trans_lt (len_lt_top G hs hp.1.2)).ne
  have hmono : wallLen γ h (W γ c i t) (Icc (mp γ c i t s) q') ≤ wallLen γ h (W γ c i t) (Icc (mp γ c i t s) q) :=
    measure_mono (Icc_subset_Icc_right hle)
  rw [← h2, ← h1] at hmono
  have hpos := len_pos (i := i) G hs (hm0.le.trans hmp) hlt hp'.1.2.le
  have hd : Disjoint (Icc (mp γ c i s t) p) (Ioo p p') :=
    Set.disjoint_left.2 fun x hx hy => absurd hx.2 (not_le.2 hy.1)
  have hsub : Icc (mp γ c i s t) p ∪ Ioo p p' ⊆ Icc (mp γ c i s t) p' :=
    union_subset (Icc_subset_Icc_right hlt.le) fun x hx => ⟨hmp.trans hx.1.le, hx.2.le⟩
  have := (measure_mono (μ := wallLen γ h (W γ c i s)) hsub).trans hmono
  rw [measure_union hd measurableSet_Ioo] at this
  exact absurd this (not_le.2 (ENNReal.lt_add_right hfin hpos.ne'))

/-- A position on the walk at `u` which joins the walk at `m` of the net length, for a `u` on the side of `s`. -/
theorem side_pos (G : GoodWalks γ h c S) {s t u : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hst : s ≠ t)
    (hside : u = s ∨ mp γ c i s u < mp γ c i s t) :
    ∃ c' ∈ Ioo (0 : ℝ) 1, (c', mp γ c i s t) ∈ (W γ c i u).tailPairs (W γ c i s) := by
  have hm := (merger_mem (i := i) G hs ht hst).1
  rcases eq_or_ne u s with rfl | hus
  · exact ⟨_, hm.1, hm.1, hm.1, rfl⟩
  have hlt := hside.resolve_left hus
  have hmu := (merger_mem (i := i) G hu hs hus).1
  obtain ⟨c', hc', h'⟩ := fwdR G hu hs hmu hlt.le hm.1.2
  exact ⟨c', ⟨hmu.1.1.trans_le hc'.1, hc'.2⟩, h'⟩

/-- A common tail of a walk on the side of `s` with a walk which joins that of `s` at the merger of `s` and `t`,
not before,
does not start before the point where the first one reaches this merger. -/
theorem meet (G : GoodWalks γ h c S) {s t u w : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (hst : s ≠ t)
    (hsu : u = s ∨ mp γ c i s u < mp γ c i s t) (hsw : s ≠ w) (hwm : mp γ c i s w = mp γ c i s t) {c' α β : ℝ}
    (hc' : (c', mp γ c i s t) ∈ (W γ c i u).tailPairs (W γ c i s))
    (hab : (α, β) ∈ (W γ c i u).tailPairs (W γ c i w)) : c' ≤ α := by
  by_contra hcon
  have hα : α < c' := not_le.1 hcon
  have hmin := (merger_mem (i := i) G hs hw hsw).2
  rcases eq_or_ne u s with rfl | hus
  · have h1 := (hmin _ hab).1
    rw [hwm] at h1
    have hc'm : c' ≤ mp γ c i u t := by
      by_contra h2
      have h3 : (c', mp γ c i t u) ∈ (W γ c i u).tailPairs (W γ c i t) :=
        tail_trans hc' (merger_mem (i := i) G hs ht hst).1
      exact lt_irrefl _ (tail_strict G hs ht hst (merger_mem (i := i) G hs ht hst).1 h3 (not_le.1 h2))
    linarith
  have hlt := hsu.resolve_left hus
  have hmu := (merger_mem (i := i) G hu hs hus).1
  have he : mp γ c i u s < c' := tail_strict G hs hu hus.symm (tail_swap hmu) (tail_swap hc') hlt
  have hx : max α (mp γ c i u s) < c' := max_lt hα he
  obtain ⟨w1, -, hw1'⟩ := fwdL G hu hs hmu (le_max_right α _) (hx.trans hc'.1.2)
  have hw1 := tail_strict G hu hs hus hw1' hc' hx
  obtain ⟨y, -, hy⟩ := fwdL G hu hw hab (le_max_left α (mp γ c i u s)) (hx.trans hc'.1.2)
  have h1 := (hmin _ (tail_trans (tail_swap hw1') hy)).1
  rw [hwm] at h1
  exact absurd h1 (not_le.2 hw1)

/-- **The two walks merge where the first one reaches the merger of `s` and `t`.** -/
theorem meet_eq (G : GoodWalks γ h c S) {s t u w : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (hst : s ≠ t)
    (hsu : u = s ∨ mp γ c i s u < mp γ c i s t) (hsw : s ≠ w) (hwm : mp γ c i s w = mp γ c i s t) {c' : ℝ}
    (hc' : (c', mp γ c i s t) ∈ (W γ c i u).tailPairs (W γ c i s)) : u ≠ w ∧ mp γ c i u w = c' := by
  have huw : u ≠ w := by
    rintro rfl
    rcases hsu with h1 | h1
    · exact hsw h1.symm
    · exact h1.ne hwm
  refine ⟨huw, le_antisymm ?_ (meet G hs ht hu hw hst hsu hsw hwm hc' (merger_mem G hu hw huw).1)⟩
  have h2 : (mp γ c i w s, mp γ c i s t) ∈ (W γ c i w).tailPairs (W γ c i s) := by
    have := (merger_mem (i := i) G hw hs hsw.symm).1
    rwa [hwm] at this
  have h1 : (c', mp γ c i w s) ∈ (W γ c i u).tailPairs (W γ c i w) := tail_trans hc' (tail_swap h2)
  exact ((merger_mem G hu hw huw).2 _ h1).1

/-! ### Short arcs -/

/-- A walk leaves every point at once. -/
theorem leaves (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) (y : Sph) {b0 : ℝ} (hb0 : 0 < b0) (hb1 : b0 ≤ 1) :
    ∃ a ∈ Ioo 0 b0, (W γ c i s).run a ≠ y := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo 0 b0 ⊆ {a ∈ unitInterval | (W γ c i s).run a ∈ (W γ c i s).multiple} := by
    intro a ha
    refine ⟨⟨ha.1.le, ha.2.le.trans hb1⟩, ?_⟩
    have hb : a / 2 ∈ Ioo 0 b0 := ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
    show (1 : ℕ∞) < ((W γ c i s).times ((W γ c i s).run a)).encard
    refine one_lt_encard_iff.2 ⟨a, a / 2, ⟨⟨ha.1.le, ha.2.le.trans hb1⟩, rfl⟩,
      ⟨⟨hb.1.le, hb.2.le.trans hb1⟩, (hcon _ hb).trans (hcon a ha).symm⟩, by linarith [ha.1]⟩
  exact (len_pos (i := i) G hs le_rfl hb0 hb1).ne' (measure_mono_null hsub (G.simple s hs i))

/-- Arcs of a walk which lie in sets shrinking to a point stop early. -/
theorem stop_early (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) {ι : Type*} {l : Filter ι} {K : ι → Set Sph} {y : Sph}
    (hK : ∀ O ∈ 𝓝 y, ∀ᶠ j in l, K j ⊆ O) {b0 : ℝ} (hb0 : 0 < b0) :
    ∀ᶠ j in l, ∀ p, (W γ c i s).run '' Icc 0 p ⊆ K j → p < b0 := by
  obtain ⟨a, ha, hne⟩ := leaves (i := i) G hs y (lt_min hb0 one_pos) (min_le_right _ _)
  filter_upwards [hK {(W γ c i s).run a}ᶜ (isOpen_compl_singleton.mem_nhds hne.symm)] with j hj p hp
  by_contra hcon
  have : (W γ c i s).run a ∈ K j :=
    hp ⟨a, ⟨ha.1.le, ha.2.le.trans ((min_le_left _ _).trans (not_lt.1 hcon))⟩, rfl⟩
  exact hj this rfl

/-- The length of a short initial arc is small. -/
theorem len_small (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b0 : ℝ, 0 < b0 ∧ wallLen γ h (W γ c i s) (Icc 0 b0) < ε := by
  set ν := wallLen γ h (W γ c i s) with hν
  have h0 : ν {0} = 0 := (G.common s hs i).2.1 0
  have hlim : Tendsto (fun r => ν (Icc (0 - r) (0 + r))) (𝓝[>] 0) (𝓝 (ν {0})) := by
    have hI : (⋂ r > (0 : ℝ), Icc (0 - r) (0 + r)) = {0} := by
      ext x
      simp only [mem_iInter, mem_Icc, mem_singleton_iff, zero_sub, zero_add]
      refine ⟨fun hx => le_antisymm (le_of_forall_pos_le_add fun r hr => by simpa using (hx r hr).2)
        (le_of_forall_pos_le_add fun r hr => by linarith [(hx r hr).1]), fun hx r hr => ?_⟩
      subst hx
      exact ⟨by linarith, hr.le⟩
    rw [← hI]
    refine tendsto_measure_biInter_gt (fun r _ => measurableSet_Icc.nullMeasurableSet)
      (fun a b _ hab => Icc_subset_Icc (by linarith) (by linarith)) ⟨1 / 2, by norm_num, ?_⟩
    refine ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => ?_) ((G.common s hs i).2.2.2.1 (1 / 2) (by norm_num)))
    exact le_trans hx.2 (by norm_num)
  rw [h0] at hlim
  obtain ⟨r, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hr : (0 : ℝ) < r := h2
  exact ⟨r, hr, lt_of_le_of_lt (measure_mono (Icc_subset_Icc (by linarith) (by linarith))) h1⟩

/-- Arcs in sets shrinking to a point have vanishing length. -/
theorem len_tendsto_zero (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) {ι : Type*} {l : Filter ι} {K : ι → Set Sph}
    {y : Sph} (hK : ∀ O ∈ 𝓝 y, ∀ᶠ j in l, K j ⊆ O) {p : ι → ℝ}
    (hp : ∀ᶠ j in l, (W γ c i s).run '' Icc 0 (p j) ⊆ K j) :
    Tendsto (fun j => (wallLen γ h (W γ c i s) (Icc 0 (p j))).toReal) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨b0, hb0, hlt⟩ := len_small (i := i) G hs (ENNReal.ofReal_pos.2 hε)
  filter_upwards [stop_early (i := i) G hs hK hb0, hp] with j hj hjp
  have hpb := hj _ hjp
  have h1 := lt_of_le_of_lt (measure_mono (Icc_subset_Icc_right hpb.le)) hlt
  rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal h1

/-- The images of intervals which close in on a time close in on the point. -/
theorem shrink (hc : Continuous c.η) {ι : Type*} {l : Filter ι} {u w : ι → ℝ} {τ : ℝ} (hu : Tendsto u l (𝓝 τ))
    (hw : Tendsto w l (𝓝 τ)) : ∀ O ∈ 𝓝 (c.η τ), ∀ᶠ j in l, c.interval (u j) (w j) ⊆ O := by
  intro O hO
  obtain ⟨l1, r1, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.continuousAt.preimage_mem_nhds hO)
  filter_upwards [hu.eventually (Ioo_mem_nhds hmem.1 hmem.2), hw.eventually (Ioo_mem_nhds hmem.1 hmem.2)]
    with j h1 h2
  rintro _ ⟨x, hx, rfl⟩
  exact hsub ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩

theorem shrink_pt (hc : Continuous c.η) {ι : Type*} {l : Filter ι} {u w : ι → ℝ} {τ : ℝ} (hu : Tendsto u l (𝓝 τ))
    (hw : Tendsto w l (𝓝 τ)) : ∀ O ∈ 𝓝 (pt (c.η τ)), ∀ᶠ j in l, pt '' c.interval (u j) (w j) ⊆ O := by
  intro O hO
  have h1 : pt ⁻¹' O ∈ 𝓝 (c.η τ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
  filter_upwards [shrink hc hu hw _ h1] with j hj
  exact image_subset_iff.2 hj

/-- **The Weyl rule on arcs closing in on a point where the change of the field is `1`.** -/
theorem weyl_lim (hc : Continuous c.η) {f : ℂ → ℝ} (hf : smooth f) {ι : Type*}
    {l : Filter ι} {t p u w : ι → ℝ} {τ L : ℝ} (ht : ∀ᶠ j in l, ∃ S, GoodWalks γ h c S ∧ t j ∈ S)
    (hp : ∀ᶠ j in l, p j < 1)
    (harc : ∀ᶠ j in l, (W γ c i (t j)).run '' Icc 0 (p j) ⊆ pt '' c.interval (u j) (w j))
    (hu : Tendsto u l (𝓝 τ)) (hw : Tendsto w l (𝓝 τ)) (hfy : f (c.η τ) = 1)
    (hL : Tendsto (fun j => (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal) l (𝓝 L)) :
    Tendsto (fun j => (wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j))).toReal) l
      (𝓝 (Real.exp (γ / 2) * L)) := by
  have hfc : Continuous f := hf.continuous
  set e := Real.exp (γ / 2) with he
  set E : ℂ → ℝ := fun z => Real.exp (γ / 2 * f z) with hE
  have hEc : Continuous E := Real.continuous_exp.comp (continuous_const.mul hfc)
  have hEy : E (c.η τ) = e := by
    show Real.exp (γ / 2 * f (c.η τ)) = e
    rw [hfy, mul_one]
  have key : ∀ ε > 0, ∀ᶠ j in l,
      |(wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j))).toReal -
          e * (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal| ≤
        ε * (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal := by
    intro ε hε
    have hO : {z | |E z - e| < ε} ∈ 𝓝 (c.η τ) := by
      have h1 := Metric.tendsto_nhds.1 (hEc.tendsto (c.η τ)) ε hε
      rw [hEy] at h1
      exact h1
    filter_upwards [ht, hp, harc, shrink hc hu hw _ hO] with j ⟨S, G, htj⟩ hpj haj hIj
    set ν := wallLen γ h (W γ c i (t j)) with hν
    have hw1 : wallLen γ (h + regular ⊤ f) (W γ c i (t j)) =
        ν.withDensity fun a => ENNReal.ofReal (E (value ((W γ c i (t j)).run a))) :=
      wallLen_eq (G.weyl f hf (t j) htj i)
    have hbound : ∀ a ∈ Icc 0 (p j), |E (value ((W γ c i (t j)).run a)) - e| < ε := by
      intro a ha
      obtain ⟨z, hz, h2⟩ := haj (mem_image_of_mem _ ha)
      rw [← h2]
      exact hIj hz
    have hfin : ν (Icc 0 (p j)) ≠ ⊤ := (len_lt_top G htj hpj).ne
    have hlo : ENNReal.ofReal (e - ε) * ν (Icc 0 (p j)) ≤
        wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j)) := by
      rw [hw1, withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Icc fun a ha => ENNReal.ofReal_le_ofReal ?_
      linarith [(abs_lt.1 (hbound a ha)).1]
    have hhi : wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j)) ≤
        ENNReal.ofReal (e + ε) * ν (Icc 0 (p j)) := by
      rw [hw1, withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Icc fun a ha => ENNReal.ofReal_le_ofReal ?_
      linarith [(abs_lt.1 (hbound a ha)).2]
    have htop : wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j)) ≠ ⊤ :=
      (hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))).ne
    have h3 := ENNReal.toReal_mono htop hlo
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hhi
    rw [ENNReal.toReal_mul] at h3 h4
    rw [ENNReal.toReal_ofReal (by linarith [Real.exp_pos (γ / 2)] : 0 ≤ e + ε)] at h4
    have h5 : (e - ε) * (ν (Icc 0 (p j))).toReal ≤ (ENNReal.ofReal (e - ε)).toReal * (ν (Icc 0 (p j))).toReal :=
      mul_le_mul_of_nonneg_right (by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _) ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> nlinarith
  have hdiff : Tendsto (fun j => (wallLen γ (h + regular ⊤ f) (W γ c i (t j)) (Icc 0 (p j))).toReal -
      e * (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hM : 0 < |L| + 1 := by positivity
    have hbd : ∀ᶠ j in l, (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal < |L| + 1 :=
      hL.eventually (gt_mem_nhds (by linarith [le_abs_self L]))
    filter_upwards [key (ε / (|L| + 1) / 2) (by positivity), hbd] with j h1 h2
    rw [Real.dist_0_eq_abs]
    refine lt_of_le_of_lt h1 ?_
    have h3 : ε / (|L| + 1) / 2 * (wallLen γ h (W γ c i (t j)) (Icc 0 (p j))).toReal ≤
        ε / (|L| + 1) / 2 * (|L| + 1) := mul_le_mul_of_nonneg_left h2.le (by positivity)
    refine lt_of_le_of_lt h3 ?_
    have h4 : ε / (|L| + 1) / 2 * (|L| + 1) = ε / 2 := by
      field_simp
    linarith
  have := hdiff.add (hL.const_mul e)
  simpa using this

end MoT.Pf.S20_N20_3
