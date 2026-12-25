import MoT.Num.N23_RayDef
import MoT.Num.N23_4Pieces
import MoT.Pf.S20_N5
import MoT.Pf.S20_N20_4a
import MoT.Pf.S20_N20_4c
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_N5sf
import MoT.S17BRA
import MoT.FullC
import MoT.SfcCone
import MoT.SfcTest

/-! # 23.6, the tree relations of the pair of contents

The content heights and the quantum heights are read on the same frontier rays. At the visit times of a dense set of points
both satisfy the merger formula `min_{[s,u]} = value at s - length on the ray from s up to the merger with the ray from u`,
for the quantum lengths by 20.N20.4 and for the contents by the argument of (eq:treeheight). Both formulas order the minima
by the position of the merger on the ray, so the two tree relations agree. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib

namespace MoT.N23.Rel

open MoT MoT.Sfc MoT.N23 MoT.N23.Piece

/-! ## Two continuous functions with the same order of their minima -/

lemma exists_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {D : Set ℝ} (hD : Dense D)
    (h : ∀ s ∈ D, ∀ u ∈ D, ∀ w ∈ D, sInf (g '' uIcc s u) < sInf (g '' uIcc s w) →
      sInf (f '' uIcc s u) < sInf (f '' uIcc s w)) {x y : ℝ} (hxy : g y < g x) : ∃ z ∈ uIcc x y, f z < f x := by
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have cm : ∀ (k : ℝ → ℝ), Continuous k → ∀ s, Continuous fun w => sInf (k '' uIcc s w) := fun k hk s =>
    (MoT.Pf.S20_N5.cont_min hk).comp (continuous_const.prodMk continuous_id)
  have le_at : ∀ (k : ℝ → ℝ), Continuous k → ∀ s w z, z ∈ uIcc s w → sInf (k '' uIcc s w) ≤ k z :=
    fun k hk s w z hz => csInf_le (isCompact_uIcc.bddBelow_image hk.continuousOn) (mem_image_of_mem k hz)
  have pick : ∀ (a b : ℝ), a ≠ b → ∀ V : Set ℝ, IsOpen V → a ∈ V → ∃ d ∈ D, d ∈ uIoo a b ∧ d ∈ V := by
    intro a b hab V hV haV
    have hcl : a ∈ closure (uIoo a b) := by
      rw [uIoo, closure_Ioo ((min_lt_max.2 hab).ne)]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    have hn : (V ∩ uIoo a b).Nonempty := mem_closure_iff.1 hcl V hV haV
    obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty _ (hV.inter isOpen_Ioo) hn
    exact ⟨d, hdD, hd.2, hd.1⟩
  obtain ⟨r, hr, hgr⟩ : ∃ r > 0, ∀ z, dist z x < r → g x - (g x - g y) / 4 < g z := by
    have := hg.continuousAt.eventually (lt_mem_nhds (show g x - (g x - g y) / 4 < g x by linarith))
    exact Metric.eventually_nhds_iff.1 this
  obtain ⟨s0, hs0D, hs0I, hs0r⟩ := pick x y hne (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hsub : ∀ a ∈ uIcc x y, ∀ b ∈ uIcc x y, uIcc a b ⊆ uIcc x y := fun a ha b hb => uIcc_subset_uIcc ha hb
  have hs0 : s0 ∈ uIcc x y := Ioo_subset_Icc_self hs0I
  -- a time whose minimum from `s0` lies strictly between `g y` and `g x - (g x - g y) / 2`
  obtain ⟨w, hwD, hw1, hw2⟩ : ∃ w ∈ D, g y < sInf (g '' uIcc s0 w) ∧
      sInf (g '' uIcc s0 w) < g x - (g x - g y) / 2 := by
    have h0 : g x - (g x - g y) / 4 < sInf (g '' uIcc s0 s0) := by
      rw [uIcc_self, image_singleton, csInf_singleton]
      exact hgr s0 hs0r
    have h1 : sInf (g '' uIcc s0 y) ≤ g y := le_at g hg s0 y y right_mem_uIcc
    have hmem : g x - 3 * (g x - g y) / 4 ∈
        uIcc (sInf (g '' uIcc s0 s0)) (sInf (g '' uIcc s0 y)) :=
      Icc_subset_uIcc' ⟨by linarith, by linarith⟩
    obtain ⟨v, -, hv⟩ := intermediate_value_uIcc (cm g hg s0).continuousOn hmem
    have hV : IsOpen ((fun w => sInf (g '' uIcc s0 w)) ⁻¹' Ioo (g y) (g x - (g x - g y) / 2)) :=
      isOpen_Ioo.preimage (cm g hg s0)
    obtain ⟨w, hw, hwD⟩ := hD.inter_open_nonempty _ hV
      ⟨v, show sInf (g '' uIcc s0 v) ∈ Ioo _ _ by
        dsimp only at hv
        rw [hv]
        constructor <;> linarith⟩
    exact ⟨w, hwD, hw.1, hw.2⟩
  have hfw : sInf (f '' uIcc s0 w) ≤ f x := by
    by_contra hc
    rw [not_le] at hc
    obtain ⟨s1, hs1D, hs1I, hs1V⟩ := pick x s0 (by
        rintro rfl
        rcases hs0I with ⟨h1, h2⟩
        rcases le_total x y with hxy' | hxy'
        · rw [min_eq_left hxy'] at h1; exact lt_irrefl _ h1
        · rw [max_eq_left hxy'] at h2; exact lt_irrefl _ h2)
      (f ⁻¹' Iio (sInf (f '' uIcc s0 w))) (isOpen_Iio.preimage hf) hc
    have hball : uIcc s0 s1 ⊆ Metric.ball x r := by
      rw [Real.ball_eq_Ioo] at hs0r ⊢
      have hx : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
      have hs1 : s1 ∈ Ioo (x - r) (x + r) :=
        ordConnected_Ioo.uIcc_subset hx hs0r (Ioo_subset_Icc_self hs1I)
      exact ordConnected_Ioo.uIcc_subset hs0r hs1
    have hg1 : g x - (g x - g y) / 4 ≤ sInf (g '' uIcc s0 s1) := by
      refine le_csInf (nonempty_uIcc.image g) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hgr z (hball hz)).le
    have := h s0 hs0D w hwD s1 hs1D (by linarith)
    have h2 := le_at f hf s0 s1 s1 right_mem_uIcc
    have h3 : f s1 < sInf (f '' uIcc s0 w) := hs1V
    linarith
  obtain ⟨u, huD, huI, huV⟩ := pick y s0 (by
      rintro rfl
      rcases hs0I with ⟨h1, h2⟩
      rcases le_total x y with hxy' | hxy'
      · rw [max_eq_right hxy'] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right hxy'] at h1; exact lt_irrefl _ h1)
    (g ⁻¹' Iio (sInf (g '' uIcc s0 w))) (isOpen_Iio.preimage hg) hw1
  have hu : u ∈ uIcc x y := hsub y right_mem_uIcc s0 hs0 (Ioo_subset_Icc_self huI)
  have hgu : sInf (g '' uIcc s0 u) < sInf (g '' uIcc s0 w) := (le_at g hg s0 u u right_mem_uIcc).trans_lt huV
  have hfu := h s0 hs0D u huD w hwD hgu
  obtain ⟨z, hz, e⟩ := (isCompact_uIcc (a := s0) (b := u)).exists_sInf_image_eq nonempty_uIcc hf.continuousOn
  exact ⟨z, hsub s0 hs0 u hu hz, by linarith⟩

lemma treeRel_subset {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {D : Set ℝ} (hD : Dense D)
    (h : ∀ s ∈ D, ∀ u ∈ D, ∀ w ∈ D, sInf (g '' uIcc s u) < sInf (g '' uIcc s w) →
      sInf (f '' uIcc s u) < sInf (f '' uIcc s w)) : treeRel f ⊆ treeRel g := by
  rintro ⟨s, t⟩ ⟨he, hm⟩
  dsimp only at he hm
  have key : ∀ u ∈ uIcc s t, g s ≤ g u := fun u hu => by
    by_contra hc
    obtain ⟨z, hz, hlt⟩ := exists_lt hf hg hD h (not_le.1 hc)
    exact absurd (hm z (uIcc_subset_uIcc_left hu hz)) (not_le.2 hlt)
  have key' : ∀ u ∈ uIcc s t, g t ≤ g u := fun u hu => by
    by_contra hc
    obtain ⟨z, hz, hlt⟩ := exists_lt hf hg hD h (not_le.1 hc)
    have hz' : z ∈ uIcc s t := by
      rw [uIcc_comm s t]
      exact uIcc_subset_uIcc_left (by rwa [uIcc_comm t s]) hz
    exact absurd (hm z hz') (not_le.2 (he ▸ hlt))
  exact ⟨le_antisymm (key t right_mem_uIcc) (key' s left_mem_uIcc), key⟩

/-! ## Lengths on a ray -/

lemma split_Ioc (l : Measure ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : l (Icc 0 b) = l (Icc 0 a) + l (Ioc a b) := by
  rw [← Icc_union_Ioc_eq_Icc ha hab, measure_union _ measurableSet_Ioc]
  exact Set.disjoint_left.2 fun x hx hy => absurd hy.1 (not_lt.2 hx.2)

lemma toReal_mono' {l : Measure ℝ} {a b : ℝ} (hab : a ≤ b) (hb : l (Icc 0 b) ≠ ∞) :
    (l (Icc 0 a)).toReal ≤ (l (Icc 0 b)).toReal :=
  ENNReal.toReal_mono hb (measure_mono (Icc_subset_Icc_right hab))

lemma toReal_strict {l : Measure ℝ} (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → 0 < l (Ioc a b)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b < 1) (hb : l (Icc 0 b) ≠ ∞) :
    (l (Icc 0 a)).toReal < (l (Icc 0 b)).toReal := by
  have e := split_Ioc l ha hab.le
  have hfin : l (Icc 0 a) ≠ ∞ ∧ l (Ioc a b) ≠ ∞ := ENNReal.add_ne_top.1 (e ▸ hb)
  rw [e, ENNReal.toReal_add hfin.1 hfin.2]
  have := ENNReal.toReal_pos (hpos a b ha hab hb1).ne' hfin.2
  linarith

lemma le_of_toReal_le {l : Measure ℝ} (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → 0 < l (Ioc a b)) {a b : ℝ}
    (hb : 0 ≤ b) (ha1 : a < 1) (ha : l (Icc 0 a) ≠ ∞) (h : (l (Icc 0 a)).toReal ≤ (l (Icc 0 b)).toReal) : a ≤ b := by
  by_contra hc
  exact absurd h (not_le.2 (toReal_strict hpos hb (not_le.1 hc) ha1 ha))

lemma run_of_part {A B : Curve} {a b : ℝ} (h : A.part a 1 = B.part b 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : A.run a = B.run b := by
  have := congrArg Curve.start h
  rwa [N31_6.start_part, N31_6.start_part] at this

/-- The data at the marked times: the rays `A`, the quantum lengths `v` and heights `Z`, the contents `μ` and heights `G`. -/
structure Rays (d : ℝ) (M : Set ℝ) (A : ℝ → Curve) (v μ : ℝ → Measure ℝ) (Z G : ℝ → ℝ) : Prop where
  dense : Dense M
  Zc : Continuous Z
  Gc : Continuous G
  merge : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → IsLeast ((A s).tailPairs (A t)) ((A s).merger (A t))
  pole : ∀ t ∈ M, (A t).run 1 = IGBlueprint.pole ∧ ∀ x ∈ Ico (0 : ℝ) 1, (A t).run x ≠ IGBlueprint.pole
  atom : ∀ t ∈ M, ∀ a, v t {a} = 0
  pos : ∀ t ∈ M, ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → 0 < v t (Ioc a b)
  fin : ∀ t ∈ M, ∀ b < 1, v t (Icc 0 b) ≠ ∞
  tails : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → ∀ p ∈ (A s).tailPairs (A t),
    v s (Icc ((A s).merger (A t)).1 p.1) = v t (Icc ((A s).merger (A t)).2 p.2)
  height : ∀ s ∈ M, ∀ t ∈ M, s < t →
    (v s (Icc 0 ((A s).merger (A t)).1)).toReal = Z s - sInf (Z '' Icc s t) ∧
      (v t (Icc 0 ((A s).merger (A t)).2)).toReal = Z t - sInf (Z '' Icc s t)
  content : ∀ t ∈ M, IsContentMeasure d (A t) (μ t)
  mfin : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → μ s (Icc 0 ((A s).merger (A t)).1) ≠ ∞
  small : ∀ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ M, ∀ t ∈ M, s ≠ t → |s - x| < δ → |t - x| < δ →
    μ s (Icc 0 ((A s).merger (A t)).1) ≤ ENNReal.ofReal ε
  incr : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → G t - G s =
    (μ t (Icc 0 ((A s).merger (A t)).2)).toReal - (μ s (Icc 0 ((A s).merger (A t)).1)).toReal

namespace Rays

variable {d : ℝ} {M : Set ℝ} {A : ℝ → Curve} {v μ : ℝ → Measure ℝ} {Z G : ℝ → ℝ} (R : Rays d M A v μ Z G)
include R

lemma mpos {t : ℝ} (ht : t ∈ M) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) : 0 < μ t (Ioc a b) :=
  ((R.content t ht).full ((a + b) / 2) b (by linarith) (by linarith) hb).trans_le
    (measure_mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)

lemma mem {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M) (hne : s ≠ t) :
    ((A s).merger (A t)).1 ∈ Ioo (0 : ℝ) 1 ∧ ((A s).merger (A t)).2 ∈ Ioo (0 : ℝ) 1 ∧
      (A s).part ((A s).merger (A t)).1 1 = (A t).part ((A s).merger (A t)).2 1 :=
  (R.merge s hs t ht hne).1

lemma swap {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M) (hne : s ≠ t) : (A t).merger (A s) = ((A s).merger (A t)).swap :=
  MoT.Pf.S20_N5.swap_merger (R.merge s hs t ht hne) (R.merge t ht s hs hne.symm)

/-- Further along a common tail, equal quantum lengths give equal contents. -/
lemma transfer_le {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M) {a b x y : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hab : (A s).part a 1 = (A t).part b 1) (hx : x ∈ Ico a 1) (hy : y ∈ Ico b 1)
    (hxy : (A s).part x 1 = (A t).part y 1)
    (htail : ∀ x' y', x' ∈ Ico a 1 → y' ∈ Ico b 1 → (A s).part x' 1 = (A t).part y' 1 →
      v s (Ioc a x') = v t (Ioc b y')) :
    μ s (Ioc a x) ≤ μ t (Ioc b y) := by
  have hfwd : ∀ p ∈ Ico a 1, ∃ q ∈ Ico b 1, (A s).part p 1 = (A t).part q 1 := fun p hp =>
    MoT.Pf.S20_N20_4.tail_forward hab ha hb hp 
      (fun e => (R.pole s hs).2 p ⟨ha.1.le.trans hp.1, hp.2⟩ (e.trans (R.pole t ht).1))
  have vs : ∀ {t : ℝ}, t ∈ M → ∀ {c p q : ℝ}, 0 ≤ c → c ≤ p → p < 1 → 0 ≤ q → c ≤ q → q < 1 →
      v t (Ioc c p) ≤ v t (Ioc c q) → p ≤ q := by
    intro t ht c p q hc hcp hp1 hq hcq hq1 hle
    by_contra hlt
    rw [not_le] at hlt
    have e : Ioc c p = Ioc c q ∪ Ioc q p := (Ioc_union_Ioc_eq_Ioc hcq hlt.le).symm
    have hfin : v t (Ioc c q) ≠ ∞ :=
      ne_top_of_le_ne_top (R.fin t ht q hq1) (measure_mono fun z hz => ⟨hc.trans hz.1.le, hz.2⟩)
    rw [e, measure_union (Set.disjoint_left.2 fun z hz hz' => absurd hz'.1 (not_lt.2 hz.2)) measurableSet_Ioc] at hle
    have := ENNReal.add_le_add_iff_left hfin |>.1 (hle.trans_eq (add_zero _).symm)
    exact absurd this (not_le.2 (R.pos t ht q p hq hlt hp1))
  have step : ∀ x1 ∈ Ioc a x, μ s (Icc x1 x) ≤ μ t (Ioc b y) := by
    intro x1 hx1
    have hx1' : x1 ∈ Ico a 1 := ⟨hx1.1.le, hx1.2.trans_lt hx.2⟩
    obtain ⟨y1, hy1, e1⟩ := hfwd x1 hx1'
    have h01 : 0 < v s (Ioc a x1) := R.pos s hs a x1 ha.1.le hx1.1 hx1'.2
    have hby1 : b < y1 := by
      refine lt_of_le_of_ne hy1.1 fun hc => ?_
      rw [htail x1 y1 hx1' hy1 e1, ← hc, Ioc_self, measure_empty] at h01
      exact lt_irrefl _ h01
    have hy1y : y1 ≤ y := by
      refine vs ht hb.1.le hy1.1 hy1.2 (hb.1.le.trans hy.1) hy.1 hy.2 ?_
      rw [← htail x1 y1 hx1' hy1 e1, ← htail x y hx hy hxy]
      exact measure_mono (Ioc_subset_Ioc_right hx1.2)
    have himg : (A s).run '' Icc x1 x = (A t).run '' Icc y1 y := by
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        have hp' : p ∈ Ico a 1 := ⟨hx1.1.le.trans hp.1, hp.2.trans_lt hx.2⟩
        obtain ⟨q, hq, e⟩ := hfwd p hp'
        refine ⟨q, ⟨?_, ?_⟩, (run_of_part e ⟨ha.1.le.trans hp'.1, hp'.2.le⟩ ⟨hb.1.le.trans hq.1, hq.2.le⟩).symm⟩
        · refine vs ht hb.1.le hy1.1 hy1.2 (hb.1.le.trans hq.1) hq.1 hq.2 ?_
          rw [← htail x1 y1 hx1' hy1 e1, ← htail p q hp' hq e]
          exact measure_mono (Ioc_subset_Ioc_right hp.1)
        · refine vs ht hb.1.le hq.1 hq.2 (hb.1.le.trans hy.1) hy.1 hy.2 ?_
          rw [← htail p q hp' hq e, ← htail x y hx hy hxy]
          exact measure_mono (Ioc_subset_Ioc_right hp.2)
      · rintro _ ⟨q, hq, rfl⟩
        have hq' : q ∈ Ico b 1 := ⟨hy1.1.trans hq.1, hq.2.trans_lt hy.2⟩
        have hbwd : ∃ p ∈ Ico a 1, (A t).part q 1 = (A s).part p 1 :=
          MoT.Pf.S20_N20_4.tail_forward hab.symm hb ha hq' 
            (fun e => (R.pole t ht).2 q ⟨hb.1.le.trans hq'.1, hq'.2⟩ (e.trans (R.pole s hs).1))
        obtain ⟨p, hp, e⟩ := hbwd
        refine ⟨p, ⟨?_, ?_⟩, run_of_part e.symm ⟨ha.1.le.trans hp.1, hp.2.le⟩ ⟨hb.1.le.trans hq'.1, hq'.2.le⟩⟩
        · refine vs hs ha.1.le hx1.1.le hx1'.2 (ha.1.le.trans hp.1) hp.1 hp.2 ?_
          rw [htail x1 y1 hx1' hy1 e1, htail p q hp hq' e.symm]
          exact measure_mono (Ioc_subset_Ioc_right hq.1)
        · refine vs hs ha.1.le hp.1 hp.2 (ha.1.le.trans hx.1) hx.1 hx.2 ?_
          rw [htail p q hp hq' e.symm, htail x y hx hy hxy]
          exact measure_mono (Ioc_subset_Ioc_right hq.2)
    have h1 := (R.content s hs).content x1 x (ha.1.trans hx1.1) hx1.2 hx.2
    have h2 := (R.content t ht).content y1 y (hb.1.trans hby1) hy1y hy.2
    have earc : arc (A s) x1 x = arc (A t) y1 y := by unfold arc; rw [himg]
    rw [HasContent, earc] at h1
    rw [HasContent] at h2
    rw [tendsto_nhds_unique h1 h2]
    exact measure_mono fun z hz => ⟨hby1.trans_le hz.1, hz.2⟩
  rcases hx.1.eq_or_lt with hax | hax
  · rw [← hax, Ioc_self, measure_empty]; exact zero_le
  have hU : Ioc a x = ⋃ n : ℕ, Icc (a + (x - a) / (n + 1)) x := by
    ext z
    simp only [mem_iUnion, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((x - a) / (z - a))
      refine ⟨n, ?_, h2⟩
      have hz : 0 < z - a := by linarith
      rw [div_lt_iff₀ hz] at hn
      have : (x - a) / (n + 1) ≤ z - a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · rintro ⟨n, h1, h2⟩
      have : 0 < (x - a) / (n + 1) := div_pos (by linarith) (by positivity)
      exact ⟨by linarith, h2⟩
  have hmono : Monotone fun n : ℕ => Icc (a + (x - a) / (n + 1)) x := by
    intro n m hnm
    refine Icc_subset_Icc_left ?_
    have : (x - a) / (m + 1) ≤ (x - a) / (n + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    linarith
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun n => step _ ⟨?_, ?_⟩
  · have : 0 < (x - a) / (n + 1) := div_pos (by linarith) (by positivity)
    linarith
  · have : (x - a) / (n + 1) ≤ x - a := div_le_self (by linarith) (by simp)
    linarith

/-- Contents on the common tail of two rays, read at equal quantum length past the merger. -/
lemma transfer {s t : ℝ} (hs : s ∈ M) (ht : t ∈ M) (hne : s ≠ t) {x : ℝ}
    (hx : x ∈ Ico ((A s).merger (A t)).1 1) :
    ∃ y ∈ Ico ((A s).merger (A t)).2 1,
      v s (Ioc ((A s).merger (A t)).1 x) = v t (Ioc ((A s).merger (A t)).2 y) ∧
        μ s (Ioc ((A s).merger (A t)).1 x) = μ t (Ioc ((A s).merger (A t)).2 y) := by
  obtain ⟨ha, hb, hab⟩ := R.mem hs ht hne
  set a := ((A s).merger (A t)).1 with hadef
  set b := ((A s).merger (A t)).2 with hbdef
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Ico b 1, (A s).part x 1 = (A t).part y 1 :=
    MoT.Pf.S20_N20_4.tail_forward hab ha hb hx 
      (fun e => (R.pole s hs).2 x ⟨ha.1.le.trans hx.1, hx.2⟩ (e.trans (R.pole t ht).1))
  have htail : ∀ x' y', x' ∈ Ico a 1 → y' ∈ Ico b 1 → (A s).part x' 1 = (A t).part y' 1 →
      v s (Ioc a x') = v t (Ioc b y') := by
    intro x' y' hx' hy' e
    have := R.tails s hs t ht hne (x', y') ⟨⟨ha.1.trans_le hx'.1, hx'.2⟩, ⟨hb.1.trans_le hy'.1, hy'.2⟩, e⟩
    rw [measure_congr (Ioc_ae_eq_Icc' (R.atom s hs a)), measure_congr (Ioc_ae_eq_Icc' (R.atom t ht b))]
    exact this
  refine ⟨y, hy, htail x y hx hy hxy, le_antisymm (R.transfer_le hs ht ha hb hab hx hy hxy htail) ?_⟩
  exact R.transfer_le ht hs hb ha hab.symm hy hx hxy.symm fun y' x' hy' hx' e => (htail x' y' hx' hy' e.symm).symm

omit R in
/-- The position of the merger on the ray from `s`, `0` for the ray itself. -/
def pos' (A : ℝ → Curve) (s u : ℝ) : ℝ := if s = u then 0 else ((A s).merger (A u)).1

lemma pos'_mem {s u : ℝ} (hs : s ∈ M) (hu : u ∈ M) : pos' A s u ∈ Ico (0 : ℝ) 1 := by
  unfold pos'
  split_ifs with h
  · exact ⟨le_rfl, one_pos⟩
  · exact ⟨(R.mem hs hu h).1.1.le, (R.mem hs hu h).1.2⟩

lemma v_zero {t : ℝ} (ht : t ∈ M) : (v t (Icc 0 0)).toReal = 0 := by
  rw [Icc_self, R.atom t ht 0, ENNReal.toReal_zero]

lemma μ_zero {t : ℝ} (ht : t ∈ M) : μ t (Icc 0 0) = 0 := by rw [Icc_self, (R.content t ht).diffuse]

lemma Zmin {s u : ℝ} (hs : s ∈ M) (hu : u ∈ M) :
    sInf (Z '' uIcc s u) = Z s - (v s (Icc 0 (pos' A s u))).toReal := by
  unfold pos'
  split_ifs with h
  · subst h
    rw [uIcc_self, image_singleton, csInf_singleton, R.v_zero hs, sub_zero]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [uIcc_of_le hlt.le, (R.height s hs u hu hlt).1]; ring
  · have e := (R.height u hu s hs hlt).2
    rw [R.swap hs hu h] at e
    rw [uIcc_of_ge hlt.le]
    change (v s (Icc 0 ((A s).merger (A u)).1)).toReal = _ at e
    rw [e]; ring

lemma Gmin_lt {s u : ℝ} (hs : s ∈ M) (hu : u ∈ M) (hsu : s < u) :
    sInf (G '' Icc s u) = G s - (μ s (Icc 0 ((A s).merger (A u)).1)).toReal := by
  have hne : s ≠ u := hsu.ne
  obtain ⟨ha, hb, -⟩ := R.mem hs hu hne
  set a := ((A s).merger (A u)).1 with hadef
  set b := ((A s).merger (A u)).2 with hbdef
  have hfa : μ s (Icc 0 a) ≠ ∞ := R.mfin s hs u hu hne
  have hZs := (R.height s hs u hu hsu)
  rw [← hadef, ← hbdef] at hZs
  -- an intermediate ray joins the ray from `s` no later
  have hG1 : ∀ p ∈ M, p ∈ Ioo s u → ((A s).merger (A p)).1 ≤ a := by
    intro p hp hpI
    have hsp : s ≠ p := hpI.1.ne
    have h1 := (R.height s hs p hp hpI.1).1
    have h2 : sInf (Z '' Icc s u) ≤ sInf (Z '' Icc s p) :=
      csInf_le_csInf (isCompact_Icc.bddBelow_image R.Zc.continuousOn) ((nonempty_Icc.2 hpI.1.le).image Z)
        (image_mono (Icc_subset_Icc_right hpI.2.le))
    have ha' := (R.mem hs hp hsp).1
    refine le_of_toReal_le (R.pos s hs) ha.1.le ha'.2 (R.fin s hs _ ha'.2) ?_
    rw [h1, hZs.1]; linarith
  have hlow : ∀ p ∈ Icc s u, G s - (μ s (Icc 0 a)).toReal ≤ G p := by
    have hcl : IsClosed {p | G s - (μ s (Icc 0 a)).toReal ≤ G p} := isClosed_le continuous_const R.Gc
    have hsub : Ioo s u ∩ M ⊆ {p | G s - (μ s (Icc 0 a)).toReal ≤ G p} := by
      rintro p ⟨hpI, hp⟩
      have h1 := R.incr s hs p hp hpI.1.ne
      have h2 := toReal_mono' (hG1 p hp hpI) hfa
      have h3 := ENNReal.toReal_nonneg (a := μ p (Icc 0 ((A s).merger (A p)).2))
      show G s - _ ≤ G p
      linarith
    intro p hp
    refine closure_minimal hsub hcl ?_
    have h1 : closure (Ioo s u) ⊆ closure (Ioo s u ∩ M) :=
      closure_minimal (R.dense.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    exact h1 (by rwa [closure_Ioo hne])
  refine le_antisymm ?_ (le_csInf ((nonempty_Icc.2 hsu.le).image G) (by
    rintro _ ⟨p, hp, rfl⟩; exact hlow p hp))
  -- the value is approached at times near the visit of the merger point
  obtain ⟨x, hx, hxZ⟩ := (isCompact_Icc (a := s) (b := u)).exists_sInf_image_eq (nonempty_Icc.2 hsu.le)
    R.Zc.continuousOn
  have hxs : x ≠ s := by
    intro h
    have := toReal_strict (R.pos s hs) le_rfl ha.1 ha.2 (R.fin s hs a ha.2)
    rw [R.v_zero hs, hZs.1, hxZ, h] at this
    linarith
  have hxu : x ≠ u := by
    intro h
    have := toReal_strict (R.pos u hu) le_rfl hb.1 hb.2 (R.fin u hu b hb.2)
    rw [R.v_zero hu, hZs.2, hxZ, h] at this
    linarith
  have hsx : s < x := lt_of_le_of_ne hx.1 hxs.symm
  have hxu' : x < u := lt_of_le_of_ne hx.2 hxu
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hsm⟩ := R.small x ε hε
  obtain ⟨p, hp, hpI⟩ := R.dense.exists_between (show max s (x - δ) < x from max_lt hsx (by linarith))
  obtain ⟨q, hq, hqI⟩ := R.dense.exists_between (show x < min u (x + δ) from lt_min hxu' (by linarith))
  have hsp : s < p := (le_max_left _ _).trans_lt hpI.1
  have hpu : p < u := hpI.2.trans hxu'
  have hpq : p < q := hpI.2.trans hqI.1
  have hqu : q < u := hqI.2.trans_le (min_le_left _ _)
  have hpx : |p - x| < δ := abs_sub_lt_iff.2
    ⟨by linarith [hpI.2], by linarith [(le_max_right s (x - δ)).trans_lt hpI.1]⟩
  have hqx : |q - x| < δ := abs_sub_lt_iff.2
    ⟨by linarith [hqI.2.trans_le (min_le_right u (x + δ))], by linarith [hqI.1]⟩
  have hsmall := hsm p hp q hq hpq.ne hpx hqx
  obtain ⟨ha', hb', -⟩ := R.mem hs hp hsp.ne
  have hc := (R.mem hp hq hpq.ne).1
  set a' := ((A s).merger (A p)).1 with ha'def
  set b' := ((A s).merger (A p)).2 with hb'def
  set c := ((A p).merger (A q)).1 with hcdef
  have haa : a' ≤ a := hG1 p hp ⟨hsp, hpu⟩
  have h1 := R.height s hs p hp hsp
  rw [← ha'def, ← hb'def] at h1
  have h2 := (R.height p hp q hq hpq).1
  rw [← hcdef] at h2
  have h3 : sInf (Z '' Icc p q) = Z x := by
    refine MoT.Pf.S20_N5.min_eq_at R.Zc ⟨hpI.2.le, hqI.1.le⟩ fun y hy => ?_
    rw [← hxZ]
    exact csInf_le (isCompact_Icc.bddBelow_image R.Zc.continuousOn)
      (mem_image_of_mem Z ⟨hsp.le.trans hy.1, hy.2.trans hqu.le⟩)
  have h4 : Z x ≤ sInf (Z '' Icc s p) := by
    rw [← hxZ]
    exact csInf_le_csInf (isCompact_Icc.bddBelow_image R.Zc.continuousOn) ((nonempty_Icc.2 hsp.le).image Z)
      (image_mono (Icc_subset_Icc_right hpu.le))
  have hbc : b' ≤ c := by
    refine le_of_toReal_le (R.pos p hp) hc.1.le hb'.2 (R.fin p hp b' hb'.2) ?_
    rw [h1.2, h2, h3]; linarith
  obtain ⟨y, hy, hvy, hμy⟩ := R.transfer hs hp hsp.ne (x := a) ⟨haa, ha.2⟩
  rw [← ha'def, ← hb'def] at hvy hμy
  rw [← hb'def] at hy
  have split : ∀ (l : Measure ℝ) {e f : ℝ}, 0 ≤ e → e ≤ f → l (Icc 0 f) ≠ ∞ →
      (l (Icc 0 f)).toReal = (l (Icc 0 e)).toReal + (l (Ioc e f)).toReal := by
    intro l e f he hef hf
    have E := split_Ioc l he hef
    have F := ENNReal.add_ne_top.1 (E ▸ hf)
    rw [E, ENNReal.toReal_add F.1 F.2]
  have hyc : y = c := by
    have e1 := split (v p) hb'.1.le hy.1 (R.fin p hp y hy.2)
    have e2 := split (v s) ha'.1.le haa (R.fin s hs a ha.2)
    have e3 : (v p (Icc 0 y)).toReal = (v p (Icc 0 c)).toReal := by
      rw [e1, ← hvy, h1.2, h2, h3]
      rw [h1.1, hZs.1, hxZ] at e2
      linarith
    exact le_antisymm
      (le_of_toReal_le (R.pos p hp) hc.1.le hy.2 (R.fin p hp y hy.2) e3.le)
      (le_of_toReal_le (R.pos p hp) (hb'.1.le.trans hy.1) hc.2 (R.fin p hp c hc.2) e3.ge)
  have hfc : μ p (Icc 0 c) ≠ ∞ := R.mfin p hp q hq hpq.ne
  have e1 := split (μ p) hb'.1.le hbc hfc
  have e2 := split (μ s) ha'.1.le haa hfa
  rw [← hyc, ← hμy, hyc] at e1
  have hinc := R.incr s hs p hp hsp.ne
  rw [← ha'def, ← hb'def] at hinc
  have hce : (μ p (Icc 0 c)).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hsmall
  have hGp : sInf (G '' Icc s u) ≤ G p :=
    MoT.Pf.S20_N5.min_le_at R.Gc ⟨hsp.le, hpu.le⟩
  linarith

lemma Gmin {s u : ℝ} (hs : s ∈ M) (hu : u ∈ M) :
    sInf (G '' uIcc s u) = G s - (μ s (Icc 0 (pos' A s u))).toReal := by
  unfold pos'
  split_ifs with h
  · subst h
    rw [uIcc_self, image_singleton, csInf_singleton, R.μ_zero hs, ENNReal.toReal_zero, sub_zero]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [uIcc_of_le hlt.le, R.Gmin_lt hs hu hlt]
  · have e := R.Gmin_lt hu hs hlt
    have hinc := R.incr s hs u hu h
    rw [R.swap hs hu h] at e
    rw [uIcc_of_ge hlt.le, e]
    change G u - (μ u (Icc 0 ((A s).merger (A u)).2)).toReal = _
    linarith

/-- The two tree relations agree. -/
theorem treeRel_eq : treeRel G = treeRel Z := by
  have key : ∀ s ∈ M, ∀ u ∈ M, ∀ w ∈ M, (sInf (G '' uIcc s u) < sInf (G '' uIcc s w) ↔
      sInf (Z '' uIcc s u) < sInf (Z '' uIcc s w)) := by
    intro s hs u hu w hw
    have pu := R.pos'_mem hs hu
    have pw := R.pos'_mem hs hw
    have fm : ∀ t ∈ M, μ s (Icc 0 (pos' A s t)) ≠ ∞ := by
      intro t ht
      unfold pos'
      split_ifs with h
      · rw [R.μ_zero hs]; exact ENNReal.zero_ne_top
      · exact R.mfin s hs t ht h
    have iff : ∀ (l : Measure ℝ), (∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → 0 < l (Ioc a b)) →
        (∀ t ∈ M, l (Icc 0 (pos' A s t)) ≠ ∞) →
        ((l (Icc 0 (pos' A s w))).toReal < (l (Icc 0 (pos' A s u))).toReal ↔ pos' A s w < pos' A s u) := by
      intro l hl hf
      constructor
      · intro h
        by_contra hc
        exact absurd h (not_lt.2 (toReal_mono' (not_lt.1 hc) (hf w hw)))
      · intro h
        exact toReal_strict hl pw.1 h pu.2 (hf u hu)
    rw [R.Gmin hs hu, R.Gmin hs hw, R.Zmin hs hu, R.Zmin hs hw, sub_lt_sub_iff_left, sub_lt_sub_iff_left,
      iff (μ s) (R.mpos hs) fm, iff (v s) (R.pos s hs) fun t ht => R.fin s hs _ (R.pos'_mem hs ht).2]
  exact Subset.antisymm
    (treeRel_subset R.Gc R.Zc R.dense fun s hs u hu w hw => (key s hs u hu w hw).2)
    (treeRel_subset R.Zc R.Gc R.dense fun s hs u hu w hw => (key s hs u hu w hw).1)

end Rays

/-! ## The contents on the rays -/

/-- Two content measures of one curve give the same mass to every initial piece. -/
lemma content_unique {d : ℝ} {A : Curve} {m n : Measure ℝ} (hm : IsContentMeasure d A m) (hn : IsContentMeasure d A n)
    (a : ℝ) : m (Icc 0 a) = n (Icc 0 a) := by
  set E : ℕ → Set ℝ := fun k => Icc (1 / (k + 2)) (min a (1 - 1 / (k + 2))) with hE
  have h0 : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 2) := fun k => by positivity
  have hmono : Monotone E := fun k l hkl => by
    have : (1 : ℝ) / (l + 2) ≤ 1 / (k + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 2)
    exact Icc_subset_Icc this (min_le_min le_rfl (by linarith))
  have hU : ⋃ k, E k = Icc 0 a ∩ Ioo 0 1 := by
    ext x
    simp only [hE, mem_iUnion, mem_Icc, le_min_iff, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      have := h0 k
      exact ⟨⟨by linarith, h2⟩, by linarith, by linarith⟩
    · rintro ⟨⟨-, ha⟩, hx0, hx1⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hx0 (sub_pos.2 hx1))
      have : (1 : ℝ) / (k + 2) ≤ 1 / (k + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have h1 := min_le_left x (1 - x)
      have h2 := min_le_right x (1 - x)
      exact ⟨k, by linarith, ha, by linarith⟩
  have hEq : ∀ k, m (E k) = n (E k) := fun k => by
    by_cases hne : 1 / ((k : ℝ) + 2) ≤ min a (1 - 1 / (k + 2))
    · have h1 : min a (1 - 1 / ((k : ℝ) + 2)) < 1 := (min_le_right _ _).trans_lt (by linarith [h0 k])
      exact tendsto_nhds_unique (hm.content _ _ (h0 k) hne h1) (hn.content _ _ (h0 k) hne h1)
    · rw [hE]; dsimp only; rw [Icc_eq_empty hne, measure_empty, measure_empty]
  have key : ∀ l : Measure ℝ, l (Ioo (0 : ℝ) 1)ᶜ = 0 → l (Icc 0 a) = ⨆ k, l (E k) := fun l hl => by
    rw [← hmono.measure_iUnion, hU, measure_inter_conull hl]
  rw [key m hm.supp, key n hn.supp]
  exact iSup_congr hEq

lemma abs_rayNet_le {γ : ℝ} {c : Contour} {s t : ℝ} {i : Side} (h : rayDist γ c s t i ≠ ∞) :
    |rayNet γ c s t i| ≤ (rayDist γ c s t i).toReal := by
  unfold rayNet rayDist at *
  dsimp only at *
  split_ifs at h ⊢ with hAB
  · simp
  have F := ENNReal.add_ne_top.1 h
  rw [ENNReal.toReal_add F.1 F.2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- The mass pair at the times of `S` is the net length, when it is so at the rationals. -/
lemma value_at {γ : ℝ} {c : Contour} {i : Side} {M : Set ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (hS : Small γ c i (range (fun q : ℚ => (q : ℝ)) ∪ M)) (hA : Additive γ c i (range (fun q : ℚ => (q : ℝ)) ∪ M))
    (hQ : ∀ q : ℚ, IsNetMass γ c q i (H q)) {s : ℝ} (hs : s ∈ M) :
    H s = rayNet γ c 0 s i := by
  have h0 : (0 : ℝ) ∈ range (fun q : ℚ => (q : ℝ)) ∪ M := Or.inl ⟨0, Rat.cast_zero⟩
  have hq : ∀ q : ℚ, H q = rayNet γ c 0 q i := by
    intro q
    obtain ⟨mA, mB, cmA, cmB, he, hne⟩ := hQ q
    unfold rayNet
    dsimp only
    split_ifs with hAB
    · exact he hAB
    · have cA : IsContentMeasure (dim γ) (walk (γ ^ 2) c q i) (contentOf γ (walk (γ ^ 2) c q i)) :=
        Classical.epsilon_spec ⟨mA, cmA⟩
      have cB : IsContentMeasure (dim γ) (walk (γ ^ 2) c 0 i) (contentOf γ (walk (γ ^ 2) c 0 i)) :=
        Classical.epsilon_spec ⟨mB, cmB⟩
      rw [(hne hAB).2.2, content_unique cmA cA, content_unique cmB cB]
  have hsS : s ∈ range (fun q : ℚ => (q : ℝ)) ∪ M := Or.inr hs
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, hsm⟩ := hS.2 (|s| + 1) (ε / 2) (by linarith)
  obtain ⟨δ', hδ', hc⟩ := Metric.continuousAt_iff.1 hH.continuousAt (ε / 2) (by linarith : 0 < ε / 2)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + min δ (min δ' 1) by
    have : 0 < min δ (min δ' 1) := lt_min hδ (lt_min hδ' one_pos)
    linarith)
  have hqS : (q : ℝ) ∈ range (fun q : ℚ => (q : ℝ)) ∪ M := Or.inl ⟨q, rfl⟩
  have hqs : |(q : ℝ) - s| < min δ (min δ' 1) := abs_sub_lt_iff.2 ⟨by linarith, by
    have : 0 < min δ (min δ' 1) := lt_min hδ (lt_min hδ' one_pos)
    linarith⟩
  have hq1' : |(q : ℝ) - s| < 1 := hqs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hqT : |(q : ℝ)| ≤ |s| + 1 := by
    have := abs_sub_abs_le_abs_sub (q : ℝ) s
    linarith
  have h1 := hsm q hqS s hsS hqT (le_add_of_nonneg_right zero_le_one) (hqs.trans_le (min_le_left _ _))
  have h2 : |rayNet γ c q s i| ≤ ε / 2 :=
    (abs_rayNet_le (hS.1 q hqS s hsS)).trans (ENNReal.toReal_le_of_le_ofReal (by linarith) h1)
  have h3 : dist (H q) (H s) < ε / 2 := hc (hqs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [hA 0 h0 q hqS s hsS, ← hq q]
  have : H s - (H q + rayNet γ c q s i) = -(H q - H s) - rayNet γ c q s i := by ring
  rw [Real.dist_eq, this]
  rw [Real.dist_eq] at h3
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-! ## One sample -/

lemma treeRel_comp (f : ℝ → ℝ) (τ : ℝ ≃o ℝ) : treeRel (f ∘ τ) = {p | (τ p.1, τ p.2) ∈ treeRel f} := by
  ext ⟨a, b⟩
  have h1 : MapsTo τ (uIcc a b) (uIcc (τ a) (τ b)) := τ.monotone.mapsTo_uIcc
  have h2 : MapsTo τ.symm (uIcc (τ a) (τ b)) (uIcc a b) := by
    have := τ.symm.monotone.mapsTo_uIcc (a := τ a) (b := τ b)
    rwa [τ.symm_apply_apply, τ.symm_apply_apply] at this
  simp only [treeRel, mem_setOf_eq, Function.comp]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h u hu => h _ (h1 hu)⟩
  have := h _ (h2 hu)
  rwa [τ.apply_symm_apply] at this

/-- One sample: the curve `c`, the quantum curve `η` which is `c` in the clock `τ.symm`, and the facts about each. -/
lemma sample {γ : ℝ} {h : PlaneField} {c η : Contour} {τ : ℝ ≃o ℝ} (hc : c.atArea) (hη : η = retime c τ.symm)
    (z : ℕ → ℂ) (i : Side) (H : ℝ → ℝ) (hH : Continuous H)
    (hD : Dense (markTimes η z))
    (hG : GoodWalks γ h η (markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0))
    (hZ : Continuous fun t => coord i (lengthPair γ h η t))
    (h4 : ∀ (n m : ℕ),
      let s := η.through (z n)
      let t := η.through (z m)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η t i
      let Z := lengthPair γ h η
      s < t →
        IsLeast ((fun u => coord i (Z u)) '' Icc s t)
            (coord i (Z s) - (wallLen γ h A (Icc 0 (A.merger B).1)).toReal) ∧
          coord i (Z s) - (wallLen γ h A (Icc 0 (A.merger B).1)).toReal =
            coord i (Z t) - (wallLen γ h B (Icc 0 (A.merger B).2)).toReal)
    (hC : ∀ s ∈ markTimes c z, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (walk (γ ^ 2) c s i) μ)
    (hSm : Small γ c i (range (fun q : ℚ => (q : ℝ)) ∪ markTimes c z))
    (hAd : Additive γ c i (range (fun q : ℚ => (q : ℝ)) ∪ markTimes c z))
    (hQ : ∀ q : ℚ, IsNetMass γ c q i (H q)) :
    treeRel H = {p | (τ p.1, τ p.2) ∈ treeRel (fun u => coord i (lengthPair γ h η u))} := by
  set Z : ℝ → ℝ := fun u => coord i (lengthPair γ h η u) with hZdef
  set M := markTimes η z with hM
  -- the marks in the two clocks
  have hmark : ∀ {s : ℝ}, s ∈ M → τ.symm s ∈ markTimes c z := by
    rintro _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    dsimp only
    rw [hη, MoT.Pf.S18_N5s.through_retime hc]
    exact (τ.symm_apply_apply _).symm
  have hwalk : ∀ s, walk (γ ^ 2) η s i = walk (γ ^ 2) c (τ.symm s) i := fun s => by
    rw [hη, walk_retime (γ ^ 2) hc.2.2 τ.symm]
  have hsub : ∀ {t : ℝ}, t ∈ M → t ∈ M ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0 :=
    fun ht => Or.inl (Or.inl ht)
  have hS : ∀ {s : ℝ}, s ∈ M → τ.symm s ∈ range (fun q : ℚ => (q : ℝ)) ∪ markTimes c z := fun hs => Or.inr (hmark hs)
  set A : ℝ → Curve := fun s => walk (γ ^ 2) η s i with hAdef
  set v : ℝ → Measure ℝ := fun s => wallLen γ h (A s) with hvdef
  set μ : ℝ → Measure ℝ := fun s => contentOf γ (A s) with hμdef
  set G : ℝ → ℝ := fun u => H (τ.symm u) with hGdef
  have hne : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → A s ≠ A t := by
    intro s hs t ht hst hAB
    have e : pt (η.η s) = pt (η.η t) := by
      rw [← (hG.ends s (hsub hs) i).1, ← (hG.ends t (hsub ht) i).1]
      exact congrArg Curve.start hAB
    have : t ∈ η.η ⁻¹' {η.η s} := (MoT.Pf.S20_N5.pt_inj e).symm
    rw [hG.single s (hsub hs)] at this
    exact hst this.symm
  have swp : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → (A t).merger (A s) = ((A s).merger (A t)).swap := fun s hs t ht hst =>
    MoT.Pf.S20_N5.swap_merger (hG.merge s (hsub hs) t (hsub ht) hst i) (hG.merge t (hsub ht) s (hsub hs) hst.symm i)
  have hdist : ∀ s ∈ M, ∀ t ∈ M, s ≠ t →
      μ s (Icc 0 ((A s).merger (A t)).1) ≤ rayDist γ c (τ.symm s) (τ.symm t) i := by
    intro s hs t ht hst
    unfold rayDist
    dsimp only
    rw [← hwalk, ← hwalk, if_neg (hne t ht s hs hst.symm), swp s hs t ht hst]
    exact le_add_self
  have hval : ∀ s ∈ M, G s = rayNet γ c 0 (τ.symm s) i := fun s hs => value_at hH hSm hAd hQ (hmark hs)
  have Rs : Rays (dim γ) M A v μ Z G :=
    { dense := hD
      Zc := hZ
      Gc := hH.comp τ.symm.continuous
      merge := fun s hs t ht hst => hG.merge s (hsub hs) t (hsub ht) hst i
      pole := fun t ht => by
        obtain ⟨-, hf, htimes⟩ := hG.ends t (hsub ht) i
        refine ⟨hf, fun x hx e => ?_⟩
        have : x ∈ (A t).times IGBlueprint.pole := ⟨⟨hx.1, hx.2.le⟩, e⟩
        rw [htimes] at this
        exact hx.2.ne this
      atom := fun t ht => (hG.common t (hsub ht) i).2.1
      pos := fun t ht a b ha hab hb =>
        ((hG.common t (hsub ht) i).2.2.1 a b ha hab hb.le).trans_le (measure_mono Ioo_subset_Ioc_self)
      fin := fun t ht b hb =>
        ne_top_of_le_ne_top ((hG.common t (hsub ht) i).2.2.2.1 b hb).ne (measure_mono Icc_subset_Iic_self)
      tails := fun s hs t ht hst => hG.tails s (hsub hs) t (hsub ht) hst i
      height := by
        rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst
        obtain ⟨hleast, heq⟩ := h4 n m hst
        have e := hleast.csInf_eq
        change sInf (Z '' Icc (η.through (z n)) (η.through (z m))) = _ at e
        refine ⟨?_, ?_⟩
        · simp only [hvdef, hAdef, hZdef] at e ⊢; rw [e]; ring
        · simp only [hvdef, hAdef, hZdef] at e ⊢; rw [e, heq]; ring
      content := fun t ht => by
        have : IsContentMeasure (dim γ) (walk (γ ^ 2) c (τ.symm t) i) (contentOf γ (walk (γ ^ 2) c (τ.symm t) i)) :=
          Classical.epsilon_spec (hC _ (hmark ht))
        rwa [← hwalk] at this
      mfin := fun s hs t ht hst =>
        ne_top_of_le_ne_top (hSm.1 _ (hS hs) _ (hS ht)) (hdist s hs t ht hst)
      small := fun x ε hε => by
        obtain ⟨δ, hδ, hsm⟩ := hSm.2 (|τ.symm x| + 1) ε hε
        obtain ⟨δ', hδ', hτ⟩ := Metric.continuousAt_iff.1 (τ.symm.continuous.continuousAt (x := x))
          (min (δ / 2) 1) (lt_min (by linarith) one_pos)
        refine ⟨δ', hδ', fun s hs t ht hst hsx htx => (hdist s hs t ht hst).trans ?_⟩
        have h1 : |τ.symm s - τ.symm x| < min (δ / 2) 1 := hτ hsx
        have h2 : |τ.symm t - τ.symm x| < min (δ / 2) 1 := hτ htx
        have bd : ∀ y : ℝ, |y - τ.symm x| < min (δ / 2) 1 → |y| ≤ |τ.symm x| + 1 := fun y hy => by
          have := abs_sub_abs_le_abs_sub y (τ.symm x)
          have := min_le_right (δ / 2) 1
          linarith
        refine hsm _ (hS hs) _ (hS ht) (bd _ h1) (bd _ h2) ?_
        have h3 := abs_sub_le (τ.symm s) (τ.symm x) (τ.symm t)
        rw [abs_sub_comm (τ.symm x)] at h3
        have := min_le_left (δ / 2) 1
        linarith
      incr := fun s hs t ht hst => by
        rw [hval s hs, hval t ht, hAd 0 (Or.inl ⟨0, Rat.cast_zero⟩) _ (hS hs) _ (hS ht), add_sub_cancel_left]
        unfold rayNet
        dsimp only
        rw [← hwalk, ← hwalk, if_neg (hne t ht s hs hst.symm), swp s hs t ht hst]
        rfl }
  have e := Rs.treeRel_eq
  have hHG : H = G ∘ τ := by
    funext u
    simp only [hGdef, Function.comp, τ.symm_apply_apply]
  rw [hHG, treeRel_comp, e]

end MoT.N23.Rel

namespace MoT.N23.Piece

open MoT MoT.Sfc MoT.N23 MoT.N23.Rel

/-- **23.6, the tree relations**, from the measurable version of the pair of 23.4, and from the three facts on the rays:
small distances and additivity at the rationals and the visit times of marks, and content measures at these visit times. -/
theorem n23_6_relations (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (H : Contour → ℝ → ℝ × ℝ) (hH : IsMassPair γ H)
    (hmin : ∃ A : Contour → ℝ → ℝ × ℝ, Measurable A ∧ (∀ c, Continuous (A c)) ∧
      (∀ᵐ c ∂Sfc.curveLaw γ, A c = pairA γ c) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
        Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))
    (hsmall : ∀ y : ℕ → ℂ, DenseRange y →
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Small γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c y))
    (hadd : ∀ y : ℕ → ℂ, DenseRange y →
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Additive γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c y))
    (hcontent : ∀ S : Set ℝ, S.Countable → ∀ y : ℕ → ℂ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ S ∪ Sfc.markTimes c y,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      Sfc.treeRel (fun t => Sfc.coord i (H c t)) = Sfc.treeRel (fun t => Sfc.coord i (pairA γ c t)) := by
  obtain ⟨A, -, -, hA, hrel⟩ := hmin
  set z : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hzdef
  have hz : DenseRange z := TopologicalSpace.denseRange_denseSeq ℂ
  set P := (coneField γ (4 - γ ^ 2)).prod (Sfc.curveLaw γ) with hPdef
  have hC : Coupled γ P Prod.fst Prod.snd := MoT.Full.coupled_prod hγ
  have := hC.prob
  have hQ : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ q : ℚ, ∀ i, IsNetMass γ c q i (coord i (H c q)) :=
    ae_all_iff.2 fun q => hH.value q
  have hlaw : ∀ᵐ c ∂Sfc.curveLaw γ, (∀ q : ℚ, ∀ i, IsNetMass γ c q i (coord i (H c q))) ∧
      (∀ i, ∀ s ∈ Sfc.markTimes c z, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ) ∧
      (∀ i, Small γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c z)) ∧
      (∀ i, Additive γ c i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes c z)) ∧ A c = pairA γ c := by
    filter_upwards [hQ, hcontent ∅ countable_empty z, hsmall z hz, hadd z hz, hA] with c h1 h2 h3 h4 h5
    exact ⟨h1, fun i s hs => h2 i s (Or.inr hs), h3, h4, h5⟩
  have hsnd : ∀ᵐ x ∂P, (∀ q : ℚ, ∀ i, IsNetMass γ x.2 q i (coord i (H x.2 q))) ∧
      (∀ i, ∀ s ∈ Sfc.markTimes x.2 z, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) x.2 s i) μ) ∧
      (∀ i, Small γ x.2 i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes x.2 z)) ∧
      (∀ i, Additive γ x.2 i (range (fun q : ℚ => (q : ℝ)) ∪ Sfc.markTimes x.2 z)) ∧ A x.2 = pairA γ x.2 :=
    ae_of_ae_map hC.curve.1 (by rwa [hC.curve.2])
  have hG : ∀ᵐ x ∂P, GoodWalks γ x.1 (quantumCurve γ x.1 x.2)
      (markTimes (quantumCurve γ x.1 x.2) z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0) := by
    have H := (MoT.SkB.lemma18_1 γ hγ P Prod.fst Prod.snd hC z (fun _ => 0) 0).1
    filter_upwards [H] with x hx
    obtain ⟨s, hs⟩ := hx.exists
    rwa [Subsingleton.elim s Fin.elim0] at hs
  have hZ : ∀ᵐ x ∂P, IsPair γ x.1 (quantumCurve γ x.1 x.2) (lengthPair γ x.1 (quantumCurve γ x.1 x.2)) := by
    obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
    exact (H P Prod.fst Prod.snd hC).2.1
  have main : ∀ᵐ x ∂P, ∀ i,
      Sfc.treeRel (fun t => Sfc.coord i (H x.2 t)) = Sfc.treeRel (fun t => Sfc.coord i (pairA γ x.2 t)) := by
    filter_upwards [hsnd, hG, hZ, MoT.Pf.S17_N17_3.quantum_clock γ hγ P Prod.fst Prod.snd hC,
      MoT.Pf.S17_N17_3.ae_coupled hγ hC, MoT.Pf.S20_N20_4c.n20_4 γ hγ P Prod.fst Prod.snd hC z hz,
      hrel _ P Prod.fst Prod.snd hC] with x hx hw hp hclock hcpl h4 hr i
    obtain ⟨hQx, hCx, hSx, hAdx, hAx⟩ := hx
    obtain ⟨hmt, hpr, hsur, -, -, τ, hτ, -, hξ⟩ := hclock
    set c := x.2 with hcdef
    set η := quantumCurve γ x.1 c with hηdef
    have hη : η = retime c τ.symm := by rw [hξ, MoT.S17BR.retime_symm]
    have hD : Dense (markTimes η z) := by
      refine dense_of_exists_between fun a b hab => ?_
      obtain ⟨n, hn⟩ := MoT.Pf.S20_N5.marks_dense _ η hmt hpr hsur z hz a b hab
      exact ⟨_, ⟨n, rfl⟩, hn.1, hn.2⟩
    have hZc : Continuous fun t => coord i (lengthPair γ x.1 η t) := by
      cases i
      · exact continuous_fst.comp hp.1
      · exact continuous_snd.comp hp.1
    have hHc : Continuous fun t => coord i (H c t) := by
      cases i
      · exact continuous_fst.comp (hH.cont c)
      · exact continuous_snd.comp (hH.cont c)
    have key := sample hcpl.2.1 hη z i (fun t => coord i (H c t)) hHc hD hw hZc (fun n k => h4 n k i) (hCx i) (hSx i) (hAdx i)
      (fun q => hQx q i)
    have hqt : ∀ t, quantumTime γ x.1 c t = τ t := fun t => (hτ t).symm
    have e2 : Sfc.treeRel (fun t => Sfc.coord i (pairA γ c t)) = areaRel γ i x.1 c := by
      rw [← hAx]
      exact (hr i).symm
    rw [key, e2]
    unfold areaRel
    simp only [hqt]
    rfl
  have : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  obtain ⟨_, key⟩ := (Measure.ae_ae_of_ae_prod main).exists
  exact key

end MoT.N23.Piece
