import MoT.Pf.S19_N19_4
import MoT.Pf.S19_N19_4b
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N6_3Cut
import MoT.Pf.S18_main

/-!
# Node 19.N19.4: the arc in the chart, from the arc at marked points

Text: Section 19, proof of Lemma 19.2 (paper, halves 133-253); reading node N19.4.

`walk_arc_exists_of` gives, at almost every time of a block, the arc in the closed half-plane which starts at the preimage
of the tip, ends at `x_i(u)` and has image the walk up to the merger. Its input on the walks is `MarkedArc`: the same
claim without the start, at the countably many times at which the curve is at the points of one fixed dense sequence.

The passage from the marked points to a typical time is deterministic (`arc_of_marks`). For a marked time `q` close to
the time `t`:
* the walks from `t` and from `q` merge early (`short_merger`): a set of positive length of the walk from `t` is away
  from the curve between the two times, so it is on the walks from `q`, and visits of the other colour, or before the
  merger, have no length;
* hence the two walks have the same merger with the root walk, up to the change of time of their common tail
  (`merger_transfer`), and the arc at `q` gives the arc at `t` away from the start; near the start the walk is in the
  open block, where the chart is inverted.

No chart is assumed injective on the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_4e

open MoT MoT.Sfc IGBlueprint.Lib MoT.Pf.S19_N19_4
open MoT.S19 (BlockChart axisSet axisEnd chartSide)

attribute [local instance] sphMetric sph_secondCountable

/-! ### Curves which stay at no point -/

/-- The curve is constant on no interval of its time. -/
def Light (A : Curve) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ x : Sph, ¬ ∀ r ∈ Ioo a b, A.run r = x

theorem light_walk {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) {t : ℝ} (ht : t ∈ S)
    (i : Side) : Light (walk (γ ^ 2) c t i) := by
  intro a b ha hab hb x hx
  set A := walk (γ ^ 2) c t i with hA
  have hpos : 0 < wallLen γ h A (Ioo a b) := (hG.common t ht i).2.2.1 a b ha hab hb
  refine hpos.ne' (measure_mono_null (fun r hr => ?_) (hG.simple t ht i))
  have hr1 : r ∈ unitInterval := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  obtain ⟨r', hr', hne⟩ : ∃ r' ∈ Ioo a b, r' ≠ r := by
    refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩, fun h => ?_⟩
    linarith [hr.1]
  have hr'1 : r' ∈ unitInterval := ⟨ha.trans hr'.1.le, hr'.2.le.trans hb⟩
  refine ⟨hr1, ?_⟩
  show 1 < (A.times (A.run r)).encard
  exact one_lt_encard_iff.2 ⟨r, r', ⟨hr1, rfl⟩, ⟨hr'1, (hx r' hr').trans (hx r hr).symm⟩, hne.symm⟩

/-- **Two curves with a common tail differ on it by a change of time.** -/
theorem tail_change {A C : Curve} {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (lA : Light A)
    (lC : Light C) (h : A.part x 1 = C.part y 1) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ Continuous φ ∧ φ x = y ∧ φ 1 = 1 ∧ (∀ a ∈ Icc x 1, A.run a = C.run (φ a)) ∧
      ∀ a ∈ Ico x 1, φ a ∈ Ico y 1 ∧ A.part a 1 = C.part (φ a) 1 := by
  have hdx : 0 < 1 - x := sub_pos.2 hx.2
  have hdy : 0 < 1 - y := sub_pos.2 hy.2
  let g : RawCurve := ⟨fun v => A.run (x + (1 - x) * v), (continuous_run' A).comp (by fun_prop)⟩
  let k : RawCurve := ⟨fun v => C.run (y + (1 - y) * v), (continuous_run' C).comp (by fun_prop)⟩
  have h1 : A.part x 1 = Curve.ofRaw g := ofFun_eq g fun _ => rfl
  have h2 : C.part y 1 = Curve.ofRaw k := ofFun_eq k fun _ => rfl
  have h0 : matchCost g k = 0 := matchCost_eq_zero_of_ofRaw_eq (h1.symm.trans (h.trans h2))
  have klight : ∀ (s t : unitInterval) (p : Sph), s < t → ¬ ∀ r, s < r → r < t → k r = p := by
    intro s t p hst hk
    have hst' : (s : ℝ) < t := hst
    refine lC (y + (1 - y) * s) (y + (1 - y) * t) (by nlinarith [hy.1, s.2.1]) (by nlinarith)
      (by nlinarith [t.2.2]) p fun r hr => ?_
    have hv : (r - y) / (1 - y) ∈ Ioo (s : ℝ) t := by
      constructor
      · rw [lt_div_iff₀ hdy]; nlinarith [hr.1]
      · rw [div_lt_iff₀ hdy]; nlinarith [hr.2]
    have hvI : (r - y) / (1 - y) ∈ unitInterval := ⟨s.2.1.trans hv.1.le, hv.2.le.trans t.2.2⟩
    have := hk ⟨_, hvI⟩ hv.1 hv.2
    change C.run (y + (1 - y) * ((r - y) / (1 - y))) = p at this
    rwa [mul_div_cancel₀ _ hdy.ne', add_sub_cancel] at this
  obtain ⟨κ, κm, κ0, κ1, hκ⟩ := S19_N19_4b.exists_time_change h0 klight
  set v : ℝ → unitInterval := fun a => projIcc 0 1 zero_le_one ((a - x) / (1 - x)) with hv
  set φ : ℝ → ℝ := fun a => y + (1 - y) * κ (v a) with hφ
  have vm : Monotone v := fun a a' haa =>
    monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) hdx.le)
  have vc : Continuous v := continuous_projIcc.comp (by fun_prop)
  have φm : Monotone φ := fun a a' haa => by
    have : (κ (v a) : ℝ) ≤ κ (v a') := κm (vm haa)
    simp only [hφ]; nlinarith
  have φc : Continuous φ := by
    simp only [hφ]
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (κ.continuous.comp vc)))
  have vx : v x = 0 := by
    simp only [hv, sub_self, zero_div]
    exact projIcc_left _
  have v1 : v 1 = 1 := by
    simp only [hv, div_self hdx.ne']
    exact projIcc_right _
  have φx : φ x = y := by simp [hφ, vx, κ0]
  have φ1 : φ 1 = 1 := by simp [hφ, v1, κ1]
  have vcoe : ∀ a ∈ Icc x 1, x + (1 - x) * (v a : ℝ) = a := by
    intro a ha
    have hm : (a - x) / (1 - x) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ha.1]) hdx.le, (div_le_one hdx).2 (by linarith [ha.2])⟩
    simp only [hv, projIcc_of_mem _ hm]
    rw [mul_div_cancel₀ _ hdx.ne', add_sub_cancel]
  have run : ∀ a ∈ Icc x 1, A.run a = C.run (φ a) := by
    intro a ha
    have := hκ (v a)
    change A.run (x + (1 - x) * (v a : ℝ)) = C.run (y + (1 - y) * (κ (v a) : ℝ)) at this
    rwa [vcoe a ha] at this
  refine ⟨φ, φm, φc, φx, φ1, run, fun a ha => ?_⟩
  have haI : a ∈ Icc x 1 := ⟨ha.1, ha.2.le⟩
  have φlt : φ a < 1 := by
    refine lt_of_le_of_ne (φ1 ▸ φm ha.2.le) fun hφa => ?_
    refine lA a 1 (hx.1.trans ha.1) ha.2 le_rfl (C.run 1) fun r hr => ?_
    have hrI : r ∈ Icc x 1 := ⟨ha.1.trans hr.1.le, hr.2.le⟩
    rw [run r hrI]
    congr 1
    exact le_antisymm (φ1 ▸ φm hr.2.le) (hφa ▸ φm hr.1.le)
  refine ⟨⟨φx ▸ φm ha.1, φlt⟩, ?_⟩
  have hda : 0 < 1 - a := sub_pos.2 ha.2
  have hdφ : 0 < 1 - φ a := sub_pos.2 φlt
  have hI : ∀ w : unitInterval, a + (1 - a) * (w : ℝ) ∈ Icc a 1 := fun w =>
    ⟨by nlinarith [w.2.1], by nlinarith [w.2.2]⟩
  have hψI : ∀ w : unitInterval, (φ (a + (1 - a) * w) - φ a) / (1 - φ a) ∈ unitInterval := fun w =>
    ⟨div_nonneg (sub_nonneg.2 (φm (hI w).1)) hdφ.le,
      (div_le_one hdφ).2 (by linarith [φ1 ▸ φm (hI w).2])⟩
  let ψ : unitInterval → unitInterval := fun w => ⟨_, hψI w⟩
  let p : RawCurve := ⟨fun w => A.run (a + (1 - a) * w), (continuous_run' A).comp (by fun_prop)⟩
  let q : RawCurve := ⟨fun w => C.run (φ a + (1 - φ a) * w), (continuous_run' C).comp (by fun_prop)⟩
  have hp : A.part a 1 = Curve.ofRaw p := ofFun_eq p fun _ => rfl
  have hq : C.part (φ a) 1 = Curve.ofRaw q := ofFun_eq q fun _ => rfl
  rw [hp, hq]
  refine N6_3.ofRaw_comp_mono (ψ := ψ) ?_ ?_ ?_ ?_ fun w => ?_
  · exact Continuous.subtype_mk (((φc.comp (by fun_prop)).sub continuous_const).div_const _) _
  · intro w w' hww
    have hww' : (w : ℝ) ≤ w' := hww
    show (φ (a + (1 - a) * w) - φ a) / (1 - φ a) ≤ (φ (a + (1 - a) * w') - φ a) / (1 - φ a)
    exact div_le_div_of_nonneg_right (sub_le_sub_right (φm (by nlinarith)) _) hdφ.le
  · refine Subtype.ext ?_
    show (φ (a + (1 - a) * 0) - φ a) / (1 - φ a) = 0
    rw [mul_zero, add_zero, sub_self, zero_div]
  · refine Subtype.ext ?_
    show (φ (a + (1 - a) * 1) - φ a) / (1 - φ a) = 1
    rw [mul_one, add_sub_cancel, φ1, div_self hdφ.ne']
  · show A.run (a + (1 - a) * w) = C.run (φ a + (1 - φ a) * ((φ (a + (1 - a) * w) - φ a) / (1 - φ a)))
    rw [mul_div_cancel₀ _ hdφ.ne', add_sub_cancel]
    exact run _ ⟨ha.1.trans (hI w).1, (hI w).2⟩

/-- **The mergers with a third curve.** If `B` and `C` have merged before `B` merges with `D`, the mergers of `B` and of
`C` with `D` are at the same time of `D`, and their times on `B` and `C` correspond. -/
theorem merger_transfer {B C D : Curve} {μ m n : ℝ × ℝ} (lC : Light C) (lD : Light D)
    (hμ : IsLeast (B.tailPairs C) μ) (hm : IsLeast (B.tailPairs D) m) (hn : IsLeast (C.tailPairs D) n)
    (hlt : μ.1 < m.1) {φ : ℝ → ℝ} (φc : Continuous φ) (φμ : φ μ.1 = μ.2)
    (hφ : ∀ a ∈ Ico μ.1 1, φ a ∈ Ico μ.2 1 ∧ B.part a 1 = C.part (φ a) 1) : φ m.1 = n.1 ∧ n.2 = m.2 := by
  obtain ⟨⟨hμ1, hμ2, hμt⟩, -⟩ := hμ
  obtain ⟨⟨hm1, hm2, hmt⟩, hmlow⟩ := hm
  obtain ⟨⟨hn1, hn2, hnt⟩, hnlow⟩ := hn
  obtain ⟨hφm, hBm⟩ := hφ m.1 ⟨hlt.le, hm1.2⟩
  have h1 : (φ m.1, m.2) ∈ C.tailPairs D :=
    ⟨⟨hμ2.1.trans_le hφm.1, hφm.2⟩, hm2, hBm.symm.trans hmt⟩
  have h2 : n ≤ (φ m.1, m.2) := hnlow h1
  by_cases hc : n.1 < μ.2
  · obtain ⟨φ0, -, -, -, -, -, h0⟩ := tail_change ⟨hn1.1.le, hn1.2⟩ ⟨hn2.1.le, hn2.2⟩ lC lD hnt
    obtain ⟨hy, hCy⟩ := h0 μ.2 ⟨hc.le, hμ2.2⟩
    have h3 : (μ.1, φ0 μ.2) ∈ B.tailPairs D :=
      ⟨hμ1, ⟨hn2.1.trans_le hy.1, hy.2⟩, hμt.trans hCy⟩
    exact absurd (hmlow h3).1 (not_le.2 hlt)
  · obtain ⟨x, hx, hxn⟩ : n.1 ∈ φ '' Icc μ.1 m.1 :=
      intermediate_value_Icc hlt.le φc.continuousOn ⟨φμ.symm ▸ not_lt.1 hc, h2.1⟩
    obtain ⟨-, hBx⟩ := hφ x ⟨hx.1, hx.2.trans_lt hm1.2⟩
    have h3 : (x, n.2) ∈ B.tailPairs D :=
      ⟨⟨hμ1.1.trans_le hx.1, hx.2.trans_lt hm1.2⟩, hn2, by rw [hBx, hxn]; exact hnt⟩
    have h4 : m ≤ (x, n.2) := hmlow h3
    have h5 : x = m.1 := le_antisymm hx.2 h4.1
    exact ⟨h5 ▸ hxn, le_antisymm h2.2 h4.2⟩

/-! ### The walks from two close times -/

/-- **The walks from two close times merge early.** -/
theorem short_merger {γ : ℝ} {h : PlaneField} {c : Contour} (hc : Continuous c.η) {S : Set ℝ}
    (hG : GoodWalks γ h c S) {t : ℝ} (ht : t ∈ S) (i : Side) {a0 : ℝ} (ha0 : 0 < a0) (ha01 : a0 < 1) :
    ∃ δ > 0, ∀ q ∈ S, |q - t| < δ → q ≠ t →
      ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c q i)).1 < a0 := by
  set B := walk (γ ^ 2) c t i with hB
  set v : Sph := pt (c.η t) with hv
  obtain ⟨r0, hr0, hr0v⟩ : ∃ r0 ∈ Ioo 0 a0, B.run r0 ≠ v := by
    by_contra hcon
    push Not at hcon
    exact light_walk hG ht i 0 a0 le_rfl ha0 ha01.le v hcon
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_compl_singleton.preimage (continuous_run' B)).inter (isOpen_Ioo (a := 0) (b := a0))) r0
    ⟨hr0v, hr0⟩
  set p := r0 - ε / 2 with hp
  set p' := r0 + ε / 2 with hp'
  have hmem : ∀ r ∈ Icc p p', B.run r ≠ v ∧ r ∈ Ioo 0 a0 := by
    intro r hr
    have : r ∈ Metric.ball r0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact ⟨(hball this).1, (hball this).2⟩
  have hpp : p < p' := by linarith
  set K : Set Sph := B.run '' Icc p p' with hK
  have hKc : IsClosed K := (isCompact_Icc.image (continuous_run' B)).isClosed
  have hvK : v ∉ K := by
    rintro ⟨r, hr, hrv⟩
    exact (hmem r hr).1 hrv
  have hη : Continuous fun r => (pt (c.η r) : Sph) := OnePoint.continuous_coe.comp hc
  obtain ⟨δ, hδ, hnear⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage hη) t hvK
  refine ⟨δ, hδ, fun q hq hqt hne => ?_⟩
  set C := walk (γ ^ 2) c q i with hC
  set μ := B.merger C with hμ
  have hmg : IsLeast (B.tailPairs C) μ := hG.merge t ht q hq hne.symm i
  have hμ1 : μ.1 ∈ Ioo (0 : ℝ) 1 := hmg.1.1
  have hpos : 0 < wallLen γ h B (Ioo p p') :=
    (hG.common t ht i).2.2.1 p p' (hmem p ⟨le_rfl, hpp.le⟩).2.1.le hpp
      ((hmem p' ⟨hpp.le, le_rfl⟩).2.2.trans ha01).le
  have hnull : wallLen γ h B ({a ∈ Ioo 0 μ.1 | B.run a ∈ C.trace} ∪
      {a ∈ Ioo 0 1 | B.run a ∈ (walk (γ ^ 2) c q i.opp).trace}) = 0 :=
    measure_union_null (hG.same t ht q hq hne.symm i) (hG.other t ht q hq i)
  obtain ⟨a, ha, han⟩ : ∃ a ∈ Ioo p p', a ∉ {a ∈ Ioo 0 μ.1 | B.run a ∈ C.trace} ∪
      {a ∈ Ioo 0 1 | B.run a ∈ (walk (γ ^ 2) c q i.opp).trace} := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' (measure_mono_null hcon hnull)
  have haI := hmem a (Ioo_subset_Icc_self ha)
  have ha1 : a < 1 := haI.2.2.trans ha01
  have haU : a ∈ unitInterval := ⟨haI.2.1.le, ha1.le⟩
  have hfin : B.run a ≠ pole := by
    intro hpa
    have h1 : a ∈ B.times pole := ⟨haU, hpa⟩
    rw [(hG.ends t ht i).2.2] at h1
    exact ha1.ne h1
  obtain ⟨g, hg⟩ := OnePoint.ne_infty_iff_exists.1 hfin
  have hg' : pt g = B.run a := hg
  have hcut : ∀ r ∈ S, ∀ g : ℂ, g ∈ Sfc.cut c r ↔
      pt g ∈ (walk (γ ^ 2) c r i).trace ∨ pt g ∈ (walk (γ ^ 2) c r i.opp).trace := by
    intro r hr g
    rw [hG.frontier r hr]
    cases i
    · rfl
    · exact Or.comm
  have hgt : g ∈ Sfc.cut c t := (hcut t ht g).2 (Or.inl (hg' ▸ mem_image_of_mem _ haU))
  have hfar : ∀ r ∈ uIcc q t, c.η r ≠ g := by
    intro r hr hrg
    have h1 : r ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      refine lt_of_le_of_lt ?_ hqt
      rw [abs_sub_comm q t, abs_sub_comm r t]
      exact abs_sub_right_of_mem_uIcc hr
    apply hnear h1
    show pt (c.η r) ∈ K
    rw [hrg, hg']
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ha)
  have hgq : g ∈ Sfc.cut c q := by
    obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hgt
    refine ⟨⟨x1, ?_, h1⟩, ⟨x2, ?_, h2⟩⟩
    · show x1 ≤ q
      refine not_lt.1 fun hqx => hfar x1 ?_ h1
      exact Icc_subset_uIcc ⟨hqx.le, hx1⟩
    · show q ≤ x2
      refine not_lt.1 fun hxq => hfar x2 ?_ h2
      exact Icc_subset_uIcc' ⟨hx2, hxq.le⟩
  rcases (hcut q hq g).1 hgq with h1 | h1
  · have h2 : μ.1 ≤ a := by
      refine not_lt.1 fun h3 => han (Or.inl ⟨⟨haI.2.1, h3⟩, hg' ▸ h1⟩)
    exact h2.trans_lt haI.2.2
  · exact absurd (Or.inr ⟨⟨haI.2.1, ha1⟩, hg' ▸ h1⟩) han

/-! ### The arc at a time from the arcs at close times -/

/-- The preimage in the open half-plane of the walk near its start: the chart is inverted on the open block. -/
theorem continuousOn_chart_inv {f : SphereMap} {V : Region} (hf : Extended f half V) {B : ℝ → Sph} {s : Set ℝ}
    (hB : ContinuousOn B s) (hV : ∀ a ∈ s, B a ∈ V) {w : ℝ → Sph} (hw : ∀ a ∈ s, w a ∈ half)
    (hfw : ∀ a ∈ s, f (w a) = B a) : ContinuousOn w s := by
  intro a ha
  refine tendsto_of_unique hf.2 (y := B a) ?_ ?_ fun x hx hfx => ?_
  · exact eventually_nhdsWithin_of_forall fun a' ha' => subset_closure (hw a' ha')
  · refine (hB a ha).congr' ?_
    exact eventually_nhdsWithin_of_forall fun a' ha' => (hfw a' ha').symm
  · exact hf.1.2.2.1.injOn (S19_N19_4b.mem_half_of_mem hf hx (hfx.symm ▸ hV a ha)) (hw a ha)
      (hfx.trans (hfw a ha).symm)

/-- **The arc at a time from the arcs at close times.** The times are `t` and the times `q` of `Q`, which accumulate at
`t`. At each `q` of `Q` the walk has a path over it in the closed half-plane which ends at `R` of the time of the axis at
which the root walk is met; the same then holds at `t`. -/
theorem arc_of_marks {γ : ℝ} {h : PlaneField} {c : Contour} (hc : Continuous c.η) {S : Set ℝ}
    (hG : GoodWalks γ h c S) (h0S : (0 : ℝ) ∈ S) {t : ℝ} (ht : t ∈ S) (ht0 : t ≠ 0) (i : Side)
    {f : SphereMap} {V : Region} (hf : Extended f half V) (htV : pt (c.η t) ∈ V)
    {z : Sph} (hz : z ∈ half) (hfz : f z = pt (c.η t)) {R : ℝ → Sph} {τ : ℝ → ℝ} (τmono : StrictMonoOn τ (Ici 0))
    {X : ℝ} (hX : 0 ≤ X) (hXm : ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c 0 i)).2 = τ X)
    {Q : Set ℝ} (hQ : ∀ δ > 0, ∃ q ∈ Q, |q - t| < δ ∧ q ≠ t ∧ q ≠ 0 ∧ q ∈ S ∧ pt (c.η q) ∈ V)
    (marked : ∀ q ∈ Q, q ∈ S → pt (c.η q) ∈ V →
      ∃ X' : ℝ, 0 ≤ X' ∧ ((walk (γ ^ 2) c q i).merger (walk (γ ^ 2) c 0 i)).2 = τ X' ∧
        ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 ((walk (γ ^ 2) c q i).merger (walk (γ ^ 2) c 0 i)).1) ∧
          (∀ a ∈ Icc 0 ((walk (γ ^ 2) c q i).merger (walk (γ ^ 2) c 0 i)).1,
            g a ∈ closure half ∧ f (g a) = (walk (γ ^ 2) c q i).run a) ∧
          g ((walk (γ ^ 2) c q i).merger (walk (γ ^ 2) c 0 i)).1 = R X') :
    ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c 0 i)).1) ∧
      (∀ a ∈ Icc 0 ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c 0 i)).1,
        G a ∈ closure half ∧ f (G a) = (walk (γ ^ 2) c t i).run a) ∧
      G 0 = z ∧ G ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c 0 i)).1 = R X := by
  set B := walk (γ ^ 2) c t i with hB
  set D := walk (γ ^ 2) c 0 i with hD
  set m := B.merger D with hm
  have hmB : IsLeast (B.tailPairs D) m := hG.merge t ht 0 h0S ht0 i
  have hm1 : m.1 ∈ Ioo (0 : ℝ) 1 := hmB.1.1
  have hVo : IsOpen V := hf.1.2.1.1
  have hinj : InjOn f half := hf.1.2.2.1.injOn
  have uniq : ∀ x ∈ closure half, ∀ y ∈ half, f x = f y → f y ∈ V → x = y := fun x hx y hy e hV =>
    hinj (S19_N19_4b.mem_half_of_mem hf hx (e.symm ▸ hV)) hy e
  -- the walk starts in the open block
  have hB0 : B.run 0 = pt (c.η t) := (hG.ends t ht i).1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hVo.preimage (continuous_run' B)) 0
    (show B.run 0 ∈ V from hB0.symm ▸ htV)
  set a0 : ℝ := min (ε / 2) (m.1 / 2) with ha0def
  have ha0 : 0 < a0 := lt_min (by linarith) (by linarith [hm1.1])
  have ha0m : a0 < m.1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hm1.1])
  have hinV : ∀ a ∈ Icc 0 a0, B.run a ∈ V := by
    intro a ha
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
    exact lt_of_le_of_lt (ha.2.trans (min_le_left _ _)) (by linarith)
  -- a marked time close to `t`
  obtain ⟨δ, hδ, hshort⟩ := short_merger hc hG ht i ha0 (ha0m.trans hm1.2)
  obtain ⟨q, hqQ, hqt, hqne, hq0, hqS, hqV⟩ := hQ δ hδ
  obtain ⟨X', hX', hXm', g, gc, gspec, gend⟩ := marked q hqQ hqS hqV
  set C := walk (γ ^ 2) c q i with hC
  set μ := B.merger C with hμ
  set n := C.merger D with hn
  have hμB : IsLeast (B.tailPairs C) μ := hG.merge t ht q hqS hqne.symm i
  have hnC : IsLeast (C.tailPairs D) n := hG.merge q hqS 0 h0S hq0 i
  have hμa : μ.1 < a0 := hshort q hqS hqt hqne
  have hμ1 : μ.1 ∈ Ioo (0 : ℝ) 1 := hμB.1.1
  have hμ2 : μ.2 ∈ Ioo (0 : ℝ) 1 := hμB.1.2.1
  obtain ⟨φ, φm, φc, φμ, -, φrun, φpart⟩ := tail_change ⟨hμ1.1.le, hμ1.2⟩ ⟨hμ2.1.le, hμ2.2⟩
    (light_walk hG ht i) (light_walk hG hqS i) hμB.1.2.2
  obtain ⟨hφm, hn2⟩ := merger_transfer (light_walk hG hqS i) (light_walk hG h0S i) hμB hmB hnC
    (hμa.trans ha0m) φc φμ φpart
  have hXX : X' = X := by
    refine τmono.injOn hX' hX ?_
    rw [← hXm', ← hXm, hn2]
  have φI : ∀ a ∈ Icc a0 m.1, φ a ∈ Icc 0 n.1 := by
    intro a ha
    refine ⟨?_, ?_⟩
    · have := φm (hμa.le.trans ha.1)
      rw [φμ] at this
      exact hμ2.1.le.trans this
    · exact hφm ▸ φm ha.2
  have gB : ∀ a ∈ Icc a0 m.1, g (φ a) ∈ closure half ∧ f (g (φ a)) = B.run a := by
    intro a ha
    obtain ⟨h1, h2⟩ := gspec _ (φI a ha)
    exact ⟨h1, h2.trans (φrun a ⟨hμa.le.trans ha.1, ha.2.trans hm1.2.le⟩).symm⟩
  -- the preimage near the start
  set w : ℝ → Sph := fun a => Function.invFunOn f half (B.run a) with hw
  have wspec : ∀ a ∈ Icc 0 a0, w a ∈ half ∧ f (w a) = B.run a := by
    intro a ha
    have h1 : ∃ x ∈ half, f x = B.run a := hf.1.2.2.1.surjOn (hinV a ha)
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have wc : ContinuousOn w (Icc 0 a0) :=
    continuousOn_chart_inv hf (continuous_run' B).continuousOn hinV (fun a ha => (wspec a ha).1)
      fun a ha => (wspec a ha).2
  set G : ℝ → Sph := fun a => if a ≤ a0 then w a else g (φ a) with hGdef
  have Gw : EqOn G w (Icc 0 a0) := fun a ha => if_pos ha.2
  have Gg : EqOn G (g ∘ φ) (Icc a0 m.1) := by
    intro a ha
    rcases eq_or_lt_of_le ha.1 with h1 | h1
    · have h2 : a ∈ Icc 0 a0 := ⟨ha0.le.trans ha.1, h1.ge⟩
      rw [Gw h2]
      obtain ⟨h3, h4⟩ := gB a ha
      exact (uniq _ h3 _ (wspec a h2).1 (h4.trans (wspec a h2).2.symm)
        ((wspec a h2).2.symm ▸ hinV a h2)).symm
    · exact if_neg (not_le.2 h1)
  have Gc : ContinuousOn G (Icc 0 m.1) := by
    rw [← Icc_union_Icc_eq_Icc ha0.le ha0m.le]
    refine ContinuousOn.union_of_isClosed (wc.congr Gw) ?_ isClosed_Icc isClosed_Icc
    exact (gc.comp φc.continuousOn fun a ha => φI a ha).congr Gg
  have Gspec : ∀ a ∈ Icc 0 m.1, G a ∈ closure half ∧ f (G a) = B.run a := by
    intro a ha
    rcases le_total a a0 with h1 | h1
    · have h2 : a ∈ Icc 0 a0 := ⟨ha.1, h1⟩
      rw [Gw h2]
      exact ⟨subset_closure (wspec a h2).1, (wspec a h2).2⟩
    · have h2 : a ∈ Icc a0 m.1 := ⟨h1, ha.2⟩
      rw [Gg h2]
      exact gB a h2
  refine ⟨G, Gc, Gspec, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 a0 := ⟨le_rfl, ha0.le⟩
    rw [Gw h0]
    refine uniq _ (subset_closure (wspec 0 h0).1) _ hz ?_ (hfz.symm ▸ htV)
    rw [(wspec 0 h0).2, hB0, hfz]
  · rw [Gg ⟨ha0m.le, le_rfl⟩, Function.comp_apply, hφm, gend, hXX]

/-- The curve which a path in the closed half-plane over the walk draws. -/
theorem curve_of_path {f : SphereMap} (hfc : ContinuousOn f (closure half)) {B : Curve} {m : ℝ} (hm : 0 ≤ m)
    {G : ℝ → Sph} (Gc : ContinuousOn G (Icc 0 m)) (Gspec : ∀ a ∈ Icc 0 m, G a ∈ closure half ∧ f (G a) = B.run a) :
    ∃ α : Curve, α.trace ⊆ closure half ∧ α.start = G 0 ∧ α.finish = G m ∧ α.map f = B.part 0 m := by
  have hmv : ∀ v : unitInterval, m * v ∈ Icc 0 m := fun v =>
    ⟨mul_nonneg hm v.2.1, mul_le_of_le_one_right hm v.2.2⟩
  let p : RawCurve := ⟨fun v => G (m * v), Gc.comp_continuous (by fun_prop) hmv⟩
  refine ⟨Curve.ofRaw p, ?_, ?_, ?_, ?_⟩
  · have h1 : (Curve.ofRaw p).trace = range p := IGBlueprint.Lib.N19_2.trace_ofRaw p
    rw [h1]
    rintro _ ⟨v, rfl⟩
    exact (Gspec _ (hmv v)).1
  · rw [N4_3Rep.start_ofRaw]
    show G (m * ((0 : unitInterval) : ℝ)) = G 0
    rw [show m * ((0 : unitInterval) : ℝ) = 0 by simp]
  · rw [N4_3Rep.finish_ofRaw]
    show G (m * ((1 : unitInterval) : ℝ)) = G m
    rw [show m * ((1 : unitInterval) : ℝ) = m by simp]
  · rw [N17_2Chart.map_ofRaw (p := p) (g := f) (K := closure half) isClosed_closure.isCompact
      (fun v => (Gspec _ (hmv v)).1) hfc]
    let k : RawCurve := ⟨fun v => B.run (m * v), (continuous_run' B).comp (by fun_prop)⟩
    have h2 : B.part 0 m = Curve.ofRaw k := ofFun_eq k fun x => by
      show B.run (m * x) = B.run (0 + (m - 0) * x)
      rw [zero_add, sub_zero]
    rw [h2]
    congr 1
    ext v
    exact (Gspec _ (hmv v)).2

/-! ### Marked times close to a time -/

/-- A time which is the only visit of its point is the limit of the times at which the curve is at the points of a dense
sequence. -/
theorem exists_mark {c : Contour} (hc : c.proper) (hsur : Function.Surjective c.η) {w : ℕ → ℂ} (hw : DenseRange w)
    {t : ℝ} (single : c.η ⁻¹' {c.η t} = {t}) {U : Set ℂ} (hU : IsOpen U) (htU : c.η t ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, |c.through (w n) - t| < δ ∧ c.η (c.through (w n)) ∈ U ∧ c.η (c.through (w n)) ≠ c.η t := by
  have hK : (pt '' Metric.closedBall (c.η t) 1 : Set Sph)ᶜ ∈ 𝓝 pole :=
    (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
      (fun ⟨x, _, hx⟩ => pole_ne_pt x hx)
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 (hc.2.1 hK)
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 (hc.2.2 hK)
  have hin : ∀ r, c.η r ∈ Metric.ball (c.η t) 1 → r ∈ Icc a b := by
    intro r hr
    have h1 : (pt (c.η r) : Sph) ∈ pt '' Metric.closedBall (c.η t) 1 :=
      mem_image_of_mem _ (Metric.ball_subset_closedBall hr)
    refine ⟨?_, ?_⟩
    · by_contra h
      exact ha r (not_le.1 h).le h1
    · by_contra h
      exact hb r (not_le.1 h).le h1
  set E : Set ℝ := Icc a b \ Metric.ball t δ with hE
  have hEc : IsClosed (c.η '' E) := ((isCompact_Icc.diff Metric.isOpen_ball).image hc.1).isClosed
  set O : Set ℂ := U ∩ Metric.ball (c.η t) 1 ∩ (c.η '' E)ᶜ with hO
  have hOo : IsOpen O := (hU.inter Metric.isOpen_ball).inter hEc.isOpen_compl
  have htO : c.η t ∈ O := by
    refine ⟨⟨htU, Metric.mem_ball_self one_pos⟩, fun ⟨r, hr, hrt⟩ => hr.2 ?_⟩
    have h1 : r ∈ c.η ⁻¹' {c.η t} := hrt
    rw [single] at h1
    rw [mem_singleton_iff.1 h1]
    exact Metric.mem_ball_self hδ
  have hO' : (O ∩ {c.η t}ᶜ).Nonempty :=
    Filter.nonempty_of_mem (f := 𝓝[≠] (c.η t)) (inter_mem (mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds htO))
      self_mem_nhdsWithin)
  obtain ⟨n, hn, hnt⟩ := hw.exists_mem_open (hOo.inter isOpen_compl_singleton) hO'
  have hne : (c.η ⁻¹' {w n}).Nonempty := hsur (w n)
  have hbd : BddBelow (c.η ⁻¹' {w n}) :=
    ⟨a, fun r hr => (hin r (by rw [show c.η r = w n from hr]; exact hn.1.2)).1⟩
  have hq : c.η (c.through (w n)) = w n :=
    (isClosed_singleton.preimage hc.1).csInf_mem hne hbd
  refine ⟨n, ?_, hq.symm ▸ hn.1.1, fun h => hnt (mem_singleton_iff.2 (hq.symm.trans h))⟩
  by_contra h
  refine hn.2 ⟨c.through (w n), ⟨hin _ (hq.symm ▸ hn.1.2), fun h1 => h ?_⟩, hq⟩
  rwa [Metric.mem_ball, Real.dist_eq] at h1

/-! ### At almost every time -/

section
variable (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)

/-- `walk_arc` at the times at which the curve is at the points `w n`: a path in the closed half-plane over the walk up
to the merger, from the point of the chart to `x_i(u)`. -/
def MarkedArc (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
      BlockChart (outward η 0 e) V f b → ∀ i : Side, ∀ (n : ℕ) (s : ℝ), e.sign * s = η.through (w n) →
        0 < s → pt (η.η (e.sign * s)) ∈ V →
          ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
            let B := walk (γ ^ 2) η (e.sign * s) i
            let σ := chartSide e i
            let m := (B.merger (walk (γ ^ 2) η 0 i)).1
            ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 m) ∧ (∀ t ∈ Icc 0 m, G t ∈ closure half ∧ f (G t) = B.run t) ∧
              G 0 = z ∧ G m = realPt (σ.sign * axisEnd b u σ)

/-- **The arc in the chart at almost every time**, from the arc at the marked points. -/
theorem walk_arc_exists_of (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hStays : StaysInBlocks γ P h ξ)
    (hPieces : BlocksArePieces γ P h ξ) (hMarks : MarkedCharts γ P h ξ) (hBanks : BankPoints γ P h ξ)
    (hFill : FillingFacts γ P h ξ) (w : ℕ → ℂ) (hw : DenseRange w) (hArc : MarkedArc γ P h ξ w) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
            let B := walk (γ ^ 2) η (e.sign * s) i
            let σ := chartSide e i
            let m := (B.merger (walk (γ ^ 2) η 0 i)).1
            ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 m) ∧ (∀ t ∈ Icc 0 m, G t ∈ closure half ∧ f (G t) = B.run t) ∧
              G 0 = z ∧ G m = realPt (σ.sign * axisEnd b u σ) := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC w (fun _ => 0) 1).1,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs, hStays, hPieces, hMarks, hBanks, hFill, hArc]
    with x hG hq hb1 hst hpc hmk hbk hfl harc
  intro η e V f b hV hb i
  obtain ⟨-, hproper, hsur, -, -, ρ, -, -, hρ⟩ := hq
  have reg : ∀ t e, halfImage η t e = closure (interior (halfImage η t e)) := fun t e => by
    have h1 := hb1.2.2 (ρ.symm t) e
    rwa [hρ, halfImage_retime, ρ.apply_symm_apply] at h1
  set σ := chartSide e i with hσ
  obtain ⟨p, hp, hpU⟩ := hpc e V hV
  obtain ⟨a, ha, hfa⟩ := hmk e p f b hp (hpU ▸ hV) (hpU ▸ hb)
  obtain ⟨τ, τmono, τcont, τrun⟩ := wall_reading hp ha hfa σ
  have hcol : walk (γ ^ 2) η 0 (e.select σ.opp σ) = walk (γ ^ 2) η 0 i := by
    have : e.select σ.opp σ = i := by
      show e.select (e.select i.opp i).opp (e.select i.opp i) = i
      cases e <;> cases i <;> rfl
    rw [this]
  replace τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (walk (γ ^ 2) η 0 i).run (τ r) = f (realPt (σ.sign * r)) :=
    fun r hr => hcol ▸ τrun r hr
  have hgood : ∀ᵐ s : ℝ, GoodWalks γ (h x) η
      (markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s)) := by
    have h1 : ∀ᵐ t : ℝ, GoodWalks γ (h x) η
        (markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hG
    cases e
    · simp only [Side.sign, neg_one_mul]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
    · simpa only [Side.sign, one_mul] using h1
  obtain ⟨hbfin, -, fill0, fill3⟩ := hfl e V f b hV hb
  obtain ⟨y1, y2, hchart⟩ := hb.1
  have hf : Extended f half V := hchart.1
  have hbtr : b.trace = closure half := hb.2.2.2.1
  have hpoleV : pole ∉ V := by
    obtain ⟨z0, -, rfl⟩ := hV
    intro h
    obtain ⟨y, -, hy⟩ := connectedComponentIn_subset _ _ h
    exact pole_ne_pt y hy
  have esq : ∀ q : ℝ, e.sign * (e.sign * q) = q := fun q => by
    cases e <;> simp [Side.sign]
  filter_upwards [hgood] with s hGs
  intro hs hsV u hu z hz hbu hfz B σ'
  set S := markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s) with hS
  have h0S : (0 : ℝ) ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have htS : e.sign * s ∈ S := Or.inr ⟨0, rfl⟩
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign] <;> intro h <;> linarith
  -- the merger of a walk from a time of the block is read on the axis
  have core : ∀ s' : ℝ, 0 < s' → e.sign * s' ∈ S → pt (η.η (e.sign * s')) ∈ V → ∀ u' ∈ unitInterval,
      ∀ z' ∈ half, b.run u' = z' → f z' = pt (η.η (e.sign * s')) →
        0 < axisEnd b u' σ ∧
          ((walk (γ ^ 2) η (e.sign * s') i).merger (walk (γ ^ 2) η 0 i)).2 = τ (axisEnd b u' σ) := by
    intro s' hs' hs'S hs'V u' hu' z' hz' hbu' hfz'
    have h1 := walk_core γ hproper hsur reg hGs h0S e hs' hs'S (hst e) hV hb hbfin i
      (hbk e V f y1 y2 hV hchart σ) (fill0 σ) (fill3 σ) τmono τcont τrun hs'V hu' hz' hbu' hfz' False False.elim
    exact ⟨h1.2.1, h1.2.2.2.1⟩
  obtain ⟨hX, hXm⟩ := core s hs htS hsV u hu z hz hbu hfz
  refine arc_of_marks (R := fun X => realPt (σ.sign * X)) (Q := {q | q ∈ markTimes η w ∧ 0 < e.sign * q})
    hproper.1 hGs h0S htS ht0 i hf hsV hz hfz τmono hX.le hXm (fun δ hδ => ?_) (fun q hq hqS hqV => ?_)
  · -- marked times close to the time
    obtain ⟨n, hnt, hnV, hne⟩ := exists_mark hproper hsur hw (hGs.single _ htS)
      (hf.1.2.1.1.preimage OnePoint.continuous_coe) hsV (lt_min hδ hs)
    have hsign : |e.sign| = 1 := by cases e <;> simp [Side.sign]
    have hpos : 0 < e.sign * η.through (w n) := by
      have h1 : |e.sign * η.through (w n) - s| < s := by
        have h2 : e.sign * η.through (w n) - s = e.sign * (η.through (w n) - e.sign * s) := by
          rw [mul_sub, esq]
        rw [h2, abs_mul, hsign, one_mul]
        exact hnt.trans_le (min_le_right _ _)
      linarith [(abs_lt.1 h1).1]
    have hq0 : η.through (w n) ≠ 0 := fun h => by
      rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    exact ⟨_, ⟨⟨n, rfl⟩, hpos⟩, hnt.trans_le (min_le_left _ _), fun h => hne (congrArg η.η h), hq0,
      Or.inl (Or.inl ⟨n, rfl⟩), hnV⟩
  · obtain ⟨⟨n, hn⟩, hqpos⟩ := hq
    have hqs : e.sign * (e.sign * q) = q := esq q
    obtain ⟨z', hz', hfz'⟩ : ∃ z' ∈ half, f z' = pt (η.η q) := hf.1.2.2.1.surjOn hqV
    obtain ⟨u', hu', hbu'⟩ : z' ∈ b.run '' unitInterval := by
      rw [show b.run '' unitInterval = b.trace from rfl, hbtr]; exact subset_closure hz'
    have hV' : pt (η.η (e.sign * (e.sign * q))) ∈ V := by rw [hqs]; exact hqV
    have hfz'' : f z' = pt (η.η (e.sign * (e.sign * q))) := by rw [hqs]; exact hfz'
    obtain ⟨hX', hXm'⟩ := core (e.sign * q) hqpos (by rw [hqs]; exact hqS) hV' u' hu' z' hz' hbu' hfz''
    obtain ⟨g, gc, gspec, -, gend⟩ := harc e V f b hV hb i n (e.sign * q) (hqs.trans hn.symm) hqpos hV' u' hu' z' hz'
      hbu' hfz''
    rw [hqs] at hXm' gc gspec gend
    exact ⟨_, hX'.le, hXm', g, gc, gspec, gend⟩

/-- `walk_arc` with the arc as a curve. -/
theorem walk_arc_curve_of (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hStays : StaysInBlocks γ P h ξ)
    (hPieces : BlocksArePieces γ P h ξ) (hMarks : MarkedCharts γ P h ξ) (hBanks : BankPoints γ P h ξ)
    (hFill : FillingFacts γ P h ξ) (w : ℕ → ℂ) (hw : DenseRange w) (hArc : MarkedArc γ P h ξ w) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
            let B := walk (γ ^ 2) η (e.sign * s) i
            let σ := chartSide e i
            ∃ α : Curve, α.trace ⊆ closure half ∧ α.start = z ∧ α.finish = realPt (σ.sign * axisEnd b u σ) ∧
              α.map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1 := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [walk_arc_exists_of γ P h ξ hγ hC hStays hPieces hMarks hBanks hFill w hw hArc,
    (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC w (fun _ => 0) 1).1] with x harc hG
  intro η e V f b hV hb i
  obtain ⟨y1, y2, hchart⟩ := hb.1
  have hfc : ContinuousOn f (closure half) := hchart.1.2
  have hgood : ∀ᵐ s : ℝ, GoodWalks γ (h x) η
      (markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s)) := by
    have h1 : ∀ᵐ t : ℝ, GoodWalks γ (h x) η
        (markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hG
    cases e
    · simp only [Side.sign, neg_one_mul]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
    · simpa only [Side.sign, one_mul] using h1
  filter_upwards [harc e V f b hV hb i, hgood] with s hs hGs
  intro h0 hsV u hu z hz hbu hfz B σ
  obtain ⟨G, Gc, Gspec, G0, Gm⟩ := hs h0 hsV u hu z hz hbu hfz
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign] <;> intro h <;> linarith
  have hm := hGs.merge _ (Or.inr ⟨0, rfl⟩) 0 (Or.inl (Or.inr ⟨0, rfl⟩)) ht0 i
  obtain ⟨α, htr, hst, hfin, hmap⟩ := curve_of_path hfc hm.1.1.1.le Gc Gspec
  exact ⟨α, htr, hst.trans G0, hfin.trans Gm, hmap⟩

end

end MoT.Pf.S19_N19_4e
