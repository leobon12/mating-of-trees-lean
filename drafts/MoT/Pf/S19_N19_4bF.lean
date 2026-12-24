/-
Node 19.N19.4b, step (e), second part: the arc of a wall as a Borel function of the curve of a chart and of the time.

For each index, the arcs which fill the common part of the two lifts form an analytic relation which has one value,
and hence give a measurable function.
-/
import MoT.Pf.S19_N19_4bE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace MoT.Pf.S19_N19_4bF

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin
open MoT.Pf.S19_N19_4bA MoT.Pf.S19_N19_4bC MoT.Pf.S19_N19_4bD MoT.Pf.S19_N19_4bE

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology

/-! ## The arcs -/

/-- `α` is an arc from the tip which fills the common part of the first lift and of the `j`-th translate of the second,
and `G` is its image in the closed half-plane. -/
def Arc (d : Dat) (j : ℤ) (α : AS) (G : RawCurve) : Prop :=
  0 < d.2.2.2.2.im ∧ G 0 = pt d.2.2.2.2 ∧ (∀ s, G (toI s) = unDisc d.2.2.2.2 (Complex.exp (α s))) ∧
  (∀ s, (α s).re ≤ 0) ∧ Function.Injective α ∧
  (∀ M : ℕ, ∃ k : ℕ, ∀ s : Ioc (0 : ℝ) 1, s.1 ≤ 1 / ((k : ℝ) + 1) → (α s).re ≤ -(M : ℝ)) ∧
  (∀ p q : ℚ, (0 : ℝ) ≤ p → p < q → (q : ℝ) ≤ 1 → ∃ s : Ioc (0 : ℝ) 1, (p : ℝ) < s.1 ∧ s.1 < q ∧ (α s).re < 0) ∧
  (∀ k M : ℕ, ∃ m : ℕ, ∀ s : Jt k, (α (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
    ∃ w : Qt m × Qt m, max (dist (d.1 (inc m w.1)) (α (incJ k s)))
      (dist (d.2.1 (inc m w.2) + turn j) (α (incJ k s))) = 0) ∧
  (∀ m M : ℕ, ∃ k : ℕ, ∀ w : Qt m × Qt m,
    (d.1 (inc m w.1) = d.2.1 (inc m w.2) + turn j ∧ (d.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
      ∃ r : Jt k, dist (α (incJ k r)) (d.1 (inc m w.1)) = 0)

lemma arc_image {d : Dat} {j : ℤ} {α : AS} {G : RawCurve} (h : Arc d j α G) :
    range α ∩ left = shiftSet (cov d.1) (cov d.2.1) j := by
  obtain ⟨-, -, -, -, -, -, -, cov1, cov2⟩ := h
  apply Subset.antisymm
  · rintro q ⟨⟨s, rfl⟩, hq⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (neg_pos.2 (show (α s).re < 0 from hq))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt s.2.1
    obtain ⟨m, hm⟩ := cov1 k M
    obtain ⟨w, hw⟩ := hm ⟨s.1, hk.le, s.2.2⟩ (by
      change (α s).re ≤ _
      linarith)
    have e : incJ k ⟨s.1, hk.le, s.2.2⟩ = s := rfl
    rw [e] at hw
    have d1 : dist (d.1 (inc m w.1)) (α s) = 0 :=
      le_antisymm ((le_max_left _ _).trans hw.le) dist_nonneg
    have d2 : dist (d.2.1 (inc m w.2) + turn j) (α s) = 0 :=
      le_antisymm ((le_max_right _ _).trans hw.le) dist_nonneg
    rw [dist_eq_zero] at d1 d2
    exact ⟨⟨⟨_, d1⟩, hq⟩, ⟨_, eq_sub_of_add_eq d2⟩, sub_turn_mem_left j hq⟩
  · rintro q ⟨⟨⟨t, ht⟩, hq⟩, ⟨t', ht'⟩, -⟩
    refine ⟨?_, hq⟩
    obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt (sub_pos.2 t.2.2)
    obtain ⟨k2, hk2⟩ := exists_nat_one_div_lt (sub_pos.2 t'.2.2)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (neg_pos.2 (show q.re < 0 from hq))
    set m := max k1 k2 with hm
    have mt1 : t.1 ∈ Qt m := mem_Qt_of_lt (le_max_left k1 k2) (by linarith)
    have mt2 : t'.1 ∈ Qt m := mem_Qt_of_lt (le_max_right k1 k2) (by linarith)
    obtain ⟨k, hk⟩ := cov2 m M
    have e1 : inc m ⟨t.1, mt1⟩ = t := rfl
    have e2 : inc m ⟨t'.1, mt2⟩ = t' := rfl
    obtain ⟨r, hr⟩ := hk (⟨t.1, mt1⟩, ⟨t'.1, mt2⟩) (by
      simp only [e1, e2, ht, ht', sub_add_cancel, true_and]
      linarith)
    rw [dist_eq_zero] at hr
    exact ⟨_, hr.trans ht⟩

/-- An arc from the tip with the listed properties satisfies `Arc`. -/
theorem arc_of {x : Curve × ℝ} {d : Dat} (hd : Data x d) {j : ℤ} {α : AS} {G : RawCurve}
    (G0 : G 0 = pt d.2.2.2.2) (Gs : ∀ s, G (toI s) = unDisc d.2.2.2.2 (Complex.exp (α s)))
    (re : ∀ s, (α s).re ≤ 0) (inj : Function.Injective α)
    (tip : ∀ M : ℕ, ∃ k : ℕ, ∀ s : Ioc (0 : ℝ) 1, s.1 ≤ 1 / ((k : ℝ) + 1) → (α s).re ≤ -(M : ℝ))
    (dense : ∀ p q : ℚ, (0 : ℝ) ≤ p → p < q → (q : ℝ) ≤ 1 →
      ∃ s : Ioc (0 : ℝ) 1, (p : ℝ) < s.1 ∧ s.1 < q ∧ (α s).re < 0)
    (img : range α ∩ left = shiftSet (cov d.1) (cov d.2.1) j) : Arc d j α G := by
  obtain ⟨-, zim, -, -, -, -, -, l1, l2⟩ := hd
  have far : ∀ (y : YS) (M k₀ m : ℕ), k₀ ≤ m →
      (∀ t : Ico (0 : ℝ) 1, 1 - 1 / ((k₀ : ℝ) + 1) ≤ t.1 → (y t).re ≤ -(M : ℝ)) →
      ∀ t : Ico (0 : ℝ) 1, -(M : ℝ) < (y t).re → t.1 ∈ Qt m := by
    intro y M k₀ m le hy t ht
    exact mem_Qt_of_lt le (lt_of_not_ge fun c => ht.not_ge (hy t c))
  refine ⟨zim, G0, Gs, re, inj, tip, dense, fun k M => ?_, fun m M => ?_⟩
  · have : Nonempty (Jt k) := ⟨⟨1, by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg k), le_rfl⟩⟩
    obtain ⟨s₀, -, smin⟩ := isCompact_univ.exists_isMinOn (f := fun s : Jt k => (α (incJ k s)).re) univ_nonempty
      (by fun_prop : Continuous fun s : Jt k => (α (incJ k s)).re).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (-(α (incJ k s₀)).re)
    obtain ⟨k1, hk1⟩ := l1.2.2.1 N
    obtain ⟨k2, hk2⟩ := l2.2.2.1 N
    refine ⟨max k1 k2, fun s hs => ?_⟩
    have neg : α (incJ k s) ∈ left := by
      have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
      change (α (incJ k s)).re < 0
      linarith
    have big : -(N : ℝ) < (α (incJ k s)).re := by
      have : (α (incJ k s₀)).re ≤ (α (incJ k s)).re := smin (mem_univ s)
      linarith
    have mem : α (incJ k s) ∈ shiftSet (cov d.1) (cov d.2.1) j := img ▸ ⟨mem_range_self _, neg⟩
    obtain ⟨⟨⟨t, ht⟩, -⟩, ⟨t', ht'⟩, -⟩ := mem
    have q1 := far d.1 N k1 _ (le_max_left k1 k2) hk1 t (ht ▸ big)
    have q2 := far d.2.1 N k2 _ (le_max_right k1 k2) hk2 t' (by
      rw [ht', Complex.sub_re, turn_re, sub_zero]
      exact big)
    refine ⟨(⟨t.1, q1⟩, ⟨t'.1, q2⟩), ?_⟩
    have e1 : inc (max k1 k2) ⟨t.1, q1⟩ = t := rfl
    have e2 : inc (max k1 k2) ⟨t'.1, q2⟩ = t' := rfl
    simp only [e1, e2, ht, ht', sub_add_cancel, dist_self, max_self]
  · rcases isEmpty_or_nonempty (Qt m × Qt m) with h | h
    · exact ⟨0, fun w => (h.false w).elim⟩
    obtain ⟨w₀, -, wmin⟩ := isCompact_univ.exists_isMinOn (f := fun w : Qt m × Qt m => (d.1 (inc m w.1)).re)
      univ_nonempty (by fun_prop : Continuous fun w : Qt m × Qt m => (d.1 (inc m w.1)).re).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (-(d.1 (inc m w₀.1)).re)
    obtain ⟨k, hk⟩ := tip N
    refine ⟨k, fun w hw => ?_⟩
    have neg : d.1 (inc m w.1) ∈ left := by
      have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
      change (d.1 (inc m w.1)).re < 0
      linarith [hw.2]
    have mem : d.1 (inc m w.1) ∈ range α ∩ left := by
      rw [img]
      exact ⟨⟨mem_range_self _, neg⟩, ⟨_, eq_sub_of_add_eq hw.1.symm⟩, sub_turn_mem_left j neg⟩
    obtain ⟨⟨s, hs⟩, -⟩ := mem
    have big : -(N : ℝ) < (α s).re := by
      have : (d.1 (inc m w₀.1)).re ≤ (d.1 (inc m w.1)).re := wmin (mem_univ w)
      rw [hs]
      linarith
    have late : 1 / ((k : ℝ) + 1) ≤ s.1 := le_of_not_ge fun c => (hk s c).not_gt big
    exact ⟨⟨s.1, late, s.2.2⟩, by
      rw [dist_eq_zero]
      exact hs⟩

lemma arc_unique {d : Dat} {j : ℤ} {α α' : AS} {G G' : RawCurve} (h : Arc d j α G) (h' : Arc d j α' G') :
    Curve.ofRaw G' = Curve.ofRaw G := by
  classical
  have image := (arc_image h).trans (arc_image h').symm
  let ex : AS → ℝ → ℂ := fun β t => if ht : t ∈ Ioc (0 : ℝ) 1 then β ⟨t, ht⟩ else 0
  have ex_at : ∀ (β : AS) (s : Ioc (0 : ℝ) 1), ex β s = β s := fun β s => dif_pos s.2
  have ex_img : ∀ β : AS, ex β '' Ioc 0 1 = range β := fun β => by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (ex_at β ⟨t, ht⟩).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, ex_at β s⟩
  have props : ∀ (β : AS) (H : RawCurve), Arc d j β H → ContinuousOn (ex β) (Ioc 0 1) ∧ InjOn (ex β) (Ioc 0 1) ∧
      Tendsto (fun s => (ex β s).re) (𝓝[>] 0) atBot ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ex β s ∈ closure (ex β '' Ioc 0 1 ∩ left) := by
    rintro β H ⟨-, -, -, -, inj, tip, dense, -, -⟩
    have cont : ContinuousOn (ex β) (Ioc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact β.continuous.congr fun s => (ex_at β s).symm
    refine ⟨cont, fun s hs t ht e => ?_, ?_, fun s hs => ?_⟩
    · rw [ex_at β ⟨s, hs⟩, ex_at β ⟨t, ht⟩] at e
      exact congrArg Subtype.val (inj e)
    · rw [tendsto_atBot]
      intro B
      obtain ⟨M, hM⟩ := exists_nat_gt (-B)
      obtain ⟨k, hk⟩ := tip M
      have : Ioc (0 : ℝ) (min (1 / ((k : ℝ) + 1)) 1) ∈ 𝓝[>] (0 : ℝ) :=
        Ioc_mem_nhdsGT (lt_min (by positivity) one_pos)
      filter_upwards [this] with t ht
      have t1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      rw [ex_at β ⟨t, t1⟩]
      exact (hk ⟨t, t1⟩ (ht.2.trans (min_le_left _ _))).trans (by linarith)
    · have : (𝓝[Ioc 0 1 ∩ {t | (ex β t).re < 0}] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
        intro ε ε0
        have l : max 0 (s - ε) < s := max_lt hs.1 (by linarith)
        obtain ⟨p, p1, p2⟩ := exists_rat_btwn l
        obtain ⟨q, q1, q2⟩ := exists_rat_btwn p2
        have p0 : (0 : ℝ) ≤ p := (le_max_left _ _).trans p1.le
        obtain ⟨t, t1, t2, t3⟩ := dense p q p0 (by exact_mod_cast q1) (q2.le.trans hs.2)
        refine ⟨t.1, ⟨t.2, ?_⟩, ?_⟩
        · change (ex β t.1).re < 0
          rwa [ex_at]
        · have pe : s - ε < p := (le_max_right _ _).trans_lt p1
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith
      have c : ContinuousWithinAt (ex β) (Ioc 0 1 ∩ {t | (ex β t).re < 0}) s :=
        (cont s hs).mono inter_subset_left
      refine mem_closure_of_tendsto c ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨mem_image_of_mem _ ht.1, ht.2⟩
  obtain ⟨c1, i1, t1, d1⟩ := props α G h
  obtain ⟨c2, i2, t2, d2⟩ := props α' G' h'
  obtain ⟨φ, φc, φm, φimg, φe⟩ := reparam c1 c2 i1 i2 t1 t2 d1 d2 (by rw [ex_img, ex_img, image])
  have φmem : ∀ s ∈ Ioc (0 : ℝ) 1, φ s ∈ Ioc (0 : ℝ) 1 := fun s hs => φimg ▸ mem_image_of_mem φ hs
  set ψ : unitInterval → unitInterval := fun u =>
    if hu : u.1 ∈ Ioc (0 : ℝ) 1 then toI ⟨φ u.1, φmem _ hu⟩ else 0 with hψ
  have pos : ∀ u : unitInterval, u ≠ 0 → u.1 ∈ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨lt_of_le_of_ne u.2.1 fun e => hu (Subtype.ext e.symm), u.2.2⟩
  have ψ0 : ψ 0 = 0 := dif_neg fun c => lt_irrefl _ c.1
  have ψv : ∀ u (hu : u.1 ∈ Ioc (0 : ℝ) 1), (ψ u).1 = φ u.1 := fun u hu => by
    simp only [hψ, dif_pos hu]
    rfl
  have ψm : Monotone ψ := by
    intro u v uv
    by_cases hu : u = 0
    · rw [hu, ψ0]
      exact (ψ v).2.1
    have up := pos u hu
    have vp : v.1 ∈ Ioc (0 : ℝ) 1 := ⟨up.1.trans_le uv, v.2.2⟩
    change (ψ u).1 ≤ (ψ v).1
    rw [ψv u up, ψv v vp]
    exact φm.monotoneOn up vp uv
  have ψ1 : ψ 1 = 1 := by
    have m1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    refine Subtype.ext ?_
    rw [ψv 1 m1]
    change φ 1 = 1
    have : (1 : ℝ) ∈ φ '' Ioc 0 1 := by
      rw [φimg]
      exact m1
    obtain ⟨s, hs, e⟩ := this
    refine le_antisymm (φmem 1 m1).2 ?_
    calc (1 : ℝ) = φ s := e.symm
      _ ≤ φ 1 := φm.monotoneOn hs m1 hs.2
  have ψs : ∀ b : unitInterval, ∃ a, ψ a = b := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, hb ▸ ψ0⟩
    have : b.1 ∈ φ '' Ioc 0 1 := by
      rw [φimg]
      exact pos b hb
    obtain ⟨s, hs, e⟩ := this
    refine ⟨⟨s, hs.1.le, hs.2⟩, Subtype.ext ?_⟩
    rw [ψv _ hs, e]
  have ψc : Continuous ψ := ψm.continuous_of_surjective ψs
  have eq : G' = G.comp ⟨ψ, ψc⟩ := by
    refine ContinuousMap.ext fun u => ?_
    change G' u = G (ψ u)
    by_cases hu : u = 0
    · rw [hu, ψ0, h.2.1, h'.2.1]
    have up := pos u hu
    have e1 : u = toI ⟨u.1, up⟩ := rfl
    have e2 : ψ u = toI ⟨φ u.1, φmem _ up⟩ := Subtype.ext (ψv u up)
    rw [e2]
    conv_lhs => rw [e1]
    rw [h'.2.2.1, h.2.2.1]
    have := φe u.1 up
    rw [ex_at α' ⟨u.1, up⟩, ex_at α ⟨φ u.1, φmem _ up⟩] at this
    rw [this]
  rw [eq]
  exact Quot.sound (IGBlueprint.Lib.N5_2.matchCost_comp_zero G ψc ψm ψ0 ψ1)

lemma measurableSet_arc (j : ℤ) :
    MeasurableSet {p : Dat × AS × RawCurve | Arc p.1 j p.2.1 p.2.2} := by
  have : BorelSpace Sph := ⟨rfl⟩
  have cpt : Continuous pt := OnePoint.continuous_coe
  have mz : Measurable fun p : Dat × AS × RawCurve => p.1.2.2.2.2 := by fun_prop
  have zim : MeasurableSet {p : Dat × AS × RawCurve | 0 < p.1.2.2.2.2.im} :=
    measurableSet_lt measurable_const (Complex.continuous_im.measurable.comp mz)
  have ev : ∀ s : Ioc (0 : ℝ) 1, Continuous fun p : Dat × AS × RawCurve => p.2.1 s := fun s =>
    (continuous_eval_const (F := AS) s).comp (continuous_fst.comp continuous_snd)
  have g0 : MeasurableSet {p : Dat × AS × RawCurve | p.2.2 0 = pt p.1.2.2.2.2} :=
    measurableSet_eqSph ((continuous_eval_const (F := RawCurve) (0 : unitInterval)).measurable.comp
      (measurable_snd.comp measurable_snd)) (cpt.measurable.comp mz)
  have gs : MeasurableSet {p : Dat × AS × RawCurve | ∀ n : ℕ,
      p.2.2 (toI (TopologicalSpace.denseSeq (Ioc (0 : ℝ) 1) n))
        = unDisc p.1.2.2.2.2 (Complex.exp (p.2.1 (TopologicalSpace.denseSeq (Ioc (0 : ℝ) 1) n)))} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eqSph
      ((continuous_eval_const (F := RawCurve) _).measurable.comp (measurable_snd.comp measurable_snd))
      (measurable_unDisc mz (Complex.continuous_exp.measurable.comp (ev _).measurable))
  have reb : MeasurableSet {p : Dat × AS × RawCurve | ∀ s, (p.2.1 s).re ≤ 0} := by
    refine IsClosed.measurableSet ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (Complex.continuous_re.comp (ev s)) continuous_const
  have evJ : ∀ k : ℕ, Continuous fun q : (Dat × AS × RawCurve) × Jt k => q.1.2.1 (incJ k q.2) := fun k =>
    continuous_eval.comp ((by fun_prop : Continuous _).prodMk (by fun_prop))
  have injm : MeasurableSet {p : Dat × AS × RawCurve | Function.Injective p.2.1} := by
    have cl : ∀ k n : ℕ, IsClosed {p : Dat × AS × RawCurve | ∃ q : Jt k × Jt k,
        1 / ((n : ℝ) + 1) ≤ dist q.1.1 q.2.1 ∧ p.2.1 (incJ k q.1) = p.2.1 (incJ k q.2)} := by
      intro k n
      refine isClosed_exists (C := {r : (Dat × AS × RawCurve) × (Jt k × Jt k) |
        1 / ((n : ℝ) + 1) ≤ dist r.2.1.1 r.2.2.1 ∧ r.1.2.1 (incJ k r.2.1) = r.1.2.1 (incJ k r.2.2)}) ?_
      rw [ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_eq
        ((evJ k).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        ((evJ k).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have e : {p : Dat × AS × RawCurve | Function.Injective p.2.1} = ⋂ k : ℕ, ⋂ n : ℕ,
        {p : Dat × AS × RawCurve | ∃ q : Jt k × Jt k,
          1 / ((n : ℝ) + 1) ≤ dist q.1.1 q.2.1 ∧ p.2.1 (incJ k q.1) = p.2.1 (incJ k q.2)}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
      constructor
      · intro inj k n q far e
        have : q.1.1 = q.2.1 := congrArg (fun s : Ioc (0 : ℝ) 1 => s.1) (inj e)
        rw [this, dist_self] at far
        exact absurd far (not_le.2 (by positivity))
      · intro h s t e
        by_contra ne
        have ne' : s.1 ≠ t.1 := fun c => ne (Subtype.ext c)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 ne')
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min s.2.1 t.2.1)
        exact h k n (⟨s.1, hk.le.trans (min_le_left _ _), s.2.2⟩, ⟨t.1, hk.le.trans (min_le_right _ _), t.2.2⟩)
          hn.le e
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun n => (cl k n).measurableSet.compl
  have tip : MeasurableSet {p : Dat × AS × RawCurve | ∀ M : ℕ, ∃ k : ℕ, ∀ s : Ioc (0 : ℝ) 1,
      s.1 ≤ 1 / ((k : ℝ) + 1) → (p.2.1 s).re ≤ -(M : ℝ)} := by
    have cl : ∀ M k : ℕ, IsClosed {p : Dat × AS × RawCurve | ∀ s : Ioc (0 : ℝ) 1,
        s.1 ≤ 1 / ((k : ℝ) + 1) → (p.2.1 s).re ≤ -(M : ℝ)} := fun M k => by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (Complex.continuous_re.comp (ev s)) continuous_const
    have e : {p : Dat × AS × RawCurve | ∀ M : ℕ, ∃ k : ℕ, ∀ s : Ioc (0 : ℝ) 1,
        s.1 ≤ 1 / ((k : ℝ) + 1) → (p.2.1 s).re ≤ -(M : ℝ)} = ⋂ M : ℕ, ⋃ k : ℕ,
        {p : Dat × AS × RawCurve | ∀ s : Ioc (0 : ℝ) 1,
          s.1 ≤ 1 / ((k : ℝ) + 1) → (p.2.1 s).re ≤ -(M : ℝ)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun k => (cl M k).measurableSet
  have dense : MeasurableSet {p : Dat × AS × RawCurve | ∀ a b : ℚ, (0 : ℝ) ≤ a → a < b → (b : ℝ) ≤ 1 →
      ∃ s : Ioc (0 : ℝ) 1, (a : ℝ) < s.1 ∧ s.1 < b ∧ (p.2.1 s).re < 0} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => IsOpen.measurableSet ?_
    simp only [ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun s => isOpen_const.inter (isOpen_const.inter
      (isOpen_lt (Complex.continuous_re.comp (ev s)) continuous_const))
  have c1 : ∀ (m : ℕ) {X : Type} [TopologicalSpace X] (f : X → Dat × AS × RawCurve) (t : X → Qt m),
      Continuous f → Continuous t → Continuous fun x => (f x).1.1 (inc m (t x)) := fun m X _ f t hf ht =>
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp hf)).prodMk ((continuous_inc m).comp ht))
  have c2 : ∀ (m : ℕ) {X : Type} [TopologicalSpace X] (f : X → Dat × AS × RawCurve) (t : X → Qt m),
      Continuous f → Continuous t → Continuous fun x => (f x).1.2.1 (inc m (t x)) := fun m X _ f t hf ht =>
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp hf))).prodMk
      ((continuous_inc m).comp ht))
  have c3 : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] (f : X → Dat × AS × RawCurve) (s : X → Jt k),
      Continuous f → Continuous s → Continuous fun x => (f x).2.1 (incJ k (s x)) := fun k X _ f s hf hs =>
    (evJ k).comp (hf.prodMk hs)
  have cov1 : MeasurableSet {p : Dat × AS × RawCurve | ∀ k M : ℕ, ∃ m : ℕ, ∀ s : Jt k,
      (p.2.1 (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
      ∃ w : Qt m × Qt m, max (dist (p.1.1 (inc m w.1)) (p.2.1 (incJ k s)))
        (dist (p.1.2.1 (inc m w.2) + turn j) (p.2.1 (incJ k s))) = 0} := by
    have one : ∀ k M m : ℕ, MeasurableSet {p : Dat × AS × RawCurve | ∀ s : Jt k,
        (p.2.1 (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
        ∃ w : Qt m × Qt m, max (dist (p.1.1 (inc m w.1)) (p.2.1 (incJ k s)))
          (dist (p.1.2.1 (inc m w.2) + turn j) (p.2.1 (incJ k s))) = 0} := by
      intro k M m
      have f1 : Continuous fun r : ((Dat × AS × RawCurve) × Jt k) × (Qt m × Qt m) => r.1.1 :=
        continuous_fst.comp continuous_fst
      have f2 : Continuous fun r : ((Dat × AS × RawCurve) × Jt k) × (Qt m × Qt m) => r.1.2 :=
        continuous_snd.comp continuous_fst
      have C : IsClosed {p : (Dat × AS × RawCurve) × Jt k |
          (p.1.2.1 (incJ k p.2)).re ≤ -(1 / ((M : ℝ) + 1))} :=
        isClosed_le (Complex.continuous_re.comp (evJ k)) continuous_const
      exact measurableSet_forall_imp (W := Qt m × Qt m) C
        (g := fun r => max (dist (r.1.1.1.1 (inc m r.2.1)) (r.1.1.2.1 (incJ k r.1.2)))
          (dist (r.1.1.1.2.1 (inc m r.2.2) + turn j) (r.1.1.2.1 (incJ k r.1.2))))
        (((c1 m _ _ f1 (continuous_fst.comp continuous_snd)).dist (c3 k _ _ f1 f2)).max
          (((c2 m _ _ f1 (continuous_snd.comp continuous_snd)).add continuous_const).dist (c3 k _ _ f1 f2)))
        fun _ => le_max_of_le_left dist_nonneg
    have e : {p : Dat × AS × RawCurve | ∀ k M : ℕ, ∃ m : ℕ, ∀ s : Jt k,
        (p.2.1 (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
        ∃ w : Qt m × Qt m, max (dist (p.1.1 (inc m w.1)) (p.2.1 (incJ k s)))
          (dist (p.1.2.1 (inc m w.2) + turn j) (p.2.1 (incJ k s))) = 0} = ⋂ k : ℕ, ⋂ M : ℕ, ⋃ m : ℕ,
        {p : Dat × AS × RawCurve | ∀ s : Jt k, (p.2.1 (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
          ∃ w : Qt m × Qt m, max (dist (p.1.1 (inc m w.1)) (p.2.1 (incJ k s)))
            (dist (p.1.2.1 (inc m w.2) + turn j) (p.2.1 (incJ k s))) = 0} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun M => MeasurableSet.iUnion fun m => one k M m
  have cov2 : MeasurableSet {p : Dat × AS × RawCurve | ∀ m M : ℕ, ∃ k : ℕ, ∀ w : Qt m × Qt m,
      (p.1.1 (inc m w.1) = p.1.2.1 (inc m w.2) + turn j ∧
        (p.1.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
      ∃ r : Jt k, dist (p.2.1 (incJ k r)) (p.1.1 (inc m w.1)) = 0} := by
    have one : ∀ m M k : ℕ, MeasurableSet {p : Dat × AS × RawCurve | ∀ w : Qt m × Qt m,
        (p.1.1 (inc m w.1) = p.1.2.1 (inc m w.2) + turn j ∧
          (p.1.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
        ∃ r : Jt k, dist (p.2.1 (incJ k r)) (p.1.1 (inc m w.1)) = 0} := by
      intro m M k
      have f1 : Continuous fun p : (Dat × AS × RawCurve) × (Qt m × Qt m) => p.1 := continuous_fst
      have h1 := c1 m _ _ f1 (continuous_fst.comp continuous_snd)
      have h2 := c2 m _ _ f1 (continuous_snd.comp continuous_snd)
      have C : IsClosed {p : (Dat × AS × RawCurve) × (Qt m × Qt m) |
          p.1.1.1 (inc m p.2.1) = p.1.1.2.1 (inc m p.2.2) + turn j ∧
            (p.1.1.1 (inc m p.2.1)).re ≤ -(1 / ((M : ℝ) + 1))} := by
        rw [ofPred_and]
        exact (isClosed_eq h1 (h2.add continuous_const)).inter
          (isClosed_le (Complex.continuous_re.comp h1) continuous_const)
      have g1 : Continuous fun r : ((Dat × AS × RawCurve) × (Qt m × Qt m)) × Jt k => r.1.1 :=
        continuous_fst.comp continuous_fst
      exact measurableSet_forall_imp (W := Jt k) C
        (g := fun r => dist (r.1.1.2.1 (incJ k r.2)) (r.1.1.1.1 (inc m r.1.2.1)))
        ((c3 k _ _ g1 continuous_snd).dist (c1 m _ _ g1 (continuous_fst.comp (continuous_snd.comp continuous_fst))))
        fun _ => dist_nonneg
    have e : {p : Dat × AS × RawCurve | ∀ m M : ℕ, ∃ k : ℕ, ∀ w : Qt m × Qt m,
        (p.1.1 (inc m w.1) = p.1.2.1 (inc m w.2) + turn j ∧
          (p.1.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
        ∃ r : Jt k, dist (p.2.1 (incJ k r)) (p.1.1 (inc m w.1)) = 0} = ⋂ m : ℕ, ⋂ M : ℕ, ⋃ k : ℕ,
        {p : Dat × AS × RawCurve | ∀ w : Qt m × Qt m,
          (p.1.1 (inc m w.1) = p.1.2.1 (inc m w.2) + turn j ∧
            (p.1.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
          ∃ r : Jt k, dist (p.2.1 (incJ k r)) (p.1.1 (inc m w.1)) = 0} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun M => MeasurableSet.iUnion fun k => one m M k
  have eq : {p : Dat × AS × RawCurve | Arc p.1 j p.2.1 p.2.2} =
      {p | 0 < p.1.2.2.2.2.im} ∩ ({p | p.2.2 0 = pt p.1.2.2.2.2} ∩ ({p | ∀ n : ℕ,
        p.2.2 (toI (TopologicalSpace.denseSeq (Ioc (0 : ℝ) 1) n))
          = unDisc p.1.2.2.2.2 (Complex.exp (p.2.1 (TopologicalSpace.denseSeq (Ioc (0 : ℝ) 1) n)))} ∩
      ({p | ∀ s, (p.2.1 s).re ≤ 0} ∩ ({p | Function.Injective p.2.1} ∩ ({p | ∀ M : ℕ, ∃ k : ℕ,
        ∀ s : Ioc (0 : ℝ) 1, s.1 ≤ 1 / ((k : ℝ) + 1) → (p.2.1 s).re ≤ -(M : ℝ)} ∩
      ({p | ∀ a b : ℚ, (0 : ℝ) ≤ a → a < b → (b : ℝ) ≤ 1 →
          ∃ s : Ioc (0 : ℝ) 1, (a : ℝ) < s.1 ∧ s.1 < b ∧ (p.2.1 s).re < 0} ∩
      ({p | ∀ k M : ℕ, ∃ m : ℕ, ∀ s : Jt k, (p.2.1 (incJ k s)).re ≤ -(1 / ((M : ℝ) + 1)) →
          ∃ w : Qt m × Qt m, max (dist (p.1.1 (inc m w.1)) (p.2.1 (incJ k s)))
            (dist (p.1.2.1 (inc m w.2) + turn j) (p.2.1 (incJ k s))) = 0} ∩
       {p | ∀ m M : ℕ, ∃ k : ℕ, ∀ w : Qt m × Qt m,
          (p.1.1 (inc m w.1) = p.1.2.1 (inc m w.2) + turn j ∧
            (p.1.1 (inc m w.1)).re ≤ -(1 / ((M : ℝ) + 1))) →
          ∃ r : Jt k, dist (p.2.1 (incJ k r)) (p.1.1 (inc m w.1)) = 0}))))))) := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, Arc]
    refine and_congr_right fun hz => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h n => h _, fun h s => ?_⟩
    have a : Continuous fun s : Ioc (0 : ℝ) 1 => p.2.2 (toI s) := p.2.2.continuous.comp continuous_toI
    have b : Continuous fun s : Ioc (0 : ℝ) 1 => unDisc p.1.2.2.2.2 (Complex.exp (p.2.1 s)) :=
      (continuous_unDisc hz).comp (Complex.continuous_exp.comp p.2.1.continuous)
    exact congrFun ((TopologicalSpace.denseRange_denseSeq (Ioc (0 : ℝ) 1)).equalizer a b (funext h)) s
  rw [eq]
  exact zim.inter (g0.inter (gs.inter (reb.inter (injm.inter (tip.inter (dense.inter (cov1.inter cov2)))))))

/-! ## The measurable functions -/

lemma exists_data : ∃ f : Curve × ℝ → Dat, Measurable f ∧ ∀ x d, Data x d → f x = d := by
  have : Nonempty Dat := ⟨(ContinuousMap.const _ 0, ContinuousMap.const _ 0, 0, 0, 0)⟩
  obtain ⟨f, fm, hf⟩ := exists_measurable_of_analytic (R := {p : (Curve × ℝ) × Dat | Data p.1 p.2})
    measurableSet_data.analyticSet (fun _ _ _ h h' => data_unique h h')
  exact ⟨f, fm, fun x d h => hf x d h⟩

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
lemma exists_arcFun (j : ℤ) : ∃ f : Dat → Curve, Measurable f ∧
    ∀ d α G, Arc d j α G → f d = Curve.ofRaw G := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := sph_secondCountable
  have : PolishSpace RawCurve := inferInstance
  have : PolishSpace Curve := inferInstance
  have : PolishSpace AS := inferInstance
  have : PolishSpace Dat := inferInstance
  have : PolishSpace (AS × RawCurve) := inferInstance
  have : PolishSpace (Curve × AS × RawCurve) := inferInstance
  have : PolishSpace (Dat × Curve × AS × RawCurve) := inferInstance
  set S : Set (Dat × Curve × AS × RawCurve) :=
    {p | Arc p.1 j p.2.2.1 p.2.2.2 ∧ p.2.1 = Curve.ofRaw p.2.2.2} with hS
  have Sm : MeasurableSet S := by
    have m : Measurable fun p : Dat × Curve × AS × RawCurve => (p.1, p.2.2) := by fun_prop
    exact (m (measurableSet_arc j)).inter (isClosed_eq (by fun_prop)
      (IGBlueprint.Lib.CurveBorel.continuous_ofRaw.comp (by fun_prop))).measurableSet
  have an : AnalyticSet ((fun p : Dat × Curve × AS × RawCurve => (p.1, p.2.1)) '' S) :=
    Sm.analyticSet.image_of_continuous (by fun_prop)
  have : Nonempty Curve := inferInstance
  obtain ⟨f, fm, hf⟩ := exists_measurable_of_analytic an (fun d c c' h h' => by
    obtain ⟨⟨a, b, α, G⟩, ⟨h1, h2⟩, e⟩ := h
    obtain ⟨⟨a', b', α', G'⟩, ⟨g1, g2⟩, e'⟩ := h'
    simp only [Prod.mk.injEq] at e e' h1 h2 g1 g2
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := e'
    rw [h2, g2]
    exact arc_unique g1 h1)
  exact ⟨f, fm, fun d α G h => hf d _ ⟨(d, Curve.ofRaw G, α, G), ⟨h, rfl⟩, rfl⟩⟩

/-- A measurable choice of the lower of two consecutive indices at which the chains exist. -/
lemma exists_index : ∃ J : Dat → ℤ, Measurable J ∧
    ∀ d j₀, (∀ j, Run' d j ↔ j = j₀ ∨ j = j₀ + 1) → J d = j₀ := by
  classical
  obtain ⟨e, es⟩ := exists_surjective_nat ℤ
  set P : Dat → ℕ → Prop := fun d n =>
    (Run' d (e n) ∧ Run' d (e n + 1)) ∨ ∀ j, ¬(Run' d j ∧ Run' d (j + 1)) with hP
  have ex : ∀ d, ∃ n, P d n := fun d => by
    by_cases h : ∃ j, Run' d j ∧ Run' d (j + 1)
    · obtain ⟨j, hj⟩ := h
      obtain ⟨n, rfl⟩ := es j
      exact ⟨n, Or.inl hj⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have Pm : ∀ n, MeasurableSet {d | P d n} := by
    intro n
    have a : ∀ j, MeasurableSet {d : Dat | Run' d j ∧ Run' d (j + 1)} := fun j =>
      (measurableSet_run' j).inter (measurableSet_run' (j + 1))
    have b : MeasurableSet {d : Dat | ∀ j, ¬(Run' d j ∧ Run' d (j + 1))} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j => (a j).compl
    exact (a (e n)).union b
  refine ⟨fun d => e (Nat.find (ex d)), (Measurable.of_discrete (f := e)).comp (measurable_find ex Pm),
    fun d j₀ h => ?_⟩
  have only : ∀ j, Run' d j ∧ Run' d (j + 1) → j = j₀ := fun j hj => by
    have a := (h j).1 hj.1
    have b := (h (j + 1)).1 hj.2
    omega
  refine only _ ?_
  rcases Nat.find_spec (ex d) with c | c
  · exact c
  · exact absurd ⟨(h j₀).2 (Or.inl rfl), (h (j₀ + 1)).2 (Or.inr rfl)⟩ (c j₀)

/-- **The arc of a wall is a Borel function of the curve and of the time.**  The arc of colour `σ`, seen from the past
on the side of the first lift, is read from the two lifts at the index `j₀` or `j₀ + 1`. -/
theorem wall_arc : ∃ a : Side → Curve × ℝ → Curve, (∀ σ, Measurable (a σ)) ∧
    ∀ x d, Data x d → ∀ j₀, (∀ j, Run' d j ↔ j = j₀ ∨ j = j₀ + 1) →
      ∀ (σ : Side) (α : AS) (G : RawCurve), Arc d (j₀ + σ.select 0 1) α G → a σ x = Curve.ofRaw G := by
  obtain ⟨D, Dm, hD⟩ := exists_data
  obtain ⟨J, Jm, hJ⟩ := exists_index
  choose A Am hA using exists_arcFun
  have Am' : Measurable fun p : Dat × ℤ => A p.2 p.1 := measurable_from_prod_countable_left Am
  refine ⟨fun σ x => A (J (D x) + σ.select 0 1) (D x), fun σ => ?_, fun x d h j₀ hj σ α G har => ?_⟩
  · exact Am'.comp (Dm.prodMk ((Jm.comp Dm).add_const _))
  · change A (J (D x) + σ.select 0 1) (D x) = Curve.ofRaw G
    rw [hD x d h, hJ d j₀ hj]
    exact hA _ d α G har

end MoT.Pf.S19_N19_4bF
