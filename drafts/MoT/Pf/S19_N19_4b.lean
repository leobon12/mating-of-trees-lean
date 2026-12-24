import MoT.SfcCone
import MoT.Pf.S19_N19_8g
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N77_4Narrow
import MoT.Pf.S18_main

/-!
# Node 19.N19.4, second half: the walk up to the merger is one Borel function of the filling and the parameter

Text: Section 19, proof of Lemma 19.2 (paper, halves 133-253); reading node N19.4.

Proved here: two curves in the closed half-plane with the same image under a chart of a block are equal when the image
is in the open block at a dense set of times (`curve_eq_of_dense`). Before its merger the walk from a point of a block is
in the open block at a dense set of parameters (`n19_8_dense`). An arc in the closed half-plane whose image is the walk up
to the merger gives a path with the clock of the walk, from the preimage of its start to the end of the arc
(`lift_of_arc`). The chart is not injective up to the boundary (the block need not be a Jordan domain); only injectivity
on the open half-plane, the boundary being sent to the boundary of the block, and totally disconnected fibres are used.
The arc itself and the theorem of the node are in `MoT.Pf.S19_N19_4bH`.

The words `BlockChart`, `chartSide` are those of the typed statement of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_4b

open MoT MoT.Sfc IGBlueprint.Lib

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- `f` is a chart `(ℍ; 0, ∞)` of the block `V` of the curve `A`, and `b` the filling of `V` seen in this chart. -/
def BlockChart (A : Curve) (V : Region) (f : SphereMap) (b : Curve) : Prop :=
  (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧ b.map f = A.inBlock V

/-- The side of the chart on which the colour `i` of the half `e` is. -/
def chartSide (e i : Side) : Side := e.select i.opp i

theorem run_rep (c : Curve) (u : unitInterval) : c.run u = c.rep u := by
  unfold Curve.run
  rw [dif_pos u.2]

/-- The image of a curve whose trace lies in a set of continuity of `f` is the class of `f ∘ c.rep`. -/
theorem map_eq_ofRaw {f : SphereMap} {C : Set Sph} (hf : ContinuousOn f C) {c : Curve} (hc : c.trace ⊆ C)
    (q : RawCurve) (hq : ∀ u : unitInterval, q u = f (c.rep u)) : c.map f = Curve.ofRaw q :=
  N1_2.ofFun_eq_ofRaw fun u => by
    rw [hq u, Function.comp_apply, run_rep]

/-! ### A curve is determined by its image under a chart of a block -/

/-- The representative of a curve has constant clock speed: constant on an interval, it is constant. -/
theorem rep_const_of_const_on (c : Curve) {a b : unitInterval} (hab : a < b)
    (hc : ∀ t, a ≤ t → t ≤ b → c.rep t = c.rep a) (u v : unitInterval) : c.rep u = c.rep v := by
  have hclk : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have h1 := N1_1.clock_eq_of_const c.rep hab.le hc
  have hL : Curve.clock c.rep 1 = 0 := by
    rw [hclk a, hclk b] at h1
    have : ((b : ℝ) - a) * Curve.clock c.rep 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · have : (a : ℝ) < b := hab
      linarith
    · exact h
  have h0 : ∀ u : unitInterval, c.rep 0 = c.rep u := fun u =>
    N4_3Rep.eq_of_clock_eq c.rep (show (0 : unitInterval) ≤ u from u.2.1)
      (by rw [N4_3Rep.clock_zero, hclk u, hL, mul_zero])
  exact (h0 u).symm.trans (h0 v)

/-- A raw curve at distance zero from a constant one is that constant. -/
theorem const_of_cost_zero {p q : RawCurve} (h : matchCost p q = 0) {x : Sph} (hp : ∀ u, p u = x)
    (u : unitInterval) : q u = x := by
  refine (dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost p q < ε by rw [h]; exact hε)
  have h1 := (CurveBorel.le_mc p q e (e.symm u)).trans he.le
  rw [hp, e.apply_symm_apply] at h1
  rw [zero_add]
  exact (CurveBorel.dist_le_sdist _ _).trans h1

/-- A raw curve at distance zero from one which is constant on no interval is a monotone time change of it. -/
theorem exists_time_change {g h : RawCurve} (h0 : matchCost g h = 0)
    (light : ∀ (s t : unitInterval) (x : Sph), s < t → ¬ ∀ r, s < r → r < t → h r = x) :
    ∃ a : C(unitInterval, unitInterval), Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧ ∀ u, g u = h (a u) := by
  have near : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, ∀ u, dist (g u) (h (e u)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt
      (show matchCost g h < 1 / ((n : ℝ) + 1) by rw [h0]; positivity)
    exact ⟨e, fun u => (CurveBorel.dist_le_sdist _ _).trans ((CurveBorel.le_mc g h e u).trans he.le)⟩
  choose e he using near
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have lim : ∀ x : ℕ → unitInterval, ∃ y, Tendsto x U (𝓝 y) := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
    exact ⟨y, hy⟩
  choose a ha using fun u => lim fun n => e n u
  choose b hb using fun r => lim fun n => (e n).symm r
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hg : ∀ u, g u = h (a u) := fun u => by
    have t1 : Tendsto (fun n => h (e n u)) U (𝓝 (h (a u))) := (h.continuous.tendsto _).comp (ha u)
    have t2 : Tendsto (fun n => h (e n u)) U (𝓝 (g u)) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact he n u) small)
    exact tendsto_nhds_unique t2 t1
  have hh : ∀ r, h r = g (b r) := fun r => by
    have t1 : Tendsto (fun n => g ((e n).symm r)) U (𝓝 (g (b r))) := (g.continuous.tendsto _).comp (hb r)
    have t2 : Tendsto (fun n => g ((e n).symm r)) U (𝓝 (h r)) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg)
        (fun n => by simpa only [OrderIso.apply_symm_apply] using he n ((e n).symm r)) small)
    exact tendsto_nhds_unique t2 t1
  have am : Monotone a := fun u v huv =>
    le_of_tendsto_of_tendsto' (ha u) (ha v) fun n => (e n).monotone huv
  have bm : Monotone b := fun u v huv =>
    le_of_tendsto_of_tendsto' (hb u) (hb v) fun n => (e n).symm.monotone huv
  have e0 : ∀ n, e n 0 = 0 := fun n =>
    le_antisymm (((e n).monotone (show (0 : unitInterval) ≤ (e n).symm 0 from ((e n).symm 0).2.1)).trans_eq
      ((e n).apply_symm_apply 0)) (e n 0).2.1
  have e1 : ∀ n, e n 1 = 1 := fun n =>
    le_antisymm (e n 1).2.2 (((e n).apply_symm_apply 1).symm.trans_le
      ((e n).monotone (show (e n).symm 1 ≤ (1 : unitInterval) from ((e n).symm 1).2.2)))
  have a0 : a 0 = 0 := tendsto_nhds_unique (ha 0) (by simp only [e0]; exact tendsto_const_nhds)
  have a1 : a 1 = 1 := tendsto_nhds_unique (ha 1) (by simp only [e1]; exact tendsto_const_nhds)
  have dr : DenseRange a := by
    refine dense_of_exists_between fun s t hst => ?_
    by_contra hn
    have out : ∀ u, s < a u → t ≤ a u := fun u hu => not_lt.1 fun h' => hn ⟨a u, ⟨u, rfl⟩, hu, h'⟩
    have flat : ∀ r1 r2, s < r1 → r1 < r2 → r2 < t → b r1 = b r2 := by
      intro r1 r2 h1 h12 h2
      refine le_antisymm (bm h12.le) (not_lt.1 fun hlt => ?_)
      obtain ⟨u, u1, u2⟩ := exists_between hlt
      have ev : ∀ᶠ n in (U : Filter ℕ), r1 ≤ e n u ∧ e n u ≤ r2 := by
        filter_upwards [(hb r1).eventually (gt_mem_nhds u1), (hb r2).eventually (lt_mem_nhds u2)] with n m1 m2
        exact ⟨((e n).apply_symm_apply r1).symm.trans_le ((e n).monotone m1.le),
          ((e n).monotone m2.le).trans_eq ((e n).apply_symm_apply r2)⟩
      have l1 : r1 ≤ a u := ge_of_tendsto (ha u) (ev.mono fun _ h => h.1)
      have l2 : a u ≤ r2 := le_of_tendsto (ha u) (ev.mono fun _ h => h.2)
      exact absurd ((out u (h1.trans_le l1)).trans l2) (not_le.2 h2)
    obtain ⟨r0, r0s, r0t⟩ := exists_between hst
    refine light s t (h r0) hst fun r rs rt => ?_
    rcases lt_trichotomy r r0 with c | c | c
    · rw [hh r, hh r0, flat r r0 rs c r0t]
    · rw [c]
    · rw [hh r, hh r0, flat r0 r r0s c rt]
  exact ⟨⟨a, am.continuous_of_denseRange dr⟩, am, a0, a1, hg⟩

/-- A point of the closed half-plane sent into the open block is in the open half-plane. -/
theorem mem_half_of_mem {f : SphereMap} {V : Region} (hf : Extended f half V) {x : Sph} (hx : x ∈ closure half)
    (hV : f x ∈ V) : x ∈ half := by
  by_contra hn
  exact (N77_4Narrow.half_frontier hf ⟨hx, hn⟩).2 (hf.1.2.1.1.interior_eq.symm ▸ hV)

/-- **The lift of a curve to the chart of a block is unique**, when the curve is in the open block at a dense set of
times. -/
theorem curve_eq_of_dense {f : SphereMap} {V : Region} (hf : Extended f half V) {c d W : Curve}
    (hc : c.trace ⊆ closure half) (hd : d.trace ⊆ closure half) (h1 : c.map f = W) (h2 : d.map f = W)
    (hD : Dense {u : unitInterval | W.rep u ∈ V}) : c = d := by
  have inh : ∀ x ∈ closure half, f x ∈ V → x ∈ half := fun _ hx hV => mem_half_of_mem hf hx hV
  have uniq : ∀ x ∈ closure half, ∀ y ∈ closure half, f x = f y → f x ∈ V → x = y := fun x hx y hy e hV =>
    hf.1.2.2.1.injOn (inh x hx hV) (inh y hy (e ▸ hV)) e
  have key : ∀ c : Curve, c.trace ⊆ closure half → c.map f = W →
      (∀ u, c.rep u ∈ closure half) ∧ ∃ q : RawCurve, (∀ u, q u = f (c.rep u)) ∧ matchCost W.rep q = 0 := by
    intro c hc h1
    have mem : ∀ u : unitInterval, c.rep u ∈ closure half := fun u => hc ⟨u, u.2, run_rep c u⟩
    let q : RawCurve := ⟨fun u => f (c.rep u), hf.2.comp_continuous c.rep.continuous mem⟩
    refine ⟨mem, q, fun _ => rfl, ?_⟩
    rw [← CurveBorel.dist_ofRaw, CurveMeas.ofRaw_rep, ← map_eq_ofRaw hf.2 hc q fun _ => rfl, h1, dist_self]
  obtain ⟨memc, qc, hqc, costc⟩ := key c hc h1
  obtain ⟨memd, qd, hqd, costd⟩ := key d hd h2
  by_cases gc : ∀ u, W.rep u = W.rep 0
  · obtain ⟨u0, hu0⟩ := hD.nonempty
    have x0 : W.rep 0 ∈ V := gc u0 ▸ hu0
    have e : c.rep = d.rep := by
      refine ContinuousMap.ext fun u => ?_
      have k1 : f (c.rep u) = W.rep 0 := (hqc u).symm.trans (const_of_cost_zero costc gc u)
      have k2 : f (d.rep u) = W.rep 0 := (hqd u).symm.trans (const_of_cost_zero costd gc u)
      exact uniq _ (memc u) _ (memd u) (k1.trans k2.symm) (k1 ▸ x0)
    rw [← CurveMeas.ofRaw_rep c, ← CurveMeas.ofRaw_rep d, e]
  · have lift : ∀ c : Curve, (∀ u, c.rep u ∈ closure half) → ∀ q : RawCurve, (∀ u, q u = f (c.rep u)) →
        matchCost W.rep q = 0 →
        ∃ a : C(unitInterval, unitInterval), Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧ ∀ u, W.rep u = f (c.rep (a u)) := by
      intro c mem q hq cost
      have light : ∀ (s t : unitInterval) (x : Sph), s < t → ¬ ∀ r, s < r → r < t → q r = x := by
        intro s t x hst hx
        obtain ⟨a, sa, at'⟩ := exists_between hst
        obtain ⟨b, ab, bt⟩ := exists_between at'
        have sub : c.rep '' Icc a b ⊆ closure half ∩ f ⁻¹' {x} := by
          rintro _ ⟨r, hr, rfl⟩
          exact ⟨mem r, (hq r).symm.trans (hx r (sa.trans_le hr.1) (hr.2.trans_lt bt))⟩
        have one := N77_4Narrow.half_fiber hf x _ sub (isPreconnected_Icc.image _ c.rep.continuous.continuousOn)
        have pc : ∀ u v, c.rep u = c.rep v := rep_const_of_const_on c ab fun r h1 h2 =>
          one (mem_image_of_mem _ ⟨h1, h2⟩) (mem_image_of_mem _ (left_mem_Icc.2 ab.le))
        have qx : ∀ u, q u = q 0 := fun u => by rw [hq, hq, pc u 0]
        refine gc fun u => ?_
        have k := const_of_cost_zero (p := q) (q := W.rep) (by rw [CurveBorel.matchCost_comm]; exact cost) qx
        rw [k u, k 0]
      obtain ⟨a, am, a0, a1, ha⟩ := exists_time_change cost light
      exact ⟨a, am, a0, a1, fun u => (ha u).trans (hq _)⟩
    obtain ⟨a, am, a0, a1, ha⟩ := lift c memc qc hqc costc
    obtain ⟨b, bm, b0, b1, hb⟩ := lift d memd qd hqd costd
    have same : c.rep.comp a = d.rep.comp b := by
      refine ContinuousMap.ext fun u => ?_
      refine congrFun (Continuous.ext_on hD (c.rep.comp a).continuous (d.rep.comp b).continuous
        fun v hv => ?_) u
      exact uniq _ (memc _) _ (memd _) ((ha v).symm.trans (hb v)) (ha v ▸ hv)
    have k1 : Curve.ofRaw (c.rep.comp a) = c := by
      refine (dist_eq_zero.1 ?_).trans (CurveMeas.ofRaw_rep c)
      rw [CurveBorel.dist_ofRaw]
      exact N5_2.matchCost_comp_zero c.rep a.continuous am a0 a1
    have k2 : Curve.ofRaw (d.rep.comp b) = d := by
      refine (dist_eq_zero.1 ?_).trans (CurveMeas.ofRaw_rep d)
      rw [CurveBorel.dist_ofRaw]
      exact N5_2.matchCost_comp_zero d.rep b.continuous bm b0 b1
    rw [← k1, ← k2, same]

/-! ### The dense set of parameters -/

/-- Before its merger with the walk from the origin, the walk from a time in `V` is in `V` at a dense set of
parameters: before the merger it has no arc in common with a wall. -/
theorem n19_8_dense {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          let B := walk (γ ^ 2) η (e.sign * s) i
          let m := B.merger (walk (γ ^ 2) η 0 i)
          Icc 0 m.1 ⊆ closure {a ∈ Icc 0 m.1 | B.run a ∈ V} := by
  exact MoT.Pf.S19_N19_8.n19_8_dense γ hγ P h ξ hC (MoT.Pf.S19_N19_8.block_stays γ hγ P h ξ hC)

/-! ### The walks of the two halves -/

/-- A statement at almost every time holds at almost every time of either half. -/
theorem ae_side (e : Side) {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, p t) : ∀ᵐ s : ℝ, p (e.sign * s) := by
  cases e
  · exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h).mono fun s hs => by
      simpa [Side.sign, Side.select] using hs
  · exact h.mono fun s hs => by simpa [Side.sign, Side.select] using hs

/-- From Lemma 18.1: the walk from a time of either half goes from the point of the curve to `∞`, and its merger with the
walk from the origin is at an interior parameter. -/
theorem ae_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e i : Side), ∀ᵐ s : ℝ, 0 < s →
        let B := walk (γ ^ 2) η (e.sign * s) i
        B.start = pt (η.η (e.sign * s)) ∧ B.finish = pole ∧ (B.merger (walk (γ ^ 2) η 0 i)).1 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1] with x hG
  intro η e i
  have G1 := (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hG
  filter_upwards [ae_side e G1] with s hg
  intro hs0 B
  have mem0 : (0 : ℝ) ∈ markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm (e.sign * s)) := Or.inl (Or.inr ⟨0, rfl⟩)
  have mem1 : e.sign * s ∈ markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm (e.sign * s)) := Or.inr ⟨0, rfl⟩
  have hne : e.sign * s ≠ 0 := mul_ne_zero (by cases e <;> norm_num [Side.sign, Side.select]) hs0.ne'
  obtain ⟨hstart, hfinish, -⟩ := hg.ends _ mem1 i
  exact ⟨hstart, hfinish, (hg.merge _ mem1 _ mem0 hne i).1.1⟩

/-- Up to its merger the walk from a point of a block is in the open block at a dense set of times. -/
theorem walk_dense (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V → ∀ i : Side,
      ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
        let B := walk (γ ^ 2) η (e.sign * s) i
        Dense {u : unitInterval | (B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1).rep u ∈ V} := by
  filter_upwards [n19_8_dense γ hγ P h ξ hC, ae_walk γ hγ P h ξ hC] with x hD hW
  intro η e V hV i
  filter_upwards [hD e V hV i, hW e i] with s hd hw
  intro hs0 hsV B
  set m := (B.merger (walk (γ ^ 2) η 0 i)).1 with hmdef
  have hm : m ∈ Ioo (0 : ℝ) 1 := (hw hs0).2.2
  have run : ∀ u : unitInterval, (B.part 0 m).rep u = B.run (m * u) := fun u => by
    rw [← run_rep, N27_1.CurveSplit.run_part0 B ⟨hm.1.le, hm.2.le⟩ u.2]
  intro u
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have mu : m * u ∈ Icc 0 m :=
    ⟨mul_nonneg hm.1.le u.2.1, mul_le_of_le_one_right hm.1.le u.2.2⟩
  obtain ⟨t, ⟨ht, htV⟩, hut⟩ := Metric.mem_closure_iff.1 (hd hs0 hsV mu) (m * ε) (mul_pos hm.1 hε)
  have w1 : t / m ∈ unitInterval := ⟨div_nonneg ht.1 hm.1.le, (div_le_one hm.1).2 ht.2⟩
  refine ⟨⟨t / m, w1⟩, ?_, ?_⟩
  · change (B.part 0 m).rep ⟨t / m, w1⟩ ∈ V
    rw [run]
    change B.run (m * (t / m)) ∈ V
    rwa [mul_div_cancel₀ _ hm.1.ne']
  · change |(u : ℝ) - t / m| < ε
    have k : (u : ℝ) - t / m = (m * u - t) / m := by
      rw [sub_div, mul_div_cancel_left₀ _ hm.1.ne']
    rw [k, abs_div, abs_of_pos hm.1, div_lt_iff₀' hm.1]
    exact hut

/-! ### The lift with the clock of the walk -/

/-- **An arc in the closed half-plane over the walk up to the merger gives a path with the clock of the walk**: from the
preimage of its start to the end of the arc. -/
theorem lift_of_arc {f : SphereMap} {V : Region} (hf : Extended f half V) {B α : Curve} {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hne : B.start ≠ B.finish) {z : Sph} (hz : z ∈ half) (hzV : f z ∈ V)
    (hstart : B.start = f z) (htr : α.trace ⊆ closure half) (hmap : α.map f = B.part 0 m) :
    ∃ c : ℝ → Sph, ContinuousOn c (Icc 0 m) ∧ (∀ a ∈ Icc 0 m, c a ∈ closure half ∧ f (c a) = B.run a) ∧
      c 0 = z ∧ c m = α.finish := by
  have hm1 : ∀ v : unitInterval, m * v ∈ unitInterval := fun v => unitInterval.mul_mem ⟨hm.1.le, hm.2.le⟩ v.2
  let hh : RawCurve := ⟨fun v => B.rep ⟨m * v, hm1 v⟩,
    B.rep.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  have amem : ∀ v : unitInterval, α.rep v ∈ closure half := fun v => htr ⟨v, v.2, run_rep α v⟩
  let q : RawCurve := ⟨fun v => f (α.rep v), hf.2.comp_continuous α.rep.continuous amem⟩
  have e1 : α.map f = Curve.ofRaw q := map_eq_ofRaw hf.2 htr q fun _ => rfl
  have e2 : B.part 0 m = Curve.ofRaw hh := N1_2.ofFun_eq_ofRaw fun v => by
    have : (0 : ℝ) + (m - 0) * v = m * v := by ring
    rw [this]
    exact (show B.run (m * v) = hh v from run_rep B ⟨m * v, hm1 v⟩).symm
  have cost : matchCost q hh = 0 := by
    rw [← CurveBorel.dist_ofRaw, ← e1, ← e2, hmap, dist_self]
  have light : ∀ (s t : unitInterval) (y : Sph), s < t → ¬ ∀ r, s < r → r < t → hh r = y := by
    intro s t y hst hy
    obtain ⟨c, sc, ct⟩ := exists_between hst
    obtain ⟨d, cd, dt⟩ := exists_between ct
    have lt : (⟨m * c, hm1 c⟩ : unitInterval) < ⟨m * d, hm1 d⟩ :=
      Subtype.mk_lt_mk.2 (mul_lt_mul_of_pos_left (show (c : ℝ) < d from cd) hm.1)
    have flat : ∀ r : unitInterval, (⟨m * c, hm1 c⟩ : unitInterval) ≤ r → r ≤ ⟨m * d, hm1 d⟩ → B.rep r = y := by
      intro r r1 r2
      have l1 : m * c ≤ r := r1
      have l2 : (r : ℝ) ≤ m * d := r2
      have w1 : (c : ℝ) ≤ r / m := (le_div_iff₀' hm.1).2 l1
      have w2 : (r : ℝ) / m ≤ d := (div_le_iff₀' hm.1).2 l2
      let w : unitInterval := ⟨r / m, c.2.1.trans w1, w2.trans d.2.2⟩
      have hw : (⟨m * w, hm1 w⟩ : unitInterval) = r := Subtype.ext (mul_div_cancel₀ _ hm.1.ne')
      have := hy w (sc.trans_le w1) (lt_of_le_of_lt (show w ≤ d from w2) dt)
      change B.rep ⟨m * w, hm1 w⟩ = y at this
      rwa [hw] at this
    have c01 : B.rep 0 = B.rep 1 := rep_const_of_const_on B lt
      (fun r r1 r2 => (flat r r1 r2).trans (flat _ le_rfl lt.le).symm) 0 1
    exact hne ((run_rep B 0).trans (c01.trans (run_rep B 1).symm))
  obtain ⟨θ, θm, θ0, θ1, hθ⟩ := exists_time_change cost light
  have surj : Function.Surjective θ := fun w => by
    obtain ⟨v, -, hv⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one)
      θ.continuous.continuousOn (show w ∈ Icc (θ 0) (θ 1) by rw [θ0, θ1]; exact ⟨w.2.1, w.2.2⟩)
    exact ⟨v, hv⟩
  have level : ∀ v w : unitInterval, v ≤ w → θ v = θ w → α.rep v = α.rep w := by
    intro v w vw e
    have sub : α.rep '' Icc v w ⊆ closure half ∩ f ⁻¹' {hh (θ v)} := by
      rintro _ ⟨r, hr, rfl⟩
      have : θ r = θ v := le_antisymm (e ▸ θm hr.2) (θm hr.1)
      exact ⟨amem r, (hθ r).trans (congrArg hh this)⟩
    exact N77_4Narrow.half_fiber hf _ _ sub (isPreconnected_Icc.image _ α.rep.continuous.continuousOn)
      (mem_image_of_mem _ (left_mem_Icc.2 vw)) (mem_image_of_mem _ (right_mem_Icc.2 vw))
  let β : unitInterval → Sph := fun w => α.rep (Function.surjInv surj w)
  have hβ : ∀ v, β (θ v) = α.rep v := fun v => by
    have e := Function.surjInv_eq surj (θ v)
    rcases le_total (Function.surjInv surj (θ v)) v with l | l
    · exact level _ _ l e
    · exact (level _ _ l e.symm).symm
  have βc : Continuous β := by
    refine (θ.continuous.isClosedMap.isQuotientMap θ.continuous surj).continuous_iff.2 ?_
    rw [show β ∘ θ = α.rep from funext hβ]
    exact α.rep.continuous
  refine ⟨fun t => β (projIcc 0 1 zero_le_one (t / m)),
    (βc.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn, fun t ht => ?_, ?_, ?_⟩
  · have w1 : t / m ∈ unitInterval := ⟨div_nonneg ht.1 hm.1.le, (div_le_one hm.1).2 ht.2⟩
    obtain ⟨v, hv⟩ := surj ⟨t / m, w1⟩
    have ev : β (projIcc 0 1 zero_le_one (t / m)) = α.rep v := by
      rw [projIcc_of_mem zero_le_one w1, ← hv, hβ]
    simp only [ev]
    refine ⟨amem v, ?_⟩
    have : f (α.rep v) = hh (θ v) := hθ v
    rw [this, hv]
    change B.rep ⟨m * (t / m), _⟩ = B.run t
    have tm : t ∈ unitInterval := ⟨ht.1, ht.2.trans hm.2.le⟩
    rw [show B.run t = B.rep ⟨t, tm⟩ from run_rep B ⟨t, tm⟩]
    exact congrArg _ (Subtype.ext (mul_div_cancel₀ _ hm.1.ne'))
  · have p0 : projIcc (0 : ℝ) 1 zero_le_one (0 / m) = 0 := by rw [zero_div, projIcc_left]; rfl
    have v0 : β 0 = α.rep 0 := by conv_lhs => rw [← θ0, hβ]
    simp only [p0, v0]
    have k : f (α.rep 0) = f z := by
      have : f (α.rep 0) = hh (θ 0) := hθ 0
      rw [this, θ0, ← hstart]
      exact (congrArg B.rep (Subtype.ext (mul_zero _))).trans (run_rep B 0).symm
    have inV : f (α.rep 0) ∈ V := k ▸ hzV
    exact hf.1.2.2.1.injOn (mem_half_of_mem hf (amem 0) inV) hz k
  · have p1 : projIcc (0 : ℝ) 1 zero_le_one (m / m) = 1 := by rw [div_self hm.1.ne', projIcc_right]; rfl
    have v1 : β 1 = α.rep 1 := by conv_lhs => rw [← θ1, hβ]
    simp only [p1, v1]
    exact (run_rep α 1).symm

end MoT.Pf.S19_N19_4b
