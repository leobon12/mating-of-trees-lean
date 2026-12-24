import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Chart

/-!
# 23.I3, second file: curves which pass two points in a given order

The relation "`f` passes through `x` and afterwards through `y`" is closed on `Curve × Sph × Sph`; scaling of the sphere is
jointly continuous; and "the common points of past and future at `0` lie in the union of the traces of two curves" is a
measurable condition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real
open IGBlueprint IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S23_I3

attribute [local instance] sphMetric sph_secondCountable

/-! ### Representatives -/

/-- `f` has a representative which is at `x` and, not earlier, at `y`. -/
def Passes (f : Curve) (x y : Sph) : Prop :=
  ∃ p : RawCurve, Curve.ofRaw p = f ∧ ∃ s u : unitInterval, s ≤ u ∧ p s = x ∧ p u = y

/-- Limits of witnesses are witnesses for every representative of the limit curve. -/
theorem passes_limit {p : RawCurve} {q : ℕ → RawCurve} {s u : ℕ → unitInterval} {x y : Sph}
    (hq : Tendsto (fun n => matchCost (q n) p) atTop (𝓝 0)) (hsu : ∀ n, s n ≤ u n)
    (hx : Tendsto (fun n => q n (s n)) atTop (𝓝 x)) (hy : Tendsto (fun n => q n (u n)) atTop (𝓝 y)) :
    ∃ s' u' : unitInterval, s' ≤ u' ∧ p s' = x ∧ p u' = y := by
  have h : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc (q n) p e < matchCost (q n) p + 1 / ((n : ℝ) + 1) :=
    fun n => exists_mc_lt (lt_add_of_pos_right _ (by positivity))
  choose e he using h
  have h0 : Tendsto (fun n => matchCost (q n) p + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hq.add tendsto_one_div_add_atTop_nhds_zero_nat
  have close : ∀ (w : ℕ → unitInterval) (z : Sph), Tendsto (fun n => q n (w n)) atTop (𝓝 z) →
      Tendsto (fun n => p (e n (w n))) atTop (𝓝 z) := by
    intro w z hz
    refine hz.congr_dist (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
    exact (dist_le_sdist _ _).trans ((le_mc _ _ _ _).trans (he n).le)
  obtain ⟨⟨s', u'⟩, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := unitInterval × unitInterval)).tendsto_subseq (x := fun n => (e n (s n), e n (u n)))
      (fun _ => mem_univ _)
  have h1 : Tendsto (fun n => e (φ n) (s (φ n))) atTop (𝓝 s') := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => e (φ n) (u (φ n))) atTop (𝓝 u') := (continuous_snd.tendsto _).comp hlim
  refine ⟨s', u', le_of_tendsto_of_tendsto' h1 h2 (fun n => (e (φ n)).monotone (hsu _)), ?_, ?_⟩
  · exact tendsto_nhds_unique ((p.continuous.tendsto _).comp h1) ((close s x hx).comp hφ.tendsto_atTop)
  · exact tendsto_nhds_unique ((p.continuous.tendsto _).comp h2) ((close u y hy).comp hφ.tendsto_atTop)

/-- Every representative witnesses. -/
theorem passes_rep {p : RawCurve} {x y : Sph} (h : Passes (Curve.ofRaw p) x y) :
    ∃ s u : unitInterval, s ≤ u ∧ p s = x ∧ p u = y := by
  obtain ⟨q, hq, s, u, hsu, hx, hy⟩ := h
  have h0 : matchCost q p = 0 := by rw [← dist_ofRaw, hq, dist_self]
  exact passes_limit (q := fun _ => q) (s := fun _ => s) (u := fun _ => u) (by rw [h0]; exact tendsto_const_nhds)
    (fun _ => hsu) (by rw [hx]; exact tendsto_const_nhds) (by rw [hy]; exact tendsto_const_nhds)

theorem isClosed_passes : IsClosed {a : Curve × Sph × Sph | Passes a.1 a.2.1 a.2.2} := by
  refine isSeqClosed_iff_isClosed.1 fun a b ha hab => ?_
  choose q hq s u hsu hx hy using ha
  obtain ⟨p, hp⟩ := ofRaw_surjective b.1
  have h1 : Tendsto (fun n => (a n).1) atTop (𝓝 b.1) := (continuous_fst.tendsto _).comp hab
  have h2 : Tendsto (fun n => (a n).2.1) atTop (𝓝 b.2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp hab
  have h3 : Tendsto (fun n => (a n).2.2) atTop (𝓝 b.2.2) := ((continuous_snd.comp continuous_snd).tendsto _).comp hab
  have h4 : Tendsto (fun n => matchCost (q n) p) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.1 h1).congr fun n => ?_
    rw [← hq n, ← hp, dist_ofRaw]
  obtain ⟨s', u', h5, h6, h7⟩ := passes_limit (p := p) h4 hsu (h2.congr fun n => (hx n).symm)
    (h3.congr fun n => (hy n).symm)
  exact ⟨p, hp, s', u', h5, h6, h7⟩

/-- The points of a curve form a closed relation. -/
theorem mem_trace_iff_passes (f : Curve) (x : Sph) : x ∈ f.trace ↔ Passes f x x := by
  have key : ∀ p : RawCurve, (Curve.ofRaw p).trace = range p := by
    intro p
    have h1 : (Curve.ofRaw p).map id = Curve.ofRaw p := by
      rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw isCompact_univ (p := p) (g := id) (fun _ => mem_univ _) continuousOn_id]
      rfl
    have run_eq : ∀ t : unitInterval, (Curve.ofRaw p).run t = (Curve.ofRaw p).rep t := fun t => by
      simp [Curve.run, t.2]
    have h0 : matchCost (Curve.ofRaw p).rep p = 0 := by
      rw [← dist_ofRaw, IGBlueprint.Lib.N17_2Chart.ofRaw_rep, dist_self]
    have sub : ∀ a b : RawCurve, matchCost a b = 0 → range a ⊆ range b := by
      rintro a b hab _ ⟨t, rfl⟩
      have hp : Passes (Curve.ofRaw a) (a t) (a t) := ⟨a, rfl, t, t, le_rfl, rfl, rfl⟩
      have e : Curve.ofRaw a = Curve.ofRaw b := by
        rw [← dist_eq_zero, dist_ofRaw, hab]
      rw [e] at hp
      obtain ⟨s, -, -, hs, -⟩ := passes_rep hp
      exact ⟨s, hs⟩
    have h2 : (Curve.ofRaw p).trace = range (Curve.ofRaw p).rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, (run_eq ⟨t, ht⟩).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, run_eq t⟩
    rw [h2]
    exact Subset.antisymm (sub _ _ h0) (sub _ _ (by rw [matchCost_comm]; exact h0))
  obtain ⟨p, rfl⟩ := ofRaw_surjective f
  rw [key]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p, rfl, t, t, le_rfl, rfl, rfl⟩
  · intro h
    obtain ⟨s, -, -, hs, -⟩ := passes_rep h
    exact ⟨s, hs⟩

theorem isClosed_mem_trace : IsClosed {a : Curve × Sph | a.2 ∈ a.1.trace} := by
  have : {a : Curve × Sph | a.2 ∈ a.1.trace} =
      (fun a : Curve × Sph => (a.1, a.2, a.2)) ⁻¹' {a : Curve × Sph × Sph | Passes a.1 a.2.1 a.2.2} := by
    ext a; exact mem_trace_iff_passes _ _
  rw [this]
  exact isClosed_passes.preimage (by fun_prop)

/-! ### The inclusion of the cut in two walks -/

/-- `x` is a point of the past and of the future of `f` at `0`. -/
def InCut (f : Curve) (x : Sph) : Prop := Passes f x (pt 0) ∧ Passes f (pt 0) x

/-- Every finite point of the cut of `f` at `0` lies on one of the two walks. -/
def CutLe (a : Curve × Curve × Curve) : Prop :=
  ∀ x : Sph, x ≠ pole → InCut a.1 x → x ∈ a.2.1.trace ∨ x ∈ a.2.2.trace

theorem measurableSet_cutLe : MeasurableSet {a : Curve × Curve × Curve | CutLe a} := by
  set K : Set ((Curve × Curve × Curve) × Sph) := {b | InCut b.1.1 b.2} with hK
  set U : Set ((Curve × Curve × Curve) × Sph) :=
    {b | b.2 ≠ pole ∧ b.2 ∉ b.1.2.1.trace ∧ b.2 ∉ b.1.2.2.trace} with hU
  have hKc : IsClosed K := by
    have h1 := isClosed_passes.preimage (f := fun b : (Curve × Curve × Curve) × Sph => (b.1.1, b.2, pt 0))
      (by fun_prop)
    have h2 := isClosed_passes.preimage (f := fun b : (Curve × Curve × Curve) × Sph => (b.1.1, pt 0, b.2))
      (by fun_prop)
    exact h1.inter h2
  have hUo : IsOpen U := by
    have h1 : IsOpen {b : (Curve × Curve × Curve) × Sph | b.2 ≠ pole} :=
      isOpen_compl_singleton.preimage continuous_snd
    have h2 := (isClosed_mem_trace.preimage (f := fun b : (Curve × Curve × Curve) × Sph => (b.1.2.1, b.2))
      (by fun_prop)).isOpen_compl
    have h3 := (isClosed_mem_trace.preimage (f := fun b : (Curve × Curve × Curve) × Sph => (b.1.2.2, b.2))
      (by fun_prop)).isOpen_compl
    exact h1.inter (h2.inter h3)
  obtain ⟨F, hFc, -, hFU, -⟩ := hUo.exists_iUnion_isClosed
  have e : {a : Curve × Curve × Curve | CutLe a} = (⋃ n, Prod.fst '' (K ∩ F n))ᶜ := by
    ext a
    simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · rintro h n ⟨b, x⟩ ⟨h1, h2⟩ rfl
      have h3 : (b, x) ∈ U := hFU ▸ mem_iUnion.2 ⟨n, h2⟩
      rcases h x h3.1 h1 with h4 | h4
      · exact h3.2.1 h4
      · exact h3.2.2 h4
    · intro h x hx hc
      by_contra hn
      rw [not_or] at hn
      have h3 : (a, x) ∈ U := ⟨hx, hn⟩
      rw [← hFU, mem_iUnion] at h3
      obtain ⟨n, h4⟩ := h3
      exact h n (a, x) ⟨hc, h4⟩ rfl
  rw [e]
  exact (MeasurableSet.iUnion fun n => (isClosedMap_fst_of_compactSpace _ (hKc.inter (hFc n))).measurableSet).compl

/-! ### Scaling the sphere -/

/-- The similarity `z ↦ a z` of the sphere. -/
def scale (a : ℂ) : Sph → Sph := atInfinity (fun z => a * z)

theorem scale_pt (a z : ℂ) : scale a (pt z) = pt (a * z) := rfl

theorem scale_pole (a : ℂ) : scale a pole = pole := rfl

theorem continuousOn_scale : ContinuousOn (fun p : ℂ × Sph => scale p.1 p.2) ({0}ᶜ ×ˢ univ) := by
  rintro ⟨a, x⟩ ⟨ha, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | infty =>
    have e : 𝓝 ((a, (OnePoint.infty : Sph)) : ℂ × Sph) =
        𝓝 a ×ˢ (Filter.map ((↑) : ℂ → Sph) (coclosedCompact ℂ) ⊔ pure OnePoint.infty) := by
      rw [nhds_prod_eq, OnePoint.nhds_infty_eq]
    unfold ContinuousAt
    rw [e, prod_sup, tendsto_sup]
    constructor
    · rw [show (𝓝 a : Filter ℂ) = Filter.map id (𝓝 a) from map_id.symm, prod_map_map_eq, tendsto_map'_iff]
      have h1 : Tendsto (fun p : ℂ × ℂ => p.1 * p.2) (𝓝 a ×ˢ coclosedCompact ℂ) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [norm_mul]
        exact Tendsto.pos_mul_atTop (norm_pos_iff.2 ha) (tendsto_fst.norm)
          (tendsto_norm_cobounded_atTop.comp tendsto_snd)
      refine (OnePoint.tendsto_coe_infty.comp h1).congr fun p => rfl
    · rw [prod_pure, tendsto_map'_iff]
      exact tendsto_const_nhds
  | coe z =>
    have h : ContinuousAt (fun p : ℂ × ℂ => scale p.1 (p.2 : Sph)) (a, z) :=
      (OnePoint.continuous_coe.comp (continuous_fst.mul continuous_snd)).continuousAt
    exact ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff (x := (a, z))).1 h

theorem continuous_scale {a : ℂ} (ha : a ≠ 0) : Continuous (scale a) :=
  continuousOn_scale.comp_continuous (f := fun x : Sph => (a, x)) (by fun_prop) fun _ => ⟨ha, mem_univ _⟩

theorem map_scale {a : ℂ} (ha : a ≠ 0) (p : RawCurve) :
    (Curve.ofRaw p).map (scale a) = Curve.ofRaw ((ContinuousMap.mk (scale a) (continuous_scale ha)).comp p) := by
  rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw isCompact_univ (p := p) (g := scale a) (fun _ => mem_univ _)
    (continuous_scale ha).continuousOn]
  rfl

theorem map_scale_one (f : Curve) : f.map (scale 1) = f := by
  obtain ⟨p, rfl⟩ := ofRaw_surjective f
  rw [map_scale one_ne_zero]
  congr 1
  ext1 u
  show scale 1 (p u) = p u
  induction p u using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg _ (one_mul z)

theorem map_scale_scale {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (f : Curve) :
    (f.map (scale a)).map (scale b) = f.map (scale (b * a)) := by
  obtain ⟨p, rfl⟩ := ofRaw_surjective f
  rw [map_scale ha, map_scale hb, map_scale (mul_ne_zero hb ha)]
  congr 1
  ext1 u
  show scale b (scale a (p u)) = scale (b * a) (p u)
  induction p u using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg _ (mul_assoc b a z).symm

/-- Scaling curves is jointly continuous off `a = 0`. -/
theorem continuousOn_map_scale : ContinuousOn (fun p : ℂ × Curve => p.2.map (scale p.1)) ({0}ᶜ ×ˢ univ) := by
  rintro ⟨a, f⟩ ⟨ha, -⟩
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
  have ha' : a ≠ 0 := ha
  set r := ‖a‖ / 2 with hr
  have hr0 : 0 < r := by have := norm_pos_iff.2 ha'; positivity
  have hsub : Metric.closedBall a r ×ˢ (univ : Set Sph) ⊆ {0}ᶜ ×ˢ univ := by
    refine prod_mono (fun b hb => ?_) subset_rfl
    rw [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    rw [Metric.mem_closedBall, dist_zero_left, hr] at hb
    linarith [norm_pos_iff.2 ha']
  have hu := ((isCompact_closedBall a r).prod (isCompact_univ (X := Sph))).uniformContinuousOn_of_continuous
    (continuousOn_scale.mono hsub)
  obtain ⟨δ, hδ, hfd⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 4) (by positivity)
  refine ⟨min (min δ r) 1, by positivity, fun {q} hq => ?_⟩
  obtain ⟨b, g⟩ := q
  rw [Prod.dist_eq, max_lt_iff] at hq
  have hba : dist b a < min δ r := hq.1.trans_le (min_le_left _ _)
  have hb : b ∈ Metric.closedBall a r := Metric.mem_closedBall.2 (hba.trans_le (min_le_right _ _)).le
  have hb0 : b ≠ 0 := (hsub (mk_mem_prod hb (mem_univ (pt 0)))).1
  obtain ⟨p, hp⟩ := ofRaw_surjective f
  obtain ⟨p', hp'⟩ := ofRaw_surjective g
  have hgf : matchCost p' p < δ := by
    rw [← dist_ofRaw, hp, hp']
    exact hq.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨e, he⟩ := exists_mc_lt hgf
  show dist (g.map (scale b)) (f.map (scale a)) < ε
  rw [← hp, ← hp', map_scale hb0, map_scale ha', dist_ofRaw]
  refine lt_of_le_of_lt (matchCost_le_mc _ _ e) (lt_of_le_of_lt (mc_le _ _ e (r := π / 2 * (ε / 4)) fun u => ?_) ?_)
  · show sdist (scale b (p' u)) (scale a (p (e u))) ≤ π / 2 * (ε / 4)
    have h1 : dist (p' u) (p (e u)) < δ :=
      (dist_le_sdist _ _).trans_lt ((le_mc p' p e u).trans_lt he)
    have h2 := hfd (b, p' u) (mk_mem_prod hb (mem_univ _)) (a, p (e u))
      (mk_mem_prod (Metric.mem_closedBall_self hr0.le) (mem_univ _))
      (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hba.trans_le (min_le_left _ _), h1⟩)
    exact (sdist_le_dist _ _).trans (mul_le_mul_of_nonneg_left h2.le (by positivity))
  · have := Real.pi_lt_four
    nlinarith

end MoT.Pf.S23_I3
