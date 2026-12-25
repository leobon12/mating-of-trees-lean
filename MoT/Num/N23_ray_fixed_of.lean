import MoT.Num.N23_ray_shift
import MoT.Num.N23_ray_move
import MoT.Pf.S18_N6a
import MoT.Pf.S18_N4w
import MoT.Pf.S20_N5
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N67_1FinClk

/-! # 23.6: the rays at a fixed time, from the lemmas on the rays from marks

The time `t` of the statement is not the visit of a mark. Seen from `t` the curve has the same law, and the marks `y + u`,
with `u` a fixed point, are seen as the marks `y + v` with `v = u - η(t)`. For a fixed `v` the curve seen from `t` can be
taken to be any curve of the law, and for it the marks `0` and `y + v` are fixed marks. So for Lebesgue almost every `u`
the lengths between the ray from `η(t)` and the rays from the marks `y + u` are finite, and small for the marks visited
near `t`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N32_3Fin

namespace MoT.N23.Piece

open MoT.N23 MoT.Sfc

/-- The walk at the time `t + a` is the moved walk at the time `a` of the curve seen from `t`. -/
lemma ray_walk_shift (k : ℝ) (c : Contour) (t a : ℝ) (i : Side) {Φ : Sph ≃ₜ Sph} (hΦ : ⇑Φ = IGBlueprint.translate (c.η t)) :
    walk k c (t + a) i = (walk k (reroot c t) a i).map Φ := by
  obtain ⟨Ψ, h1, h2, h3⟩ := ray_translate ((reroot c t).η a)
  obtain ⟨Θ, k1, k2, k3⟩ := ray_translate (c.η (t + a))
  obtain ⟨Φ', m1, m2, m3⟩ := ray_translate (c.η t)
  have hΦ' : Φ = Φ' := by
    refine Homeomorph.ext fun p => ?_
    rw [hΦ, m1]
  have e : Φ ∘ Ψ = Θ := by
    rw [hΦ']
    funext p
    induction p using OnePoint.rec with
    | infty =>
      show Φ' (Ψ pole) = Θ pole
      rw [h3, m3, k3]
    | coe z =>
      show Φ' (Ψ (pt z)) = Θ (pt z)
      rw [h2, m2, k2]
      congr 1
      show z + (c.η (t + a) - c.η t) + c.η t = z + c.η (t + a)
      ring
  unfold walk
  rw [reroot_reroot, ← h1, ← k1,
    IGBlueprint.Lib.N67_1Fin.map_map' Ψ.continuous.continuousOn Φ.continuous.continuousOn, e]

/-- The first visit of `w`, read from the curve seen from the time `t`. -/
lemma ray_through {c : Contour} (hc : c ∈ Gd) (t : ℝ) (w : ℂ) :
    c.through w = t + (reroot c t).through (w - c.η t) := by
  set S : Set ℝ := c.η ⁻¹' {w} with hS
  have hne : S.Nonempty := hc.2 w
  have hbd : BddBelow S := by
    have h : ∀ᶠ s in atBot, pt (c.η s) ≠ pt w := hc.1.2.1.eventually_ne (OnePoint.infty_ne_coe w)
    obtain ⟨a, ha⟩ := h.exists_forall_of_atBot
    refine ⟨a, fun s hs => ?_⟩
    by_contra hlt
    have hs' : c.η s = w := hs
    exact ha s (le_of_lt (not_le.1 hlt)) (by rw [hs'])
  have e : (reroot c t).η ⁻¹' {w - c.η t} = OrderIso.addLeft (-t) '' S := by
    ext s
    constructor
    · intro h
      have h' : c.η (t + s) - c.η t = w - c.η t := h
      refine ⟨t + s, sub_left_inj.1 h', ?_⟩
      show -t + (t + s) = s
      ring
    · rintro ⟨r, hr, rfl⟩
      have hr' : c.η r = w := hr
      show c.η (t + (-t + r)) - c.η t = w - c.η t
      rw [add_neg_cancel_left, hr']
  rw [Contour.through, Contour.through, e, ← (OrderIso.addLeft (-t)).map_csInf' hne hbd]
  show sInf S = t + (-t + sInf S)
  ring

/-- The two walks from the first visit of a fixed point start there and end at `∞`. -/
lemma ray_ends (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) : ∀ᵐ c ∂curveLaw γ, ∀ i,
    (walk (γ ^ 2) c (c.through w) i).start = pt w ∧ (walk (γ ^ 2) c (c.through w) i).finish = pole := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
  have h0 : ∀ᵐ c ∂curveLaw γ, ∀ i, (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through w))).start = pt 0 ∧
      (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through w))).finish = pole := by
    refine ae_of_ae_map (p := fun d => ∀ i, (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i d).start = pt 0 ∧
      (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i d).finish = pole) h.1 ?_
    rw [h.2]
    exact MoT.Pf.S18_N4w.ae_ends γ hγ
  filter_upwards [h0, MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)] with c hc hmd i
  obtain ⟨Φ, h1, h2, h3⟩ := ray_translate w
  have e : walk (γ ^ 2) c (c.through w) i =
      (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through w))).map Φ := by
    rw [MoT.Pf.S18_N6.walk_mark hmd, h1]
    rfl
  rw [e, IGBlueprint.Lib.N53_2Fin.start_map_on Φ.continuous.continuousOn,
    IGBlueprint.QGrow.finish_map' _ _ Φ.continuous.continuousOn, (hc i).1, (hc i).2, h2, zero_add, h3]
  exact ⟨rfl, rfl⟩

attribute [local irreducible] rayLen

/-- The sum of the two lengths up to the merger, as a function of the two curves. -/
def rayD (γ : ℝ) (A B : Curve) : ℝ≥0∞ :=
  rayLen (dim γ) A (A.merger B).1 + rayLen (dim γ) B (A.merger B).2

lemma ray_meas_D (γ : ℝ) : Measurable fun p : Curve × Curve => rayD γ p.1 p.2 := by
  have hm : Measurable fun p : Curve × Curve => p.1.merger p.2 := CurveMeas.measurable_merger
  have h1 : Measurable fun p : Curve × Curve => ((p.1, (p.1.merger p.2).1) : Curve × ℝ) := measurable_fst.prodMk hm.fst
  have h2 : Measurable fun p : Curve × Curve => ((p.2, (p.1.merger p.2).2) : Curve × ℝ) := measurable_snd.prodMk hm.snd
  have h3 := (ray_meas_len (dim γ)).comp h1
  have h4 := (ray_meas_len (dim γ)).comp h2
  exact h3.add h4

/-- The merger of two curves is the least point of their common tails. -/
def rayLeast (A B : Curve) : Prop := CurveMeas.sig (A.rep, B.rep) ∈ CurveMeas.T (A.rep, B.rep)

lemma ray_least_iff (A B : Curve) : IsLeast (A.tailPairs B) (A.merger B) ↔ rayLeast A B := by
  rw [rayLeast, CurveMeas.tailPairs_eq]
  constructor
  · intro h
    exact (CurveMeas.isLeast_sig_iff _).1 ⟨_, h⟩
  · intro h
    rw [CurveMeas.merger_eq, ite_eq_left h]
    exact CurveMeas.isLeast_sig h

lemma ray_least_mem {A B : Curve} (h : rayLeast A B) :
    (A.merger B).1 ∈ Ioo (0 : ℝ) 1 ∧ (A.merger B).2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := ((ray_least_iff A B).2 h).1
  rw [CurveMeas.tailPairs_eq] at h1
  exact h1.1

lemma ray_meas_least : MeasurableSet {p : Curve × Curve | rayLeast p.1 p.2} := by
  have hR : Measurable fun p : Curve × Curve => (p.1.rep, p.2.rep) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have hS : MeasurableSet {x : RawCurve × RawCurve | CurveMeas.sig x ∈ CurveMeas.T x} := by
    have e : {x : RawCurve × RawCurve | CurveMeas.sig x ∈ CurveMeas.T x} =
        CurveMeas.sig ⁻¹' CurveMeas.box ∩ (fun x => (x, CurveMeas.sig x)) ⁻¹' CurveMeas.tailRel := rfl
    rw [e]
    exact (CurveMeas.measurable_sig (isOpen_Ioo.prod isOpen_Ioo).measurableSet).inter
      ((measurable_id.prodMk CurveMeas.measurable_sig) CurveMeas.isClosed_tailRel.measurableSet)
  exact hR hS

/-- The length of a moved curve up to the moved time. -/
lemma ray_half {γ : ℝ} {A : Curve} (hne : A.start ≠ A.finish) {Φ : Sph ≃ₜ Sph} {v : ℂ}
    (hΦ : ∀ z, Φ (pt z) = pt (z + v))
    (h : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (A.map Φ) μ) {e : ℝ ≃o ℝ} (H : MoT.Pf.S19_AtTime.Timed A Φ e)
    {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : contentOf γ (A.map Φ) (Icc 0 (e m)) = rayLen (dim γ) A m := by
  obtain ⟨μ, hμ⟩ := h
  have hs : ∀ z, Φ.symm (pt z) = pt (z + -v) := fun z => by
    rw [Φ.symm_apply_eq, hΦ, neg_add_cancel_right]
  have hne' : (A.map Φ).start ≠ (A.map Φ).finish := by
    rw [IGBlueprint.Lib.N53_2Fin.start_map_on Φ.continuous.continuousOn,
      IGBlueprint.QGrow.finish_map' _ _ Φ.continuous.continuousOn]
    exact fun h => hne (Φ.injective h)
  obtain ⟨f, F⟩ := MoT.Pf.S19_AtTime.exists_timed hne' Φ.symm
  have hν := ray_content_move hμ F hs
  rw [MoT.Pf.S19_AtTime.map_symm_map] at hν
  have h1 := ray_content_move hν H hΦ
  have h2 : contentOf γ (A.map Φ) = (μ.map f).map e := (ray_contentOf hμ).trans (ray_content_unique hμ h1)
  have h3 : e ⁻¹' Icc 0 (e m) = Icc 0 m := by
    rw [e.preimage_Icc, e.symm_apply_apply, show e.symm 0 = 0 from e.symm_apply_eq.2 H.zero.symm]
  have hem : Measurable e := e.toHomeomorph.measurable
  rw [h2, Measure.map_apply hem measurableSet_Icc, h3, ray_len_eq hν hm]

/-- The two lengths of two moved curves are those of the curves. -/
lemma ray_move_sum {γ : ℝ} {A B : Curve} (hA : A.start ≠ A.finish) (hB : B.start ≠ B.finish) {Φ : Sph ≃ₜ Sph} {v : ℂ}
    (hΦ : ∀ z, Φ (pt z) = pt (z + v)) (hl : rayLeast A B)
    (hcA : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (A.map Φ) μ)
    (hcB : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (B.map Φ) μ) :
    contentOf γ (A.map Φ) (Icc 0 ((A.map Φ).merger (B.map Φ)).1) +
      contentOf γ (B.map Φ) (Icc 0 ((A.map Φ).merger (B.map Φ)).2) = rayD γ A B := by
  obtain ⟨e, H⟩ := MoT.Pf.S19_AtTime.exists_timed hA Φ
  obtain ⟨f, F⟩ := MoT.Pf.S19_AtTime.exists_timed hB Φ
  rw [MoT.Pf.S19_AtTime.merger_move H F ((ray_least_iff A B).2 hl), ray_half hA hΦ hcA H (ray_least_mem hl).1,
    ray_half hB hΦ hcB F (ray_least_mem hl).2]
  rfl

/-- What is asked of a curve `c` seen from a time and of the shift `v` of the marks. -/
def rayGood (γ : ℝ) (y : ℕ → ℂ) (c : Contour) (v : ℂ) : Prop :=
  ∀ i : Side,
    (∀ n : ℕ, (rayLeast (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0))
          (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v)) ∧
        rayLeast (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v))
          (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0))) ∧
      rayD γ (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0))
        (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v)) ≠ ∞ ∧
      rayD γ (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v))
        (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0)) ≠ ∞) ∧
    ∀ j : ℕ, ∃ m : ℕ, ∀ n : ℕ, |fst (y n + v) c| < 1 / ((m : ℝ) + 1) →
      rayD γ (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0))
          (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v)) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      rayD γ (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v))
          (MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0)) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))

attribute [local irreducible] rayD MoT.Pf.S18_WalkMeas.walkFrom in
lemma ray_meas_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ) :
    MeasurableSet {p : Contour × ℂ | rayGood γ y p.1 p.2} := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  refine measurableSet_setOfPred.2 (Measurable.forall fun i => ?_)
  have hA : Measurable fun p : Contour × ℂ => MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (p.1, 0) :=
    (MoT.Pf.S18_WalkMeas.measurable_walkFrom hk i).comp (measurable_fst.prodMk measurable_const)
  have hB : ∀ n, Measurable fun p : Contour × ℂ => MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (p.1, y n + p.2) := fun n =>
    (MoT.Pf.S18_WalkMeas.measurable_walkFrom hk i).comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hD : ∀ {f g : Contour × ℂ → Curve}, Measurable f → Measurable g → Measurable fun p => rayD γ (f p) (g p) :=
    fun hf hg => Measurable.comp (g := fun p : Curve × Curve => rayD γ p.1 p.2) (ray_meas_D γ) (hf.prodMk hg)
  have hL : ∀ {f g : Contour × ℂ → Curve}, Measurable f → Measurable g → Measurable fun p => rayLeast (f p) (g p) :=
    fun hf hg => measurableSet_setOfPred.1 ((hf.prodMk hg) ray_meas_least)
  have hτ : ∀ n, Measurable fun p : Contour × ℂ => fst (y n + p.2) p.1 := fun n =>
    Measurable.comp (g := fun q : Contour × ℂ => fst q.2 q.1) MoT.Pf.S18_N8.meas_fst_joint
      (measurable_fst.prodMk (measurable_const.add measurable_snd))
  have hle : ∀ {f : Contour × ℂ → ℝ≥0∞} (a : ℝ≥0∞), Measurable f → Measurable fun p => f p ≤ a := fun a hf =>
    measurableSet_setOfPred.1 (measurableSet_le hf measurable_const)
  have hne : ∀ {f : Contour × ℂ → ℝ≥0∞}, Measurable f → Measurable fun p => f p ≠ ∞ := fun hf =>
    (measurableSet_setOfPred.1 (measurableSet_eq_fun hf measurable_const)).not
  refine Measurable.and (Measurable.forall fun n => ?_) (Measurable.forall fun j => Measurable.exists fun m =>
    Measurable.forall fun n => ?_)
  · exact ((hL hA (hB n)).and (hL (hB n) hA)).and ((hne (hD hA (hB n))).and (hne (hD (hB n) hA)))
  · exact (measurableSet_setOfPred.1 (measurableSet_lt (continuous_abs.measurable.comp (hτ n))
      measurable_const)).imp ((hle _ (hD hA (hB n))).and (hle _ (hD (hB n) hA)))

/-- The sum of the lengths of two walks which have content measures and merge is their distance. -/
lemma ray_D_dist {γ : ℝ} {c : Contour} {s t : ℝ} {i : Side} {A B : Curve} (eA : walk (γ ^ 2) c t i = A)
    (eB : walk (γ ^ 2) c s i = B) (hne : A ≠ B) (hl : rayLeast A B)
    (hA : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) A μ) (hB : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) B μ) :
    rayD γ A B = rayDist γ c s t i := by
  obtain ⟨μ, hμ⟩ := hA
  obtain ⟨ν, hν⟩ := hB
  unfold rayDist
  simp only [eA, eB]
  rw [ite_eq_right hne, rayD, ray_len_eq hμ (ray_least_mem hl).1, ray_len_eq hν (ray_least_mem hl).2, ray_contentOf hμ,
    ray_contentOf hν]

/-- For a fixed shift of the marks, other than the ones which put a mark at `0`, almost every curve is good. -/
lemma ray_good_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hsmall : ∀ z : ℕ → ℂ, DenseRange z → ∀ᵐ c ∂curveLaw γ, ∀ i, Small γ c i (markTimes c z))
    (hcont : ∀ (S : Set ℝ), S.Countable → ∀ z : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ s ∈ S ∪ markTimes c z,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (walk (γ ^ 2) c s i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) (v : ℂ) (hv : ∀ n, y n + v ≠ 0) :
    ∀ᵐ c ∂curveLaw γ, rayGood γ y c v := by
  set z : ℕ → ℂ := fun n => Nat.casesOn n 0 fun m => y m + v with hz
  have hz0 : z 0 = 0 := rfl
  have hzs : ∀ n, z (n + 1) = y n + v := fun n => rfl
  have hzd : DenseRange z := by
    have h : DenseRange fun n => y n + v :=
      (Homeomorph.addRight v).surjective.denseRange.comp hy (Homeomorph.addRight v).continuous
    refine Dense.mono ?_ h
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  have hends : ∀ᵐ c ∂curveLaw γ, ∀ n, ∀ i, (walk (γ ^ 2) c (c.through (z n)) i).start = pt (z n) ∧
      (walk (γ ^ 2) c (c.through (z n)) i).finish = pole := ae_all_iff.2 fun n => ray_ends γ hγ (z n)
  filter_upwards [hsmall z hzd, hcont ∅ countable_empty z, MoT.Pf.S18_N6.merge_marks γ hγ z,
    MoT.Pf.S18_WalkMeas.walkFrom_eq hγ, curveLaw_good hγ, ray_ae_area γ hγ, hends]
    with c hsm hco hme hwf hg harea hen i
  have h0 : c.through 0 = 0 := hg.2
  set A : Curve := walk (γ ^ 2) c 0 i with hAd
  have eA : MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, 0) = A := by rw [hwf, h0]
  set τ : ℕ → ℝ := fun n => c.through (y n + v) with hτ
  set B : ℕ → Curve := fun n => walk (γ ^ 2) c (τ n) i with hBd
  have eB : ∀ n, MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (c, y n + v) = B n := fun n => by rw [hwf]
  have m0 : (0 : ℝ) ∈ markTimes c z := ⟨0, by simp only [hz0, h0]⟩
  have mτ : ∀ n, τ n ∈ markTimes c z := fun n => ⟨n + 1, rfl⟩
  have hcA : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) A μ := hco i 0 (Or.inr m0)
  have hcB : ∀ n, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (B n) μ := fun n => hco i _ (Or.inr (mτ n))
  have hne : ∀ n, A ≠ B n := fun n h => by
    have h1 := (hen 0 i).1
    rw [hz0, h0] at h1
    have h2 := (hen (n + 1) i).1
    rw [hzs] at h2
    have h3 : (pt 0 : Sph) = pt (y n + v) := h1.symm.trans ((congrArg Curve.start h).trans h2)
    exact hv n (OnePoint.coe_injective h3).symm
  have hl : ∀ n, rayLeast A (B n) ∧ rayLeast (B n) A := fun n => by
    have h1 := hme 0 (n + 1) (by rw [hz0, hzs]; exact (hv n).symm) i
    have h2 := hme (n + 1) 0 (by rw [hz0, hzs]; exact hv n) i
    simp only [hz0, hzs, h0] at h1 h2
    exact ⟨(ray_least_iff _ _).1 h1, (ray_least_iff _ _).1 h2⟩
  have d1 : ∀ n, rayD γ A (B n) = rayDist γ c (τ n) 0 i := fun n =>
    ray_D_dist rfl rfl (hne n) (hl n).1 hcA (hcB n)
  have d2 : ∀ n, rayD γ (B n) A = rayDist γ c 0 (τ n) i := fun n =>
    ray_D_dist rfl rfl (hne n).symm (hl n).2 (hcB n) hcA
  refine ⟨fun n => ?_, fun j => ?_⟩
  · simp only [eA, eB]
    refine ⟨hl n, ?_, ?_⟩
    · rw [d1]
      exact (hsm i).1 _ (mτ n) 0 m0
    · rw [d2]
      exact (hsm i).1 0 m0 _ (mτ n)
  obtain ⟨δ, hδ, h⟩ := (hsm i).2 1 (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
  refine ⟨m, fun n hn => ?_⟩
  have hfst : fst (y n + v) c = τ n := ite_eq_left harea.1
  rw [hfst] at hn
  have h1 := lt_min_iff.1 (hn.trans hm)
  have a0 : |(0 : ℝ)| ≤ 1 := by simp
  simp only [eA, eB, d1, d2]
  exact ⟨h _ (mτ n) 0 m0 h1.2.le a0 (by rw [sub_zero]; exact h1.1),
    h 0 m0 _ (mτ n) a0 h1.2.le (by rw [zero_sub, abs_neg]; exact h1.1)⟩

/-- **The rays at a fixed time**, from the small distances, the triangle inequality, the additivity and the content
measures for the rays from marks and from countably many fixed times. -/
theorem ray_fixed_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hsmall : ∀ z : ℕ → ℂ, DenseRange z → ∀ᵐ c ∂curveLaw γ, ∀ i, Small γ c i (markTimes c z))
    (htri : ∀ (S : Set ℝ), S.Countable → ∀ z : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ r ∈ S ∪ markTimes c z,
      ∀ s ∈ S ∪ markTimes c z, ∀ t ∈ S ∪ markTimes c z, rayDist γ c r t i ≤ rayDist γ c r s i + rayDist γ c s t i)
    (hcoc : ∀ (S : Set ℝ), S.Countable → ∀ z : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, ∀ i,
      (∀ s ∈ S ∪ markTimes c z, ∀ t ∈ S ∪ markTimes c z, rayDist γ c s t i ≠ ∞) → Additive γ c i (S ∪ markTimes c z))
    (hcont : ∀ (S : Set ℝ), S.Countable → ∀ z : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ s ∈ S ∪ markTimes c z,
      ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (walk (γ ^ 2) c s i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) (t : ℝ) :
    ∃ ρ : Measure (ℕ → ℂ), IsProbabilityMeasure ρ ∧ ∀ᵐ p ∂(curveLaw γ).prod ρ, range y ⊆ range p.2 ∧
      ∀ i, Small γ p.1 i (insert t (markTimes p.1 p.2)) ∧ Additive γ p.1 i (insert t (markTimes p.1 p.2)) := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hshift := ray_shift γ hγ t
  have hrm := ray_meas_reroot t
  have back : ∀ {p : Contour → Prop}, (∀ᵐ d ∂curveLaw γ, p d) → ∀ᵐ c ∂curveLaw γ, p (reroot c t) := fun h =>
    ae_of_ae_map hrm.aemeasurable (by rw [hshift]; exact h)
  -- a good shift of the marks
  have hbad : (range fun n => -y n).Countable := countable_range _
  have h1 : ∀ᵐ v ∂(volume : Measure ℂ), ∀ᵐ c ∂curveLaw γ, rayGood γ y c v := by
    filter_upwards [hbad.ae_notMem volume] with v hv
    refine ray_good_ae γ hγ hsmall hcont y hy v fun n h => hv ⟨n, ?_⟩
    exact neg_eq_of_add_eq_zero_right h
  have h2 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ v ∂(volume : Measure ℂ), rayGood γ y c v :=
    (Measure.ae_ae_comm (p := fun c v => rayGood γ y c v) (ray_meas_good γ hγ y)).2 h1
  have h3 : ∀ᵐ c ∂curveLaw γ, ∀ᵐ u ∂(volume : Measure ℂ), rayGood γ y (reroot c t) (u - c.η t) := by
    filter_upwards [back (p := fun d => ∀ᵐ v ∂(volume : Measure ℂ), rayGood γ y d v) h2] with c hc
    exact (measurePreserving_sub_right volume (c.η t)).quasiMeasurePreserving.ae hc
  have hm3 : MeasurableSet {p : Contour × ℂ | rayGood γ y (reroot p.1 t) (p.2 - p.1.η t)} :=
    ((hrm.comp measurable_fst).prodMk (measurable_snd.sub ((meas_eval t).comp measurable_fst)))
      (ray_meas_good γ hγ y)
  obtain ⟨u, hu⟩ := ((Measure.ae_ae_comm (p := fun c u => rayGood γ y (reroot c t) (u - c.η t)) hm3).1 h3).exists
  -- the marks
  set z : ℕ → ℂ := fun n => if n % 2 = 0 then y (n / 2) else y (n / 2) + u with hz
  have hze : ∀ n, z (2 * n) = y n := fun n => by
    simp only [hz, Nat.mul_mod_right, ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀]
  have hzo : ∀ n, z (2 * n + 1) = y n + u := fun n => by
    have a1 : (2 * n + 1) % 2 = 1 := by omega
    have a2 : (2 * n + 1) / 2 = n := by omega
    simp only [hz, a1, a2, one_ne_zero, ite_false]
  have hsub : range y ⊆ range z := by
    rintro _ ⟨n, rfl⟩
    exact ⟨2 * n, hze n⟩
  have hzd : DenseRange z := Dense.mono hsub hy
  have hyu : DenseRange fun n => y n + u :=
    (Homeomorph.addRight u).surjective.denseRange.comp hy (Homeomorph.addRight u).continuous
  refine ⟨Measure.dirac z, inferInstance, ?_⟩
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right z).ae_map_iff]
  have hends : ∀ᵐ c ∂curveLaw γ, ∀ n, ∀ i, (walk (γ ^ 2) c (c.through (y n + u)) i).start = pt (y n + u) ∧
      (walk (γ ^ 2) c (c.through (y n + u)) i).finish = pole := ae_all_iff.2 fun n => ray_ends γ hγ (y n + u)
  have hends0 := back (p := fun d => ∀ i, (walk (γ ^ 2) d (d.through 0) i).start = pt 0 ∧
    (walk (γ ^ 2) d (d.through 0) i).finish = pole) (ray_ends γ hγ 0)
  filter_upwards [hu, hsmall z hzd, htri {t} (countable_singleton t) z, hcoc {t} (countable_singleton t) z,
    hcont {t} (countable_singleton t) z, curveLaw_good hγ, ray_ae_area γ hγ,
    back (MoT.Pf.S18_WalkMeas.walkFrom_eq hγ), back (curveLaw_good hγ), back (ray_ae_area γ hγ), hends, hends0]
    with c hgood hsm htr hco hct hg harea hwf hg' harea' hen hen0
  refine ⟨hsub, fun i => ?_⟩
  obtain ⟨Φ, hΦ1, hΦ2, -⟩ := ray_translate (c.η t)
  set d : Contour := reroot c t with hd
  have h0 : d.through 0 = 0 := hg'.2
  set τ : ℕ → ℝ := fun n => d.through (y n + (u - c.η t)) with hτ
  set b : ℕ → ℝ := fun n => c.through (y n + u) with hb
  have hbτ : ∀ n, b n = t + τ n := fun n => by
    show c.through (y n + u) = t + d.through (y n + (u - c.η t))
    rw [ray_through harea.1 t, add_sub_assoc]
  set A : Curve := walk (γ ^ 2) d 0 i with hAd
  set B : ℕ → Curve := fun n => walk (γ ^ 2) d (τ n) i with hBd
  have eA : MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (d, 0) = A := by rw [hwf, h0]
  have eB : ∀ n, MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (d, y n + (u - c.η t)) = B n := fun n => by rw [hwf]
  have mA : walk (γ ^ 2) c t i = A.map Φ := by
    have h := ray_walk_shift (γ ^ 2) c t 0 i hΦ1
    rwa [add_zero] at h
  have mB : ∀ n, walk (γ ^ 2) c (b n) i = (B n).map Φ := fun n => by
    rw [hbτ]
    exact ray_walk_shift (γ ^ 2) c t (τ n) i hΦ1
  set M : Set ℝ := markTimes c z with hM
  have mb : ∀ n, b n ∈ M := fun n => ⟨2 * n + 1, by simp only [hzo, hb]⟩
  have hcA : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (A.map Φ) μ := mA ▸ hct i t (Or.inl rfl)
  have hcB : ∀ n, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) ((B n).map Φ) μ := fun n => mB n ▸ hct i _ (Or.inr (mb n))
  have hsA : A.start ≠ A.finish := by
    have h := hen0 i
    rw [h0] at h
    rw [h.1, h.2]
    exact OnePoint.coe_ne_infty _
  have hsB : ∀ n, (B n).start ≠ (B n).finish := fun n heq => by
    have h : ((B n).map Φ).start = ((B n).map Φ).finish := by
      rw [IGBlueprint.Lib.N53_2Fin.start_map_on Φ.continuous.continuousOn,
        IGBlueprint.QGrow.finish_map' _ _ Φ.continuous.continuousOn, heq]
    rw [← mB n, (hen n i).1, (hen n i).2] at h
    exact OnePoint.coe_ne_infty _ h
  have hgd := hgood i
  simp only [eA, eB] at hgd
  have q1 : ∀ n, rayDist γ c (b n) t i ≤ rayD γ A (B n) := fun n => by
    rw [← ray_move_sum hsA (hsB n) hΦ2 (hgd.1 n).1.1 hcA (hcB n)]
    unfold rayDist
    simp only [mA, mB]
    split_ifs
    · exact zero_le
    · exact le_rfl
  have q2 : ∀ n, rayDist γ c t (b n) i ≤ rayD γ (B n) A := fun n => by
    rw [← ray_move_sum (hsB n) hsA hΦ2 (hgd.1 n).1.2 (hcB n) hcA]
    unfold rayDist
    simp only [mA, mB]
    split_ifs
    · exact zero_le
    · exact le_rfl
  have tS : t ∈ ({t} : Set ℝ) ∪ M := Or.inl rfl
  have mS : ∀ a ∈ M, a ∈ ({t} : Set ℝ) ∪ M := fun a ha => Or.inr ha
  have self : rayDist γ c t t i = 0 := ite_eq_left rfl
  have fin : ∀ s ∈ insert t M, ∀ a ∈ insert t M, rayDist γ c s a i ≠ ∞ := by
    rintro s (hs | hs) a (ha | ha)
    · rw [hs, ha, self]
      exact ENNReal.zero_ne_top
    · rw [hs]
      refine ne_top_of_le_ne_top ?_ (htr i t tS (b 0) (mS _ (mb 0)) a (mS a ha))
      exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (hgd.1 0).2.2 (q2 0), (hsm i).1 _ (mb 0) a ha⟩
    · rw [ha]
      refine ne_top_of_le_ne_top ?_ (htr i s (mS s hs) (b 0) (mS _ (mb 0)) t tS)
      exact ENNReal.add_ne_top.2 ⟨(hsm i).1 s hs _ (mb 0), ne_top_of_le_ne_top (hgd.1 0).2.1 (q1 0)⟩
    · exact (hsm i).1 s hs a ha
  refine ⟨⟨fin, fun T ε hε => ?_⟩, ?_⟩
  swap
  · have e : insert t M = {t} ∪ M := (singleton_union).symm
    rw [e] at fin ⊢
    exact hco i fin
  obtain ⟨δ1, hδ1, hsm1⟩ := (hsm i).2 (|T| + 1) (ε / 2) (half_pos hε)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := hgd.2 j
  set δ : ℝ := min (δ1 / 2) (min (1 / ((m : ℝ) + 1)) 1) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hδ1) (lt_min (by positivity) one_pos)
  have hδa : δ ≤ δ1 / 2 := min_le_left _ _
  have hδb : δ ≤ 1 / ((m : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have near : ∃ n, |t - b n| < δ := by
    obtain ⟨n, hn⟩ := MoT.Pf.S20_N5.marks_dense _ c hg.1.2.2 hg.1.1 hg.1.2.1 _ hyu (t - δ) (t + δ) (by linarith)
    refine ⟨n, abs_lt.2 ⟨?_, ?_⟩⟩
    · have : b n < t + δ := hn.2
      linarith
    · have : t - δ < b n := hn.1
      linarith
  obtain ⟨n, hn⟩ := near
  have hτn : |fst (y n + (u - c.η t)) d| < 1 / ((m : ℝ) + 1) := by
    have e : fst (y n + (u - c.η t)) d = τ n := ite_eq_left harea'.1
    have e' : |τ n| = |t - b n| := by rw [hbτ, sub_add_cancel_left, abs_neg]
    rw [e, e']
    exact hn.trans_le hδb
  have hD := hm n hτn
  have hsum : ENNReal.ofReal (1 / ((j : ℝ) + 1)) + ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (half_pos hε).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have bwin : |b n| ≤ |T| + 1 ∨ ¬ |t| ≤ T := by
    by_cases h : |t| ≤ T
    · refine Or.inl ?_
      have h1 := abs_sub_abs_le_abs_sub (b n) t
      rw [abs_sub_comm] at h1
      have h2 := le_abs_self T
      linarith
    · exact Or.inr h
  have awin : ∀ a : ℝ, |a| ≤ T → |a| ≤ |T| + 1 := fun a ha => by
    have := le_abs_self T
    linarith
  have close : ∀ a : ℝ, |t - a| < δ → |a - b n| < δ1 := fun a ha => by
    have h1 := abs_sub_le a t (b n)
    rw [abs_sub_comm a t] at h1
    linarith
  refine ⟨δ, hδ0, ?_⟩
  rintro s (hs | hs) a (ha | ha) hsT haT hsa
  · rw [hs, ha, self]
    exact zero_le
  · rw [hs] at hsT hsa ⊢
    have hbw : |b n| ≤ |T| + 1 := bwin.resolve_right (not_not.2 hsT)
    have hab := close a hsa
    rw [abs_sub_comm] at hab
    refine (htr i t tS (b n) (mS _ (mb n)) a (mS a ha)).trans (le_trans ?_ hsum)
    exact add_le_add ((q2 n).trans hD.2) (hsm1 _ (mb n) a ha hbw (awin a haT) (by rwa [abs_sub_comm] at hab ⊢))
  · rw [ha] at haT hsa ⊢
    have hbw : |b n| ≤ |T| + 1 := bwin.resolve_right (not_not.2 haT)
    rw [abs_sub_comm] at hsa
    refine (htr i s (mS s hs) (b n) (mS _ (mb n)) t tS).trans (le_trans ?_ hsum)
    rw [add_comm (ENNReal.ofReal _)]
    exact add_le_add (hsm1 s hs _ (mb n) (awin s hsT) hbw (close s hsa)) ((q1 n).trans hD.1)
  · refine hsm1 s hs a ha (awin s hsT) (awin a haT) (hsa.trans_le (hδa.trans (by linarith))) |>.trans ?_
    exact ENNReal.ofReal_le_ofReal (by linarith)

end MoT.N23.Piece
