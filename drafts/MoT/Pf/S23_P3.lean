import MoT.Pf.S23_P2
import MoT.Pf.S23_P3b
import MoT.Pf.S23_P3c
import IGBlueprint.S25FieldsData
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N8_1FinSb
import LQGMetric.Field.StandardBorelRange

/-!
23.P3: a Borel set of fields of `B₄` modulo constants which says, up to a null set, that some interval of
the space-filling curve between two rational points is thin.

An interval between two seeds is the inside of the closed walk of their flow lines. If the interval stays in
`B₃`, the walk is read from the flow lines until they leave `B_{7/2}`, and these are functions of the field
on `B_{15/4}`. So the event is determined by the field on `B₄`, and Lusin's separation theorem gives the
Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace MoT.Pf.S23_P3

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)
open IGBlueprint.Lib.N32_1Fin (World pth cv wlk rays worldStep least)
open IGBlueprint.Lib.N32_2Fin (reduce_law)
open MoT.Sfc (ThinPiece)
open MoT.Pf.S23_P3a MoT.Pf.S23_P3b MoT.Pf.S23_P3c

/-! ### Separation of the images of two Borel sets -/

lemma borel_separation {α γ : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace γ]
    [StandardBorelSpace γ] {f : α → γ} (hf : Measurable f) {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : Disjoint (f '' s) (f '' t)) :
    ∃ U : Set γ, f '' s ⊆ U ∧ Disjoint (f '' t) U ∧ MeasurableSet U := by
  let := upgradeStandardBorel α
  let := upgradeStandardBorel γ
  exact (hs.analyticSet_image hf).measurablySeparable (ht.analyticSet_image hf) h

/-! ### The walk has finite points only -/

lemma half_fin {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ} (W : World k e e' S) (hu : u ∈ S)
    (hv : v ∈ S) (huv : u ≠ v) : ((cv e u).joinPath (cv e v)).trace ⊆ range pt := by
  obtain ⟨s, t, h, hl⟩ := least W hu hv huv
  unfold cv
  rw [joinPath_eq (W.ridge hu) (W.ridge hv) huv h hl,
    IGBlueprint.Lib.N7_3Fin.trace_join (meet_parts (W.ridge hu) (W.ridge hv) h), trace_rev,
    IGBlueprint.Lib.N31_2Fin.crv_part_eq, IGBlueprint.Lib.N31_2Fin.crv_part_eq]
  exact union_subset (image_subset_range _ _) (image_subset_range _ _)

lemma wlk_fin {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ} (W : World k e e' S) (hu : u ∈ S)
    (hv : v ∈ S) (huv : u ≠ v) : (wlk e e' u v).trace ⊆ range pt := by
  unfold wlk
  rw [IGBlueprint.Lib.N7_3Fin.trace_join (halves_meet W hu hv huv).1]
  exact union_subset (half_fin W hu hv huv) (half_fin W.sw hv hu huv.symm)

/-! ### The words on a contour with one visit to each seed -/

variable {q : ℕ → ℂ}

/-- Two seeds have an interval which is thin. -/
def test (q : ℕ → ℂ) (β : ℝ) (c : Contour) : Prop :=
  ∃ i j : ℕ, thinF c.η (tau c.η (q i)) (tau c.η (q j)) β

def fine (q : ℕ → ℂ) (c : Contour) : Prop := Continuous c.η ∧ ∀ i, once c.η (q i)

lemma measurable_eta (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable _))

lemma measurable_test (q : ℕ → ℂ) (β : ℝ) : Measurable (test q β) :=
  Measurable.exists fun i => Measurable.exists fun j =>
    measurable_thinF measurable_eta (measurable_tau measurable_eta (q i))
      (measurable_tau measurable_eta (q j)) β

lemma measurable_fine (q : ℕ → ℂ) : Measurable (fine q) := by
  classical
  have h : Measurable fun c : Contour => @decide (Continuous c.η) (Classical.propDecidable _) :=
    measurable_snd.comp (comap_measurable _)
  have h1 : MeasurableSet {c : Contour | Continuous c.η} := by
    have := h (measurableSet_singleton true)
    simpa [preimage, decide_eq_true_eq] using this
  exact (measurableSet_setOfPred.1 h1).and (Measurable.forall fun i => measurable_once measurable_eta (q i))

lemma through_of {c : Contour} {w : ℂ} {T : ℝ} (hT : ∀ u, c.η u = w ↔ u = T) : c.through w = T := by
  have h : c.η ⁻¹' {w} = {T} := by
    ext u
    exact hT u
  unfold Contour.through
  rw [h, csInf_singleton]

lemma test_iff {c : Contour} {β : ℝ} (hβ : 0 < β) (hc : Continuous c.η)
    (hT : ∀ i u, c.η u = q i ↔ u = c.through (q i)) :
    test q β c ↔ ∃ i j, c.through (q i) < c.through (q j) ∧
      Thin β (c.interval (c.through (q i)) (c.through (q j))) := by
  unfold test
  refine exists_congr fun i => exists_congr fun j => ?_
  rw [tau_eq hc (hT i), tau_eq hc (hT j), thinF_iff hc hβ]
  rfl

lemma thinPiece_iff {c : Contour} {β : ℝ} (hβ : 0 < β) (e : ℕ ≃ ℚ × ℚ) (hc : fine (fun i => MoT.Sfc.ratPoint (e i)) c) :
    ThinPiece c β ↔ test (fun i => MoT.Sfc.ratPoint (e i)) β c := by
  have hT : ∀ i u, c.η u = MoT.Sfc.ratPoint (e i) ↔ u = c.through (MoT.Sfc.ratPoint (e i)) := by
    intro i u
    obtain ⟨T, hT⟩ := (once_iff hc.1).1 (hc.2 i)
    rw [through_of hT]
    exact hT u
  rw [test_iff (q := fun i => MoT.Sfc.ratPoint (e i)) hβ hc.1 hT]
  constructor
  · rintro ⟨a, b, I, rfl, h1, h2, h3⟩
    refine ⟨e.symm a, e.symm b, ?_⟩
    simp only [e.apply_symm_apply]
    refine ⟨lt_of_not_ge fun h => ?_, h1, h2, h3⟩
    have h4 : (c.interval (c.through (MoT.Sfc.ratPoint a)) (c.through (MoT.Sfc.ratPoint b))).Subsingleton :=
      (subsingleton_Icc_of_ge h).image _
    rw [Metric.diam_subsingleton h4] at h2
    norm_num at h2
  · rintro ⟨i, j, -, h1, h2, h3⟩
    exact ⟨e i, e j, _, rfl, h1, h2, h3⟩

lemma thinPiece_mono {c : Contour} {β β' : ℝ} (h : β ≤ β') (hc : ThinPiece c β) : ThinPiece c β' := by
  obtain ⟨a, b, I, hI, h1, h2, h3⟩ := hc
  exact ⟨a, b, I, hI, h1, h2, fun x hx => h3 x ((Metric.ball_subset_ball h).trans hx)⟩

/-! ### The Borel set -/

theorem borel_test {k : ℝ} (hk : flowing k) (β : ℚ) (hβ : 0 < β) :
    ∃ S : Set (ModField (IGBlueprint.ballWin 0 4) (period k)), MeasurableSet S ∧
      ∀ᵐ H ∂wpField (period k),
        (H.part (IGBlueprint.ballWin 0 4) ∈ S ↔ ThinPiece (planeContour k H) β) := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  set en : ℕ ≃ ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm with hen
  set q : ℕ → ℂ := fun i => MoT.Sfc.ratPoint (en i) with hq
  have hqi : Function.Injective q := by
    intro i j h
    have h1 : ((en i).1 : ℝ) = (en j).1 := congrArg Complex.re h
    have h2 : ((en i).2 : ℝ) = (en j).2 := congrArg Complex.im h
    exact en.injective (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  have hqd : DenseRange q := by
    have h : range q = range MoT.Sfc.ratPoint := en.surjective.range_comp MoT.Sfc.ratPoint
    show Dense (range q)
    rw [h]
    exact dense_ratPoint
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  have hr : (sd k).r = period k := sd_r hk
  have hrpos : 0 < (sd k).r := IGBlueprint.Lib.N21_2.seed_r_pos (good hk)
  have hper : 0 < period k := hr ▸ hrpos
  -- the two families of rays
  choose L _ hL _ using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
      (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  have ht : WholeTrees k (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) :=
    ⟨⟨hqd, hqi⟩, fam _ L hL, fam _ R hR⟩
  -- the windows
  set V : ℕ → Window := fun i => win (Metric.ball (-(q i)) (7 / 2)) with hV
  set O : ℕ → Window := fun i => win (Metric.ball (-(q i)) (15 / 4)) with hO
  set B : Window := IGBlueprint.ballWin 0 4 with hB
  set θ : Bool → ℝ := fun b => cond b (π / 2) (-π / 2) with hθ
  have pV : ∀ i, points (V i) = Metric.ball (-(q i)) (7 / 2) := fun i => Metric.isOpen_ball.interior_eq
  have pO : ∀ i, points (O i) = Metric.ball (-(q i)) (15 / 4) := fun i => Metric.isOpen_ball.interior_eq
  have pB : points B = Metric.ball 0 4 := Metric.isOpen_ball.interior_eq
  have hPr : ∀ i, ‖q i‖ < 3 → Pr (V i) (O i) := by
    intro i hi
    have hcl : ∀ s : ℝ, IsCompact (closure (Metric.ball (-(q i)) s)) := fun s =>
      Metric.isBounded_ball.isCompact_closure
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [pV, Metric.mem_ball, dist_zero_left, norm_neg]
      linarith
    · rw [pV]
      exact (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by norm_num))
    · rw [pO]
      exact (convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by norm_num))
    · rw [pV]
      exact hcl _
    · rw [pV, pO]
      exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
    · rw [pO]
      exact hcl _
  have hmaps : ∀ i, ∀ w ∈ points (O i), w + q i ∈ points B := by
    intro i w hw
    rw [pO, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
    rw [pB, Metric.mem_ball, dist_zero_right]
    linarith
  -- the local data of a field on the disk of radius four
  have hmove : ∀ (i : ℕ) (c : ℝ) (g g' : Fld B), fieldCongr (period k) g g' →
      reduceField (sd k).r (moveField (O i) (q i) c g) =
        reduceField (sd k).r (moveField (O i) (q i) c g') := by
    rintro i c g g' ⟨j, rfl⟩
    have h : moveField (O i) (q i) c (shift g (j * period k)) =
        shift (moveField (O i) (q i) c g) (j * (sd k).r) := by
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      rw [IGBlueprint.Lib.N25_2Pin.shift_apply, moveField_apply (hmaps i), moveField_apply (hmaps i),
        IGBlueprint.Lib.N25_2Pin.shift_apply, mass_bk, hr]
      ring
    rw [h, reduce_shift_int]
  set G : ∀ i : ℕ, Bool → ModField B (period k) → ModField (O i) (sd k).r := fun i b =>
    Quot.lift (fun g => reduceField (sd k).r (moveField (O i) (q i) (θ b * (sd k).σ) g))
      (hmove i (θ b * (sd k).σ)) with hGdef
  have hGm : ∀ i b, Measurable (G i b) := by
    intro i b s hs
    have h : Measurable fun g : Fld B =>
        reduceField (sd k).r (moveField (O i) (q i) (θ b * (sd k).σ) g) :=
      (IGBlueprint.Lib.N22_1Fin.measurable_reduceField (sd k).r).comp
        (IGBlueprint.Lib.N28_2Fin.measurable_moveField (hmaps i))
    exact h hs
  set Y : ModField B (period k) → ℕ × Bool → Curve := fun y p =>
    lg hk hG (V p.1) (O p.1) (G p.1 p.2 y) with hY
  have hYm : Measurable Y := Measurable.of_eval fun p => (measurable_lg hk hG _ _).comp (hGm _ _)
  set π₄ : PlaneField → ModField B (period k) := fun x => reduceField (period k) (restrictField B x)
    with hπ
  have hπm : Measurable π₄ := (IGBlueprint.Lib.N22_1Fin.measurable_reduceField (period k)).comp
    (IGBlueprint.Lib.N2_3R.measurable_restrictField le_top)
  have hpart : ∀ x : PlaneField, (reduceField (period k) x).part B = π₄ x := by
    intro x
    obtain ⟨m, hm⟩ := rep_reduce_ex hper x
    show reduceField (period k) (restrictField B (reduceField (period k) x).rep) = _
    rw [hm, IGBlueprint.Lib.N25_2.restrictField_shift, reduce_shift_int]
  have hGπ : ∀ (x : PlaneField) i b, G i b (π₄ x) =
      (nf (sd k).r (q i) (θ b * (sd k).σ) x).part (O i) := by
    intro x i b
    rw [part_nf hrpos]
    show reduceField (sd k).r (moveField (O i) (q i) _ (restrictField B x)) = _
    congr 1
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (hmaps i), IGBlueprint.Lib.N2_3R.restrictField_apply le_top,
      IGBlueprint.Lib.N2_3R.restrictField_apply le_top, moveField_apply (maps_top (q i))]
    have h1 : asTest ⊤ (bk (q i) (hmaps i) φ) = bk (q i) (maps_top (q i)) (asTest ⊤ φ) := by
      ext w
      rw [IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _), bk_apply, bk_apply,
        IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _)]
    have h2 : mass (asTest ⊤ φ) = mass φ := by
      unfold mass
      rw [IGBlueprint.Lib.N2_3.coe_asTest _ (subset_univ _)]
    rw [h1, h2]
  -- what holds almost surely
  have key : ∀ᵐ x ∂plaw (sd k),
      World k (rays F (π / 2) x) (rays F (-π / 2) x) (range q) ∧
      Continuous (planeContour k (reduceField (period k) x)).η ∧
      (∀ i u, (planeContour k (reduceField (period k) x)).η u = q i ↔
        u = (planeContour k (reduceField (period k) x)).through (q i)) ∧
      (∀ i j, (planeContour k (reduceField (period k) x)).through (q i) <
          (planeContour k (reduceField (period k) x)).through (q j) →
        (planeContour k (reduceField (period k) x)).interval
            ((planeContour k (reduceField (period k) x)).through (q i))
            ((planeContour k (reduceField (period k) x)).through (q j)) =
          inside (wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j))) ∧
      ∀ i b, ‖q i‖ < 3 → Y (π₄ x) (i, b) = (ray F (θ b) (q i) x).exitPath (V i) := by
    have hrays : ∀ᵐ x ∂plaw (sd k), ∃ J J' : ℕ → ℤ,
        (∀ i, L i x = ((ray F (π / 2) (q i) x).addIndex (J i)).sequence) ∧
        (∀ i, R i x = ((ray F (-π / 2) (q i) x).addIndex (J' i)).sequence) := by
      have hh : (plaw (sd k)).map (id : PlaneField → PlaneField) = plaw (sd k) := Measure.map_id
      filter_upwards [ae_all_iff.2 fun i => sample_ray hk hF ⟨aemeasurable_id, hh⟩ (hL i),
        ae_all_iff.2 fun i => sample_ray hk hF ⟨aemeasurable_id, hh⟩ (hR i)] with x eL eR
      choose J hJ using eL
      choose J' hJ' using eR
      exact ⟨J, J', hJ, hJ'⟩
    have hloc : ∀ᵐ x ∂plaw (sd k), ∀ i b, ‖q i‖ < 3 →
        lg hk hG (V i) (O i) ((nf (sd k).r (q i) (θ b * (sd k).σ) x).part (O i)) =
          (ray F (θ b) (q i) x).exitPath (V i) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun b => ?_
      by_cases hi : ‖q i‖ < 3
      · have h1 := ae_read (good hk) hF (q i) (θ b * (sd k).σ)
          (Q := fun y => lg hk hG (V i) (O i) (y.2.part (O i)) = y.1.exitPath (V i))
          (ae_lg hk hG (hPr i hi))
        exact h1.mono fun _ h2 _ => h2
      · exact ae_of_all _ fun _ h => absurd h hi
    filter_upwards [worldStep hk hF (range q) (countable_range q),
      (n32_2 k hk).1.2 (plaw (sd k)) q id _ _ ht,
      MoT.Pf.S23_P2.P2_walk_subset k (plaw (sd k)) q id _ _ ht, hrays, hloc]
      with x W hreal hsub ⟨J, J', eL, eR⟩ hl
    simp only [id_eq] at hreal hsub
    set c := planeContour k (reduceField (period k) x) with hcdef
    obtain ⟨hA, -, hU, hM, hI⟩ := hreal
    obtain ⟨-, T, -, -, hTr, hTz⟩ := hU.1
    have hth : ∀ i, c.through (q i) = T i := fun i => by
      have : T i ∈ c.η ⁻¹' {q i} := hTz i
      rw [hM i] at this
      exact this.symm
    have hT : ∀ i u, c.η u = q i ↔ u = c.through (q i) := fun i u => by
      have := Set.ext_iff.1 (hM i) u
      simpa using this
    refine ⟨W, hA.1.1, hT, fun i j hij => ?_, fun i b hi => ?_⟩
    · have hr' : leftOrder k q (fun i => L i x) i j := (hTr i j).2 (by rwa [← hth i, ← hth j])
      have h1 := hsub i j hr'
      have h2 := (hI i j hr').2.2
      have hw : walkAround q (fun i => L i x) (fun i => R i x) i j =
          wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j) := by
        have bL : ∀ m, planeBranch (q m) (L m x) = cv (rays F (π / 2) x) (q m) := fun m => by
          unfold planeBranch
          rw [eL m]
          exact (W.nL _ (mem_range_self m)).limitPath _ _
        have bR : ∀ m, planeBranch (q m) (R m x) = cv (rays F (-π / 2) x) (q m) := fun m => by
          unfold planeBranch
          rw [eR m]
          exact (W.nR _ (mem_range_self m)).limitPath _ _
        unfold walkAround treeJoin branches IGBlueprint.Lib.N32_1Fin.wlk
        rw [bL i, bL j, bR i, bR j]
      rw [hw] at h1 h2
      ext w
      by_cases hwf : w ∈ (wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j)).finiteTrace
      · exact iff_of_true (h1 hwf) (Or.inl hwf)
      · obtain ⟨h3, h4⟩ := h2 w hwf
        rw [h4]
        constructor
        · exact fun h => Or.inr ⟨_, h, h3⟩
        · rintro (h | ⟨n, hn, h⟩)
          · exact (hwf h).elim
          · rwa [IGBlueprint.Lib.N32_1Fin.winds_unique h h3] at hn
    · show lg hk hG (V i) (O i) (G i b (π₄ x)) = _
      rw [hGπ]
      exact hl i b hi
  -- a measurable set of full measure on which this holds
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 key)
  set E : Set PlaneField := {x | test q β (planeContour k (reduceField (period k) x))} with hE
  have hcm : Measurable fun x : PlaneField => planeContour k (reduceField (period k) x) :=
    (n32_2 k hk).1.1.comp (IGBlueprint.Lib.N22_1Fin.measurable_reduceField (period k))
  have hEm : MeasurableSet E := measurableSet_setOfPred.2 ((measurable_test q β).comp hcm)
  have hgood : ∀ x ∉ N, _ := fun x hx => not_not.1 fun h => hx (hN h)
  have hdet : ∀ x ∉ N, ∀ x' ∉ N, Y (π₄ x) = Y (π₄ x') → x ∈ E → x' ∈ E := by
    intro x hx x' hx' hYe hxE
    obtain ⟨W, hc, hT, hin, hl⟩ := hgood x hx
    obtain ⟨W', hc', hT', hin', hl'⟩ := hgood x' hx'
    obtain ⟨i, j, hij, hthin⟩ := (test_iff hβ' hc hT).1 hxE
    refine (test_iff hβ' hc' hT').2 ?_
    have huv : q i ≠ q j := fun h => by
      rw [h] at hij
      exact lt_irrefl _ hij
    have hu : q i ∈ range q := mem_range_self i
    have hv : q j ∈ range q := mem_range_self j
    rw [hin i j hij] at hthin
    have hnorm : ∀ m, q m ∈ inside (wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j)) →
        ‖q m‖ < 3 := fun m hm => by
      have := hthin.1 hm
      rwa [Metric.mem_ball, dist_zero_right] at this
    have hi3 : ‖q i‖ < 3 := hnorm i (by
      rw [← hin i j hij]
      exact ⟨_, left_mem_Icc.2 hij.le, (hT i _).2 rfl⟩)
    have hj3 : ‖q j‖ < 3 := hnorm j (by
      rw [← hin i j hij]
      exact ⟨_, right_mem_Icc.2 hij.le, (hT j _).2 rfl⟩)
    have hag : ∀ m, ‖q m‖ < 3 → ∀ b,
        (ray F (θ b) (q m) x).exitPath (V m) = (ray F (θ b) (q m) x').exitPath (V m) := by
      intro m hm b
      rw [← hl m b hm, ← hl' m b hm, hYe]
    have htr : (wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j)).trace ⊆
        pt '' Metric.closedBall (0 : ℂ) 3 := by
      intro p hp
      obtain ⟨w, rfl⟩ := wlk_fin W hu hv huv hp
      exact ⟨w, Metric.ball_subset_closedBall (hthin.1 (Or.inl hp)), rfl⟩
    have he : wlk (rays F (π / 2) x) (rays F (-π / 2) x) (q i) (q j) =
        wlk (rays F (π / 2) x') (rays F (-π / 2) x') (q i) (q j) :=
      wlk_local W W' hu hv huv
        (agree_of_exit (W.nL _ hu) (W'.nL _ hu) hi3 (hag i hi3 true))
        (agree_of_exit (W.nL _ hv) (W'.nL _ hv) hj3 (hag j hj3 true))
        (agree_of_exit (W.nR _ hu) (W'.nR _ hu) hi3 (hag i hi3 false))
        (agree_of_exit (W.nR _ hv) (W'.nR _ hv) hj3 (hag j hj3 false)) htr
    rw [he] at hthin
    have hne : (planeContour k (reduceField (period k) x')).through (q i) ≠
        (planeContour k (reduceField (period k) x')).through (q j) := fun h => by
      refine huv ?_
      rw [← (hT' i _).2 rfl, ← (hT' j _).2 rfl, h]
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨i, j, h, ?_⟩
      rwa [hin' i j h]
    · refine ⟨j, i, h, ?_⟩
      rw [hin' j i h, inside_wlk_swap W' hu hv huv]
      exact hthin
  -- Lusin separation
  set f : PlaneField → ℕ × Bool → Curve := fun x => Y (π₄ x) with hf
  have hfm : Measurable f := hYm.comp hπm
  have h3 : Disjoint (f '' (Nᶜ ∩ E)) (f '' (Nᶜ \ E)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx, hxE⟩, rfl⟩ ⟨x', ⟨hx', hxE'⟩, h⟩
    exact hxE' (hdet x hx x' hx' h.symm hxE)
  obtain ⟨U, hU1, hU2, hU3⟩ :=
    borel_separation hfm (hNm.compl.inter hEm) (MeasurableSet.diff hNm.compl hEm) h3
  refine ⟨Y ⁻¹' U, hYm hU3, ?_⟩
  have hsep : ∀ᵐ x ∂plaw (sd k), π₄ x ∈ Y ⁻¹' U ↔ x ∈ E := by
    have : ∀ᵐ x ∂plaw (sd k), x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with x hx
    constructor
    · intro h
      by_contra hxE
      exact Set.disjoint_left.1 hU2 (mem_image_of_mem f ⟨hx, hxE⟩) h
    · exact fun h => hU1 (mem_image_of_mem f ⟨hx, h⟩)
  -- back to the field modulo constants
  have hlaw : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    have := reduce_law hk
    rwa [hr] at this
  have hrm : Measurable (reduceField (U := ⊤) (period k)) :=
    IGBlueprint.Lib.N22_1Fin.measurable_reduceField (period k)
  have hFm := (n32_2 k hk).1.1
  have hfine : ∀ᵐ H ∂wpField (period k), fine q (planeContour k H) := by
    rw [← hlaw, ae_map_iff hrm.aemeasurable]
    · filter_upwards [key] with x ⟨_, hc, hT, _⟩
      exact ⟨hc, fun i => (once_iff hc).2 ⟨_, hT i⟩⟩
    · exact measurableSet_setOfPred.2 ((measurable_fine q).comp hFm)
  have hiff : ∀ᵐ H ∂wpField (period k), (H.part B ∈ Y ⁻¹' U ↔ test q β (planeContour k H)) := by
    rw [← hlaw, ae_map_iff hrm.aemeasurable]
    · filter_upwards [hsep] with x hx
      rw [hpart]
      exact hx
    · have hpm : Measurable fun H : WPField (period k) => H.part B :=
        IGBlueprint.Lib.N22_1Fin.measurable_part hper B
      exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (hpm (hYm hU3))).iff
        ((measurable_test q β).comp hFm))
  filter_upwards [hfine, hiff] with H h1 h2
  rw [h2]
  exact (thinPiece_iff hβ' en h1).symm

theorem P3_test (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ T : ℚ → Set (ModField (IGBlueprint.ballWin 0 4) (period (γ ^ 2))),
      (∀ β, 0 < β → MeasurableSet (T β)) ∧ (∀ β β', 0 < β → β ≤ β' → T β ⊆ T β') ∧
      ∀ β : ℚ, 0 < β → ∀ᵐ H ∂wpField (period (γ ^ 2)),
        (H.part (IGBlueprint.ballWin 0 4) ∈ T β ↔ ThinPiece (planeContour (γ ^ 2) H) β) := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  choose S hS hae using fun b : {b : ℚ // 0 < b} => borel_test hk b.1 b.2
  refine ⟨fun β => ⋃ b ∈ {b : {b : ℚ // 0 < b} | b.1 ≤ β}, S b, fun β _ => ?_, fun β β' _ h => ?_,
    fun β hβ => ?_⟩
  · exact MeasurableSet.biUnion (to_countable _) fun b _ => hS b
  · exact biUnion_subset_biUnion_left fun b (hb : b.1 ≤ β) => hb.trans h
  · filter_upwards [ae_all_iff.2 hae] with H hH
    simp only [mem_iUnion, exists_prop]
    change (∃ b : {b : ℚ // 0 < b}, b.1 ≤ β ∧ H.part (IGBlueprint.ballWin 0 4) ∈ S b) ↔ _
    constructor
    · rintro ⟨b, hb, h⟩
      exact thinPiece_mono (by exact_mod_cast hb) ((hH b).1 h)
    · intro h
      exact ⟨⟨β, hβ⟩, le_rfl, (hH ⟨β, hβ⟩).2 h⟩

end MoT.Pf.S23_P3
