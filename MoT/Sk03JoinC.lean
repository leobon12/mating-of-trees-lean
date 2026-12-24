import IGBlueprint.Lib.N79_1ForLoc
import MoT.S03F2
import MoT.S03F4
import MoT.S03J2

/-!
# The join of Section 3, part C: the local splitting and the equivalence of local laws, from 3.F2, 3.F4 and `S03J2.dirichlet_edge`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc MoT.S03F2 MoT.S03F1

theorem gff_zero_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h : Ω → Fld U} :
    GFF P h (fun _ => 0) ↔ IsProbabilityMeasure P ∧ Measurable h ∧ LQGMetric.IsZeroBoundaryGFF U h P := by
  have := Lib.N25_2.gff_iff (P := P) (h := h) (m := fun _ => (0 : ℝ)) locallyIntegrableOn_zero
  simpa only [Lib.N25_2.regular_zero, sub_zero] using this

theorem local_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {C : Cell} {Z Z' : Ω → Fld C.dom} (hZ : C.IsLocal P Z)
    (hm : Measurable Z') (h : Z' =ᵐ[P] Z) : C.IsLocal P Z' :=
  isLocal_of_map_eq hZ hm (Measure.map_congr h)

theorem star_ball {x r : ℝ} : MapsTo star (Metric.ball (x : ℂ) r) (Metric.ball (x : ℂ) r) := fun z hz => by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have : star z - (x : ℂ) = star (z - x) := by simp
  rw [this, norm_star]; exact hz

theorem even_meas (x r : ℝ) : Measurable (evenFld (halfBallW x r) : Fld (ballW x r) → Fld (halfBallW x r)) :=
  measurable_evenFld star_ball inf_le_left

theorem mixed_of_gff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x r : ℝ} {Z : Ω → Fld (ballW x r)} (hZ : GFF P Z fun _ => 0) :
    IsMixed x r P fun ω => evenFld (halfBallW x r) (Z ω) :=
  ⟨(even_meas x r).comp hZ.2.1, Ω, _, P, Z, (gff_zero_iff.1 hZ).2.2, rfl⟩

/-! ## The splitting -/

/-- The harmonic function of a cell, chosen from the remainder. -/
def harmOf (C : Cell) (T : Fld C.dom) : ℂ → ℝ :=
  if H : ∃ g : ℂ → ℝ, C.Harm g ∧ T = regular C.dom g then H.choose else 0

theorem harmOf_spec {C : Cell} {T : Fld C.dom} (H : ∃ g : ℂ → ℝ, C.Harm g ∧ T = regular C.dom g) :
    C.Harm (harmOf C T) ∧ T = regular C.dom (harmOf C T) := by
  unfold harmOf; rw [dite_eq_left H]; exact H.choose_spec

/-- Off the closed cells the remainder is the field. -/
theorem outer_eq {U W : Window} {ι : Type} {C : ι → Cell} (hWU : W ≤ U) (hW : ∀ i, Disjoint (points W) (closure (points (C i).dom)))
    {h R : Fld U} (H : ∀ φ : Test U, (∀ i, Disjoint (tsupport φ) (closure (points (C i).dom))) → h φ = R φ) :
    restrictField W h = restrictField W R := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N2_3R.restrictField_apply hWU, Lib.N2_3R.restrictField_apply hWU]
  refine H _ fun i => (hW i).mono_left ?_
  refine subset_trans (closure_mono ?_) φ.tsupport_subset
  intro z hz hz'
  exact hz ((S03F1.asTest_apply hWU φ z).trans hz')

theorem text_split : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} (hU : S03F1.Flat U K)
    {σ : Measure ℂ} (hσ : S03F1.IsPin U σ) {h : Ω → Fld U} (hm : Measurable h) (hh : S03F1.IsGauss U (S03F1.pinKer K σ) P h)
    {n : ℕ} (z : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hz : ∀ i, Metric.closedBall (z i) (r i) ⊆ points U)
    (hd : _root_.Pairwise fun i j => Disjoint (Metric.closedBall (z i) (r i)) (Metric.closedBall (z j) (r j)))
    (h0 : σ (⋃ i, Metric.closedBall (z i) (r i)) = 0),
    ∃ (Z : (i : Fin n) → Ω → Fld (ballW (z i) (r i))) (a : Fin n → Ω → ℂ → ℝ),
      (∀ i, GFF P (Z i) fun _ => 0) ∧ (∀ i, ∀ᵐ ω ∂P, Harmonic (Metric.ball (z i) (r i)) (a i ω) ∧
        restrictField (ballW (z i) (r i)) (h ω) = Z i ω + regular (ballW (z i) (r i)) (a i ω)) ∧
      iIndepFun Z P ∧
      IndepFun (fun ω i => Z i ω) (fun ω => (restrictField (win (points U \ ⋃ i, Metric.closedBall (z i) (r i))) (h ω),
        fun i => regular (ballW (z i) (r i)) (a i ω))) P := by
  intro Ω _ P U K hU σ hσ h hm hh n z r hr hz hd h0
  have hs : ∀ i, points (Cell.disk (z i) (r i)).dom ⊆ Metric.closedBall (z i) (r i) := fun i => Metric.ball_subset_closedBall
  obtain ⟨Z, R, H⟩ := S03F2.split hU hσ hh (fun i => Cell.disk (z i) (r i)) (fun i => (hs i).trans (hz i))
    (fun i j hij => (hd hij).mono (hs i) (hs j))
    fun i => measure_mono_null ((hs i).trans (subset_iUnion (fun i => Metric.closedBall (z i) (r i)) i)) h0
  choose Φ hΦ hZ using H.read
  have hP := hh.prob
  refine ⟨fun i ω => Φ i (h ω), fun i ω => harmOf (Cell.disk (z i) (r i)) (restrictField (Cell.disk (z i) (r i)).dom (R ω)),
    fun i => ?_, fun i => ?_, H.indep.congr hZ, ?_⟩
  · exact gff_zero_iff.2 ⟨hP, (hΦ i).comp hm, local_congr (H.loc i) ((hΦ i).comp hm) ((hZ i).mono fun ω h => h.symm)⟩
  · filter_upwards [H.inside i, H.harm i, hZ i] with ω h1 h2 h3
    have h4 := harmOf_spec h2
    exact ⟨h4.1, by rw [← h3]; exact h1.trans (congrArg _ h4.2)⟩
  · have hle : ∀ i, (Cell.disk (z i) (r i)).dom ≤ U := fun i => (hs i).trans (hz i)
    have hW : win (points U \ ⋃ i, Metric.closedBall (z i) (r i)) ≤ U := interior_subset.trans sdiff_subset
    have hΨ : Measurable fun T : Fld U => (restrictField (win (points U \ ⋃ i, Metric.closedBall (z i) (r i))) T,
        fun i => restrictField (Cell.disk (z i) (r i)).dom T) :=
      (Lib.N2_3R.measurable_restrictField hW).prodMk (measurable_pi_iff.2 fun i => Lib.N2_3R.measurable_restrictField (hle i))
    refine (H.rest.comp measurable_id hΨ).congr ?_ ?_
    · filter_upwards [ae_all_iff.2 hZ] with ω h1
      exact funext h1
    · filter_upwards [H.outside, ae_all_iff.2 H.harm] with ω h1 h2
      refine Prod.ext ?_ (funext fun i => (harmOf_spec (h2 i)).2)
      refine (outer_eq hW (fun i => ?_) h1).symm
      refine Disjoint.mono_right Metric.closure_ball_subset_closedBall ?_
      refine disjoint_left.2 fun w hw hw' => (interior_subset hw).2 (mem_iUnion.2 ⟨i, hw'⟩)

theorem text_split_edge : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ : Measure ℂ} (hσ : S03F1.IsPin hWin σ)
    {h : Ω → HField} (hm : Measurable h) (hh : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH σ) P h) {x r : ℝ} (hr : 0 < r)
    (h0 : σ (Metric.closedBall (x : ℂ) r) = 0),
    ∃ (M : Ω → Fld (halfBallW x r)) (a : Ω → ℂ → ℝ), Measurable M ∧
      (∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Z : Ω' → Fld (ballW x r)), GFF P' Z (fun _ => 0) →
        P.map M = P'.map fun ω => S03F1.evenFld (halfBallW x r) (Z ω)) ∧
      (∀ᵐ ω ∂P, Harmonic (Metric.ball (x : ℂ) r) (a ω) ∧ (∀ z, a ω (Star.star z) = a ω z) ∧
        restrictField (halfBallW x r) (h ω) = M ω + regular (halfBallW x r) (a ω)) ∧
      IndepFun M (fun ω => (restrictField (win (points hWin \ Metric.closedBall (x : ℂ) r)) (h ω),
        regular (halfBallW x r) (a ω))) P := by
  intro Ω _ P σ hσ h hm hh x r hr h0
  have hs : points (Cell.half x r).dom ⊆ Metric.closedBall (x : ℂ) r := fun z hz => Metric.ball_subset_closedBall hz.1
  obtain ⟨Z, R, H⟩ := S03F2.split .half hσ hh (fun _ : Unit => Cell.half x r) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => measure_mono_null Metric.ball_subset_closedBall h0
  obtain ⟨Φ, hΦ, hZ⟩ := H.read ()
  have hP := hh.prob
  have hMl : IsMixed x r P fun ω => Φ (h ω) := local_congr (H.loc ()) (hΦ.comp hm) (hZ.mono fun ω h => h.symm)
  refine ⟨fun ω => Φ (h ω), fun ω => harmOf (Cell.half x r) (restrictField (Cell.half x r).dom (R ω)), hΦ.comp hm,
    fun Ω' _ P' Z' hZ' => ?_, ?_, ?_⟩
  · obtain ⟨-, Ω₀, _, P₀, Z₀, h1, h2⟩ := hMl
    have h3 := LQGMetric.IsZeroBoundaryGFF.map_eq h1 (gff_zero_iff.1 hZ').2.2
    refine h2.trans ?_
    have e1 := Measure.map_map (even_meas x r) h1.measurable (μ := P₀)
    have e2 := Measure.map_map (even_meas x r) hZ'.2.1 (μ := P')
    exact e1.symm.trans ((congrArg (Measure.map (evenFld (halfBallW x r))) h3).trans e2)
  · filter_upwards [H.inside (), H.harm (), hZ] with ω h1 h2 h3
    have h4 := harmOf_spec h2
    exact ⟨h4.1.1, h4.1.2, by rw [← h3]; exact h1.trans (congrArg _ h4.2)⟩
  · have hle : (Cell.half x r).dom ≤ hWin := inf_le_right
    have hW : win (points hWin \ Metric.closedBall (x : ℂ) r) ≤ hWin := interior_subset.trans sdiff_subset
    have hΨ : Measurable fun T : HField => (restrictField (win (points hWin \ Metric.closedBall (x : ℂ) r)) T,
        restrictField (Cell.half x r).dom T) :=
      (Lib.N2_3R.measurable_restrictField hW).prodMk (Lib.N2_3R.measurable_restrictField hle)
    refine (H.rest.comp (measurable_pi_apply ()) hΨ).congr ?_ ?_
    · filter_upwards [hZ] with ω h1 using h1
    · filter_upwards [H.outside, H.harm ()] with ω h1 h2
      refine Prod.ext ?_ (harmOf_spec h2).2
      refine (outer_eq hW (fun i => ?_) h1).symm
      refine Disjoint.mono_right (closure_minimal hs Metric.isClosed_closedBall) ?_
      exact disjoint_left.2 fun w hw hw' => (interior_subset hw).2 hw'

/-! ## Equivalence of local laws -/

theorem fld_empty {V : Window} (hV : points V = ∅) (S T : Fld V) : S = T := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  have : φ = 0 := by
    ext z
    refine image_eq_zero_of_notMem_tsupport fun hz => ?_
    have := φ.tsupport_subset hz
    rw [show (V : Set ℂ) = ∅ from hV] at this
    exact this
  rw [this, map_zero, map_zero]

/-- 3.F4 (b) in the form of the text: joint laws with `T`. -/
theorem equiv_cell (C : Cell) {s : ℝ} (hsr : s < C.rad) (he : s ≤ 0 → points (C.conc s).dom = ∅) (hle : (C.conc s).dom ≤ C.dom)
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {T : Ω → E} (hT : AEMeasurable T P) {u : E → ℂ → ℝ}
    {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) (hi : IndepFun Z T P) (hu : ∀ t, SmoothOn (u t) C.body)
    (hm : Measurable fun t => regular C.dom (u t)) :
    EquivLaw (P.map fun ω => (T ω, restrictField (C.conc s).dom (Z ω + regular C.dom (u (T ω)))))
      (P.map fun ω => (T ω, restrictField (C.conc s).dom (Z ω))) := by
  rcases le_or_gt s 0 with hs | hs
  · have : (fun ω => (T ω, restrictField (C.conc s).dom (Z ω + regular C.dom (u (T ω))))) =
        fun ω => (T ω, restrictField (C.conc s).dom (Z ω)) := funext fun ω => Prod.ext rfl (fld_empty (he hs) _ _)
    rw [this]; exact ⟨.rfl, .rfl⟩
  have hZm : Measurable Z := isLocal_measurable hZ
  have hH : AEMeasurable (fun ω => regular C.dom (u (T ω))) P := hm.comp_aemeasurable hT
  have H := (S03F4.local_equiv_cond C hs hsr hZ hH hT (hi.comp measurable_id (hm.prodMk measurable_id))
    (Eventually.of_forall fun ω => ⟨u (T ω), S03F4.reg_of_contDiffOn C ((hu (T ω)).of_le (by exact_mod_cast le_top)), rfl⟩)).2
  have hr := Lib.N2_3R.measurable_restrictField hle
  have hadd : AEMeasurable (fun ω => Z ω + regular C.dom (u (T ω))) P := by
    refine (Lib.N2_3R.measurable_fld_iff (f := fun p : Fld C.dom × Fld C.dom => p.1 + p.2)).2 (fun φ => ?_)
      |>.comp_aemeasurable (hZm.aemeasurable.prodMk hH)
    exact ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)
  have hf : Measurable fun q : (Fld C.dom × E) × Fld (C.conc s).dom => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have e1 := AEMeasurable.map_map_of_aemeasurable hf.aemeasurable ((hH.prodMk hT).prodMk (hr.comp_aemeasurable hadd))
  have e2 := AEMeasurable.map_map_of_aemeasurable hf.aemeasurable ((hH.prodMk hT).prodMk (hr.comp hZm).aemeasurable)
  refine ⟨?_, ?_⟩
  · have := H.1.map hf; erw [e1, e2] at this; exact this
  · have := H.2.map hf; erw [e1, e2] at this; exact this

theorem harm_reg {z : ℂ} {r : ℝ} {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (Metric.ball z r)) : (Cell.disk z r).Reg g :=
  S03F4.reg_of_contDiffOn (.disk z r) fun w hw => ((hg w hw).1.of_le (by norm_num)).contDiffWithinAt

theorem equi_snd {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} {F G : Ω → A × B}
    (hF : Measurable F) (hG : Measurable G) (H : S03F4.Equi (μ.map F) (μ.map G)) :
    EquivLaw (μ.map fun ω => (F ω).2) (μ.map fun ω => (G ω).2) := by
  have e1 := Measure.map_map (μ := μ) measurable_snd hF
  have e2 := Measure.map_map (μ := μ) measurable_snd hG
  have g1 := H.1.map measurable_snd
  have g2 := H.2.map measurable_snd
  rw [e1, e2] at g1; rw [e1, e2] at g2
  exact ⟨g1, g2⟩

theorem text_equiv : (∀ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace E) (P : Measure Ω) (T : Ω → E) (u : E → ℂ → ℝ) (r' r : ℝ), r' < r →
      AEMeasurable T P →
      (∀ (z : ℂ) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) → IndepFun Z T P → (∀ t, SmoothOn (u t) (Metric.ball z r)) →
        (Measurable fun t => regular (ballW z r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (ballW z r') (Z ω + regular (ballW z r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (ballW z r') (Z ω)))) ∧
      (∀ (x : ℝ) (Z : Ω → Fld (ballW x r)), GFF P Z (fun _ => 0) → IndepFun Z T P →
        (∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) → (Measurable fun t => regular (halfBallW x r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r')
            (S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (halfBallW x r') (S03F1.evenFld (halfBallW x r) (Z ω))))) ∧
      ∀ (x : ℝ) (Z : Ω → Fld (halfBallW x r)), GFF P Z (fun _ => 0) → IndepFun Z T P →
        (∀ t, SmoothOn (u t) (Metric.ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) → (∀ (t : E) (y : ℝ), |y - x| < r → u t y = 0) →
        (Measurable fun t => regular (halfBallW x r) (u t)) →
        EquivLaw (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω + regular (halfBallW x r) (u (T ω)))))
          (P.map fun ω => (T ω, restrictField (halfBallW x r') (Z ω)))) ∧
    ∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ → ∀ (z : ℂ) (r' r : ℝ), r' < r →
      Metric.closedBall z r ⊆ points U → σ (Metric.closedBall z r) = 0 →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) →
        EquivLaw ((gaussField U (S03F1.pinKer K σ)).map (restrictField (ballW z r')))
          (P.map fun ω => restrictField (ballW z r') (Z ω)) := by
  have hb : ∀ {z : ℂ} {s : ℝ}, s ≤ 0 → points (Cell.disk z s).dom = ∅ := fun hs => Metric.ball_eq_empty.2 hs
  refine ⟨fun Ω E _ _ P T u r' r hr hT => ⟨fun z Z hZ hi hu hm => ?_, fun x Z hZ hi hu hm => ?_, fun x Z hZ hi hu h0 hm => ?_⟩, ?_⟩
  · exact equiv_cell (.disk z r) (s := r') hr hb (Metric.ball_subset_ball hr.le) hT (gff_zero_iff.1 hZ).2.2 hi hu hm
  · refine equiv_cell (.half x r) (s := r') hr (fun hs => ?_) (inf_le_inf_right _ (Metric.ball_subset_ball hr.le)) hT
      (mixed_of_gff hZ) (hi.comp (even_meas x r) measurable_id) hu hm
    exact subset_eq_empty (fun z hz => hz.1) (hb hs)
  · exact MoT.S03J2.dirichlet_edge Ω E _ _ P T u r' r hr hT x Z hZ hi hu h0 hm
  · intro U K σ hU hσ z r' r hr hz h0 Ω _ P Z hZ
    set μ := gaussField U (pinKer K σ) with hμ
    have hG : IsGauss U (pinKer K σ) μ id := isGauss_id.2 (isGaussField_pin_aux hU hσ)
    have hs : points (Cell.disk z r).dom ⊆ Metric.closedBall z r := Metric.ball_subset_closedBall
    have hle : (Cell.disk z r).dom ≤ U := hs.trans hz
    have hle' : (Cell.disk z r').dom ≤ (Cell.disk z r).dom := Metric.ball_subset_ball hr.le
    have hr1 := Lib.N2_3R.measurable_restrictField hle
    have hr2 := Lib.N2_3R.measurable_restrictField hle'
    have hZ' := (gff_zero_iff.1 hZ).2.2
    have hP := hZ.1
    rcases le_or_gt r' 0 with h' | h'
    · have : ∀ S : Fld (ballW z r'), ∀ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
          (F : X → Fld (ballW z r')), ν.map F = Measure.dirac S := fun S X _ ν _ F => by
        rw [show F = fun _ => S from funext fun ω => fld_empty (hb h') _ _, Measure.map_const, measure_univ, one_smul]
      rw [this 0 _ _ μ inferInstance, this 0 _ _ P hP]; exact ⟨.rfl, .rfl⟩
    obtain ⟨Y, R, H⟩ := S03F2.split hU hσ hG (fun _ : Unit => Cell.disk z r) (fun _ => hle)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => measure_mono_null hs h0
    have hY := H.loc ()
    have hE := (S03F4.local_equiv_cond (.disk z r) h' hr hY (H := fun ω => restrictField (Cell.disk z r).dom (R ω)) (W := fun _ => ())
      (hr1.comp H.meas).aemeasurable aemeasurable_const
      (H.rest.comp (measurable_pi_apply ()) (hr1.prodMk measurable_const))
      ((H.harm ()).mono fun ω ⟨g, hg, h1⟩ => ⟨g, harm_reg hg, h1⟩)).2
    have hYm : Measurable (Y ()) := isLocal_measurable hY
    have hin := H.inside ()
    have e0 : (μ.map fun ω => restrictField (Cell.disk z r').dom (Y () ω)) =
        P.map fun ω => restrictField (Cell.disk z r').dom (Z ω) := by
      have h3 := LQGMetric.IsZeroBoundaryGFF.map_eq (g := Y ()) (g' := Z) hY hZ'
      have e1 := Measure.map_map hr2 hYm (μ := μ)
      have e2 := Measure.map_map hr2 hZ.2.1 (μ := P)
      exact e1.symm.trans ((congrArg (Measure.map (restrictField (Cell.disk z r').dom)) h3).trans e2)
    have ha : (fun ω => ((restrictField (Cell.disk z r).dom (R ω), ()),
        restrictField ((Cell.disk z r).conc r').dom (Y () ω + restrictField (Cell.disk z r).dom (R ω)))) =ᵐ[μ]
        fun ω => ((restrictField (Cell.disk z r).dom (R ω), ()), restrictField (Cell.disk z r').dom ω) := by
      filter_upwards [hin] with ω h1
      refine Prod.ext rfl ?_
      show restrictField _ (Y () ω + restrictField (Cell.disk z r).dom (R ω)) = _
      rw [← h1]; exact Lib.N79_1For.restrict_twice hle hle' ω
    rw [Measure.map_congr ha] at hE
    have hE' := equi_snd (F := fun ω => ((restrictField (Cell.disk z r).dom (R ω), ()), restrictField (Cell.disk z r').dom ω))
      (G := fun ω => ((restrictField (Cell.disk z r).dom (R ω), ()), restrictField (Cell.disk z r').dom (Y () ω)))
      (((hr1.comp H.meas).prodMk measurable_const).prodMk (Lib.N2_3R.measurable_restrictField (hle'.trans hle)))
      (((hr1.comp H.meas).prodMk measurable_const).prodMk (hr2.comp hYm)) hE
    have hE2 : EquivLaw (μ.map fun ω => restrictField (Cell.disk z r').dom ω)
      (μ.map fun ω => restrictField (Cell.disk z r').dom (Y () ω)) := hE'
    rw [e0] at hE2
    exact hE2

end MoT.Sk03
