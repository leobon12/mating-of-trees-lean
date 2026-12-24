import IGBlueprint.Lib.N18_1FinChrRead
import IGBlueprint.Lib.N2_8Transfer

/-!
# The driving function is a Borel function of the trace

For `0 < k < 4` the line of a ready word is simple up to its lifetime, which may be finite.
The theorem of Lusin and Souslin on standard Borel codes of (lifetime, stopped driver) gives one
Borel map from curves to drivers that inverts the trace for every word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.Pf.S18_N5.RC

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N2_8Transfer
open InteractingSLE.Sec2.Assembly (enc)

/-- The driver stopped at the lifetime. -/
def stopD (a : Stage) : ℝ≥0 → ℝ := fun t => a.W (min (t : ℝ≥0∞) a.life).toNNReal

theorem continuous_clock (ζ : ℝ≥0∞) : Continuous fun t : ℝ≥0 => (min (t : ℝ≥0∞) ζ).toNNReal := by
  induction ζ using ENNReal.recTopCoe with
  | top => simpa using continuous_id'
  | coe x =>
    simp only [← ENNReal.coe_min, ENNReal.toNNReal_coe]
    exact continuous_id.min continuous_const

theorem stopD_eq {a : Stage} {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) : stopD a t = a.W t := by
  simp [stopD, min_eq_left ht]

theorem continuous_stopD {a : Stage} (h : Continuous a.W) : Continuous (stopD a) :=
  h.comp (continuous_clock a.life)

/-- The code of the lifetime and the stopped driver. -/
def lcode (a : Stage) : StageCode :=
  (a.life, enc (stopD a), fun _ => enc fun _ => 0, fun _ => enc fun _ => 0)

theorem measurable_lcode_decode : Measurable fun c => lcode (decode c) := by
  have hj : Measurable (Function.uncurry fun (t : ℝ≥0) (c : StageCode) => (decodeDrive c).W t) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun c => continuous_regC _)
      (fun t => ((measurable_pi_apply t).comp measurable_decodeDrive_W).stronglyMeasurable)).measurable
  have hs : ∀ t, Measurable fun c : StageCode => stopD (decode c) t := by
    intro t
    have hm : Measurable fun c : StageCode => (min (t : ℝ≥0∞) c.1).toNNReal :=
      (measurable_const.min measurable_fst).ennreal_toNNReal
    exact hj.comp (hm.prodMk measurable_id)
  exact measurable_fst.prodMk ((measurable_enc_comp hs).prodMk
    (measurable_const.prodMk measurable_const))

/-- The codes of simple lines. -/
def codes : Set StageCode := {c | lcode (decode c) = c ∧ decode c ∈ G8 ∧ decode c ∈ good}

theorem measurableSet_codes : MeasurableSet codes := by
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  exact (measurableSet_eq_fun measurable_lcode_decode measurable_id).inter
    ((measurable_decode measurableSet_G8).inter (measurable_decode IGBlueprint.Lib.PathMeasurable.measurableSet_good))

/-- What a code of `codes` gives. -/
theorem codes_facts {c : StageCode} (hc : c ∈ codes) :
    (decode c).generated ∧ Continuous (decode c).W ∧ (decode c).W 0 = 0 ∧
      InjOn (decode c).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (decode c).life} ∧
      (decode c).W = stopD (decode c) := by
  obtain ⟨he, h8, hgood⟩ := hc
  have hW : Continuous (decode c).W := continuous_regC _
  have h0 : (decode c).W 0 = 0 := h8.2.1
  have htr := isGeneratingTrace_of_mem h8
  have hcη : Continuous (decode c).η := IGBlueprint.Lib.StageLaw.continuous_creg _
  have hinj := injOn_of_injCond hcη h8.2.2.2.2.2.2
  have hfz : ∀ t : ℝ≥0, (decode c).η t = (decode c).η (min (t : ℝ≥0∞) (decode c).life).toNNReal := by
    have hdt : (InteractingSLE.LP.drivingTrace ((decode c).life, (decode c).W)).2 =
        fun t : ℝ≥0 => (decode c).η (min (t : ℝ≥0∞) (decode c).life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq htr hW.continuousOn h0
        fun _ _ => rfl)
    have e0 : (decode c).η = IGBlueprint.Lib.StageLaw.creg
        (InteractingSLE.LP.drivingTrace ((decode c).life, (decode c).W)).2 := rfl
    have e1 : IGBlueprint.Lib.StageLaw.creg
          (InteractingSLE.LP.drivingTrace ((decode c).life, (decode c).W)).2 =
        fun t : ℝ≥0 => (decode c).η (min (t : ℝ≥0∞) (decode c).life).toNNReal := by
      rw [hdt]
      exact IGBlueprint.Lib.StageLaw.creg_eq (hcη.comp (continuous_clock _))
    have e := e0.trans e1
    exact fun t => congrFun e t
  have hgen : (decode c).generated := by
    refine ⟨htr, fun t ht => IGBlueprint.Lib.StageLaw.im_nonneg_of_isGeneratingTrace htr hW.continuousOn h0 ht,
      fun t ht => ?_, fun hT => ?_⟩
    · rw [hfz t, min_eq_right ht]
    · have h := tendsto_of_good hgood
      have hend : (decode c).endPoint = pole := by simp [Stage.endPoint, hT]
      rwa [hend] at h
  refine ⟨hgen, hW, h0, hinj, ?_⟩
  have hc2 : c.2.1 = enc (stopD (decode c)) := (congrArg (fun x : StageCode => x.2.1) he).symm
  show regC c.2.1 = _
  rw [hc2, regC_enc (continuous_stopD hW)]

/-- Equal paths of two coded lines give equal codes. -/
theorem injOn_codes : InjOn (fun c => Curve.ofRaw (raw (decode c))) codes := by
  intro c hc d hd h
  obtain ⟨hga, hWa, h0a, hia, hsa⟩ := codes_facts hc
  obtain ⟨hgb, hWb, h0b, hib, hsb⟩ := codes_facts hd
  have hp : (decode c).path = (decode d).path := by
    rw [path_eq_raw (good_of_generated hga), path_eq_raw (good_of_generated hgb)]
    exact h
  obtain ⟨hl, hη⟩ := IGBlueprint.Lib.N4_5CapacityRead.life_eta_eq_of_path_eq hga hgb
    (hia.mono fun t (ht : (t : ℝ≥0∞) < (decode c).life) => ht.le)
    (hib.mono fun t (ht : (t : ℝ≥0∞) < (decode d).life) => ht.le) hWa hWb h0a h0b hp
  have hW := IGBlueprint.Lib.N4_5CapacityRead.driver_eq_before_end hga hgb hWa hWb h0a h0b hl hη
  have hs : stopD (decode c) = stopD (decode d) := by
    funext t
    set u := (min (t : ℝ≥0∞) (decode c).life).toNNReal with hu
    have hud : stopD (decode d) t = (decode d).W u := by rw [hu, hl]; rfl
    rw [hud]
    change (decode c).W u = (decode d).W u
    have hule : (u : ℝ≥0∞) ≤ (decode c).life := by
      rw [hu, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with h00 | hpos
    · rw [← h00, h0a, h0b]
    · have hcl : u ∈ closure {s : ℝ≥0 | (s : ℝ≥0∞) < (decode c).life} := by
        have : u ∈ closure (Iio u) := by
          rw [closure_Iio' (show (Iio u).Nonempty from ⟨0, hpos⟩)]; exact self_mem_Iic
        exact closure_mono (fun s (hs : s < u) =>
          lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) hule) this
      exact closure_minimal (t := {s | (decode c).W s = (decode d).W s}) hW
        (isClosed_eq hWa hWb) hcl
  calc c = lcode (decode c) := hc.1.symm
    _ = lcode (decode d) := by unfold lcode; rw [hl, hs]
    _ = d := hd.1

/-- **One Borel map from curves to codes** inverts the path on all coded lines. -/
theorem exists_reader : ∃ R : Curve → StageCode, Measurable R ∧
    ∀ c ∈ codes, R (Curve.ofRaw (raw (decode c))) = c := by
  let f : StageCode → Curve := fun c => Curve.ofRaw (raw (decode c))
  have hfm : Measurable f := measurable_path'.comp measurable_decode
  have : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  let F : codes → Curve := f ∘ Subtype.val
  have hF : MeasurableEmbedding F := by
    refine ⟨injOn_iff_injective.1 injOn_codes, hfm.comp measurable_subtype_coe, fun A hA => ?_⟩
    have hAm := (MeasurableEmbedding.subtype_coe measurableSet_codes).measurableSet_image.2 hA
    have h := hAm.image_of_measurable_injOn hfm (injOn_codes.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h
  obtain ⟨R, hR, hcomp⟩ := hF.exists_measurable_extend
    (g := ((↑) : codes → StageCode)) measurable_subtype_coe
    (fun _ => inferInstance : Curve → Nonempty StageCode)
  exact ⟨R, hR, fun c hc => congrFun hcomp ⟨c, hc⟩⟩

/-- A simple generated line has its code in `codes`, and the code has the same path. -/
theorem lcode_mem {a : Stage} (w : Word) (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) :
    lcode a ∈ codes ∧ Curve.ofRaw (raw (decode (lcode a))) = a.path ∧
      (decode (lcode a)).W = stopD a := by
  have hbW : (decode (lcode a)).W = stopD a := regC_enc (continuous_stopD hW)
  have hbl : (decode (lcode a)).life = a.life := rfl
  have hbV : ∀ s i, (decode (lcode a)).V s i = fun _ => 0 := by
    intro s i
    cases s <;> exact regC_enc continuous_const
  have h0' : stopD a 0 = 0 := by rw [stopD_eq (by simp), h0]
  have htr : InteractingSLE.IsGeneratingTrace (stopD a) a.life a.η :=
    InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hg.1 fun s hs => stopD_eq hs.le
  have hbη : (decode (lcode a)).η = a.η := by
    have hdt : (InteractingSLE.LP.drivingTrace (a.life, stopD a)).2 =
        fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq htr
        (continuous_stopD hW).continuousOn h0' fun _ _ => rfl)
    change IGBlueprint.Lib.StageLaw.creg (InteractingSLE.LP.drivingTrace (a.life, (decode (lcode a)).W)).2 = a.η
    rw [hbW, hdt]
    have hcη := IGBlueprint.Lib.N4_3Start.eta_continuous hg
    rw [IGBlueprint.Lib.StageLaw.creg_eq (by exact hcη.comp (continuous_clock _))]
    funext t
    rcases le_total (t : ℝ≥0∞) a.life with h | h
    · rw [min_eq_left h, ENNReal.toNNReal_coe]
    · rw [min_eq_right h, ← hg.2.2.1 t h]
  have hbg : (decode (lcode a)).generated := by
    unfold Stage.generated
    rw [hbW, hbη, hbl]
    exact ⟨htr, hg.2⟩
  have hbc : Continuous (decode (lcode a)).W := by rw [hbW]; exact continuous_stopD hW
  have hfz : (decode (lcode a)).toDrive.frozen w := by
    refine ⟨hbc, fun s i => ?_, fun s i _ => hbV s i, fun t ht => ⟨?_, fun s i => ?_⟩⟩
    · rw [hbV s i]; exact continuous_const
    · change (decode (lcode a)).W t = (decode (lcode a)).W a.life.toNNReal
      rw [hbW]
      have hne : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
      have e : (min ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) a.life).toNNReal = a.life.toNNReal := by
        rw [ENNReal.coe_toNNReal hne, min_self]
      unfold stopD
      rw [e, min_eq_right (show a.life ≤ (t : ℝ≥0∞) from ht)]
    · rw [hbV s i]
  have hb0 : (decode (lcode a)).W 0 = 0 := by rw [hbW]; exact h0'
  have hbi : InjOn (decode (lcode a)).η
      {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (decode (lcode a)).life} := by
    rw [hbη]; exact hi
  have hstop : stopD (decode (lcode a)) = stopD a := by
    funext t
    change (decode (lcode a)).W (min (t : ℝ≥0∞) a.life).toNNReal = _
    rw [hbW]
    have hule : (((min (t : ℝ≥0∞) a.life).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _
    rw [stopD_eq hule]
    rfl
  refine ⟨⟨?_, mem_G8 hfz hbg hb0 hbi, good_of_generated hbg⟩, ?_, hbW⟩
  · exact congrArg (fun f => ((a.life, enc f, (fun _ : ℕ => enc fun _ => (0 : ℝ)),
      fun _ : ℕ => enc fun _ => (0 : ℝ)) : StageCode)) hstop
  · rw [← path_eq_raw (good_of_generated hbg)]
    exact IGBlueprint.Lib.N18_1Fin.path_congr hbl hbη

/-- **The driving function is read off the trace**, by one function for all words. -/
theorem drive_of_trace {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) :
    ∃ g : Curve → ℝ≥0 → ℝ, (∀ t, Measurable fun l => g l t) ∧ (∀ l, Continuous (g l)) ∧
      ∀ w : Word, w.ready → ∀ᵐ X ∂stageLaw k w, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ X.life →
        g X.path t = X.W t := by
  obtain ⟨R, hR, hrec⟩ := exists_reader
  set g : Curve → ℝ≥0 → ℝ := fun l => (decode (R l)).W with hg
  have hgm : ∀ t, Measurable fun l => g l t := fun t =>
    (measurable_pi_apply t).comp (measurable_decodeDrive_W.comp hR)
  have hgc : ∀ l, Continuous (g l) := fun l => continuous_regC _
  refine ⟨g, hgm, hgc, fun w hw => ?_⟩
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hRun, -, hmap⟩ := hμ
  set T : Set Stage := {a | a ∈ good ∧ decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
    g (Curve.ofRaw (raw a)) 0 = a.W 0 ∧ ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
      g (Curve.ofRaw (raw a)) (q : ℝ).toNNReal = a.W (q : ℝ).toNNReal} with hT
  have hTm : MeasurableSet T := by
    have h1 : ∀ t : ℝ≥0, MeasurableSet {a : Stage | g (Curve.ofRaw (raw a)) t = a.W t} := fun t =>
      measurableSet_eq_fun ((hgm t).comp measurable_path')
        ((measurable_pi_apply t).comp measurable_W)
    refine IGBlueprint.Lib.PathMeasurable.measurableSet_good.inter ((measurable_flag (measurableSet_singleton true)).inter
      ((h1 0).inter ?_))
    change MeasurableSet {a : Stage | ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
      g (Curve.ofRaw (raw a)) (q : ℝ).toNNReal = a.W (q : ℝ).toNNReal}
    refine measurableSet_setOfPred.2 (Measurable.forall fun q => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const IGBlueprint.Lib.PathMeasurable.measurable_life))
      (measurableSet_setOfPred.1 (h1 _)))
  have hrun : ∀ᵐ ω ∂e.law, X ω ∈ T := by
    have hinj := IGBlueprint.Lib.N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
    obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hRun
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    have h0 : (X ω).W 0 = 0 := hp.1
    have hW : Continuous (X ω).W := hω.1.1
    obtain ⟨hmem, hpath, hbW⟩ := lcode_mem w hω.2 hW h0 hi
    have hgood := good_of_generated hω.2
    have hread : g (Curve.ofRaw (raw (X ω))) = stopD (X ω) := by
      have h := hrec _ hmem
      rw [hpath, path_eq_raw hgood] at h
      simp only [hg]
      rw [h, hbW]
    refine ⟨hgood, decide_eq_true ⟨hW, hω.1.2.1⟩, ?_, fun q hq => ?_⟩
    · rw [hread, stopD_eq (by simp)]
    · rw [hread, stopD_eq hq.le]
  have hae : ∀ᵐ a ∂stageLaw k w, a ∈ T := by
    rw [← hmap]
    exact (ae_map_iff hRun.1.aemeasurable hTm).2 hrun
  filter_upwards [hae] with a ha t ht
  obtain ⟨hgood, hdc, h00, hq⟩ := ha
  rw [path_eq_raw hgood]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
  · rw [← h0]; exact h00
  · have hcl : t ∈ closure {s : ℝ≥0 | ∃ q : ℚ, s = (q : ℝ).toNNReal ∧ s < t} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have htr : (0 : ℝ) < t := hpos
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max ((t : ℝ) - ε) 0 < t from
        max_lt (by linarith) htr)
      have hq0 : (0 : ℝ) ≤ q := (le_max_right _ _).trans h1.le
      have hc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      refine ⟨(q : ℝ).toNNReal, ⟨q, rfl, ?_⟩, ?_⟩
      · rw [← NNReal.coe_lt_coe, hc]; exact h2
      · rw [NNReal.dist_eq, hc, abs_of_pos (by linarith)]
        linarith [le_max_left ((t : ℝ) - ε) 0]
    refine closure_minimal (t := {s | g (Curve.ofRaw (raw a)) s = a.W s}) ?_
      (isClosed_eq (hgc _) (of_decide_eq_true hdc).1) hcl
    rintro s ⟨q, rfl, hs⟩
    exact hq q (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) ht)

end MoT.Pf.S18_N5.RC
