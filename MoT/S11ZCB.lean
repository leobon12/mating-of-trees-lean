import MoT.S11ZCA
import MoT.S11ZGB
import MoT.S03A4
import MoT.S03A2M
import MoT.S05M6
import MoT.SrfGroup

/-!
# The zoom at a point of the plane, part B: it is a Borel function, and is read from the field near the point

* `measurable_scaleC`, `measurable_zoomC`, `measurable_unitC`: Borel in the height and the field together.
* `scaleC_near`, `rescale_near`: on radius `R` the zoom with gauge radius `δ` only depends on the field on radius `δ`, if `ε R ≤ δ`.
* `size_ball`: if the area exists as a limit, the gauge read on radius `r` is the area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZC

open Anc

variable {γ : ℝ}

/-! ## The area of the balls -/

/-- The part of `D` off the root. -/
def off (D : Set ℂ) : Window := win (D \ {0})

theorem points_off {D : Set ℂ} (hD : IsOpen D) : points (off D) = D \ {0} := (hD.sdiff isClosed_singleton).interior_eq

theorem off_zero (D : Set ℂ) : (0 : ℂ) ∉ points (off D) := fun h => (interior_subset h).2 rfl

theorem area_off {U : Window} (γ : ℝ) (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split_ifs with H
  · exact H.choose_spec.1
  · rfl

/-- The area of the balls is a size which is continuous from the left, for every field. -/
theorem lft_disc (γ : ℝ) (D : Set ℂ) (h : PlaneField) (R : ℝ≥0∞) : Lft (discSize γ D h) R := by
  set μ := qArea γ (restrictField (off D) h) with hμ
  have hs : discSize γ D h = fun a => μ (Metric.ball 0 a) := rfl
  have h00 : μ {0} = 0 := measure_mono_null (fun z hz => by rw [mem_singleton_iff.1 hz]; exact off_zero D) (area_off γ (restrictField (off D) h))
  rw [hs]
  refine ⟨fun a b hab => measure_mono (Metric.ball_subset_ball hab), fun a h0 => ?_, fun a h0 _ hf m hm => ?_⟩
  · have hU : Metric.ball (0 : ℂ) a = ⋃ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < a}, Metric.ball 0 (q : ℝ) := by
      refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun q => Metric.ball_subset_ball q.2.2.le)
      rw [mem_ball_zero_iff] at hz
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hz
      exact mem_iUnion.2 ⟨⟨q, (norm_nonneg z).trans_lt h1, h2⟩, mem_ball_zero_iff.2 h1⟩
    have hd : Directed (· ⊆ ·) fun q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < a} => Metric.ball (0 : ℂ) (q : ℝ) := fun x y =>
      (le_total x y).elim (fun h => ⟨y, Metric.ball_subset_ball (by exact_mod_cast h), subset_rfl⟩)
        fun h => ⟨x, subset_rfl, Metric.ball_subset_ball (by exact_mod_cast h)⟩
    show μ (Metric.ball 0 a) ≤ _
    rw [hU, hd.measure_iUnion]
    refine iSup_le fun q => le_trans (le_of_eq ?_) (le_iSup _ q.1)
    rw [ite_eq_left q.2]
  · have h1 : Tendsto (fun n : ℕ => μ (Metric.ball 0 (a / ((n : ℝ) + 1)))) atTop (𝓝 (μ (⋂ n : ℕ, Metric.ball 0 (a / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun n => measurableSet_ball.nullMeasurableSet) (fun n k hnk => Metric.ball_subset_ball ?_) ⟨0, ?_⟩
      · gcongr
      · simpa using hf.ne
    have h2 : ⋂ n : ℕ, Metric.ball (0 : ℂ) (a / ((n : ℝ) + 1)) = {0} := by
      refine subset_antisymm (fun z hz => ?_) fun z hz => mem_iInter.2 fun n => ?_
      · by_contra hz0
        have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hz0 h0)
        have h3 := mem_ball_zero_iff.1 (mem_iInter.1 hz n)
        rw [lt_div_iff₀ h0] at hn
        have : a / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) * a := by ring
        linarith
      · rw [mem_singleton_iff.1 hz]; exact Metric.mem_ball_self (by positivity)
    rw [h2, h00] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hm)).exists
    exact ⟨_, by positivity, hn⟩

theorem measurable_disc (γ : ℝ) (D : Set ℂ) (a : ℝ) : Measurable fun h : PlaneField => discSize γ D h a :=
  (Measure.measurable_coe measurableSet_ball).comp (((S03A2M.choice_borel γ).1 (off D)).1.comp (Lib.N2_3R.measurable_restrictField le_top))

/-! ## The scale and the zoom are Borel -/

/-- The scale of the zoom. -/
def scaleC (γ r b : ℝ) (h : PlaneField) : ℝ :=
  scaleOf (discSize γ (Metric.ball 0 r) h) (ENNReal.ofReal r) (ENNReal.ofReal (Real.exp (-γ * b)))

theorem zoomC_eq (γ r b : ℝ) (h : PlaneField) : zoomC γ r b h = rescale γ (scaleC γ r b h) b h := rfl

theorem level_pos (x : ℝ) : 0 < ENNReal.ofReal (Real.exp x) := ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem scaleC_pos (γ r b : ℝ) (h : PlaneField) : 0 < scaleC γ r b h := scale_pos (lft_disc γ _ h _) (level_pos _) ENNReal.ofReal_lt_top

theorem measurable_scaleC (γ r : ℝ) : Measurable fun q : ℝ × PlaneField => scaleC γ r q.1 q.2 :=
  measurable_scale (Θ := ℝ × PlaneField) (B := fun q => discSize γ (Metric.ball 0 r) q.2) (R := ENNReal.ofReal r)
    (l := fun q => ENNReal.ofReal (Real.exp (-γ * q.1)))
    (fun a => Measurable.comp (g := fun h : PlaneField => discSize γ (Metric.ball 0 r) h a) (f := fun q : ℝ × PlaneField => q.2)
      (measurable_disc γ _ a) measurable_snd)
    (measurable_fst.const_mul _).exp.ennreal_ofReal (fun q => lft_disc γ _ q.2 _) fun _ => level_pos _

theorem conf_pos {ε : ℝ} (hε : 0 < ε) : Conf (mulChart ε) ⊤ ⊤ := conf_mul_plane (Complex.ofReal_ne_zero.2 hε.ne')

theorem measurable_dilC (γ : ℝ) : Measurable fun q : PlaneField × {ε : ℝ // 0 < ε} => chg γ ⊤ (mulChart (q.2 : ℝ)) q.1 := by
  refine S05M6.measurable_chg_family (F := fun (ε : {ε : ℝ // 0 < ε}) => mulChart ((ε : ℝ) : ℂ)) γ (fun ε => conf_pos ε.2) fun z _ => ?_
  exact (Complex.measurable_ofReal.comp measurable_subtype_coe).mul_const z

/-- A random dilation and a random constant. -/
theorem measurable_rescale (γ : ℝ) {c : ℝ × PlaneField → ℝ} (hc : Measurable c) (h0 : ∀ q, 0 < c q) :
    Measurable fun q : ℝ × PlaneField => rescale γ (c q) q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × PlaneField => (⟨c q, h0 q⟩ : {ε : ℝ // 0 < ε}) := hc.subtype_mk
  have h2 := (measurable_dilC γ).comp (measurable_snd.prodMk h1)
  exact Lib.N25_2.measurable_shiftMap.comp (h2.prodMk measurable_fst)

/-- **The zoom is a Borel function of the height and the field together.** -/
theorem measurable_zoomC (γ r : ℝ) : Measurable fun q : ℝ × PlaneField => zoomC γ r q.1 q.2 :=
  measurable_rescale γ (measurable_scaleC γ r) fun q => scaleC_pos γ r q.1 q.2

theorem measurable_fix (b : ℝ) : Measurable fun h : PlaneField => (b, h) := measurable_const.prodMk measurable_id

theorem measurable_scale1 (γ r b : ℝ) : Measurable (scaleC γ r b) :=
  Measurable.comp (g := fun q : ℝ × PlaneField => scaleC γ r q.1 q.2) (f := fun h : PlaneField => (b, h)) (measurable_scaleC γ r) (measurable_fix b)

theorem measurable_zoom1 (γ r b : ℝ) : Measurable (zoomC γ r b) :=
  Measurable.comp (g := fun q : ℝ × PlaneField => zoomC γ r q.1 q.2) (f := fun h : PlaneField => (b, h)) (measurable_zoomC γ r) (measurable_fix b)

theorem measurable_unitC (γ : ℝ) : Measurable (unitChartC γ) := by
  have h1 : Measurable fun q : ℝ × PlaneField => scaleOf (discSize γ univ q.2) ⊤ 1 :=
    measurable_scale (Θ := ℝ × PlaneField) (B := fun q => discSize γ univ q.2) (R := ⊤) (l := fun _ => 1)
      (fun a => Measurable.comp (g := fun h : PlaneField => discSize γ univ h a) (f := fun q : ℝ × PlaneField => q.2)
        (measurable_disc γ _ a) measurable_snd)
      measurable_const (fun q => lft_disc γ _ q.2 _) fun _ => one_pos
  exact Measurable.comp (g := fun q : ℝ × PlaneField => rescale γ (scaleOf (discSize γ univ q.2) ⊤ 1) q.1 q.2) (f := fun h : PlaneField => (0, h))
    (measurable_rescale γ h1 fun q => scale_pos (lft_disc γ _ q.2 _) one_pos ENNReal.one_lt_top) (measurable_fix 0)

/-! ## Locality -/

theorem near_mono {δ r : ℝ} (hδ : δ ≤ r) {h h' : PlaneField} (hh : near r h = near r h') : near δ h = near δ h' := by
  have hW : ballWin ⊤ δ ≤ ballWin ⊤ r := interior_mono fun _ hz => ⟨Metric.ball_subset_ball hδ hz.1, hz.2⟩
  have e : ∀ k : PlaneField, near δ k = restrictField (ballWin ⊤ δ) (near r k) := fun k =>
    (S03S2.rest_rest hW (S11ZG.ballWin_le ⊤ r) k).symm
  rw [e, e, hh]

theorem off_near (δ : ℝ) : off (Metric.ball 0 δ) ≤ ballWin ⊤ δ := fun _ hz =>
  S11ZG.mem_ballWin_top.2 (mem_ball_zero_iff.1 (interior_subset hz).1)

theorem scaleC_near (δ b : ℝ) {h h' : PlaneField} (hh : near δ h = near δ h') : scaleC γ δ b h = scaleC γ δ b h' := by
  have e : ∀ k : PlaneField, restrictField (off (Metric.ball 0 δ)) k = restrictField (off (Metric.ball 0 δ)) (near δ k) := fun k =>
    (S03S2.rest_rest (off_near δ) (S11ZG.ballWin_le ⊤ δ) k).symm
  have h1 : discSize γ (Metric.ball 0 δ) h = discSize γ (Metric.ball 0 δ) h' := by
    funext a
    show qArea γ (restrictField (off (Metric.ball 0 δ)) h) _ = qArea γ (restrictField (off (Metric.ball 0 δ)) h') _
    rw [e h, e h', hh]
  unfold scaleC; rw [h1]

theorem conf_near {ε R δ : ℝ} (hε : 0 < ε) (hR : ε * R ≤ δ) : Conf (mulChart ε) (ballWin ⊤ R) (ballWin ⊤ δ) where
  diff := (conf_pos hε).diff.mono (S11ZG.ballWin_le ⊤ R)
  inj := (conf_pos hε).inj.mono (S11ZG.ballWin_le ⊤ R)
  maps z hz := by
    refine S11ZG.mem_ballWin_top.2 ?_
    show ‖(ε : ℂ) * z‖ < δ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left (S11ZG.mem_ballWin_top.1 hz) hε).trans_le hR

theorem rescale_near {ε R δ : ℝ} (hε : 0 < ε) (hR : ε * R ≤ δ) (b : ℝ) {h h' : PlaneField} (hh : near δ h = near δ h') :
    near R (rescale γ ε b h) = near R (rescale γ ε b h') := by
  have e : ∀ k : PlaneField, near R (chg γ ⊤ (mulChart ε) k) = chg γ (ballWin ⊤ R) (mulChart ε) (near δ k) := fun k =>
    (S03S2.rest_chg γ (conf_pos hε) (S11ZG.ballWin_le ⊤ R) k).trans
      (S03S2.chg_rest γ (conf_near hε hR) (S11ZG.ballWin_le ⊤ δ) k).symm
  unfold rescale shift
  rw [S11ZG.near_add, S11ZG.near_add, e, e, hh]

/-! ## The gauge read on a radius -/

/-- The limit which defines the area off the root exists. -/
def Lm (γ : ℝ) (h : PlaneField) : Prop :=
  QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane h)) (qArea γ (restrictField deletedPlane h))

theorem points_del : points deletedPlane = ({0} : Set ℂ)ᶜ := isOpen_compl_singleton.interior_eq

/-- The area of the ball of radius `a` about the root. -/
def ar (γ : ℝ) (h : PlaneField) (a : ℝ) : ℝ≥0∞ := planeArea γ h (Metric.ball 0 a)

theorem ar_mono (γ : ℝ) (h : PlaneField) : Monotone (ar γ h) := fun _ _ ha => measure_mono (Metric.ball_subset_ball ha)

theorem ball_off {a r : ℝ} (ha : a ≤ r) : Metric.ball (0 : ℂ) a ∩ {0}ᶜ ⊆ points (off (Metric.ball 0 r)) := by
  rw [points_off Metric.isOpen_ball]; exact fun z hz => ⟨Metric.ball_subset_ball ha hz.1, hz.2⟩

theorem planeArea_punct (h : PlaneField) (a : ℝ) : ar γ h a = qArea γ (restrictField deletedPlane h) (Metric.ball 0 a ∩ {0}ᶜ) := by
  have h0 := area_off γ (restrictField deletedPlane h)
  rw [points_del] at h0
  exact (measure_inter_conull h0).symm

theorem off_del (D : Set ℂ) : off D ≤ deletedPlane := interior_mono fun _ hz => hz.2

theorem size_ball {h : PlaneField} (H : Lm γ h) {r a : ℝ} (ha : a ≤ r) : discSize γ (Metric.ball 0 r) h a = ar γ h a := by
  have h1 := (S03A4.area_restrict (off_del (Metric.ball 0 r)) H).2
  rw [S03S2.rest_rest (off_del _) le_top] at h1
  have hm : MeasurableSet (points (off (Metric.ball (0 : ℂ) r))) := (off (Metric.ball (0 : ℂ) r)).isOpen.measurableSet
  show qArea γ (restrictField (off (Metric.ball 0 r)) h) (Metric.ball 0 a) = _
  rw [h1, Measure.restrict_apply measurableSet_ball, planeArea_punct]
  congr 1
  exact subset_antisymm (fun z hz => ⟨hz.1, fun h0 => off_zero _ (mem_singleton_iff.1 h0 ▸ hz.2)⟩) fun z hz => ⟨hz.1, ball_off ha hz⟩

/-- The area near the root is read from the field near the root. -/
theorem ar_local {h h' : PlaneField} (H : Lm γ h) (H' : Lm γ h') {r a : ℝ} (he : near r h = near r h') (ha : a ≤ r) : ar γ h a = ar γ h' a := by
  rw [← size_ball H ha, ← size_ball H' ha]
  show qArea γ (restrictField (off (Metric.ball 0 r)) h) _ = qArea γ (restrictField (off (Metric.ball 0 r)) h') _
  rw [← S03S2.rest_rest (off_near r) (S11ZG.ballWin_le ⊤ r) h, ← S03S2.rest_rest (off_near r) (S11ZG.ballWin_le ⊤ r) h']
  exact congrArg (fun k => qArea γ (restrictField (off (Metric.ball 0 r)) k) (Metric.ball 0 a)) he

end MoT.S11ZC
