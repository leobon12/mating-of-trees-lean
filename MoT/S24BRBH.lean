import MoT.S24BRBG
import MoT.S24N15AC
import MoT.S24N15AD

/-!
# 24.N14 (a), part H: the field drawn again inside the unit half-disk

`redrawn`: 3.F2 splits the free field pinned on the semicircle into a local field in the half-disk and an independent rest, harmonic there. Keep the local
field and draw the field again: the new one has the law of the free field, is independent of the old one on `{|z| > 1}`, and differs from it in the
half-disk by an even harmonic function `g`. `rad_same`: then both have the same radial part in the half-disk, and `g(0) = 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-- An even function which is harmonic in the unit disk. -/
def Ev (g : ℂ → ℝ) : Prop := InnerProductSpace.HarmonicOnNhd g (Metric.ball 0 1) ∧ ∀ z, g (star z) = g z

theorem Ev.cont {g : ℂ → ℝ} (h : Ev g) : ContinuousOn g (Metric.ball 0 1) := fun z hz => (h.1 z hz).1.continuousAt.continuousWithinAt

theorem half_ball : points halfUnit ⊆ Metric.ball 0 1 := fun _ hz => (S24N15A.halfUnit_ball hz).1

theorem half_le : halfUnit ≤ hWin := S11ZG.ballWin_le hWin 1

/-- The half-disk as a cell of 3.F2. -/
abbrev cel : Unit → S03F2.Cell := fun _ => .half 0 1

theorem cel_dom : (S03F2.Cell.half 0 1).dom = halfUnit := by
  apply TopologicalSpace.Opens.ext
  ext z
  have h := S11ZA.mem_ballWin (r := 1) (z := z)
  refine Iff.trans ?_ h.symm
  show z ∈ Metric.ball ((0 : ℝ) : ℂ) 1 ∧ z ∈ points hWin ↔ _
  rw [Complex.ofReal_zero, mem_ball_zero_iff]

theorem hu_dom : halfUnit ≤ (S03F2.Cell.half 0 1).dom := cel_dom.ge

theorem dom_le : (S03F2.Cell.half 0 1).dom ≤ hWin := fun _ hz => hz.2

theorem measurable_rest {U V : Window} (h : V ≤ U) : Measurable (restrictField V : Fld U → Fld V) := Lib.N2_3R.measurable_restrictField h

/-- **The field drawn again in the half-disk.** -/
theorem redrawn : ∃ F : HField × I → HField, Measurable F ∧ (freeH.prod (volume : Measure I)).map F = freeH ∧
    IndepFun F (fun q => restrictField outW q.1) (freeH.prod (volume : Measure I)) ∧
    ∀ᵐ q ∂freeH.prod (volume : Measure I), ∃ g, Ev g ∧ restrictField halfUnit q.1 = restrictField halfUnit (F q) + regular halfUnit g := by
  have h0 : ∀ i, semi (points (cel i).full) = 0 := fun _ => by
    refine measure_mono_null (t := {w | ¬ ‖w‖ = 1}) (fun z hz h1 => ?_) (ae_iff.1 semi_norm)
    have h2 : z ∈ Metric.ball ((0 : ℝ) : ℂ) 1 := hz
    rw [Complex.ofReal_zero, mem_ball_zero_iff, h1] at h2
    exact lt_irrefl _ h2
  obtain ⟨Z, R, H⟩ := S03F2.split .half semi_pin.1 gauss_id cel (fun _ => rfl) (fun i j h => absurd (Subsingleton.elim i j) h) h0
  obtain ⟨Φ, mΦ, hΦ⟩ := H.read ()
  obtain ⟨Ψ, mΨ, hΨ⟩ := H.readR
  simp only [id] at hΦ hΨ
  have hin : ∀ᵐ G ∂freeH, ∃ g, Ev g ∧ restrictField (S03F2.Cell.half 0 1).dom G = Φ G + regular (S03F2.Cell.half 0 1).dom g := by
    filter_upwards [H.inside (), H.harm (), hΦ] with G h1 ⟨g, h2, h3⟩ h4
    refine ⟨g, ⟨by simpa using h2.1, h2.2⟩, ?_⟩
    rw [← h4, ← h3]; exact h1
  have hout : ∀ᵐ G ∂freeH, restrictField outW (Ψ G) = restrictField outW G := by
    filter_upwards [H.outside, hΨ] with G h1 h2
    refine S03S2.fext fun φ => ?_
    rw [restrict_eval out_le, restrict_eval out_le, ← h2]
    refine (h1 _ fun _ => ?_).symm
    have e : (asTest hWin φ : ℂ → ℝ) = φ := funext (asTest_apply out_le φ)
    rw [e, Set.disjoint_left]
    intro z hz hz'
    have h3 : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      closure_minimal (fun w (hw : w ∈ points (S03F2.Cell.half 0 1).dom) => Metric.ball_subset_closedBall (by
        have h4 : w ∈ Metric.ball ((0 : ℝ) : ℂ) 1 := hw.1
        rwa [Complex.ofReal_zero] at h4)) Metric.isClosed_closedBall hz'
    rw [mem_closedBall_zero_iff] at h3
    exact absurd (mem_out.1 (φ.tsupport_subset hz)).2 (not_lt.2 h3)
  have hind : IndepFun Φ Ψ freeH :=
    ((H.rest.comp (measurable_pi_apply ()) measurable_id).congr hΦ hΨ)
  have : StandardBorelSpace (Fld (S03F2.Cell.half 0 1).dom) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty HField := ⟨0⟩
  obtain ⟨f, mf, hf⟩ := S24N15A.redraw (R := freeH) mΦ.aemeasurable
  have mp : MeasurePreserving (fun q : HField × I => (Φ q.1, q.2)) (freeH.prod volume) ((freeH.map Φ).prod volume) :=
    (MeasurePreserving.mk mΦ rfl).prod (MeasurePreserving.id _)
  have mF : Measurable fun q : HField × I => f (Φ q.1, q.2) := mf.comp mp.measurable
  have mQ : Measurable fun q : HField × I => (Φ q.1, f (Φ q.1, q.2)) := (mΦ.comp measurable_fst).prodMk mF
  have hQ : (freeH.prod (volume : Measure I)).map (fun q => (Φ q.1, f (Φ q.1, q.2))) = freeH.map fun y => (Φ y, y) := by
    rw [← hf, ← mp.map_eq, Measure.map_map (measurable_fst.prodMk mf) mp.measurable]; rfl
  refine ⟨fun q => f (Φ q.1, q.2), mF, ?_, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) hQ
    rw [Measure.map_map measurable_snd mQ, Measure.map_map measurable_snd (show Measurable fun y : HField => (Φ y, y) from mΦ.prodMk measurable_id)] at h1
    exact h1.trans Measure.map_id
  · have h1 := (indepFun_iff_map_prod_eq_prod_map_map mΦ.aemeasurable mΨ.aemeasurable).1 hind
    have : IsProbabilityMeasure (freeH.map Ψ) := (Measure.isProbabilityMeasure_map_iff mΨ.aemeasurable).2 inferInstance
    have h2 := S24N15A.add_aux (N := (volume : Measure I)) (MeasurePreserving.id _) mΦ mΨ h1
    have m1 : Measurable fun q : HField × I => (Φ q.1, id q.2) := (mΦ.comp measurable_fst).prodMk measurable_snd
    have m2 : Measurable fun q : HField × I => Ψ q.1 := mΨ.comp measurable_fst
    have h3 : IndepFun (fun q : HField × I => (Φ q.1, id q.2)) (fun q => Ψ q.1) (freeH.prod volume) := by
      refine (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).2 (h2.trans ?_)
      congr 1
      · exact mp.map_eq.symm
      · rw [show (fun q : HField × I => Ψ q.1) = Ψ ∘ Prod.fst from rfl, ← Measure.map_map mΨ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    refine (h3.comp mf (measurable_rest out_le)).congr (Eventually.of_forall fun _ => rfl) ?_
    exact Measure.quasiMeasurePreserving_fst.ae hout
  · have h1 : ∀ᵐ x ∂freeH.map fun y => (Φ y, y), ∃ g, Ev g ∧ restrictField (S03F2.Cell.half 0 1).dom x.2 = x.1 + regular (S03F2.Cell.half 0 1).dom g :=
      S03F2.ae_law (mΦ.prodMk measurable_id) hin
    rw [← hQ] at h1
    filter_upwards [ae_of_ae_map mQ.aemeasurable h1, Measure.quasiMeasurePreserving_fst.ae hin] with q ⟨g₂, a1, a2⟩ ⟨g₁, b1, b2⟩
    refine ⟨fun z => g₁ z - g₂ z, ⟨fun z hz => (b1.1 z hz).sub (a1.1 z hz), fun z => by show g₁ (star z) - g₂ (star z) = _; rw [b1.2, a1.2]⟩, ?_⟩
    have hd : points (S03F2.Cell.half 0 1).dom ⊆ Metric.ball 0 1 := fun z hz => by
      have h4 : z ∈ Metric.ball ((0 : ℝ) : ℂ) 1 := hz.1
      rwa [Complex.ofReal_zero] at h4
    have l1 := S03S2.loc_cont (b1.cont.mono hd)
    have l2 := S03S2.loc_cont (a1.cont.mono hd)
    have l3 : LocallyIntegrableOn (fun z => g₁ z - g₂ z) (points halfUnit) := S03S2.loc_cont ((b1.cont.sub a1.cont).mono half_ball)
    have e3 : regular halfUnit g₁ = regular halfUnit g₂ + regular halfUnit fun z => g₁ z - g₂ z :=
      (congrArg (regular halfUnit) (funext fun z => by ring)).trans (S03S2.reg_add (S03S2.loc_cont (a1.cont.mono half_ball)) l3)
    have e1 : restrictField halfUnit q.1 = restrictField halfUnit (Φ q.1) + regular halfUnit g₁ := by
      rw [← S03S2.rest_rest hu_dom dom_le, b2, S03S2.rest_add hu_dom, S03S2.rest_reg hu_dom l1]
    have e2 : restrictField halfUnit (f (Φ q.1, q.2)) = restrictField halfUnit (Φ q.1) + regular halfUnit g₂ := by
      rw [← S03S2.rest_rest hu_dom dom_le, a2, S03S2.rest_add hu_dom, S03S2.rest_reg hu_dom l2]
    show _ = restrictField halfUnit (f (Φ q.1, q.2)) + _
    rw [e1, e2, add_assoc, ← e3]

/-! ## The radial part -/

/-- What 3.F3 gives for the radial map. -/
def IsR (R : HField → C(ℝ, ℝ)) : Prop := Measurable R ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}, IsGauss hWin kerS P h →
  HasLawOn P (fun ω => (R (h ω), h ω - S03F3.radFld hWin (R (h ω)))) ((S03F3.radLaw 2).prod (gaussField hWin latH)) ∧
    ∀ x, IsMean kerH P h (S03F3.semiAt x) fun ω => R (h ω) x

theorem IsR.zero {R : HField → C(ℝ, ℝ)} (hR : IsR R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (H : IsGauss hWin kerS P h) :
    ∀ᵐ ω ∂P, R (h ω) 0 = 0 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hR.2 H
  have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have h5 : ∀ᵐ q ∂(S03F3.radLaw 2).prod (gaussField hWin latH), q.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae (S03F3.radLaw_zero 2)
  rw [← h2] at h5
  exact ae_of_ae_map h1 h5

/-- At one radius the difference of the averages is the value of the harmonic function at `0`. -/
theorem rad_at {R : HField → C(ℝ, ℝ)} (hR : IsR R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h₁ h₂ : Ω → HField} (H₁ : IsGauss hWin kerS P h₁)
    (H₂ : IsGauss hWin kerS P h₂) {x : ℝ} (hx : x < 0) : ∀ᵐ ω ∂P, ∀ g, Ev g →
      restrictField halfUnit (h₁ ω) = restrictField halfUnit (h₂ ω) + regular halfUnit g → R (h₁ ω) x - R (h₂ ω) x = g 0 := by
  have hr1 : Real.exp x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hx
  obtain ⟨ρ, hρ, hs, hc⟩ := exists_avg (S03F3.semiAt_isPin x) (S03F3.norm_semiAt x)
  have M₁ := (hR.2 H₁).2 x
  have M₂ := (hR.2 H₂).2 x
  obtain ⟨ms, hms, h1⟩ := sub_ae (fun n => aem_eval H₁.meas (ρ n)) M₁.meas (M₁.lim ρ hρ)
  obtain ⟨ls, hls, h2⟩ := sub_ae (fun n => aem_eval H₂.meas (ρ (ms n))) M₂.meas ((M₂.lim ρ hρ).comp hms.tendsto_atTop)
  have ht : Tendsto (fun k => ms (ls k)) atTop atTop := hms.tendsto_atTop.comp hls.tendsto_atTop
  filter_upwards [h1, h2] with ω a b g hg he
  have hε : 0 < (1 - Real.exp x) / 2 := by linarith
  have hsub : ring (Real.exp x) ((1 - Real.exp x) / 2) ⊆ Metric.ball 0 1 := fun z hz => by
    have h3 : |‖z‖ - Real.exp x| ≤ (1 - Real.exp x) / 2 := hz
    rw [mem_ball_zero_iff]; linarith [(abs_le.1 h3).2]
  have h4 := (hc _ g hε (hg.cont.mono hsub)).comp ht
  rw [mean_harm hg.1 hg.2 hx] at h4
  refine tendsto_nhds_unique (((a.comp hls.tendsto_atTop).sub b)) (h4.congr' ?_)
  filter_upwards [(scale_zero.comp ht).eventually (gt_mem_nhds hε)] with k hk
  have h5 : tsupport (ρ (ms (ls k))) ⊆ points halfUnit := fun z hz => by
    refine S11ZA.mem_ballWin.2 ⟨?_, (ρ _).tsupport_subset hz⟩
    exact mem_ball_zero_iff.1 (hsub (le_trans (hs _ hz) (le_of_lt hk)))
  obtain ⟨ψ, h6, hψ⟩ := rest_test half_le (ρ (ms (ls k))) h5
  show ∫ z, g z * ρ (ms (ls k)) z = h₁ ω (ρ (ms (ls k))) - h₂ ω (ρ (ms (ls k)))
  rw [hψ, hψ, he, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont (hg.cont.mono half_ball))]
  simp only [h6]; ring

/-- **The same radial part inside, and `g(0) = 0`.** -/
theorem rad_same {R : HField → C(ℝ, ℝ)} (hR : IsR R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h₁ h₂ : Ω → HField} (H₁ : IsGauss hWin kerS P h₁)
    (H₂ : IsGauss hWin kerS P h₂) : ∀ᵐ ω ∂P, ∀ g, Ev g → restrictField halfUnit (h₁ ω) = restrictField halfUnit (h₂ ω) + regular halfUnit g →
      g 0 = 0 ∧ ∀ x ≤ 0, R (h₁ ω) x = R (h₂ ω) x := by
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) < 0 → ∀ g, Ev g → restrictField halfUnit (h₁ ω) = restrictField halfUnit (h₂ ω) + regular halfUnit g →
      R (h₁ ω) q - R (h₂ ω) q = g 0 := ae_all_iff.2 fun q => by
    by_cases hq : (q : ℝ) < 0
    · exact (rad_at hR H₁ H₂ hq).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [h1, hR.zero H₁, hR.zero H₂] with ω a b c g hg he
  have hcl : IsClosed {x : ℝ | R (h₁ ω) x - R (h₂ ω) x = g 0} := isClosed_eq (by fun_prop) continuous_const
  have key : ∀ x ≤ 0, R (h₁ ω) x - R (h₂ ω) x = g 0 := fun x hx => by
    refine hcl.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show x - ε < x by linarith)
    refine ⟨q, a q (h3.trans_le hx) g hg he, ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have h0 : g 0 = 0 := by rw [← key 0 le_rfl, b, c, sub_zero]
  exact ⟨h0, fun x hx => sub_eq_zero.1 ((key x hx).trans h0)⟩

end MoT.S24BRB
