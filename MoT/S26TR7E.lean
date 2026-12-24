import MoT.S26DAE

/-!
# 26.Tr7, part E: a property of all local free fields holds in the charts of all components of all beads

The proof of `S26DA.fine_charts` with any Borel class `A` of half-plane fields in place of `Fine γ`: `A` must have full measure for every law which is locally
that of a free field. Result: `charts_in`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR7

open MoT.Sfc MoT.For MoT.Sec25Comp MoT.Sk25 MoT.S26DA IGBlueprint.Lib

variable {γ K : ℝ} {A : Set HField}

/-- `A` has full measure for every local free field. -/
def Full (A : Set HField) : Prop := MeasurableSet A ∧ ∀ μ : Measure HField, Anc.LocGFF hWin μ → ∀ᵐ h ∂μ, h ∈ A

theorem Full.chart (H : Full A) {μ : Measure HField} (hμ : Anc.LocGFF hWin μ) {ψ : ℂ → ℂ} (hψ : Conf ψ hWin hWin) :
    ∀ᵐ h ∂μ, chg γ hWin ψ h ∈ A :=
  ae_of_ae_map (measurable_chg γ hψ).aemeasurable (H.2 _ ((MoT.Sk03.text_closed γ).2.1 ψ hψ hμ))

variable {χ : ℕ → Curve → SphereMap} {W : Set Curve}

def GoodA (γ : ℝ) (A : Set HField) (χ : ℕ → Curve → SphereMap) (W : Set Curve) : Set (Dec hWin 1) :=
  {p | (p.2 0).map exchange ∈ W ∧ ∀ i, chg γ hWin (planeChart χ W i ((p.2 0).map exchange)) (chg γ hWin turn p.1) ∈ A}

theorem meas_goodA (γ : ℝ) (hA : MeasurableSet A) (H : Charts K χ W) : MeasurableSet (GoodA γ A χ W) := by
  have hE : Measurable fun p : Dec hWin 1 => (p.2 0).map exchange :=
    Lib.N17_1Fin.measurable_ex.comp ((measurable_pi_apply 0).comp measurable_snd)
  have e : GoodA γ A χ W = {p | (p.2 0).map exchange ∈ W} ∩
      ⋂ i, {p | chg γ hWin (planeChart χ W i ((p.2 0).map exchange)) (chg γ hWin turn p.1) ∈ A} := by
    ext p; simp [GoodA]
  rw [e]
  refine (hE H.meas).inter (MeasurableSet.iInter fun i => ?_)
  have h1 := S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := planeChart χ W i) (H.conf i) fun z _ => H.measurable i z
  exact (h1.comp (((measurable_chg γ conf_turn).comp measurable_fst).prodMk hE)) hA

/-- **Chord fixed, field random.** -/
theorem ae_fieldA (hA : Full A) (H : Charts (bigK γ) χ W) {μ : Measure HField} [SFinite μ] (hμ : Anc.LocGFF hWin μ)
    {k : ℕ → Fin 1 → Curve} (hk : ∀ n, ∀ᵐ a : ℝ, ((k n 0).map exchange).map (dilation (Real.exp a)) ∈ W) :
    ∀ᵐ g ∂μ, ∀ n, (g, k n) ∈ Smear γ (GoodA γ A χ W) := by
  refine ae_all_iff.2 fun n => ?_
  have hm : MeasurableSet {q : HField × ℝ | mulDec γ ((Real.exp q.2 : ℝ) : ℂ) (q.1, k n) ∈ GoodA γ A χ W} :=
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd : Measurable fun q : HField × ℝ => ((q.1, k n), q.2))
      (meas_pair γ (meas_goodA γ hA.1 H))
  refine (Measure.ae_ae_comm (p := fun (g : HField) (a : ℝ) => mulDec γ ((Real.exp a : ℝ) : ℂ) (g, k n) ∈ GoodA γ A χ W) hm).2 ?_
  filter_upwards [hk n] with a ha
  set c := ((k n 0).map exchange).map (dilation (Real.exp a)) with hc
  have h1 : ∀ᵐ g ∂μ, ∀ i, chg γ hWin ((mulChart ((Real.exp a : ℝ) : ℂ) ∘ turn) ∘ planeChart χ W i c) g ∈ A :=
    ae_all_iff.2 fun i => hA.chart hμ (((conf_mul_half (Real.exp_pos a)).comp conf_turn).comp (H.conf i c))
  filter_upwards [h1] with g hg
  have e : ((mulDec γ ((Real.exp a : ℝ) : ℂ) (g, k n)).2 0).map exchange = c := map_turn _ (Real.exp_pos a)
  refine ⟨by rw [e]; exact ha, fun i => ?_⟩
  rw [e]
  show chg γ hWin (planeChart χ W i c) (chg γ hWin turn (chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) g)) ∈ _
  rw [chg_comp γ (conf_mul_half (Real.exp_pos a)) conf_turn,
    chg_comp γ ((conf_mul_half (Real.exp_pos a)).comp conf_turn) (H.conf i c)]
  exact hg i

/-- **The model.** In the wedge with independent critical chords all entries are good. -/
theorem ae_modelA (hγ : γ ∈ Ioo (√2) 2) (hA : Full A) (H : Charts (bigK γ) χ W) : ∀ᵐ r ∂critWedge γ, beads γ r ∈ AllIn γ (GoodA γ A χ W) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨hdm, hd⟩ := ae_dilated hγ H
  have hP := (S25FL3.crit_miss hγ).1
  have hall := meas_all γ (meas_goodA γ hA.1 H)
  have hEm : Measurable fun c : Curve => c.map exchange := Lib.N17_1Fin.measurable_ex
  -- the curves
  have h1 : ∀ᵐ k ∂(Measure.infinitePi fun _ : ℕ => asProb (oneCurve (inwardCrit γ))), ∀ n, ∀ᵐ a : ℝ,
      ((k n 0).map exchange).map (dilation (Real.exp a)) ∈ W := by
    refine ae_all_iff.2 fun n => ?_
    refine ae_of_ae_map (f := fun k : ℕ → Fin 1 → Curve => k n) (measurable_pi_apply n).aemeasurable
      (p := fun c : Fin 1 → Curve => ∀ᵐ a : ℝ, ((c 0).map exchange).map (dilation (Real.exp a)) ∈ W) ?_
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ => asProb (oneCurve (inwardCrit γ))) n, asProb_eq]
    have hO : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have hN : MeasurableSet {c : Curve | ∀ᵐ a : ℝ, c.map (dilation (Real.exp a)) ∈ W} := by
      have h2 : Measurable fun c : Curve => (volume : Measure ℝ) (Prod.mk c ⁻¹' {q : Curve × ℝ | q.1.map (dilation (Real.exp q.2)) ∈ W}ᶜ) :=
        measurable_measure_prodMk_left hdm.compl
      exact h2 (measurableSet_singleton 0)
    have hN1 : MeasurableSet {c : Fin 1 → Curve | ∀ᵐ a : ℝ, ((c 0).map exchange).map (dilation (Real.exp a)) ∈ W} :=
      (hEm.comp (measurable_pi_apply 0)) hN
    unfold oneCurve inwardCrit inChart
    rw [Measure.map_map hO hEm]
    refine (ae_map_iff (hO.comp hEm).aemeasurable hN1).2 (hd.mono fun c hc => ?_)
    have e : (c.map exchange).map exchange = c := by
      rw [Lib.N67_1Fin.map_map' Lib.N17_2Rev.continuous_exchange.continuousOn Lib.N17_2Rev.continuous_exchange.continuousOn,
        show exchange ∘ exchange = id from funext Lib.N3_2.exchange_exchange]
      exact Lib.N1_1.map_id c
    show ∀ᵐ a : ℝ, ((c.map exchange).map exchange).map (dilation (Real.exp a)) ∈ W
    rw [e]; exact hc
  unfold critWedge rawDecorated
  refine (ae_map_iff S15O1.measurable_attach.aemeasurable ((measurable_beads γ 1) hall)).2 ?_
  have hS : MeasurableSet {x : RawChain HField × (ℕ → Fin 1 → Curve) | beads γ (attach x) ∈ AllIn γ (GoodA γ A χ W)} :=
    ((measurable_beads γ 1).comp S15O1.measurable_attach) hall
  refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
  refine (Measure.ae_ae_comm (p := fun r k => beads γ (attach (r, k)) ∈ AllIn γ (GoodA γ A χ W)) hS).2 ?_
  filter_upwards [h1] with k hk
  have h2 : ∀ᵐ r ∂rawWedge γ (midW γ), ∀ i l g, r i = some (l, g) → ∀ n, (g, k n) ∈ Smear γ (GoodA γ A χ W) :=
    GEN.ae_wedge hγ' (fun _ => ae_fieldA hA H (S03S2.thick γ _).1 hk) fun c hc => by
      have := SRO3.sigmaFinite_beadMeasure hγ' hc
      exact ae_fieldA hA H (S03S2.bead γ c).1 hk
  filter_upwards [h2] with r hr
  refine beads_mem.2 fun n l p hn => ?_
  obtain ⟨⟨l', g⟩, hrn, e⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hn)
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  exact hr n l' g hrn n

/-- **Charts in the class `A`.** Almost surely every component of the chord of every bead has, in a suitable chart of the bead, a closed chart with the root at
`∞` in which the field is in `A`; the times of the filling are the same. -/
theorem charts_in (hγ : γ ∈ Ioo (√2) 2) (hA : Full A) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (inChord p).faces,
        ∃ p' F' β' V' χ, BeadPath γ (h x) η a D p' F' o e β' ∧ V' ∈ (inChord p').faces ∧ fillStart β' V' = fillStart β V ∧
          fillEnd β' V' = fillEnd β V ∧ RootChart (inChord p') V' χ ∧ chg γ hWin (localCoord (F' ∘ χ)) (h x) ∈ A := by
  obtain ⟨χ, W, H⟩ := exists_charts (narrow_bigK hγ)
  filter_upwards [ae_chord_in hγ (meas_goodA γ hA.1 H) (ae_modelA hγ hA H) P h ξ hC a, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, S25J.n25_J2 hγ P h ξ hC a]
    with x hS hB hJ
  intro η D p F o e β hb V hV
  have hS' : ∀ᵐ a : ℝ, mulDec γ ((Real.exp a : ℝ) : ℂ) (p.1, fun _ : Fin 1 => (inChord p).map exchange) ∈ GoodA γ A χ W :=
    hS D p hb.bead.comp hb.bead.isBlock
  obtain ⟨a₀, ha₀⟩ := hS'.exists
  set s := Real.exp a₀ with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hD := S25J.pole_notMem hb
  obtain ⟨F', o', e', β', hb'⟩ := hB.2.1 D (mulDec γ (s : ℂ) p) hb.bead.comp (S22G6A.block_mul hb.bead.isBlock hD hs0)
  obtain ⟨rfl, rfl⟩ := S25J.same_times hb hb'
  obtain ⟨v, hv, h1, -, -, h4⟩ := hJ D _ F' o e β' p F o e β hb' hb
  have hproj := (hB.2.2 D p F o e β hb).2.2.2.2.1
  have hread : readIn (mulDec γ (s : ℂ) p) = (readIn p).map (dilation s) := by
    have hg : Continuous (atInfinity (mulChart (s : ℂ)⁻¹)) := continuous_mulSph (inv_ne_zero (Complex.ofReal_ne_zero.2 hs0.ne'))
    show (((p.2 0).map (atInfinity (mulChart (s : ℂ)⁻¹))).rev).map exchange = _
    rw [N3_2.rev_map isCompact_univ (subset_univ _) hg.continuousOn]
    exact map_turn _ hs0
  have hch : inChord (mulDec γ (s : ℂ) p) = (inChord p).map (dilation s) := by
    show chordOf _ = _
    rw [hread]; exact S25J.chordOf_dil (S25J.readIn_trace hb) hproj hs0
  have hgood : ((mulDec γ (s : ℂ) (p.1, fun _ : Fin 1 => (inChord p).map exchange)).2 0).map exchange = inChord (mulDec γ (s : ℂ) p) := by
    rw [hch]
    refine (map_turn _ hs0).trans ?_
    rw [N67_1Fin.map_map' N17_2Rev.continuous_exchange.continuousOn N17_2Rev.continuous_exchange.continuousOn,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
    exact congrArg (fun c : Curve => c.map (dilation s)) (N1_1.map_id _)
  obtain ⟨g1, g2⟩ := ha₀
  rw [hgood] at g1
  have hV' := (h4 V).1 hV
  obtain ⟨i, hi⟩ := H.all _ g1 _ hV'
  have hpre : β' ⁻¹' (dilation v '' V) = β ⁻¹' V := by
    ext u
    show β' u ∈ dilation v '' V ↔ β u ∈ V
    rw [h1 u]; exact (S25J.dil_inj hv).mem_set_image
  refine ⟨_, F', β', _, χ i (inChord (mulDec γ (s : ℂ) p)), hb', hV', by unfold fillStart; rw [hpre], by unfold fillEnd; rw [hpre], hi, ?_⟩
  have g3 := g2 i
  rw [hgood] at g3
  have e1 : planeChart χ W i (inChord (mulDec γ (s : ℂ) p)) = localCoord (χ i (inChord (mulDec γ (s : ℂ) p))) := ite_eq_left g1
  rw [e1] at g3
  rw [← field_chart hb' hV' hi]
  exact g3

end MoT.S26TR7
