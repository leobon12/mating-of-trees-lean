import MoT.S26DAB
import MoT.S25FL3

/-!
# 26.D, part C: fine fields in the charts of all components of all beads

The way of 25.Fl3: an event of (field, chord), Borel and independent of the chart of the bead (`Smear`), holds in the wedge with independent critical
chords, hence in the actual half (`S25BRB.n25_Fl2_read`, 19.1). In the model the chord is fixed first and the field is random: in a fixed chart
almost every field has an area of the median chart. Results: `ae_chord_in`, `ae_model`; they are put together in `S26DAE.fine_charts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ}

/-! ## Events which do not depend on the chart of the bead -/

/-- In almost every dilated chart. -/
def Smear (γ : ℝ) (E : Set (Dec hWin 1)) : Set (Dec hWin 1) := {p | ∀ᵐ a : ℝ, mulDec γ ((Real.exp a : ℝ) : ℂ) p ∈ E}

theorem meas_pair (γ : ℝ) {E : Set (Dec hWin 1)} (hE : MeasurableSet E) :
    MeasurableSet {q : Dec hWin 1 × ℝ | mulDec γ ((Real.exp q.2 : ℝ) : ℂ) q.1 ∈ E} :=
  (S05M5.measurable_mulDec (Real.measurable_exp.comp measurable_snd) (fun _ => Real.exp_pos _) measurable_fst) hE

theorem meas_smear (γ : ℝ) {E : Set (Dec hWin 1)} (hE : MeasurableSet E) : MeasurableSet (Smear γ E) := by
  have h2 : Measurable fun p : Dec hWin 1 =>
      (volume : Measure ℝ) (Prod.mk p ⁻¹' {q : Dec hWin 1 × ℝ | mulDec γ ((Real.exp q.2 : ℝ) : ℂ) q.1 ∈ E}ᶜ) :=
    measurable_measure_prodMk_left (meas_pair γ hE).compl
  exact h2 (measurableSet_singleton 0)

theorem smear_same {E : Set (Dec hWin 1)} {p q : Dec hWin 1} (h : DBead.mk γ p = DBead.mk γ q) (hq : q ∈ Smear γ E) : p ∈ Smear γ E := by
  obtain ⟨c, hc, rfl⟩ := (DBead.mk_eq_iff γ q p).1 h.symm
  refine ((measurePreserving_add_left (volume : Measure ℝ) (Real.log c)).quasiMeasurePreserving.ae hq).mono fun a ha => ?_
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have he : ((Real.exp a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos a).ne'
  rw [mulDec_mul γ hc0 he (conf_mul_half hc) (conf_mul_half (Real.exp_pos a)), ← Complex.ofReal_mul]
  have e : c * Real.exp a = Real.exp (Real.log c + a) := by rw [Real.exp_add, Real.exp_log hc]
  rw [e]; exact ha

/-! ## All entries of a chain (as in `S25FL3C`, for any event) -/

variable {E : Set (Dec hWin 1)}

/-- All entries are in the event. -/
def AllIn (γ : ℝ) (E : Set (Dec hWin 1)) : Set (Chain (DBead γ 1)) :=
  {c | ∃ r : RawChain (DBead γ 1), Chain.mk r = c ∧ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear γ E}

theorem mk_mem {r : RawChain (DBead γ 1)} : Chain.mk r ∈ AllIn γ E ↔ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear γ E := by
  refine ⟨?_, fun h => ⟨r, rfl, h⟩⟩
  rintro ⟨s, hs, h⟩ n q hn
  obtain ⟨e, h1, -⟩ : SameChain r s := (Quotient.exact hs).symm
  have ho : (r n).isSome := by rw [hn]; rfl
  have h2 := h1 ⟨n, ho⟩
  have h3 := h (e ⟨n, ho⟩) _ (Option.some_get (e ⟨n, ho⟩).2).symm
  rw [← h2] at h3
  have h4 : (r n).get ho = q := by simp [hn]
  exact h4 ▸ h3

theorem bead_mem {p : Dec hWin 1} : DBead.mk γ p ∈ DBead.mk γ '' Smear γ E ↔ p ∈ Smear γ E :=
  ⟨fun ⟨_, hq, h⟩ => smear_same h.symm hq, fun h => ⟨p, h, rfl⟩⟩

theorem beads_mem {r : RawChain (Dec hWin 1)} : beads γ r ∈ AllIn γ E ↔ ∀ n l p, r n = some (l, p) → p ∈ Smear γ E := by
  unfold beads
  rw [mk_mem]
  constructor
  · intro h n l p hn
    exact bead_mem.1 (h n (l, DBead.mk γ p) (by show (r n).map _ = _; rw [hn]; rfl))
  · intro h n q hq
    obtain ⟨⟨l, p⟩, hn, rfl⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hq)
    exact bead_mem.2 (h n l p hn)

theorem meas_all (γ : ℝ) (hE : MeasurableSet E) : MeasurableSet (AllIn γ E) := by
  have h1 : MeasurableSet (DBead.mk γ '' Smear γ E) := by
    show MeasurableSet (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Smear γ E))
    have e : (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Smear γ E)) = Smear γ E := by ext p; exact bead_mem
    rw [e]; exact meas_smear γ hE
  refine measurableSet_quotient.2 ?_
  have e : (Quotient.mk'' ⁻¹' AllIn γ E : Set (RawChain (DBead γ 1))) = {r | ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear γ E} := by
    ext r; exact mk_mem
  exact e ▸ S25FL3.meas_entry h1

/-- **The transfer** from the wedge with independent critical chords to the beads of the actual half with their chords. -/
theorem ae_chord_in (hγ : γ ∈ Ioo (√2) 2) (hE : MeasurableSet E) (hM : ∀ᵐ r ∂critWedge γ, beads γ r ∈ AllIn γ E) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, ∀ D p, IsComp (openHalf (quantumCurve γ (h x) (ξ x)) a) D →
      Sfc.IsBlock γ (h x) (outward (quantumCurve γ (h x) (ξ x)) a .right) D p →
        (p.1, fun _ : Fin 1 => (inChord p).map exchange) ∈ Smear γ E := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨C, hCm, hClaw, -, hCr⟩ := MoT.S25BRB.n25_Fl2_read hγ
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.SkB.prop19_1 γ hγ' P h ξ hC a
  have hb : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have hprob : IsProbabilityMeasure (halfLaw γ) := by unfold halfLaw; infer_instance
  have h1 : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have h2 := congrArg (Measure.map Prod.snd) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hb _).prodMk (hb _)), ← Measure.snd, Measure.snd_prod] at h2
    exact h2
  have h2 : ∀ᵐ x ∂P, C (beads γ (r .right x)) ∈ AllIn γ E := by
    refine ae_of_ae_map (hb .right) (p := fun c => C c ∈ AllIn γ E) ?_
    rw [h1]
    refine ae_of_ae_map hCm.aemeasurable (p := fun c => c ∈ AllIn γ E) ?_
    rw [hClaw]
    exact (ae_map_iff (measurable_beads γ 1).aemeasurable (meas_all γ hE)).2 hM
  filter_upwards [h2, hr, hCr P h ξ hC a, Pf.S19_N19_U.isHalf_unique γ hγ' P h ξ hC a .right] with x hx hrx hCx hux D p hD hp
  obtain ⟨r', n, l, hr', hn⟩ := S25FL3.put_block (hrx .right) hD hp
  rw [hux _ _ (hrx .right) hr', hCx r' hr'] at hx
  exact beads_mem.1 hx n l _ (by show (r' n).map _ = _; rw [hn]; rfl)

/-! ## The model -/

variable {χ : ℕ → Curve → SphereMap} {W : Set Curve}

/-- The dilation of the outward chart, seen in the inward chart. -/
theorem map_turn (c : Curve) {s : ℝ} (hs : 0 < s) :
    (c.map (atInfinity (mulChart (s : ℂ)⁻¹))).map exchange = (c.map exchange).map (dilation s) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hg := continuous_mulSph (inv_ne_zero hs')
  rw [Lib.N67_1Fin.map_map' hg.continuousOn Lib.N17_2Rev.continuous_exchange.continuousOn,
    Lib.N67_1Fin.map_map' Lib.N17_2Rev.continuous_exchange.continuousOn (S25J.dil_cont hs).continuousOn]
  have e0 : exchange pole = pt 0 := by show pt (((-1 : ℝ) : ℂ) * 0) = pt 0; rw [mul_zero]
  have e1 : exchange (pt 0) = pole := by
    show dilation (-1) (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
    rw [ite_eq_left rfl]; rfl
  have e2 : ∀ z : ℂ, z ≠ 0 → exchange (pt z) = pt (-z⁻¹) := fun z hz => by
    show dilation (-1) (if z = 0 then pole else pt z⁻¹) = _
    rw [ite_eq_right hz]
    show pt (((-1 : ℝ) : ℂ) * z⁻¹) = _
    congr 1; push_cast; ring
  refine congrArg c.map (funext fun x => ?_)
  induction x using OnePoint.rec with
  | infty =>
    show exchange pole = dilation s (exchange pole)
    rw [e0]; show pt 0 = pt (s * 0); rw [mul_zero]
  | coe z =>
    show exchange (pt ((s : ℂ)⁻¹ * z)) = dilation s (exchange (pt z))
    by_cases hz : z = 0
    · rw [hz, mul_zero, e1]; rfl
    · rw [e2 z hz, e2 _ (mul_ne_zero (inv_ne_zero hs') hz)]
      show _ = pt (s * -z⁻¹)
      rw [mul_inv, inv_inv, mul_neg]

/-- For almost every critical chord almost all its dilations are in `W`. -/
theorem ae_dilated (hγ : γ ∈ Ioo (√2) 2) (H : Charts (bigK γ) χ W) :
    MeasurableSet {q : Curve × ℝ | q.1.map (dilation (Real.exp q.2)) ∈ W} ∧
      ∀ᵐ c ∂critical (bigK γ), ∀ᵐ a : ℝ, c.map (dilation (Real.exp a)) ∈ W := by
  have hK := narrow_bigK hγ
  have hP : IsProbabilityMeasure (critical (bigK γ)) := Lib.N38_5Fin.crit_prob hK
  have hm : MeasurableSet {q : Curve × ℝ | q.1.map (dilation (Real.exp q.2)) ∈ W} :=
    (Lib.N72_7Fin.Acs.dil_meas measurable_fst (Real.measurable_exp.comp measurable_snd) fun _ => Real.exp_pos _) H.meas
  refine ⟨hm, (Measure.ae_ae_comm (p := fun (c : Curve) (a : ℝ) => c.map (dilation (Real.exp a)) ∈ W) hm).2 (Eventually.of_forall fun a => ?_)⟩
  have h1 : (critical (bigK γ)).map (fun c => c.map (dilation (Real.exp a))) = critical (bigK γ) :=
    Lib.N16_1Fin.adj_dil (by linarith [hK.1]) (Real.exp_pos a)
  have h2 : Measurable fun c : Curve => c.map (dilation (Real.exp a)) :=
    Lib.N72_7Fin.Acs.dil_meas measurable_id measurable_const fun _ => Real.exp_pos a
  exact ae_of_ae_map h2.aemeasurable (p := fun c => c ∈ W) (h1.symm ▸ H.full)

/-- **Chord fixed, field random.** -/
theorem ae_field (hγ : γ ∈ Ioo 0 2) (H : Charts (bigK γ) χ W) {μ : Measure HField} [SFinite μ] (hμ : Anc.LocGFF hWin μ)
    {k : ℕ → Fin 1 → Curve} (hk : ∀ n, ∀ᵐ a : ℝ, ((k n 0).map exchange).map (dilation (Real.exp a)) ∈ W) :
    ∀ᵐ g ∂μ, ∀ n, (g, k n) ∈ Smear γ (Good0 γ χ W) := by
  refine ae_all_iff.2 fun n => ?_
  have hm : MeasurableSet {q : HField × ℝ | mulDec γ ((Real.exp q.2 : ℝ) : ℂ) (q.1, k n) ∈ Good0 γ χ W} :=
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd : Measurable fun q : HField × ℝ => ((q.1, k n), q.2))
      (meas_pair γ (meas_good0 γ H))
  refine (Measure.ae_ae_comm (p := fun (g : HField) (a : ℝ) => mulDec γ ((Real.exp a : ℝ) : ℂ) (g, k n) ∈ Good0 γ χ W) hm).2 ?_
  filter_upwards [hk n] with a ha
  set c := ((k n 0).map exchange).map (dilation (Real.exp a)) with hc
  have h1 : ∀ᵐ g ∂μ, ∀ i, chg γ hWin ((mulChart ((Real.exp a : ℝ) : ℂ) ∘ turn) ∘ planeChart χ W i c) g ∈ Fine γ :=
    ae_all_iff.2 fun i => ae_fine_chart hγ hμ (((conf_mul_half (Real.exp_pos a)).comp conf_turn).comp (H.conf i c))
  filter_upwards [h1] with g hg
  have e : ((mulDec γ ((Real.exp a : ℝ) : ℂ) (g, k n)).2 0).map exchange = c := map_turn _ (Real.exp_pos a)
  refine ⟨by rw [e]; exact ha, fun i => ?_⟩
  rw [e]
  show chg γ hWin (planeChart χ W i c) (chg γ hWin turn (chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) g)) ∈ _
  rw [chg_comp γ (conf_mul_half (Real.exp_pos a)) conf_turn,
    chg_comp γ ((conf_mul_half (Real.exp_pos a)).comp conf_turn) (H.conf i c)]
  exact hg i

/-- **The model.** In the wedge with independent critical chords all entries are good. -/
theorem ae_model (hγ : γ ∈ Ioo (√2) 2) (H : Charts (bigK γ) χ W) : ∀ᵐ r ∂critWedge γ, beads γ r ∈ AllIn γ (Good0 γ χ W) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨hdm, hd⟩ := ae_dilated hγ H
  have hP := (S25FL3.crit_miss hγ).1
  have hall := meas_all γ (meas_good0 γ H)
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
  have hS : MeasurableSet {x : RawChain HField × (ℕ → Fin 1 → Curve) | beads γ (attach x) ∈ AllIn γ (Good0 γ χ W)} :=
    ((measurable_beads γ 1).comp S15O1.measurable_attach) hall
  refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
  refine (Measure.ae_ae_comm (p := fun r k => beads γ (attach (r, k)) ∈ AllIn γ (Good0 γ χ W)) hS).2 ?_
  filter_upwards [h1] with k hk
  have h2 : ∀ᵐ r ∂rawWedge γ (midW γ), ∀ i l g, r i = some (l, g) → ∀ n, (g, k n) ∈ Smear γ (Good0 γ χ W) := by
    have hk2 : 2 < γ ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [hγ.1, Real.sqrt_nonneg 2]
    have hthin : midW γ < γ ^ 2 / 2 := by unfold midW; linarith
    have e : rawWedge γ (midW γ) = thinRaw γ (midW γ) := ite_eq_right (not_le.2 hthin)
    rw [e]
    refine S08L.ae_thin hγ' hthin fun c hc => ?_
    · have := SRO3.sigmaFinite_beadMeasure hγ' hc
      exact ae_field hγ' H (S03S2.bead γ c).1 hk
  filter_upwards [h2] with r hr
  refine beads_mem.2 fun n l p hn => ?_
  obtain ⟨⟨l', g⟩, hrn, e⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hn)
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  exact hr n l' g hrn n

end MoT.S26DA
