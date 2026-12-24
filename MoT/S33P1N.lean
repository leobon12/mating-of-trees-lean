import MoT.S33P1F
import MoT.S33P1K
import MoT.S33P1L

/-!
# 33.P1b, part N: the chain of the exterior wedge is good

The property `GoodCh` of the chain (all beads nice, different labels, local sums, null complement) holds for almost every sample of the Poisson process
(4.C2a, 4.C2e, `ae_nice_disk`), is measurable on the chains, and gives `GoodExt` for every choice of embeddings and labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For MoT.Sk33 MoT.Zip

variable {γ : ℝ} {e : Side}

/-- What holds for almost every point of the intensity holds for all points of the sample. -/
theorem ae_points {X : Type} [MeasurableSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ] {A : Set X} (hAm : MeasurableSet A) (h : ∀ᵐ x ∂μ, x ∈ A) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → x ∈ A := by
  have hN := S04J0.isPoisson_poissonSeq μ
  have hf : Measurable (Aᶜ.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hAm.compl
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hAm.compl, show μ Aᶜ = 0 from h, lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0] with r hr n x hx
  refine by_contra fun hn => ?_
  have h1 : (pointMeasure r) Aᶜ = 0 := by rw [← lintegral_indicator_one hAm.compl]; exact hr
  rw [pointMeasure, Measure.sum_apply _ hAm.compl, ENNReal.tsum_eq_zero] at h1
  have := h1 n
  rw [hx] at this
  simp [hAm.compl, hn] at this

/-! ## The sizes as functions of the bead -/

theorem nice_dil (hγ : γ ∈ Ioo 0 2) (h : HField) {a : ℝ} (ha : 0 < a) : Nice γ (chg γ hWin (affChart a 0) h) ↔ Nice γ h := by
  refine ⟨fun H => ?_, fun H => H.aff hγ 0 ha⟩
  have := H.aff hγ 0 (inv_pos.2 ha)
  rwa [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (S35S4B.confOnto_aff 0 (inv_pos.2 ha)).conf,
    show affChart a 0 ∘ affChart a⁻¹ 0 = id by
      funext z
      have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      simp [affChart, this], chg_id] at this

/-- The length of a bank of a nice field, `0` for the others. -/
def nb (γ : ℝ) (s : Side) (h : HField) : ℝ≥0∞ := {h | Nice γ h}.indicator (fun h => qLen γ h s.ray) h

theorem nb_eq {h : HField} (H : Nice γ h) (s : Side) : nb γ s h = bankTotal γ h s := by
  rw [nb, indicator_of_mem (show h ∈ {h | Nice γ h} from H), bankTotal_eq]

theorem measurable_nb (γ : ℝ) (s : Side) : Measurable (nb γ s) :=
  ((Measure.measurable_coe (measurable_ray s)).comp (measurable_qLen γ)).indicator (measurable_nice γ)

theorem nb_dil (hγ : γ ∈ Ioo 0 2) (s : Side) (h : HField) (a : ℝ) (ha : 0 < a) : nb γ s (chg γ hWin (affChart a 0) h) = nb γ s h := by
  by_cases H : Nice γ h
  · rw [nb_eq H, nb_eq ((nice_dil hγ h ha).2 H), bankTotal_eq, bankTotal_eq, ← H.whole, ← (H.aff hγ 0 ha).whole, (root_aff hγ H.ev 0 ha).2,
      Measure.map_apply (by fun_prop) (measurable_ray s)]
    congr 1
    ext x
    simp only [Side.ray, mem_preimage, mem_ofPred_eq, sub_zero, ← mul_div_assoc]
    exact div_pos_iff_of_pos_right ha
  · rw [nb, nb, indicator_of_notMem (show h ∉ {h | Nice γ h} from H),
      indicator_of_notMem (show _ ∉ {h | Nice γ h} from fun h' => H ((nice_dil hγ h ha).1 h'))]

/-- The good chains of fields: `GoodCh` with nice fields, the perimeter, and the glued bank. -/
def GoodF (γ : ℝ) (e : Side) (r : RawChain HField) : Prop := GoodCh {h | Nice γ h} (fun h => nb γ .left h + nb γ .right h) (nb γ e.opp) r

theorem perim_eq {h : HField} (H : Nice γ h) : ENNReal.ofReal (perim γ h) = nb γ .left h + nb γ .right h := by
  have hev : EdgeEvent γ {0}ᶜ h := by
    have h1 := (edge_loc le_rfl (flat_half open_zero) (subset_univ _) H.ev).1
    rwa [Lib.N21_2.restrictField_self] at h1
  rw [perim, ENNReal.ofReal_toReal H.fin.ne, nb_eq H, nb_eq H, H.whole, qLen_univ hev]

theorem iSup_bank (h : HField) (s : Side) : ⨆ x : ℝ, bankLen γ h s (Ioc 0 x) = bankTotal γ h s := by
  have hm : Monotone fun x : ℝ => Ioc (0 : ℝ) x := fun x y hxy => Ioc_subset_Ioc_right hxy
  rw [← hm.measure_iUnion]
  have : ⋃ x : ℝ, Ioc (0 : ℝ) x = Ioi 0 := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨y, h1, le_rfl⟩⟩
  rw [this, bankTotal, bankLen, Measure.restrict_apply measurableSet_Ioi, inter_self, Measure.restrict_apply_univ]

theorem GoodF.nice {r : RawChain HField} (H : GoodF γ e r) (i : ℕ) (hi : (r i).isSome) : Nice γ (fieldAt r i) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
  have := H.obj i q hq
  rwa [fieldAt, hq]

theorem wt_field (g : HField → ℝ≥0∞) {r : RawChain HField} {i : ℕ} (hi : (r i).isSome) : wt g (r i) = g (fieldAt r i) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
  rw [fieldAt, hq]; rfl

/-- The right end of the glued interval. -/
theorem fin_end {r : RawChain HField} (hn : ∀ i, (r i).isSome → Nice γ (fieldAt r i)) (s : Side) {i : ℕ} (hi : (r i).isSome) :
    fin (nb γ s) r i = (endLen γ r s i).toReal := by
  unfold fin endLen prefixLen
  rw [wt_field _ hi, nb_eq (hn i hi)]
  congr 2
  refine tsum_congr fun j => ?_
  split_ifs with h
  · rw [wt_field _ h.1, nb_eq (hn j h.1)]
  · rfl

theorem gluedEnd_eq (r : RawChain HField) (i : ℕ) : gluedEnd γ e r i = (endLen γ r e.opp i).toReal := by
  unfold gluedEnd endLen prefixLen bankPos
  rw [← ENNReal.add_iSup, iSup_bank]

/-- **From the good chain to the statement of 33.P1b.** -/
theorem GoodF.ext (hγ : γ ∈ Ioo 0 2) {r : RawChain HField} (H : GoodF γ e r) : GoodExt γ e r where
  bead i hi := (H.nice i hi).good hγ
  labels := H.inj
  summable i hi := by
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) (H.sum i hi)
    split_ifs with h
    · rw [wt_field _ h.1, perim_eq (H.nice j h.1)]
    · rfl
  null := by
    refine (congrArg volume (congrArg (Ioi (0 : ℝ) \ ·) ?_)).trans H.null
    refine iUnion_congr fun i => iUnion_congr fun hi => ?_
    rw [fin_end H.nice e.opp hi, ← gluedEnd_eq, wt_field _ hi, nb_eq (H.nice i hi)]
    rfl

/-- **Almost every sample is good.** -/
theorem ae_goodF (hγ : Zip.Range γ) (e : Side) : ∀ᵐ r ∂thinRaw γ (γ ^ 2 - 2), GoodF γ e r := by
  have hγ' := range_mem hγ
  have h2 : (2 : ℝ) < γ ^ 2 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have hw : 0 < γ ^ 2 - 2 := by linarith
  have hw' : γ ^ 2 - 2 < γ ^ 2 / 2 := by nlinarith [hγ'.1, hγ'.2]
  have hN : ∀ᵐ r ∂thinRaw γ (γ ^ 2 - 2), ∀ i q, r i = some q → q ∈ (univ : Set ℝ) ×ˢ {h | Nice γ h} := by
    have hσ : SigmaFinite (diskField γ 2) := SRO3.sigmaFinite_beadMeasure hγ' (drift_pos hγ')
    rw [thinRaw_eq_disk, show γ ^ 2 - (γ ^ 2 - 2) = 2 by ring]
    refine ae_points (MeasurableSet.univ.prod (measurable_nice γ)) ?_
    exact (Measure.quasiMeasurePreserving_snd.ae (ae_nice_disk hγ)).mono fun q hq => ⟨trivial, hq⟩
  filter_upwards [hN, MoT.GEN.ae_thin hγ' hw hw', S04C2E.pinch hγ' hw hw'] with r h1 h3 h4
  have hn : ∀ i, (r i).isSome → Nice γ (fieldAt r i) := fun i hi => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
    rw [fieldAt, hq]
    exact (h1 i q hq).2
  refine ⟨fun i q hq => (h1 i q hq).2, h3.2.1, fun i hi => ?_, ?_⟩
  · have h5 := ENNReal.add_lt_top.2 ⟨(h3.2.2.2 .left).1 (lab r i), (h3.2.2.2 .right).1 (lab r i)⟩
    rw [← ENNReal.tsum_add] at h5
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) h5
    split_ifs with h
    · rw [wt_field _ h.1, nb_eq (hn j h.1), nb_eq (hn j h.1)]
    · simp
  · obtain ⟨h5, h6, -⟩ := h4.1 e.opp
    refine measure_mono_null ?_ h6
    rintro x ⟨hx, hx'⟩
    refine ⟨le_of_lt hx, fun i hi hm => hx' (mem_iUnion₂.2 ⟨i, hi, ?_⟩)⟩
    have h7 := (h5 i hi).ne
    have h8 : prefixLen γ r e.opp i ≠ ⊤ := fun h => h7 (by rw [endLen, h, top_add])
    have h9 : bankTotal γ (fieldAt r i) e.opp ≠ ⊤ := fun h => h7 (by rw [endLen, h, add_top])
    have hx0 : (0 : ℝ) < x := hx
    rw [fin_end hn e.opp hi, wt_field _ hi, nb_eq (hn i hi)]
    constructor
    · rw [endLen, ENNReal.toReal_add h8 h9, add_sub_cancel_right]
      exact (ENNReal.lt_ofReal_iff_toReal_lt h8).1 hm.1
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hx0.le h7).1 hm.2

/-- **33.P1b.** -/
theorem good_ext_aux (hγ : Zip.Range γ) (e : Side) : GoodLaw γ e (wedge γ (γ ^ 2 - 2)) := by
  have hγ' := range_mem hγ
  have hw' : ¬ γ ^ 2 / 2 ≤ γ ^ 2 - 2 := by nlinarith [hγ'.1, hγ'.2]
  refine ⟨inferInstance, ?_⟩
  obtain ⟨N, hN, hN'⟩ := exists_lift (γ := γ) (G := fun h => Nice γ h) (measurableSet_setOfPred.1 (measurable_nice γ))
    fun h a ha => propext (nice_dil hγ' h ha)
  obtain ⟨B, hB, hB'⟩ := exists_lift (measurable_nb γ e.opp) (nb_dil hγ' e.opp)
  obtain ⟨p, hp, hp'⟩ := exists_lift ((measurable_nb γ .left).add (measurable_nb γ .right))
    fun h a ha => by show nb γ .left _ + nb γ .right _ = nb γ .left _ + nb γ .right _; rw [nb_dil hγ' _ h a ha, nb_dil hγ' _ h a ha]
  -- the set of the good chains
  set S : Set (Chain (Bead γ)) := {C | ∃ ρ, Chain.mk ρ = C ∧ GoodCh {b | N b} p B ρ} with hS
  have hmk : ∀ ρ, Chain.mk ρ ∈ S ↔ GoodCh {b | N b} p B ρ := fun ρ =>
    ⟨fun ⟨σ, h1, h2⟩ => h2.same (Quotient.exact h1), fun h => ⟨ρ, rfl, h⟩⟩
  have hr : ∀ r, plainBeads γ r ∈ S ↔ GoodF γ e r := fun r => by
    rw [plainBeads, hmk, goodCh_map, GoodF]
    have e1 : Bead.of γ ⁻¹' {b | N b} = {h | Nice γ h} := by ext h; exact iff_of_eq (hN' h)
    have e2 : p ∘ Bead.of γ = fun h => nb γ .left h + nb γ .right h := funext hp'
    have e3 : B ∘ Bead.of γ = nb γ e.opp := funext hB'
    rw [e1, e2, e3]
  have hSm : MeasurableSet S := by
    have h1 := measurable_goodCh (G := {b | N b}) (measurableSet_setOfPred.2 hN) hp hB
    have h2 : (Chain.mk : RawChain (Bead γ) → Chain (Bead γ)) ⁻¹' S = {ρ | GoodCh {b | N b} p B ρ} := by ext ρ; exact hmk ρ
    exact measurableSet_quotient.2 (h2 ▸ h1)
  have h1 : ∀ᵐ C ∂wedge γ (γ ^ 2 - 2), C ∈ S := by
    rw [wedge]
    refine (ae_map_iff (measurable_plainBeads γ).aemeasurable hSm).2 ?_
    rw [rawWedge, ite_eq_right hw']
    exact (ae_goodF hγ e).mono fun r h => (hr r).2 h
  filter_upwards [h1] with C hC r hrC
  exact ((hr r).1 (hrC ▸ hC)).ext hγ'

end MoT.S33P1
