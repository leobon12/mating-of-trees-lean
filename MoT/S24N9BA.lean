import MoT.S33P1C
import MoT.S33P1M

/-!
# 24.N9b, part A: the normalized length, and the length after one mark is moved

`Evt γ`: the Borel set of fields whose length off the opening mark exists, with total in `(0, ∞)`. `tot γ h` the total, `nor γ h` the normalized
length, a finite kernel. `nor_move`: when a chart moves one mark to a point which has no mass, total and normalized length are carried along.
(`mark_len` of `S33P1B` is not used, since that file rests on 24.5.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9B

open MoT.Anc MoT.S03A2 MoT.S03A1B MoT.S33P1 For

variable {γ : ℝ}

/-- The length exists off the opening mark, and its total is positive and finite. -/
def Evt (γ : ℝ) : Set HField := {h | EdgeEvent γ {0}ᶜ h ∧ 0 < qLen γ h univ ∧ qLen γ h univ < ⊤}

theorem meas_total (γ : ℝ) : Measurable fun h : HField => qLen γ h univ := (Measure.measurable_coe MeasurableSet.univ).comp (measurable_qLen γ)

theorem measurable_evt : MeasurableSet (Evt γ) :=
  (measurable_event open_zero).inter ((measurableSet_lt measurable_const (meas_total γ)).inter (measurableSet_lt (meas_total γ) measurable_const))

/-- The total length, `1` off `Evt`. -/
def tot (γ : ℝ) (h : HField) : ℝ≥0∞ := if h ∈ Evt γ then qLen γ h univ else 1

theorem measurable_tot : Measurable (tot γ) := Measurable.ite measurable_evt (meas_total γ) measurable_const

/-- The normalized length, `0` off `Evt`. -/
def nor (γ : ℝ) : Kernel HField ℝ where
  toFun h := if h ∈ Evt γ then (qLen γ h univ)⁻¹ • qLen γ h else 0
  measurable' := by
    refine Measurable.ite measurable_evt (Measure.measurable_of_measurable_coe _ fun s hs => ?_) measurable_const
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (meas_total γ).inv.mul ((Measure.measurable_coe hs).comp (measurable_qLen γ))

theorem tot_on {h : HField} (H : h ∈ Evt γ) : tot γ h = qLen γ h univ := ite_eq_left H
theorem nor_on {h : HField} (H : h ∈ Evt γ) : nor γ h = (qLen γ h univ)⁻¹ • qLen γ h := by
  show (if h ∈ Evt γ then _ else _) = _
  rw [ite_eq_left H]
theorem nor_off {h : HField} (H : h ∉ Evt γ) : nor γ h = 0 := by
  show (if h ∈ Evt γ then _ else _) = _
  rw [ite_eq_right H]

theorem nor_univ {h : HField} (H : h ∈ Evt γ) : nor γ h univ = 1 := by
  rw [nor_on H, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel H.2.1.ne' H.2.2.ne]

instance : IsFiniteKernel (nor γ) := ⟨1, ENNReal.one_lt_top, fun h => by
  by_cases H : h ∈ Evt γ
  · exact (nor_univ H).le
  · rw [nor_off H]; simp⟩

/-! ## Dilations and constants -/

theorem evt_dil' (hγ : γ ∈ Ioo 0 2) {h : HField} (H : h ∈ Evt γ) {a : ℝ} (ha : 0 < a) : chg γ hWin (affChart a 0) h ∈ Evt γ := by
  obtain ⟨h1, h2⟩ := event_dil hγ H.1 ha
  have e : qLen γ (chg γ hWin (affChart a 0) h) univ = qLen γ h univ := by
    rw [h2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  exact ⟨h1, by rw [e]; exact H.2⟩

theorem evt_dil (hγ : γ ∈ Ioo 0 2) (h : HField) {a : ℝ} (ha : 0 < a) : chg γ hWin (affChart a 0) h ∈ Evt γ ↔ h ∈ Evt γ := by
  refine ⟨fun H => ?_, fun H => evt_dil' hγ H ha⟩
  have := evt_dil' hγ H (inv_pos.2 ha)
  rwa [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (S35S4B.confOnto_aff 0 (inv_pos.2 ha)).conf,
    show affChart a 0 ∘ affChart a⁻¹ 0 = id by
      funext z
      have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      simp [affChart, this], chg_id] at this

theorem tot_dil (hγ : γ ∈ Ioo 0 2) (h : HField) {a : ℝ} (ha : 0 < a) : tot γ (chg γ hWin (affChart a 0) h) = tot γ h := by
  by_cases H : h ∈ Evt γ
  · rw [tot_on H, tot_on (evt_dil' hγ H ha), (event_dil hγ H.1 ha).2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  · rw [tot, tot, ite_eq_right H, ite_eq_right (fun h' => H ((evt_dil hγ h ha).1 h'))]

theorem nor_dil (hγ : γ ∈ Ioo 0 2) (h : HField) {a : ℝ} (ha : 0 < a) : nor γ (chg γ hWin (affChart a 0) h) = (nor γ h).map fun x => x / a := by
  by_cases H : h ∈ Evt γ
  · have e := tot_dil hγ h ha
    rw [tot_on H, tot_on (evt_dil' hγ H ha)] at e
    rw [nor_on H, nor_on (evt_dil' hγ H ha), e, (event_dil hγ H.1 ha).2, Measure.map_smul]
    exact (by fun_prop : Measurable fun x : ℝ => x / a).aemeasurable
  · rw [nor_off H, nor_off (fun h' => H ((evt_dil hγ h ha).1 h')), Measure.map_zero]

/-- A constant added to the field multiplies the length, so it does not change the normalized length. -/
theorem nor_shift {h : HField} (H : EdgeWeyl γ {0}ᶜ h) (H' : h ∈ Evt γ) (c : ℝ) : nor γ (shift h c) = nor γ h := by
  set k := ENNReal.ofReal (Real.exp (γ / 2 * c)) with hk
  have k0 : k ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have k1 : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : qLen γ (shift h c) = k • qLen γ h := by
    have := H.weyl (fun _ => c) continuousOn_const
    rwa [withDensity_const, edgeLen_zero, edgeLen_zero] at this
  have H2 : shift h c ∈ Evt γ := by
    refine ⟨H.add (fun _ => c) continuousOn_const, ?_, ?_⟩
    · rw [e]; exact ENNReal.mul_pos k0 H'.2.1.ne'
    · rw [e]; exact ENNReal.mul_lt_top k1.lt_top H'.2.2
  rw [nor_on H', nor_on H2, e, Measure.smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl k0) (Or.inl k1), mul_right_comm,
    ENNReal.inv_mul_cancel k0 k1, one_mul]

/-! ## Moving one mark -/

/-- **One mark is moved.** `f` is a chart with boundary values `r` off `0` and `e`; the point `e` has no mass in the new chart. -/
theorem nor_move (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (HE : h ∈ Evt γ) (h0 : ∀ x, qLen γ h {x} = 0) {f : ℂ → ℂ} {r : ℝ → ℝ} {e : ℝ}
    (hf : EdgeChart f hWin hWin {0, e}ᶜ {0}ᶜ r) (hr : Measurable r) (hi : Function.Injective r) (hc : (r '' {0, e}ᶜ)ᶜ.Finite)
    (H' : chg γ hWin f h ∈ Evt γ) (he : nor γ (chg γ hWin f h) {e} = 0) :
    tot γ (chg γ hWin f h) = tot γ h ∧ (nor γ (chg γ hWin f h)).map r = nor γ h := by
  set ν := qLen γ h with hν
  set ν' := qLen γ (chg γ hWin f h) with hν'
  have hIo : IsOpen ({0, e}ᶜ : Set ℝ) := (Set.toFinite ({0, e} : Set ℝ)).isClosed.isOpen_compl
  have hI0 : ({0, e}ᶜ : Set ℝ) ⊆ {0}ᶜ := compl_subset_compl.2 (by simp)
  obtain ⟨-, -, H1, H2⟩ := S03A4.edge_chart hγ (flat_half open_zero) H hf
  have hR : edgeLen γ {0, e}ᶜ (chg γ hWin f h) = ν'.restrict {0, e}ᶜ := by
    have h1 : Vg {0, e}ᶜ (edgeSeq γ (chg γ hWin f h)) ((edgeLen γ {0}ᶜ (chg γ hWin f h)).restrict {0, e}ᶜ) := Vg.restrict H'.1.lim hIo hI0
    rw [edgeLen_zero] at h1
    exact Vg.unique hIo H1.lim h1
  have hna : NullSingletonClass ν := ⟨fun x => h0 x⟩
  have he' : ν' {e} = 0 := by
    rw [nor_on H', Measure.smul_apply, smul_eq_mul] at he
    exact (mul_eq_zero.1 he).resolve_left (ENNReal.inv_ne_zero.2 H'.2.2.ne)
  have hI2 : ν' ({0, e} : Set ℝ) = 0 := by
    rw [show ({0, e} : Set ℝ) = {0} ∪ {e} from rfl]
    exact measure_union_null (qLen_zero H'.1) he'
  have key : ν'.map r = ν := by
    ext B hB
    have hBm : MeasurableSet (r ⁻¹' B ∩ {0, e}ᶜ) := (hr hB).inter hIo.measurableSet
    rw [Measure.map_apply hr hB, ← measure_inter_conull (s := r ⁻¹' B) (t := {0, e}ᶜ) (by rwa [compl_compl])]
    have h1 : ν' (r ⁻¹' B ∩ {0, e}ᶜ) = ν'.restrict {0, e}ᶜ (r ⁻¹' B ∩ {0, e}ᶜ) := by
      rw [Measure.restrict_apply hBm, inter_assoc, inter_self]
    rw [h1, ← hR]
    refine (H2 _ inter_subset_right hBm).trans ?_
    rw [edgeLen_zero, image_preimage_inter]
    exact measure_inter_conull (hc.measure_zero ν)
  have ht : ν' univ = ν univ := by rw [← key, Measure.map_apply hr MeasurableSet.univ, preimage_univ]
  refine ⟨by rw [tot_on H', tot_on HE]; exact ht, ?_⟩
  rw [nor_on H', nor_on HE, Measure.map_smul]
  · show (ν' univ)⁻¹ • ν'.map r = _
    rw [key, ht]
  · exact hr.aemeasurable

/-- The disk with the opening mark `a` and the closing mark `b`. -/
def mv (γ : ℝ) (h : HField) (a b : ℝ) : HField := chg γ hWin (markChart a b) h

/-- The disk with the opening mark `c`, in the chart in which `c` is `0`. -/
def at0 (γ : ℝ) (h : HField) (c : ℝ) : HField := chg γ hWin (affChart 1 c) h

theorem measurable_mv (γ : ℝ) : Measurable fun q : HField × (ℝ × ℝ) => mv γ q.1 q.2.1 q.2.2 := by
  refine S05M6.measurable_chg_family γ (F := fun ω : ℝ × ℝ => markChart ω.1 ω.2) (fun ω => conf_mark _ _) fun z _ => ?_
  unfold markChart
  fun_prop

theorem measurable_at0 (γ : ℝ) : Measurable fun q : HField × ℝ => at0 γ q.1 q.2 := by
  refine S05M6.measurable_chg_family γ (F := fun c : ℝ => affChart 1 c) (fun c => (S35S4B.confOnto_aff c one_pos).conf) fun z _ => ?_
  unfold affChart
  fun_prop

theorem measurable_real (a b : ℝ) : Measurable (markReal a b) := by unfold markReal; fun_prop

theorem at0_mv (h : HField) (a b c : ℝ) : at0 γ (mv γ h a b) c = mv γ h (markReal a b c) b := by
  unfold at0 mv
  rw [chg_comp γ (conf_mark a b) (S35S4B.confOnto_aff c one_pos).conf]
  congr 1
  funext z
  rw [← markChart_shift]
  simp [affChart]

theorem at0_dil (h : HField) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    at0 γ (chg γ hWin (affChart a 0) h) c = chg γ hWin (affChart a 0) (at0 γ h (a * c)) := by
  unfold at0
  rw [chg_comp γ (S35S4B.confOnto_aff 0 ha).conf (S35S4B.confOnto_aff c one_pos).conf,
    chg_comp γ (S35S4B.confOnto_aff _ one_pos).conf (S35S4B.confOnto_aff 0 ha).conf]
  congr 1
  funext z
  simp only [affChart, Function.comp]; push_cast; ring

/-- The opening mark is moved to `b`; the old one is at `-b`. -/
theorem move_open (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (HE : h ∈ Evt γ) (h0 : ∀ x, qLen γ h {x} = 0) {b : ℝ}
    (H' : at0 γ h b ∈ Evt γ) (he : nor γ (at0 γ h b) {-b} = 0) : tot γ (at0 γ h b) = tot γ h ∧ (nor γ (at0 γ h b)).map (fun x => x + b) = nor γ h := by
  have hIo : IsOpen ({0, -b}ᶜ : Set ℝ) := (Set.toFinite ({0, -b} : Set ℝ)).isClosed.isOpen_compl
  refine nor_move hγ H HE h0 (e := -b) ⟨(S35S4B.confOnto_aff b one_pos).conf, flat_half hIo, fun x hx => ⟨?_, ?_⟩⟩ (by fun_prop)
    (add_left_injective b) (((Set.toFinite ({b, 0} : Set ℝ))).subset ?_) H' he
  · intro h1
    exact hx (Or.inr (eq_neg_of_add_eq_zero_left h1))
  · have h1 : Continuous (affChart 1 b) := by unfold affChart; fun_prop
    have h2 : affChart 1 b (x : ℂ) = ((x + b : ℝ) : ℂ) := by simp [affChart]
    rw [← h2]
    exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · intro y hy
    by_contra h1
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h1
    refine hy ⟨y - b, ?_, by simp⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨sub_ne_zero.2 h1.1, fun h2 => h1.2 (by linarith)⟩

/-- The closing mark is moved to `b`; the old one is at `-1/b`. -/
theorem move_close (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (HE : h ∈ Evt γ) (h0 : ∀ x, qLen γ h {x} = 0) {b : ℝ}
    (H' : mv γ h 0 b ∈ Evt γ) (he : nor γ (mv γ h 0 b) {-b⁻¹} = 0) : tot γ (mv γ h 0 b) = tot γ h ∧ (nor γ (mv γ h 0 b)).map (markReal 0 b) = nor γ h := by
  have hIo : IsOpen ({0, -b⁻¹}ᶜ : Set ℝ) := (Set.toFinite ({0, -b⁻¹} : Set ℝ)).isClosed.isOpen_compl
  have hinj : Function.Injective (markReal 0 b) := fun _ _ h => add_right_cancel (inv_injective (sub_right_injective h))
  have hdom : ∀ x : ℝ, x ∈ ({0, -b⁻¹}ᶜ : Set ℝ) → x + (b - 0)⁻¹ ≠ 0 := fun x hx h1 => hx (Or.inr (by
    rw [sub_zero] at h1; exact eq_neg_of_add_eq_zero_left h1))
  refine nor_move hγ H HE h0 (e := -b⁻¹) ⟨conf_mark 0 b, flat_half hIo, fun x hx => ⟨?_, tendsto_mark (hdom x hx)⟩⟩ (measurable_real 0 b) hinj
    ((Set.toFinite ({0, b} : Set ℝ)).subset ?_) H' he
  · intro h1
    exact hx (Or.inl (hinj ((show markReal 0 b x = 0 from h1).trans markReal_zero.symm)))
  · intro y hy
    by_contra h1
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h1
    have h2 : y ∈ markReal 0 b '' markDom 0 b := by rw [image_markDom]; simp [h1.1, h1.2]
    obtain ⟨x, hx, rfl⟩ := h2
    refine hy ⟨x, ?_, rfl⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h3 => h1.1 (by rw [h3, markReal_zero]), fun h3 => hx.1 (by rw [h3, sub_zero]; ring)⟩

/-! ## The disk measure -/

/-- What holds for almost every disk. -/
structure Ok (γ : ℝ) (h : HField) : Prop where
  good : Sk03.EdgeGood γ {0}ᶜ h
  evt : h ∈ Evt γ
  weyl : EdgeWeyl γ {0}ᶜ h
  atom : ∀ x, qLen γ h {x} = 0

theorem ae_ok (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskField γ 2, Ok γ h := by
  have hc := ((S03S2.fields hγ).2.2.2.2.2.2.1 _ (drift_pos hγ)).2
  filter_upwards [ae_disk hγ, S03A2.edge_class hγ hWin _ (diskField γ 2) (flat_half open_zero) hc,
    ((S04C1.tails hγ).2.1 _ (drift_pos hγ)).1] with h h1 h2 h3
  refine ⟨h1.1, ⟨h2.self, ?_⟩, h2, h1.2.1⟩
  rw [qLen_univ h2.self]
  exact ⟨(h3.2.2 .left).1.trans_le le_self_add, ENNReal.add_lt_top.2 ⟨(h3.2.2 _).2, (h3.2.2 _).2⟩⟩

end MoT.S24N9B
