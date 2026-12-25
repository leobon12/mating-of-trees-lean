import MoT.Num.N23_5e_Chord
import MoT.Num.N23_C1
import MoT.Sk06JoinC

/-! # 23.5, step e: the chaos moves with the chart

Both chords are read in capacity time. The content of the old chord after the time `t`, and the content of the new chord with the density
`|ψ'|^d`, are two measures on capacity times. They have the same mass on every compact interval of `(t, ∞)`, by the change of the content
under a chart (`Piece.content_change_of_chart`, proved) and since a set has one content; so they agree there. This is the condition on the
base in `ChaosRule`, and the rule gives the chaos of the new pair. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.S29N0

namespace MoT.N23.ChordChaos

variable {γ : ℝ} {x x' : HField × Curve}

/-- Two measures on times which agree and are finite on the compact intervals of `(t, ∞)` agree on `(t, ∞)`. -/
theorem restrict_Ioi_eq {μ ν : Measure ℝ≥0} {t : ℝ≥0} (hf : ∀ u v, t < u → u ≤ v → μ (Icc u v) ≠ ∞)
    (h : ∀ u v, t < u → u ≤ v → μ (Icc u v) = ν (Icc u v)) : μ.restrict (Ioi t) = ν.restrict (Ioi t) := by
  have hU : Ioi t = ⋃ n : ℕ, Icc (t + ((n : ℝ≥0) + 1)⁻¹) (t + (n + 1)) := by
    ext u; simp only [mem_Ioi, mem_iUnion, mem_Icc]; constructor
    · intro hu
      obtain ⟨w, rfl⟩ : ∃ w, u = t + w := ⟨u - t, (add_tsub_cancel_of_le hu.le).symm⟩
      have hw : 0 < w := pos_of_lt_add_right hu
      obtain ⟨n, hn⟩ := exists_nat_ge (max w w⁻¹)
      have h1 : w ≤ n + 1 := (le_max_left _ _).trans (hn.trans (le_add_of_nonneg_right zero_le_one))
      have h2 : w⁻¹ ≤ n + 1 := (le_max_right _ _).trans (hn.trans (le_add_of_nonneg_right zero_le_one))
      exact ⟨n, by gcongr; exact inv_le_of_inv_le₀ hw h2, by gcongr⟩
    · rintro ⟨n, hn, -⟩
      exact (lt_add_of_pos_right t (by positivity)).trans_le hn
  rw [hU, Measure.restrict_iUnion_congr]
  intro n
  set p := t + ((n : ℝ≥0) + 1)⁻¹
  set q := t + ((n : ℝ≥0) + 1)
  have hp : t < p := lt_add_of_pos_right t (by positivity)
  have hfin : ∀ a, μ (Iic a ∩ Icc p q) = ν (Iic a ∩ Icc p q) := fun a => by
    have e : Iic a ∩ Icc p q = Icc p (min a q) := by ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
    rw [e]
    rcases le_or_gt p (min a q) with h1 | h1
    · exact h _ _ hp h1
    · rw [Icc_eq_empty h1.not_ge, measure_empty, measure_empty]
  have : IsFiniteMeasure (μ.restrict (Icc p q)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    rcases le_or_gt p q with h1 | h1
    · exact (hf _ _ hp h1).lt_top
    · rw [Icc_eq_empty h1.not_ge, measure_empty]; exact ENNReal.zero_lt_top
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, hfin]

/-- Curve time and capacity time between the ends. -/
theorem chord_time (hx : Fine γ x) : ∃ T : ℝ → ℝ≥0, StrictMonoOn T (Ioo 0 1) ∧ T '' Ioo 0 1 = Ioi 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, x.2.run r = pt (tip x.2 (T r)) := by
  obtain ⟨T, h1, h2, h0, h3, -, -⟩ := cap_time (Zip.capOf_spec hx.drives) hx.nice
  refine ⟨T, h1.mono Ioo_subset_Ico_self, ?_, fun r hr => h3 r ⟨hr.1.le, hr.2⟩⟩
  ext u; constructor
  · rintro ⟨r, hr, rfl⟩
    have := h1 ⟨le_rfl, one_pos⟩ ⟨hr.1.le, hr.2⟩ hr.1
    rwa [h0] at this
  · intro hu
    obtain ⟨r, hr, rfl⟩ : u ∈ T '' Ico 0 1 := h2 ▸ mem_univ _
    have hr0 : r ≠ 0 := fun e => by rw [e, h0] at hu; exact lt_irrefl (0 : ℝ≥0) hu
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 hr0.symm, hr.2⟩, rfl⟩

theorem point_eq {c : Curve} {r : ℝ} {z : ℂ} (h : c.run r = pt z) : point c r = z := by unfold point; rw [h]; rfl

section Time
variable {T : ℝ → ℝ≥0}

theorem time_image (h1 : StrictMonoOn T (Ioo 0 1)) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (h2 : T '' Ioo 0 1 = Ioi 0) :
    T '' Icc p q = Icc (T p) (T q) := by
  have hs : Icc p q ⊆ Ioo 0 1 := fun r hr => ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩
  ext u; constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨h1.monotoneOn hp (hs hr) hr.1, h1.monotoneOn (hs hr) hq hr.2⟩
  · intro hu
    have h0 : (0 : ℝ≥0) < T p := by have : T p ∈ T '' Ioo 0 1 := ⟨p, hp, rfl⟩; rwa [h2] at this
    obtain ⟨r, hr, rfl⟩ : u ∈ T '' Ioo 0 1 := h2 ▸ (h0.trans_le hu.1 : (0 : ℝ≥0) < u)
    exact ⟨r, ⟨(h1.le_iff_le hp hr).1 hu.1, (h1.le_iff_le hr hq).1 hu.2⟩, rfl⟩

theorem time_preimage (h1 : StrictMonoOn T (Ioo 0 1)) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    T ⁻¹' Icc (T p) (T q) ∩ Ioo 0 1 = Icc p q := by
  ext r; constructor
  · rintro ⟨h, hr⟩
    exact ⟨(h1.le_iff_le hp hr).1 h.1, (h1.le_iff_le hr hq).1 h.2⟩
  · intro hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩
    exact ⟨⟨h1.monotoneOn hp hr' hr.1, h1.monotoneOn hr' hq hr.2⟩, hr'⟩

theorem point_tip (h3 : ∀ r ∈ Ioo (0 : ℝ) 1, x.2.run r = pt (tip x.2 (T r))) {S : Set ℝ} (hS : S ⊆ Ioo 0 1) : point x.2 '' S = tip x.2 '' (T '' S) := by
  rw [← image_comp]
  exact image_congr fun r hr => point_eq (h3 r (hS hr))

theorem arc_eq (h3 : ∀ r ∈ Ioo (0 : ℝ) 1, x.2.run r = pt (tip x.2 (T r)))
    {p q : ℝ} (hS : Icc p q ⊆ Ioo 0 1) : arc x.2 p q = point x.2 '' Icc p q := by
  ext z; constructor
  · rintro ⟨r, hr, e⟩; exact ⟨r, hr, point_eq e⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, by rw [point_eq (h3 r (hS hr))]; exact h3 r (hS hr)⟩

theorem point_cont (h3 : ∀ r ∈ Ioo (0 : ℝ) 1, x.2.run r = pt (tip x.2 (T r))) : ContinuousOn (point x.2) (Ioo 0 1) := by
  rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
  refine (IGBlueprint.Lib.N17_2Window.continuous_run x.2).continuousOn.congr fun r hr => ?_
  show pt (point x.2 r) = x.2.run r
  rw [point_eq (h3 r hr), h3 r hr]

end Time

/-- **The bases correspond.** -/
theorem base_eq (hd : dim γ ∈ Ioo (1 : ℝ) 2) (hx : Fine γ x) (hx' : Fine γ x') {ψ : ℂ → ℂ} {t lam : ℝ≥0} (H : Move γ x x' ψ t lam)
    {m m' : Measure ℝ} (hm : IsContentMeasure (dim γ) x.2 m) (hm' : IsContentMeasure (dim γ) x'.2 m') :
    (m.map (point x.2)).restrict (ψ '' points hWin) =
      (((m'.map (point x'.2)).restrict (points hWin)).withDensity fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ dim γ)).map ψ := by
  obtain ⟨T, a1, a2, a3⟩ := chord_time hx
  obtain ⟨T', b1, b2, b3⟩ := chord_time hx'
  have hinj : Function.Injective (tip x.2) := (cap_time (Zip.capOf_spec hx.drives) hx.nice).choose_spec.2.2.2.2.1
  have hH : ∀ u : ℝ≥0, 0 < u → tip x.2 u ∈ IGBlueprint.H := (cap_time (Zip.capOf_spec hx.drives) hx.nice).choose_spec.2.2.2.2.2
  have htc : Continuous (tip x.2) := cont_tip hx
  have hHm : MeasurableSet IGBlueprint.H := hWin.isOpen.measurableSet
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < T' r := fun r hr => by
    have : T' r ∈ T' '' Ioo 0 1 := ⟨r, hr, rfl⟩
    rwa [b2] at this
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ dim γ) with hg
  have hgm : Measurable g := ((measurable_deriv ψ).norm.pow_const _).ennreal_ofReal
  set S : ℝ → ℝ≥0 := fun r => t + lam * T' r with hS
  have hSm : StrictMonoOn S (Ioo 0 1) := fun r hr s hs h => by
    have := mul_lt_mul_of_pos_left (b1 hr hs h) H.pos
    exact add_lt_add_right this t
  have hmr : m.restrict (Ioo 0 1) = m := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hm.supp)
  have hmr' : m'.restrict (Ioo 0 1) = m' := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hm'.supp)
  set n : Measure ℝ := m'.withDensity (g ∘ point x'.2) with hn
  have hnr : n.restrict (Ioo 0 1) = n := by rw [hn, restrict_withDensity measurableSet_Ioo, hmr']
  have hTa : AEMeasurable T m := hmr ▸ aemeasurable_restrict_of_monotoneOn measurableSet_Ioo a1.monotoneOn
  have hSa : AEMeasurable S n := hnr ▸ aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hSm.monotoneOn
  have aem : ∀ᵐ r ∂m, r ∈ Ioo (0 : ℝ) 1 := mem_ae_iff.2 hm.supp
  have aem' : ∀ᵐ r ∂m', r ∈ Ioo (0 : ℝ) 1 := mem_ae_iff.2 hm'.supp
  have aen : ∀ᵐ r ∂n, r ∈ Ioo (0 : ℝ) 1 := (withDensity_absolutelyContinuous m' _).ae_le aem'
  have hψ : ∀ r ∈ Ioo (0 : ℝ) 1, point x'.2 r ∈ IGBlueprint.H ∧ ψ (point x'.2 r) = tip x.2 (S r) := fun r hr => by
    rw [point_eq (b3 r hr)]; exact H.run _ (hpos r hr)
  -- the masses of the intervals of capacity time
  have old : ∀ u v, t < u → u ≤ v → HasContent (dim γ) (tip x.2 '' Icc u v) (m.map T (Icc u v)) ∧ m.map T (Icc u v) ≠ ∞ := by
    intro u v hu huv
    have hu0 : 0 < u := zero_le.trans_lt hu
    obtain ⟨p, hp, rfl⟩ : u ∈ T '' Ioo 0 1 := a2 ▸ hu0
    obtain ⟨q, hq, rfl⟩ : v ∈ T '' Ioo 0 1 := a2 ▸ hu0.trans_le huv
    have hpq : p ≤ q := (a1.le_iff_le hp hq).1 huv
    have hs : Icc p q ⊆ Ioo 0 1 := fun r hr => ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩
    have e : m.map T (Icc (T p) (T q)) = m (Icc p q) := by
      rw [Measure.map_apply_of_aemeasurable hTa measurableSet_Icc, ← time_preimage a1 hp hq,
        measure_inter_conull' (by rw [← nonpos_iff_eq_zero, ← hm.supp]; exact measure_mono fun _ h => h.2)]
    rw [e, ← time_image a1 hp hq a2, ← point_tip a3 hs, ← arc_eq a3 hs]
    exact ⟨hm.content p q hp.1 hpq hq.2, hm.finite p q hp.1 hq.2⟩
  have new : ∀ u v, t < u → u ≤ v → HasContent (dim γ) (tip x.2 '' Icc u v) (n.map S (Icc u v)) := by
    intro u v hu huv
    have hS2 : ∀ w, t < w → ∃ r ∈ Ioo (0 : ℝ) 1, S r = w := fun w hw => by
      obtain ⟨r, hr, e⟩ : lam⁻¹ * (w - t) ∈ T' '' Ioo 0 1 := b2 ▸ mul_pos (inv_pos.2 H.pos) (tsub_pos_of_lt hw)
      exact ⟨r, hr, by rw [hS]; simp only; rw [e, mul_inv_cancel_left₀ H.pos.ne', add_tsub_cancel_of_le hw.le]⟩
    obtain ⟨p, hp, rfl⟩ := hS2 u hu
    obtain ⟨q, hq, rfl⟩ := hS2 v (hu.trans_le huv)
    have hpq : p ≤ q := (hSm.le_iff_le hp hq).1 huv
    have hs : Icc p q ⊆ Ioo 0 1 := fun r hr => ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩
    have e : n.map S (Icc (S p) (S q)) = ∫⁻ r in Icc p q, ENNReal.ofReal (‖deriv ψ (point x'.2 r)‖ ^ dim γ) ∂m' := by
      rw [Measure.map_apply_of_aemeasurable hSa measurableSet_Icc, ← measure_inter_conull' (t := Ioo (0 : ℝ) 1),
        time_preimage hSm hp hq, hn, withDensity_apply _ measurableSet_Icc]
      · rfl
      · rw [← nonpos_iff_eq_zero, ← mem_ae_iff.1 aen]; exact measure_mono fun _ h => h.2
    have himg : (ψ ∘ point x'.2) '' Icc p q = tip x.2 '' Icc (S p) (S q) := by
      ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨S r, ⟨hSm.monotoneOn hp (hs hr) hr.1, hSm.monotoneOn (hs hr) hq hr.2⟩, ((hψ r (hs hr)).2).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨r, hr, rfl⟩ := hS2 w (hu.trans_le hw.1)
        exact ⟨r, ⟨(hSm.le_iff_le hp hr).1 hw.1, (hSm.le_iff_le hr hq).1 hw.2⟩, (hψ r hr).2⟩
    rw [e, ← himg]
    refine MoT.N23.Piece.content_change_of_chart hd ((point_cont b3).mono hs) (fun r hr s hs' h => ?_) m' hm'.diffuse (hm'.finite p q hp.1 hq.2)
      (fun a b ha hab hb => ?_) hWin.isOpen (fun r hr => (hψ r (hs hr)).1) H.conf.diff H.conf.inj p q le_rfl hpq le_rfl
    · refine hSm.injOn (hs hr) (hs hs') (hinj ?_)
      rw [← (hψ r (hs hr)).2, ← (hψ s (hs hs')).2, h]
    · rw [← arc_eq b3 ((Icc_subset_Icc ha hb).trans hs)]
      exact hm'.content a b (hp.1.trans_le ha) hab (hb.trans_lt hq.2)
  have key : (m.map T).restrict (Ioi t) = (n.map S).restrict (Ioi t) :=
    restrict_Ioi_eq (fun u v hu huv => (old u v hu huv).2) fun u v hu huv => tendsto_nhds_unique (old u v hu huv).1 (new u v hu huv)
  -- back to the plane
  have hSt : (n.map S).restrict (Ioi t) = n.map S := by
    refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hSa measurableSet_Ioi).2 (aen.mono fun r hr => ?_))
    exact lt_add_of_pos_right t (mul_pos H.pos (hpos r hr))
  have hpre : tip x.2 ⁻¹' (ψ '' points hWin) = Ioi t := by
    rw [show ψ '' points hWin = _ from H.onto]
    ext u; constructor
    · rintro ⟨-, h⟩
      exact not_le.1 fun hu => h ⟨u, ⟨zero_le, hu⟩, rfl⟩
    · intro hu
      refine ⟨hH u (zero_le.trans_lt hu), ?_⟩
      rintro ⟨s, hs, e⟩
      exact absurd (hinj e ▸ hs.2) (not_le.2 hu)
  have hSet : MeasurableSet (ψ '' points hWin) := by
    rw [show ψ '' points hWin = _ from H.onto]
    exact hHm.diff (isCompact_Icc.image htc).isClosed.measurableSet
  have hL : m.map (point x.2) = (m.map T).map (tip x.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable htc.measurable.aemeasurable hTa]
    exact Measure.map_congr (aem.mono fun r hr => point_eq (a3 r hr))
  have hpm := measurable_point x'.2
  have hR0 : (m'.map (point x'.2)).restrict (points hWin) = m'.map (point x'.2) :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hpm.aemeasurable hHm).2 (aem'.mono fun r hr => (hψ r hr).1))
  have hR1 : (m'.map (point x'.2)).withDensity g = n.map (point x'.2) := by
    refine Measure.ext fun B hB => ?_
    rw [withDensity_apply _ hB, setLIntegral_map hB hgm hpm, Measure.map_apply hpm hB, hn, withDensity_apply _ (hpm hB)]; rfl
  have hψa : AEMeasurable ψ (n.map (point x'.2)) := by
    have h : (n.map (point x'.2)).restrict (points hWin) = n.map (point x'.2) :=
      Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hpm.aemeasurable hHm).2 (aen.mono fun r hr => (hψ r hr).1))
    rw [← h]
    exact H.conf.diff.continuousOn.aemeasurable hHm
  rw [hR0, hR1, AEMeasurable.map_map_of_aemeasurable hψa hpm.aemeasurable, hL, Measure.restrict_map htc.measurable hSet, hpre, key, hSt,
    AEMeasurable.map_map_of_aemeasurable htc.measurable.aemeasurable hSa]
  exact Measure.map_congr (aen.mono fun r hr => (hψ r hr).2.symm)

/-- **The chaos moves with the chart**: the mass of an arc of the new chord is the mass of its image on the old one. -/
theorem chaos_move (hγ : γ ∈ Ioo (0 : ℝ) 2) (hx : Fine γ x) (hx' : Fine γ x') {ψ : ℂ → ℂ} {t lam : ℝ≥0} (H : Move γ x x' ψ t lam)
    {m m' : Measure ℝ} (hm : IsContentMeasure (dim γ) x.2 m) (hm' : IsContentMeasure (dim γ) x'.2 m') {M M' : Measure ℂ}
    (hr : ChaosRule γ hWin x.1 (m.map (point x.2)) M)
    (hM' : QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosOn γ x'.1 (m'.map (point x'.2))) M') (a b : ℝ≥0) :
    M' (tip x'.2 '' Ioc a b) = M (tip x.2 '' Ioc (t + lam * a) (t + lam * b)) := by
  have hd : dim γ ∈ Ioo (1 : ℝ) 2 := by
    unfold dim; constructor <;> nlinarith [hγ.1, hγ.2, mul_pos hγ.1 hγ.1]
  obtain ⟨M'', h1, h2⟩ := hr.2 (fun _ => 0) continuousOn_const hWin ψ H.conf _ (base_eq hd hx hx' H hm hm')
  rw [MoT.Sk06.regular_zero, add_zero, ← H.field] at h1
  obtain rfl : M' = M'' := QuantumZipper.isVagueLimitOn_unique hWin.isOpen hM' h1
  have hc := cap_time (Zip.capOf_spec hx'.drives) hx'.nice
  have hinj : Function.Injective (tip x'.2) := hc.choose_spec.2.2.2.2.1
  have hsub : tip x'.2 '' Ioc a b ⊆ points hWin := by
    rintro _ ⟨u, hu, rfl⟩
    exact (H.run u (zero_le.trans_lt hu.1)).1
  rw [h2 _ hsub (measurableSet_Ioc.image_of_continuousOn_injOn (cont_tip hx').continuousOn hinj.injOn)]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]
  congr 1
  ext z; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨t + lam * u, ⟨?_, ?_⟩, (H.run u (zero_le.trans_lt hu.1)).2.symm⟩
    · have := mul_lt_mul_of_pos_left hu.1 H.pos; gcongr
    · gcongr; exact hu.2
  · rintro ⟨w, hw, rfl⟩
    have ht : t ≤ w := le_self_add.trans hw.1.le
    obtain ⟨u, rfl⟩ : ∃ u, w = t + lam * u :=
      ⟨lam⁻¹ * (w - t), by rw [mul_inv_cancel_left₀ H.pos.ne', add_tsub_cancel_of_le ht]⟩
    have hu : u ∈ Ioc a b := ⟨lt_of_mul_lt_mul_left' (lt_of_add_lt_add_left hw.1), le_of_mul_le_mul_left (le_of_add_le_add_left hw.2) H.pos⟩
    exact ⟨_, ⟨u, hu, rfl⟩, (H.run u (zero_le.trans_lt hu.1)).2⟩

end MoT.N23.ChordChaos
