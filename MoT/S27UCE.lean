import MoT.S27UCDef
import MoT.S26TR7A
import MoT.S16C2LB
import MoT.S26TR15A

/-!
# 27.U3a, part E: the clock of a filling is read from the area

`filled_unique`: field and untimed curve have at most one area-timed filling. `measurableSet_filled`: a Borel relation. So by `S26TR7.exists_solution` one
Borel map gives the timed curve (`exists_decoder`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.S26TR7 MoT.Lev MoT.Sk26

variable {γ : ℝ}

theorem leb_icc {a b : ℝ≥0} (h : a ≤ b) : leb (Icc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  rw [S26TR15.leb_eq _ measurableSet_Icc]
  have e : Real.toNNReal ⁻¹' Icc a b ∩ Ici 0 = Icc (a : ℝ) b := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h2 : (0 : ℝ) ≤ x := h2
      exact ⟨by rw [← Real.coe_toNNReal x h2]; exact NNReal.coe_le_coe.2 h1.1, by rw [← Real.coe_toNNReal x h2]; exact NNReal.coe_le_coe.2 h1.2⟩
    · intro hx
      have h2 : (0 : ℝ) ≤ x := a.2.trans hx.1
      exact ⟨⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal x h2]; exact hx.1, by rw [← NNReal.coe_le_coe, Real.coe_toNNReal x h2]; exact hx.2⟩, h2⟩
  rw [e, Real.volume_Icc, ← NNReal.coe_sub h, ENNReal.ofReal_coe_nnreal]

theorem continuous_backRun (ζ : ℝ≥0) (β : C(ℝ≥0, Sph)) : Continuous (backRun ζ β) :=
  β.continuous.comp (continuous_const.mul (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))

theorem measurableSet_tail (ζ : ℝ≥0) (β : C(ℝ≥0, Sph)) (s : ℝ) : MeasurableSet (tailSet ζ β s) :=
  hWin.isOpen.measurableSet.inter
    (((isCompact_Icc.image (continuous_backRun ζ β)).isClosed.preimage OnePoint.continuous_coe).measurableSet)

/-- **The area of the last piece of the curve is its duration.** -/
theorem area_tail {g : HField} {c : Curve} {q : TDisk} (H : IsFilled γ g c q) (hf : qArea γ g univ < ⊤) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    qArea γ g (tailSet (tot γ g) q.2 s) = tot γ g * (s.toNNReal : ℝ≥0) := by
  set ζ := tot γ g with hζ
  have : IsFiniteMeasure (qArea γ g) := ⟨hf⟩
  have hocc : occ ζ q.2 = qArea γ g := (AeFactor.ext_piGen fun s => (H.occ s).symm).symm
  have hm := measurable_val q.2
  rw [← hocc, occ, Measure.map_apply hm (measurableSet_tail ζ q.2 s), Measure.restrict_apply (hm (measurableSet_tail ζ q.2 s))]
  -- almost every time is in the open half-plane
  have hH : leb {u | u ≤ ζ ∧ value (q.2 u) ∉ points hWin} = 0 := by
    have h1 := (Pf.S24_N11.qArea_props γ g).1
    have hc : MeasurableSet (points hWin)ᶜ := hWin.isOpen.measurableSet.compl
    rw [← hocc, occ, Measure.map_apply hm hc, Measure.restrict_apply (hm hc)] at h1
    exact measure_mono_null (fun u hu => show u ∈ _ ∩ Iic ζ from ⟨hu.2, hu.1⟩) h1
  set a : ℝ≥0 := ζ * (1 - s).toNNReal with ha
  have ha' : a ≤ ζ := mul_le_of_le_one_right bot_le (Real.toNNReal_le_one.2 (by linarith [hs.1]))
  have e1 : ζ - a = ζ * s.toNNReal := by
    have h1 : (1 - s).toNNReal + s.toNNReal = 1 := by
      rw [← Real.toNNReal_add (by linarith [hs.2]) hs.1, sub_add_cancel, Real.toNNReal_one]
    rw [ha]
    refine tsub_eq_of_eq_add ?_
    rw [← mul_add, add_comm, h1, mul_one]
  have e2 : leb (Icc a ζ) = ζ * s.toNNReal := by
    rw [leb_icc ha', e1, ENNReal.coe_mul]
  rw [← e2]
  refine measure_congr ?_
  -- the images of the times of the last piece
  have himg : ∀ u, u ∈ Icc a ζ → q.2 u ∈ backRun ζ q.2 '' Icc 0 s := fun u hu => by
    have hz : 0 < ζ := H.pos
    refine ⟨1 - u / ζ, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg]; exact_mod_cast div_le_one_of_le₀ hu.2 bot_le
    · have h2 : (a : ℝ) = ζ * (1 - s) := by rw [ha, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hs.2])]
      have h3 : (a : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
      have hz' : (0 : ℝ) < ζ := NNReal.coe_pos.2 hz
      have : 1 - s ≤ (u : ℝ) / ζ := by rw [le_div_iff₀ hz']; linarith
      linarith
    · show q.2 (ζ * (1 - (1 - (u : ℝ) / ζ)).toNNReal) = q.2 u
      congr 1
      rw [sub_sub_cancel, ← NNReal.coe_div, Real.toNNReal_coe, mul_div_cancel₀ _ hz.ne']
  have hO := H.once
  have hnull : ∀ᵐ u ∂leb, ¬ (u ≤ ζ ∧ value (q.2 u) ∉ points hWin) ∧ ¬ (u ≤ ζ ∧ ((((0, ζ) : S02C9.Mk), q.2), u) ∈ Mult) :=
    (measure_eq_zero_iff_ae_notMem.1 hH).and (measure_eq_zero_iff_ae_notMem.1 hO)
  filter_upwards [hnull] with u ⟨h1, h2⟩
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨-, hu2⟩, hu3⟩ := h
    have hu3 : u ≤ ζ := hu3
    refine ⟨?_, hu3⟩
    have hne : q.2 u ≠ pole := fun hp => h1 ⟨hu3, by rw [hp]; exact fun h0 => lt_irrefl (0 : ℝ) h0⟩
    have hu2 : pt (value (q.2 u)) ∈ backRun ζ q.2 '' Icc 0 s := hu2
    rw [N17_2Chart.pt_value hne] at hu2
    obtain ⟨r, hr, e⟩ := hu2
    by_contra hlt
    refine h2 ⟨hu3, ⟨1 - r, by linarith [hr.2, hs.2], by linarith [hr.1]⟩, e, fun e' => hlt ?_⟩
    have e' : ζ * (1 - r).toNNReal = u := e'
    rw [← e', ha]
    gcongr
    exact hr.2
  · have hin : value (q.2 u) ∈ points hWin := by_contra fun hn => h1 ⟨h.2, hn⟩
    have hne : q.2 u ≠ pole := fun hp => by rw [hp] at hin; exact lt_irrefl (0 : ℝ) hin
    refine ⟨⟨hin, ?_⟩, h.2⟩
    show pt (value (q.2 u)) ∈ backRun ζ q.2 '' Icc 0 s
    rw [N17_2Chart.pt_value hne]; exact himg u h

theorem filled_unique {g : HField} {c : Curve} (hf : qArea γ g univ < ⊤) {q q' : TDisk} (H : IsFilled γ g c q) (H' : IsFilled γ g c q') :
    q = q' := by
  set ζ := tot γ g with hζ
  have hz : 0 < ζ := H.pos
  obtain ⟨φ, m, -, mI, -, -, hs, hr⟩ := N11_1FinFin.clock_exists (continuous_backRun ζ q.2).continuousOn
  obtain ⟨φ', m', -, mI', -, -, hs', hr'⟩ := N11_1FinFin.clock_exists (continuous_backRun ζ q'.2).continuousOn
  have ec : Curve.ofFun (backRun ζ q.2) = c := H.curve
  have ec' : Curve.ofFun (backRun ζ q'.2) = c := H'.curve
  rw [ec] at hr; rw [ec'] at hr'
  -- the pieces are pieces of `c`
  have key : ∀ {ψ : ℝ → ℝ} {β : ℝ≥0 → Sph}, MonotoneOn ψ (Icc 0 1) → MapsTo ψ (Icc 0 1) (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ψ s = t) →
      (∀ s ∈ Icc (0 : ℝ) 1, c.run (ψ s) = backRun ζ β s) → ∀ s ∈ Icc (0 : ℝ) 1, backRun ζ β '' Icc 0 s = c.run '' Icc 0 (ψ s) := by
    intro ψ β hm hI hsur hrun s hs
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
      exact ⟨ψ r, ⟨(hI hr1).1, hm hr1 hs hr.2⟩, hrun r hr1⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hsur t ⟨ht.1, ht.2.trans (hI hs).2⟩
      rcases le_total r s with h | h
      · exact ⟨r, ⟨hr.1, h⟩, (hrun r hr).symm⟩
      · have : ψ r = ψ s := le_antisymm ht.2 (hm hs hr h)
        exact ⟨s, ⟨hs.1, le_rfl⟩, by rw [this]; exact (hrun s hs).symm⟩
  have k1 := key m mI hs hr
  have k2 := key m' mI' hs' hr'
  have a1 : ∀ s ∈ Icc (0 : ℝ) 1, qArea γ g (points hWin ∩ pt ⁻¹' (c.run '' Icc 0 (φ s))) = ζ * (s.toNNReal : ℝ≥0) := fun s h => by
    rw [← k1 s h]; exact area_tail H hf h
  have a2 : ∀ s ∈ Icc (0 : ℝ) 1, qArea γ g (points hWin ∩ pt ⁻¹' (c.run '' Icc 0 (φ' s))) = ζ * (s.toNNReal : ℝ≥0) := fun s h => by
    rw [← k2 s h]; exact area_tail H' hf h
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (ζ : ℝ≥0∞) * (s.toNNReal : ℝ≥0) = ζ * (t.toNNReal : ℝ≥0) → s = t := fun s hs t ht h => by
    have h1 : ζ * s.toNNReal = ζ * t.toNNReal := by exact_mod_cast h
    have h2 := mul_left_cancel₀ hz.ne' h1
    rwa [Real.toNNReal_eq_toNNReal_iff hs.1 ht.1] at h2
  have he : ∀ s ∈ Icc (0 : ℝ) 1, φ s = φ' s := fun s h => by
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨t, ht, e⟩ := hs' (φ s) (mI h)
    have h1 : s = t := hinj s h t ht (by rw [← a1 s h, ← a2 t ht, e])
    rw [← h1] at e
    exact hne (by rw [e, sub_self])
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, backRun ζ q.2 s = backRun ζ q'.2 s := fun s h => by rw [← hr s h, ← hr' s h, he s h]
  refine Prod.ext (H.field.trans H'.field.symm) (ContinuousMap.ext fun u => ?_)
  rcases le_total u ζ with hu | hu
  · have hd : (u : ℝ) / ζ ≤ 1 := by exact_mod_cast div_le_one_of_le₀ hu bot_le
    have h1 := hrun (1 - u / ζ) ⟨by linarith, by linarith [show (0 : ℝ) ≤ u / ζ by positivity]⟩
    have e : ζ * (1 - (1 - (u : ℝ) / ζ)).toNNReal = u := by
      rw [sub_sub_cancel, ← NNReal.coe_div, Real.toNNReal_coe, mul_div_cancel₀ _ hz.ne']
    simp only [backRun, e] at h1
    exact h1
  · rw [H.stop u hu, H'.stop u hu]

/-! ## The decoder -/

theorem measurable_tot (γ : ℝ) : Measurable (tot γ) :=
  ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp (S08K.area_meas γ hWin))

theorem measurable_toPt (γ : ℝ) : Measurable (toPt γ) :=
  (measurable_const.prodMk ((measurable_tot γ).comp (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_snd)

theorem measurable_back : Measurable fun x : Pt => backCurve x.1.2 x.2 := by
  refine S16C2L.meas_ofFun (fun x => (continuous_backRun x.1.2 x.2).continuousOn) fun s _ => ?_
  have h1 : Continuous fun x : Pt => (x, x.1.2 * (1 - s).toNNReal) := by fun_prop
  exact ((by fun_prop : Continuous fun q : Pt × ℝ≥0 => q.1.2 q.2).comp h1).measurable

theorem measurable_occ {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun x : Pt => occ x.1.2 x.2 A := by
  have hev : Measurable fun q : Pt × ℝ≥0 => value (q.1.2 q.2) :=
    Lib.N34_4.OfChordMeas.measurable_value.comp (by fun_prop : Continuous fun q : Pt × ℝ≥0 => q.1.2 q.2).measurable
  have e : (fun x : Pt => occ x.1.2 x.2 A) = fun x => leb (Prod.mk x ⁻¹' {q : Pt × ℝ≥0 | value (q.1.2 q.2) ∈ A ∧ q.2 ≤ q.1.1.2}) := by
    funext x
    unfold occ
    rw [Measure.map_apply (measurable_val _) hA, Measure.restrict_apply' measurableSet_Iic]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left ((hev hA).inter (measurableSet_le (by fun_prop) (by fun_prop)))

theorem measurableSet_filled (γ : ℝ) : MeasurableSet {p : (HField × Curve) × TDisk | IsFilled γ p.1.1 p.1.2 p.2} := by
  have i1 : StandardBorelSpace HField := std_hfield
  have i2 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hT := measurable_toPt γ
  have hg : Measurable fun p : (HField × Curve) × TDisk => p.1.1 := measurable_fst.comp measurable_fst
  have e : {p : (HField × Curve) × TDisk | IsFilled γ p.1.1 p.1.2 p.2} =
      {p | p.2.1 = p.1.1} ∩ ({p | 0 < tot γ p.1.1} ∩ ({p | backCurve (toPt γ p).1.2 (toPt γ p).2 = p.1.2} ∩
        ((⋂ s, {p | occ (toPt γ p).1.2 (toPt γ p).2 (AeFactor.piGen ℂ s) = qArea γ p.1.1 (AeFactor.piGen ℂ s)}) ∩
          (toPt γ ⁻¹' {x : Pt | leb {t | t ≤ x.1.2 ∧ (x, t) ∈ Mult} = 0} ∩ toPt γ ⁻¹' {x : Pt | ∀ u, x.1.2 ≤ u → x.2 u = pole})))) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact ⟨fun h => ⟨h.field, h.pos, h.curve, h.occ, h.once, h.stop⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  rw [e]
  refine (measurableSet_eq_fun (measurable_fst.comp measurable_snd) hg).inter ((measurableSet_lt measurable_const ((measurable_tot γ).comp hg)).inter
    ((measurableSet_eq_fun (measurable_back.comp hT) (measurable_snd.comp measurable_fst)).inter ((MeasurableSet.iInter fun s => ?_).inter
      ((hT meas_once).inter (hT closed_stop.measurableSet)))))
  have hA := AeFactor.measurableSet_piGen (Y := ℂ) s
  exact measurableSet_eq_fun ((measurable_occ hA).comp hT) ((Measure.measurable_coe hA).comp ((S08K.area_meas γ hWin).comp hg))

theorem measurable_bare (γ : ℝ) : Measurable (bare γ) := by
  have h : Measurable fun q : TDisk => (((0, tot γ q.1), q.2) : Pt) :=
    (measurable_const.prodMk ((measurable_tot γ).comp measurable_fst)).prodMk measurable_snd
  exact measurable_fst.prodMk (measurable_back.comp h)

/-- **One Borel map gives the timed disk from its field and its untimed curve**, for a countable family of random timed disks. -/
theorem exists_decoder {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → TDisk}
    (hY : ∀ i, AEMeasurable (Y i) P) {Q : ι → Ω → Prop}
    (h : ∀ i, ∀ᵐ x ∂P, Q i x → qArea γ (Y i x).1 univ < ⊤ ∧ IsFilled γ (bare γ (Y i x)).1 (bare γ (Y i x)).2 (Y i x)) :
    ∃ D : HField × Curve → TDisk, Measurable D ∧ ∀ i, ∀ᵐ x ∂P, Q i x → D (bare γ (Y i x)) = Y i x := by
  have i1 : StandardBorelSpace HField := std_hfield
  have i2 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : PolishSpace C(ℝ≥0, Sph) := LQGMetric.polishSpace_continuousMap _ _
  have i3 : StandardBorelSpace TDisk := inferInstanceAs (StandardBorelSpace (HField × C(ℝ≥0, Sph)))
  obtain ⟨D, hD, h1⟩ := S26TR7.exists_solution (P := P) (fun i => (measurable_bare γ).comp_aemeasurable (hY i)) (measurableSet_filled γ) (Q := Q)
    fun i => (h i).mono fun x hx hQ => ⟨Y i x, (hx hQ).2, fun y hy => filled_unique (hx hQ).1 hy (hx hQ).2⟩
  refine ⟨D, hD, fun i => ?_⟩
  filter_upwards [h i, h1 i] with x h2 h3 hQ
  exact filled_unique (h2 hQ).1 (h3 hQ) (h2 hQ).2

end MoT.S27UC
