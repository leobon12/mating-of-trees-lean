import MoT.Num.N30_Cells

/-!
# The clock until `δ` is a function of the field and of the driver until `δ`

`tint_loc`: two pairs with the same field and with drivers which agree until `δ` have the same clock and the same weights until `δ`. `indep_cell`: hence the
continuation at the time `δ` is independent of the weighted clock of `(0, δ]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ CA : ℝ} {ρ : ℂ → ℝ}

/-! ## Two chords with the same beginning -/

theorem area_loc {x y : HField × Curve} (hCA : 0 < CA) (hx : Nice γ CA x) (hy : Nice γ CA y) (h1 : x.1 = y.1) {δ : ℝ≥0}
    (h2 : ∀ t ≤ δ, off t x.2 = off t y.2 ∧ rest (Zip.capOf x.2) t = rest (Zip.capOf y.2) t) :
    (areaClock γ CA x).restrict (Iic δ) = (areaClock γ CA y).restrict (Iic δ) := by
  have h3 : ∀ t ≤ δ, areaClock γ CA x (Iic t) = areaClock γ CA y (Iic t) := fun t ht => by
    have a1 := (tendstoLocallyUniformlyOn_univ.2 (hx.isArea hCA).lim).tendsto_at (mem_univ t)
    have a2 := (tendstoLocallyUniformlyOn_univ.2 (hy.isArea hCA).lim).tendsto_at (mem_univ t)
    refine (ENNReal.toReal_eq_toReal_iff' ((hx.isArea hCA).fin t).ne ((hy.isArea hCA).fin t).ne).1 (tendsto_nhds_unique a1 (a2.congr fun ε => ?_))
    unfold areaCountApp
    rw [big_track hx.1, big_track hy.1]
    unfold bigT
    rw [(h2 t ht).1, (h2 t ht).2, h1]
  have hf : IsFiniteMeasure ((areaClock γ CA x).restrict (Iic δ)) := ⟨by rw [Measure.restrict_apply_univ]; exact (hx.isArea hCA).fin δ⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
  exact h3 _ (min_le_right _ _)

/-- What is used of one sample. -/
structure Ok (γ CA : ℝ) (p : HalfPath × HField) : Prop where
  zero : p.1 0 = 0
  mem : scl (Zip.ctr γ) p.1 ∈ Dr
  nice : Nice γ CA (smp γ p)

theorem ae_ok (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : ∀ᵐ p ∂base ρ, Ok γ CA p := by
  have h1 := ae_nice hγ hρ hCA
  rw [← smp_law hγ ρ] at h1
  filter_upwards [ae_smp hγ ρ, ae_of_ae_map (measurable_smp γ).aemeasurable h1] with p h2 h3 using ⟨h2.1, h2.2, h3⟩

theorem uz_loc {p q : HalfPath × HField} (hp : Ok γ CA p) (hq : Ok γ CA q) {δ : ℝ≥0} (h : S04L1.stopPath δ p.1 = S04L1.stopPath δ q.1) {t : ℝ≥0} (ht : t ≤ δ) :
    EqOn ((Zip.capOf (smp γ p).2).unzip t) ((Zip.capOf (smp γ q).2).unzip t) IGBlueprint.H := by
  have hW : ∀ {p : HalfPath × HField}, Ok γ CA p → ∀ u, (Zip.capOf (smp γ p).2).W u = Real.sqrt (Zip.ctr γ) * p.1 u := fun {p} hp u => by
    have h1 := drives_crv hp.mem
    have hc := Zip.capOf_spec ⟨_, h1⟩
    show (Zip.capOf (crv (scl (Zip.ctr γ) p.1))).W u = _
    rw [(hc.unique h1 0).2.1]; rfl
  have hs : S04L1.stopPath t p.1 = S04L1.stopPath t q.1 := by
    ext u
    have := DFunLike.congr_fun h (min u t)
    have e : min (min u t) δ = min u t := min_eq_left ((min_le_right _ _).trans ht)
    change p.1 (min (min u t) δ) = q.1 (min (min u t) δ) at this
    rw [e] at this; exact this
  intro z hz
  rw [unzip_rev (hW hp) hp.zero t hz, unzip_rev (hW hq) hq.zero t hz, ← bk_stop t p.1, ← bk_stop t q.1, hs]

theorem eta_loc {p q : HalfPath × HField} (hp : Ok γ CA p) (hq : Ok γ CA q) {δ : ℝ≥0} (h : S04L1.stopPath δ p.1 = S04L1.stopPath δ q.1) {t : ℝ≥0} (ht : t ≤ δ) :
    (Zip.capOf (smp γ p).2).η t = (Zip.capOf (smp γ q).2).η t := by
  have h1 := gBar_tendsto hp.nice.1.drv t (z := 0) (by simp)
  have h2 := gBar_tendsto hq.nice.1.drv t (z := 0) (by simp)
  have : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH (by simp))
  rw [gBar_zero hp.nice.1.drv] at h1
  rw [gBar_zero hq.nice.1.drv] at h2
  exact tendsto_nhds_unique h1 (h2.congr' (eventually_mem_nhdsWithin.mono fun z hz => (uz_loc hp hq h ht hz).symm))

theorem tint_loc (hCA : 0 < CA) {p q : HalfPath × HField} (hp : Ok γ CA p) (hq : Ok γ CA q) (hG : p.2 = q.2) {δ : ℝ≥0}
    (h : S04L1.stopPath δ p.1 = S04L1.stopPath δ q.1) : tint γ CA ρ (fun _ _ => 1) δ (smp γ p) = tint γ CA ρ (fun _ _ => 1) δ (smp γ q) := by
  have hf : (smp γ p).1 = (smp γ q).1 := by show p.2 + _ = q.2 + _; rw [hG]
  have h1 := area_loc hCA hp.nice hq.nice hf (δ := δ) fun t ht => by
    have e1 : (Zip.capOf (smp γ p).2).track t = (Zip.capOf (smp γ q).2).track t :=
      EqOn.image_eq fun s hs => eta_loc hp hq h (le_trans hs.2 ht)
    have e2 : off t (smp γ p).2 = off t (smp γ q).2 := by unfold off; rw [e1]
    refine ⟨e2, ?_⟩
    have a1 := (conf hp.nice.1.drv t).2.image_eq
    have a2 := (conf hq.nice.1.drv t).2.image_eq
    rw [← a1, ← a2]
    exact (uz_loc hp hq h ht).image_eq
  have h2 : ∀ t ≤ δ, wgt γ ρ (smp γ p) t = wgt γ ρ (smp γ q) t := fun t ht => by
    have : (Zip.cutAt γ (smp γ p) t).1 = (Zip.cutAt γ (smp γ q) t).1 := by
      show Zip.cutField γ (smp γ p).1 _ t = Zip.cutField γ (smp γ q).1 _ t
      rw [hf]; exact chg_congr γ (uz_loc hp hq h ht) _
    unfold wgt capC; rw [this]
  unfold tint
  have e : (Ioc (0 : ℝ≥0) δ) = Ioc 0 δ ∩ Iic δ := (inter_eq_left.2 fun t ht => ht.2).symm
  rw [e, ← Measure.restrict_restrict measurableSet_Ioc, ← Measure.restrict_restrict measurableSet_Ioc, h1]
  rw [Measure.restrict_restrict measurableSet_Ioc, ← e]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by dsimp only; rw [h2 t ht.2]

/-! ## New increments after `δ` -/

/-- The path `a` until `δ`, then the increments `b`. -/
def glue (δ : ℝ≥0) (q : HalfPath × HalfPath) : HalfPath :=
  ⟨fun u => q.1 (min u δ) + q.2 (u - δ), (q.1.continuous.comp (continuous_id.min continuous_const)).add (q.2.continuous.comp (continuous_id.sub continuous_const))⟩

theorem glue_meas (δ : ℝ≥0) : Measurable (glue δ) := ContinuousMap.measurable_iff_eval.2 fun u =>
  ((ContinuousMap.measurable_eval (min u δ)).comp measurable_fst).add ((ContinuousMap.measurable_eval (u - δ)).comp measurable_snd)

theorem glue_law (δ : ℝ≥0) : (Lev.wiener.prod Lev.wiener).map (glue δ) = Lev.wiener := by
  have h1 := S04L1.map_stop_incr δ
  have hs := S04L1.measurable_stopPath δ
  have h2 : (Lev.wiener.map (S04L1.stopPath δ)).prod Lev.wiener = (Lev.wiener.prod Lev.wiener).map (Prod.map (S04L1.stopPath δ) id) := by
    rw [← Measure.map_prod_map _ _ hs measurable_id, Measure.map_id]
  rw [h2] at h1
  have h3 := congrArg (Measure.map (glue δ)) h1
  rw [Measure.map_map (glue_meas δ) (hs.prodMk (S04L1.measurable_incr δ)), Measure.map_map (glue_meas δ) (hs.prodMap measurable_id)] at h3
  have e1 : (glue δ ∘ fun w => (S04L1.stopPath δ w, S04L1.incr δ w)) = id := by
    funext w; ext u
    show w (min (min u δ) δ) + (w (δ + (u - δ)) - w δ) = w u
    rcases le_total u δ with h | h
    · rw [min_eq_left h, min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
    · rw [min_eq_right h, min_self, add_tsub_cancel_of_le h]; ring
  have e2 : (glue δ ∘ Prod.map (S04L1.stopPath δ) id) = glue δ := by
    funext q; ext u
    show q.1 (min (min u δ) δ) + _ = q.1 (min u δ) + _
    rw [min_eq_left (min_le_right u δ)]; rfl
  rw [e1, e2, Measure.map_id] at h3
  exact h3.symm

theorem glue_facts (δ : ℝ≥0) (q : HalfPath × HalfPath) (h : q.2 0 = 0) : S04L1.stopPath δ (glue δ q) = S04L1.stopPath δ q.1 ∧ S04L1.incr δ (glue δ q) = q.2 := by
  constructor
  · ext u
    show q.1 (min (min u δ) δ) + q.2 (min u δ - δ) = q.1 (min u δ)
    rw [min_eq_left (min_le_right u δ), tsub_eq_zero_of_le (min_le_right u δ), h, add_zero]
  · ext u
    show q.1 (min (δ + u) δ) + q.2 (δ + u - δ) - (q.1 (min δ δ) + q.2 (δ - δ)) = q.2 u
    rw [min_eq_right le_self_add, add_tsub_cancel_left, min_self, tsub_self, h]; ring

theorem lint_mp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν) {F : B → ℝ≥0∞}
    (hF : AEMeasurable F ν) : ∫⁻ a, F (f a) ∂μ = ∫⁻ b, F b ∂ν := by
  have hF' : AEMeasurable F (μ.map f) := by rw [h.map_eq]; exact hF
  have := lintegral_map' hF' h.measurable.aemeasurable
  rw [h.map_eq] at this; exact this.symm

theorem resample (δ : ℝ≥0) {X : HalfPath × HField → ℝ≥0∞} (hXm : AEMeasurable X (base ρ)) {O : HalfPath × HField → Prop} (hok : ∀ᵐ p ∂base ρ, O p)
    (hl : ∀ p q, O p → O q → p.2 = q.2 → S04L1.stopPath δ p.1 = S04L1.stopPath δ q.1 → X p = X q) {g : HalfPath → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (S04L1.incr δ p.1) * X p ∂base ρ = (∫⁻ w, g w ∂Lev.wiener) * ∫⁻ p, X p ∂base ρ := by
  have hΦ : MeasurePreserving (Prod.map (glue δ) id) ((Lev.wiener.prod Lev.wiener).prod (pinnedField ρ)) (base ρ) :=
    MeasurePreserving.prod ⟨glue_meas δ, glue_law δ⟩ (MeasurePreserving.id _)
  have hπ : MeasurePreserving (Prod.map Prod.fst id) ((Lev.wiener.prod Lev.wiener).prod (pinnedField ρ)) (base ρ) :=
    MeasurePreserving.prod measurePreserving_fst (MeasurePreserving.id _)
  have h2 : AEMeasurable (fun p : HalfPath × HField => g (S04L1.incr δ p.1) * X p) (base ρ) :=
    ((hg.comp ((S04L1.measurable_incr δ).comp measurable_fst)).aemeasurable).mul hXm
  have h0 : ∀ᵐ q ∂((Lev.wiener.prod Lev.wiener).prod (pinnedField ρ)), q.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae S04L1.ae_wiener_zero)
  have h3 : ∀ᵐ q ∂((Lev.wiener.prod Lev.wiener).prod (pinnedField ρ)), g (S04L1.incr δ (glue δ q.1)) * X (glue δ q.1, q.2) = g q.1.2 * hXm.mk X (q.1.1, q.2) := by
    filter_upwards [h0, hΦ.quasiMeasurePreserving.ae hok, hπ.quasiMeasurePreserving.ae hok, hπ.quasiMeasurePreserving.ae hXm.ae_eq_mk] with q a0 a1 a2 a3
    obtain ⟨b1, b2⟩ := glue_facts δ q.1 a0
    have a3' : X (q.1.1, q.2) = hXm.mk X (q.1.1, q.2) := a3
    rw [b2, ← a3']
    congr 1
    exact hl _ _ a1 a2 rfl b1
  have hY := hXm.measurable_mk
  rw [← lint_mp hΦ h2]
  refine (lintegral_congr_ae h3).trans ?_
  have hF : Measurable fun q : (HalfPath × HalfPath) × HField => g q.1.2 * hXm.mk X (q.1.1, q.2) :=
    (hg.comp measurable_fst.snd).mul (hY.comp (measurable_fst.fst.prodMk measurable_snd))
  rw [lintegral_prod _ hF.aemeasurable]
  have h4 : ∀ q : HalfPath × HalfPath, ∫⁻ G, g q.2 * hXm.mk X (q.1, G) ∂pinnedField ρ = (∫⁻ G, hXm.mk X (q.1, G) ∂pinnedField ρ) * g q.2 := fun q => by
    have h5 : Measurable fun G => hXm.mk X (q.1, G) := hY.comp measurable_prodMk_left
    rw [lintegral_const_mul _ h5, mul_comm]
  simp only [h4]
  rw [lintegral_prod_mul (f := fun w => ∫⁻ G, hXm.mk X (w, G) ∂pinnedField ρ) hY.lintegral_prod_right'.aemeasurable hg.aemeasurable, mul_comm,
    ← lintegral_prod _ hY.aemeasurable]
  congr 1
  exact lintegral_congr_ae (hXm.ae_eq_mk.mono fun p hp => hp.symm)

/-- **The continuation at `δ` and the clock until `δ`.** -/
theorem indep_cell (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (δ : ℝ≥0) {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (Zip.cutAt γ x δ).2 * tint γ CA ρ (fun _ _ => 1) δ x ∂pairLaw γ ρ =
      (∫⁻ c, g c ∂chord γ) * ∫⁻ x, tint γ CA ρ (fun _ _ => 1) δ x ∂pairLaw γ ρ := by
  have hT := tint_meas hγ hρ hCA (Ψ := fun _ _ => 1) measurable_const δ
  have hc : Measurable fun w : HalfPath => crv (scl (Zip.ctr γ) w) := measurable_crv.comp (measurable_scl _)
  have hmp : MeasurePreserving (smp γ) (base ρ) (pairLaw γ ρ) := ⟨measurable_smp γ, smp_law hγ ρ⟩
  have hd : ∀ᵐ x ∂pairLaw γ ρ, x.2 ∈ Chords := (ae_nice hγ hρ hCA).mono fun x hx => hx.1.chd
  have hC : AEMeasurable (fun x => g (Zip.cutAt γ x δ).2) (pairLaw γ ρ) :=
    (hg.comp measurable_snd).comp_aemeasurable (aemeas_cut γ aemeasurable_id aemeasurable_const hd)
  have hCT : AEMeasurable (fun x => g (Zip.cutAt γ x δ).2 * tint γ CA ρ (fun _ _ => 1) δ x) (pairLaw γ ρ) := hC.mul hT
  rw [← lint_mp hmp hCT, ← lint_mp hmp hT]
  have h1 : ∀ᵐ p ∂base ρ, g (Zip.cutAt γ (smp γ p) δ).2 * tint γ CA ρ (fun _ _ => 1) δ (smp γ p) =
      g (crv (scl (Zip.ctr γ) (S04L1.incr δ p.1))) * tint γ CA ρ (fun _ _ => 1) δ (smp γ p) := by
    filter_upwards [ae_smp hγ ρ] with p hp
    have h2 : (Zip.cutAt γ (smp γ p) δ).2 = crv (scl (Zip.ctr γ) (S04L1.incr δ p.1)) := congrArg Prod.snd (theta_smp hγ hρ δ hp.1 hp.2)
    rw [h2]
  have hXm : AEMeasurable (fun p => tint γ CA ρ (fun _ _ => 1) δ (smp γ p)) (base ρ) := by
    have h3 := hT
    rw [← smp_law hγ ρ] at h3
    exact h3.comp_aemeasurable (measurable_smp γ).aemeasurable
  have h4 := resample δ hXm (ae_ok hγ hρ hCA) (fun p q hp hq h5 h6 => tint_loc hCA hp hq h5 h6) (g := fun w => g (crv (scl (Zip.ctr γ) w))) (hg.comp hc)
  refine (lintegral_congr_ae h1).trans (h4.trans ?_)
  congr 1
  show _ = ∫⁻ c, g c ∂adjLaw (Zip.ctr γ) 0 0
  rw [(chord_law (Zip.ctr_range hγ).1).2, lintegral_map hg hc]

end MoT.N30
