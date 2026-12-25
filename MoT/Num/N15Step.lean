import MoT.Num.N15Coupling
import MoT.Num.N15Strip
import MoT.Num.N15Push

/-!
# 15.2: the limit on one block, for a height which is not random

`block_fix`: the limit on the event that the contact is before `x_v` and the path up to `T_v` misses the strip `farStrip ε`. At a contact the height enters as `b + c`, where `c` depends on the sample. To make
`c` harmless without a random height, the Palm measure on this event is written as the image of a measure `≪ dt ⊗ (Palm)` under the push `(t, a, k, x) ↦ (a, push f t k, x)`; after the push the height is
`b + c + t`, and `((c + t, label), family)` has a law `≪ (du ⊗ ds) ⊗ thinRaw`, so `fix_limit` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w L ε : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

/-- The deviation at a contact for the height `N`. -/
def dev (γ w L : ℝ) (G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)) (F : ℝ → Chain (Bead γ) → ℝ) (N : ℝ) (p : (Stage × HField) × ℝ) : ℝ :=
  F N (G (p, N)) - wedgeMean γ w L (F N)

theorem dev_meas {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} (hG : Measurable G) {F : ℝ → Chain (Bead γ) → ℝ} (hF : ∀ N, Measurable (F N)) (N : ℝ) :
    Measurable (dev γ w L G F N) := ((hF N).comp (hG.comp measurable_prodMk_right)).sub_const _

/-- Its size. -/
theorem dev_le (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} {F : ℝ → Chain (Bead γ) → ℝ} {C : ℝ}
    (hC : ∀ N x, |F N x| ≤ C) (N : ℝ) (p : (Stage × HField) × ℝ) : ‖dev γ w L G F N p‖ ≤ 2 * C := by
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖wedgeMean γ w L (F N)‖ ≤ C := wedgeMean_le hγ hw hw' (hC N)
  have h1 : ‖F N (G (p, N))‖ ≤ C := hC N _
  linarith

/-- The event of the block. -/
def blockEvent (X : Stage → ℝ) (T : Stage → ℝ≥0) (ε : ℝ) : Set ((Stage × HField) × ℝ) := {p | p.2 < X p.1.1 ∧ p.1.1 ∈ misses T ε}

/-- The event is Borel. -/
theorem blockEvent_meas {X : Stage → ℝ} (hX : Measurable X) {T : Stage → ℝ≥0} (hT : Measurable T) (ε : ℝ) : MeasurableSet (blockEvent X T ε) :=
  (measurableSet_lt measurable_snd (hX.comp (measurable_fst.comp measurable_fst))).inter ((measurable_fst.comp measurable_fst) (misses_meas hT ε))

/-- **The limit on one block.** -/
theorem block_fix (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hℓ : ContactClock γ w ℓ) {v : ℝ≥0} (hv : 0 < v) (hε : 0 < ε)
    {M : Stage × HField → Measure ℝ} (hM : IsContactKernel γ w M) {D : Stage × HField → ℝ≥0∞} {κ : Kernel (Stage × HField) ℝ} (hK : IsKer (base γ w) M D κ)
    {G : ((Stage × HField) × ℝ) × ℝ → Chain (Bead γ)} (hGm : Measurable G)
    (hG : ∀ (a : Stage) (k : HField) (t : ℝ≥0) (b : ℝ), Chord a → t ∈ zeros a → 0 < t →
      recordB γ L (chainAt γ (a, k) (a.η t).re b) = G (((a, k), (a.η t).re), b))
    {F : ℝ → Chain (Bead γ) → ℝ} (hF : ∀ N, Measurable (F N)) {C : ℝ} (hC0 : 0 < C) (hC : ∀ N x, |F N x| ≤ C) {X : Stage → ℝ} (hX : Measurable X)
    (hXe : ∀ᵐ a ∂fwdLaw γ w, cX ℓ a v = X a) {T : Stage → ℝ≥0} (hT : Measurable T) (hTe : ∀ᵐ a ∂fwdLaw γ w, cT ℓ a v = T a)
    [hPf : IsFiniteMeasure (palmOn (base γ w) D κ (q := id) measurable_id)] {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ p in blockEvent X T ε, dev γ w L G F (b n) p ∂palmOn (base γ w) D κ (q := id) measurable_id) atTop (𝓝 0) := by
  obtain ⟨f, -, hs, hf⟩ := exists_bump hε
  obtain ⟨R, cc, hR, hcc, Ω', mΩ', P', q, r, hq, hr, hrl, h⟩ := block_exists hγ hw hw' hℓ hv
  have := prob_fwd hγ hw
  have : IsProbabilityMeasure (base γ w) := by unfold base; infer_instance
  have hP' : IsFiniteMeasure P' := ⟨by
    have h1 := hq.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h1; rw [h1]; exact measure_lt_top _ _⟩
  have := hK.fin
  have hsf : SFinite (thinRaw γ w) := by rw [← hrl]; infer_instance
  obtain ⟨M', hM', hMe⟩ := hM.1
  set Θ := palmOn P' D κ hq.measurable with hΘ
  set Pm := palmOn (base γ w) D κ (q := id) measurable_id with hPd
  have hmap : Θ.map (Prod.map q id) = Pm := map_palm hK hq
  have hqm : Measurable (Prod.map q (id : ℝ → ℝ)) := hq.measurable.prodMap measurable_id
  have hΘf : IsFiniteMeasure Θ := ⟨by
    have h1 : Θ.map (Prod.map q id) univ < ⊤ := by rw [hmap]; exact measure_lt_top _ _
    rwa [Measure.map_apply hqm MeasurableSet.univ, preimage_univ] at h1⟩
  have hXq : Measurable fun q : Stage × HField => X q.1 := hX.comp measurable_fst
  have hqi : Measurable fun p : Ω' × ℝ => (q p.1, p.2) := (hq.measurable.comp measurable_fst).prodMk measurable_snd
  let lb : Ω' × ℝ → ℝ := fun p => (R (q p.1))⁻¹ * (M' (q p.1) (Ioo p.2 (X (q p.1).1))).toReal
  have hlb : Measurable lb := ((hR.comp (hq.measurable.comp measurable_fst)).inv).mul ((mass_meas hM' hXq).comp hqi).ennreal_toReal
  have hE' := blockEvent_meas hX hT ε
  let E : Set (Ω' × ℝ) := (fun p : Ω' × ℝ => (q p.1, p.2)) ⁻¹' blockEvent X T ε
  have hE : MeasurableSet E := hqi hE'
  -- the pushed point, and the reading of it
  let Ψ : ℝ × (Ω' × ℝ) → (Stage × HField) × ℝ := fun y => (pushPair f y.1 (q y.2.1), y.2.2)
  have hΨ : Measurable Ψ := by
    have h1 : Measurable fun y : ℝ × (Ω' × ℝ) => q y.2.1 := hq.measurable.comp (measurable_fst.comp measurable_snd)
    exact ((measurable_fst.comp h1).prodMk ((meas_push f).comp (measurable_fst.prodMk (measurable_snd.comp h1)))).prodMk (measurable_snd.comp measurable_snd)
  let ψ : ℝ × (Ω' × ℝ) → (ℝ × ℝ) × RawChain HField := fun y => ((cc (q y.2.1) + y.1, lb y.2), r y.2.1)
  have hψ : Measurable ψ := (((hcc.comp (hq.measurable.comp (measurable_fst.comp measurable_snd))).add measurable_fst).prodMk (hlb.comp measurable_snd)).prodMk
    (hr.comp (measurable_fst.comp measurable_snd))
  set μ := (volume.restrict (Icc (0 : ℝ) 1)).prod (Θ.restrict E) with hμ
  -- the good samples
  have hlarge : ∀ᵐ ω ∂P', ∀ s : ℝ, 0 ≤ s → ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∀ᶠ b in atTop, ENNReal.ofReal L ≤ tot γ (s + δ) b (fut s (r ω)) := by
    have h1 := fut_large hγ hw hw'
    rw [← hrl] at h1
    exact ae_of_ae_map hr.aemeasurable h1
  have hlen : ∀ᵐ q ∂base γ w, ∀ t : ℝ, qLen γ (push f t q.2) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (push_len hγ (w / γ) hs)
  have hgood : ∀ (B : Set (ℝ × RawChain HField)), (∀ᵐ ω ∂P', ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (s, r ω) ∉ B) →
      ∀ᵐ ω ∂P', ∀ᵐ x ∂(M (q ω)).restrict (Ioo 0 1), (ω, x) ∈ E → (lb (ω, x), r ω) ∉ B ∧
        ∀ t, ∀ᶠ b in atTop, G ((pushPair f t (q ω), x), b) = recAfter γ L (lb (ω, x), r ω, b + (cc (q ω) + t)) := by
    intro B hB
    filter_upwards [h, hlarge, hB, hq.quasiMeasurePreserving.ae hM.2, hq.quasiMeasurePreserving.ae hMe, hq.quasiMeasurePreserving.ae hlen,
      hq.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (hXe.and hTe))] with ω ⟨lam, ρ, K, sz, e, hB1, hS, hRe⟩ h2 h3 h4 h5 hl ⟨h6, hT6⟩
    by_cases hmiss : (q ω).1 ∈ misses T ε
    swap
    · exact ae_of_all _ fun x hx => absurd hx.2 hmiss
    have h7 := at_all hε hs (fun t ht => misses_all hB1.ch hmiss t (ht.trans hT6.le)) hl hB1 hS h4 h2 hG h3
    have h6' : ((q ω).1.η (cT ℓ (q ω).1 v)).re = X (q ω).1 := h6
    rw [h6', hRe] at h7
    rw [ae_restrict_iff' measurableSet_Ioo] at h7 ⊢
    filter_upwards [h7] with x hx h01 hxE
    have h8 := hx ⟨h01.1, hxE.1⟩
    have h9 : lb (ω, x) = (R (q ω))⁻¹ * (M (q ω) (Ioo x (X (q ω).1))).toReal := by
      show (R (q ω))⁻¹ * (M' (q ω) (Ioo x (X (q ω).1))).toReal = _
      rw [← h5]
    rw [h9]; exact ⟨h8.1, h8.2.2⟩
  -- the Palm measure is absolutely continuous with respect to the pushed one
  have hac1 : Pm.restrict (blockEvent X T ε) ≪ μ.map Ψ := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [Measure.map_apply hΨ hB, Measure.measure_prod_null (hΨ hB)] at h0
    have hne : NeBot (ae (volume.restrict (Icc (0 : ℝ) 1))) := ae_neBot.2 fun h => by
      have h1 : (volume : Measure ℝ) (Icc 0 1) = 0 := Measure.restrict_eq_zero.1 h
      simp at h1
    obtain ⟨t, ht⟩ := h0.exists
    have hB1 : MeasurableSet (B ∩ blockEvent X T ε) := hB.inter hE'
    have hB2 : MeasurableSet ((fun p : (Stage × HField) × ℝ => (pushPair f t p.1, p.2)) ⁻¹' (B ∩ blockEvent X T ε)) :=
      (((pushPair_meas f t).comp measurable_fst).prodMk measurable_snd) hB1
    have h1 : Pm ((fun p : (Stage × HField) × ℝ => (pushPair f t p.1, p.2)) ⁻¹' (B ∩ blockEvent X T ε)) = 0 := by
      rw [← hmap, Measure.map_apply hqm hB2]
      have h2 : (Θ.restrict E) (Prod.mk t ⁻¹' (Ψ ⁻¹' B)) = 0 := ht
      rw [Measure.restrict_apply (measurable_prodMk_left (hΨ hB))] at h2
      exact h2
    have h2 := palm_push hγ hw hf.ne' hs hM t hB1 ((palm_null hK hB2).1 h1)
    rw [Measure.restrict_apply hB]
    exact (palm_null hK hB1).2 h2
  obtain ⟨Λ, hΛ, hΛm⟩ := lift_ac hΨ hac1
  have hΛf : IsFiniteMeasure Λ := ⟨by
    have h1 : Λ.map Ψ univ < ⊤ := by rw [hΛm]; exact measure_lt_top _ _
    rwa [Measure.map_apply hΨ MeasurableSet.univ, preimage_univ] at h1⟩
  -- the law of the shift, the label and the family
  have hac2 : Λ.map ψ ≪ ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))).prod (thinRaw γ w) := by
    refine (hΛ.map hψ).trans (Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_)
    obtain ⟨m2, h1⟩ := slice_null hB h0
    rw [← hrl] at h1
    have h2 := hgood {z | volume {u : ℝ | ((u, z.1), z.2) ∈ B} ≠ 0} ((ae_of_ae_map hr.aemeasurable h1).mono fun ω hω => hω.mono fun s hs => not_not.2 hs)
    have m3 : Measurable fun p : Ω' × ℝ => (lb p, r p.1) := hlb.prodMk (hr.comp measurable_fst)
    have h3 := ae_palm hK hq (S := ((fun p : Ω' × ℝ => (lb p, r p.1)) ⁻¹' {z | volume {u : ℝ | ((u, z.1), z.2) ∈ B} ≠ 0} ∩ E)ᶜ) ((m3 m2).inter hE).compl
      (h2.mono fun ω hω => hω.mono fun x hx hx' => (hx hx'.2).1 hx'.1)
    rw [Measure.map_apply hψ hB, hμ, Measure.prod_apply_symm (hψ hB), lintegral_eq_zero_iff (measurable_measure_prodMk_right (hψ hB))]
    refine (ae_restrict_iff' hE).2 (h3.mono fun p hp hpE => ?_)
    have h4 : volume {u : ℝ | ((u, lb p), r p.1) ∈ B} = 0 := by
      by_contra h5; exact hp ⟨h5, hpE⟩
    refine measure_mono_null (t := (fun t : ℝ => cc (q p.1) + t) ⁻¹' {u : ℝ | ((u, lb p), r p.1) ∈ B}) subset_rfl ?_ |> fun h => Measure.absolutelyContinuous_of_le Measure.restrict_le_self h
    rw [measure_preimage_add]; exact h4
  have hlim := ((fix_limit (L := L) hγ hw hw' hF hC0 hC hac2).comp hb)
  -- the difference
  let dl : ℕ → ℝ × (Ω' × ℝ) → ℝ := fun n y => dev γ w L G F (b n) (Ψ y) - devAfter γ w L F (b n) (ψ y)
  have hdm : ∀ n, Measurable (dl n) := fun n => ((dev_meas hGm hF _).comp hΨ).sub ((devAfter_meas hF _).comp hψ)
  have hd : ∀ᵐ y ∂Λ, Tendsto (fun n => dl n y) atTop (𝓝 0) := by
    refine hΛ.ae_le ?_
    have m1 : MeasurableSet {y | Tendsto (fun n => dl n y) atTop (𝓝 0)} := measurableSet_tendsto _ hdm
    have h1 : μ {y | Tendsto (fun n => dl n y) atTop (𝓝 0)}ᶜ = 0 := by
      rw [hμ, Measure.measure_prod_null m1.compl]
      refine ae_of_all _ fun t => ?_
      have m2 : MeasurableSet {p : Ω' × ℝ | Tendsto (fun n => dl n (t, p)) atTop (𝓝 0)} := measurable_prodMk_left m1
      have h3 := ae_palm hK hq (S := ({p : Ω' × ℝ | Tendsto (fun n => dl n (t, p)) atTop (𝓝 0)}ᶜ ∩ E)ᶜ) (m2.compl.inter hE).compl
        ((hgood ∅ (ae_of_all _ fun ω => ae_of_all _ fun s => notMem_empty _)).mono fun ω hω => hω.mono fun x hx hx' => hx'.1 ?_)
      · have h4 : ∀ᵐ p ∂Θ.restrict E, Tendsto (fun n => dl n (t, p)) atTop (𝓝 0) :=
          (ae_restrict_iff' hE).2 (h3.mono fun p hp hpE => by by_contra h5; exact hp ⟨h5, hpE⟩)
        exact h4
      · refine tendsto_const_nhds.congr' ((hb.eventually ((hx hx'.2).2 t)).mono fun n hn => ?_)
        show 0 = (F (b n) (G ((pushPair f t (q ω), x), b n)) - _) - (F (b n) (recAfter γ L (lb (ω, x), r ω, b n + (cc (q ω) + t))) - _)
        rw [hn, sub_self]
    exact h1
  have hd0 : Tendsto (fun n => ∫ y, dl n y ∂Λ) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := Λ) (F := dl) (f := fun _ => 0) (fun _ => 4 * C) (fun n => (hdm n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => ?_) hd
    · simpa using h1
    · refine (norm_sub_le _ _).trans ?_
      have h1 := dev_le (L := L) (G := G) hγ hw hw' hC (b n) (Ψ y)
      have h2 := devAfter_le (L := L) hγ hw hw' hC (b n) (ψ y)
      linarith
  have hsum := hd0.add hlim
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  have i1 : Integrable (fun y => dev γ w L G F (b n) (Ψ y)) Λ :=
    Integrable.of_bound ((dev_meas hGm hF _).comp hΨ).aestronglyMeasurable (2 * C) (ae_of_all _ fun y => dev_le hγ hw hw' hC _ _)
  have i2 : Integrable (fun y => devAfter γ w L F (b n) (ψ y)) Λ :=
    Integrable.of_bound ((devAfter_meas hF _).comp hψ).aestronglyMeasurable (2 * C) (ae_of_all _ fun y => devAfter_le hγ hw hw' hC _ _)
  show ∫ y, (dev γ w L G F (b n) (Ψ y) - devAfter γ w L F (b n) (ψ y)) ∂Λ + ∫ z, devAfter γ w L F (b n) z ∂Λ.map ψ = _
  rw [integral_map hψ.aemeasurable (devAfter_meas hF _).aestronglyMeasurable, integral_sub i1 i2, sub_add_cancel, ← hΛm,
    integral_map hΨ.aemeasurable (dev_meas hGm hF _).aestronglyMeasurable]

end MoT.Num.N15
