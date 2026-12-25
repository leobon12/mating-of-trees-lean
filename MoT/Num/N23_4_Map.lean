import MoT.Num.N23_4Pieces
import MoT.Pf.S17_N17_3b
import MoT.Pf.S19_N1f
import MoT.Pf.S21_H4Def
import MoT.Pf.S21_O3

/-! # 23.4: the plane map between the two resampled curves

Both curves of the resampled pair have the law of `ξ` and the same `E`, so they identify the same pairs of times.
Hence `φ(ξ t) = ξ' t` is well defined; both curves are proper and keep Lebesgue area, so `φ` is an area preserving
homeomorphism. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.PlaneMap

open MoT.N23

/-! ## The resampled pair -/

variable {γ : ℝ} {A : Contour → ℝ → ℝ × ℝ} {Q : Measure (Contour × Contour)}

/-- The data of `E` are measurable: otherwise the conditional expectations vanish and `Q` has no mass. -/
lemma code_le (hQ : IsResample γ A Q) :
    MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) := by
  by_contra h
  have := hQ.prob
  have h1 := hQ.indep univ univ MeasurableSet.univ MeasurableSet.univ
  rw [univ_prod_univ, probReal_univ] at h1
  simp only [condExp_of_not_le h, Pi.zero_apply, mul_zero, integral_zero] at h1
  exact one_ne_zero h1

/-- Both curves of the pair have the law of `ξ`. -/
lemma marginals (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) :
    Q.map Prod.fst = Sfc.curveLaw γ ∧ Q.map Prod.snd = Sfc.curveLaw γ := by
  have := hQ.prob
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hle := code_le hQ
  have one : (Sfc.curveLaw γ)[(univ : Set Contour).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (code A) inferInstance] = fun _ => (1 : ℝ) := by
    rw [indicator_univ]
    exact condExp_const hle (1 : ℝ)
  have key : ∀ S : Set Contour, MeasurableSet S →
      ∫ c, ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (code A) inferInstance]) c ∂Sfc.curveLaw γ = (Sfc.curveLaw γ).real S := by
    intro S hS
    rw [integral_condExp hle]
    exact integral_indicator_one hS
  constructor
  · ext S hS
    have h := hQ.indep S univ hS MeasurableSet.univ
    simp only [one, mul_one] at h
    rw [key S hS, prod_univ] at h
    rw [Measure.map_apply measurable_fst hS]
    exact (measureReal_eq_measureReal_iff).1 h
  · ext S hS
    have h := hQ.indep univ S MeasurableSet.univ hS
    simp only [one, one_mul] at h
    rw [key S hS, univ_prod] at h
    rw [Measure.map_apply measurable_snd hS]
    exact (measureReal_eq_measureReal_iff).1 h

lemma ae_fst (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) {P : Contour → Prop} (h : ∀ᵐ c ∂Sfc.curveLaw γ, P c) :
    ∀ᵐ p ∂Q, P p.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by rwa [(marginals hγ hQ).1])

lemma ae_snd (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) {P : Contour → Prop} (h : ∀ᵐ c ∂Sfc.curveLaw γ, P c) :
    ∀ᵐ p ∂Q, P p.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (by rwa [(marginals hγ hQ).2])

/-- The two curves have the same data of `E`. -/
lemma ae_code (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) : ∀ᵐ p ∂Q, code A p.1 = code A p.2 := by
  have := hQ.prob
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hle := code_le hQ
  have self : ∀ S : Set Contour, MeasurableSet[MeasurableSpace.comap (code A) inferInstance] S →
      (Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance] =
        S.indicator (fun _ => (1 : ℝ)) := fun S hS =>
    condExp_of_stronglyMeasurable hle (stronglyMeasurable_const.indicator hS)
      ((integrable_const (1 : ℝ)).indicator (hle _ hS))
  have null : ∀ S : Set Contour, MeasurableSet[MeasurableSpace.comap (code A) inferInstance] S →
      Q (S ×ˢ Sᶜ) = 0 := by
    intro S hS
    have h := hQ.indep S Sᶜ (hle _ hS) (hle _ hS).compl
    rw [self S hS, self Sᶜ hS.compl] at h
    have z : ∀ c : Contour, S.indicator (fun _ => (1 : ℝ)) c * Sᶜ.indicator (fun _ => (1 : ℝ)) c = 0 := by
      intro c
      by_cases hc : c ∈ S <;> simp [hc]
    simp only [z, integral_zero] at h
    exact (measureReal_eq_zero_iff).1 h
  have each : ∀ k, ∀ᵐ p ∂Q, (code A p.1 k ↔ code A p.2 k) := by
    intro k
    have hS : MeasurableSet[MeasurableSpace.comap (code A) inferInstance] {c | code A c k} := by
      refine ⟨{f | f k}, ?_, rfl⟩
      exact measurableSet_setOfPred.2 (measurable_pi_apply k)
    have h1 := null _ hS
    have h2 := null _ hS.compl
    rw [compl_compl] at h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2] with p n1 n2
    constructor
    · intro h
      by_contra h'
      exact n1 ⟨h, h'⟩
    · intro h
      by_contra h'
      exact n2 ⟨h', h⟩
  have : Countable Side := Function.Injective.countable (f := fun i : Side => decide (i = Side.left))
    (by intro a b; cases a <;> cases b <;> simp)
  filter_upwards [ae_all_iff.2 each] with p hp
  exact funext fun k => propext (hp k)

/-- A relation of a continuous contour is closed. -/
lemma isClosed_relOf (hAc : ∀ c, Continuous (A c)) (i : Side) (c : Contour) : IsClosed (relOf A i c) := by
  set z : ℝ → ℝ := fun t => Sfc.coord i (A c t) with hz
  have zc : Continuous z := by
    cases i
    · exact continuous_fst.comp (hAc c)
    · exact continuous_snd.comp (hAc c)
  have e : relOf A i c = {p : ℝ × ℝ | z p.1 = z p.2} ∩
      ⋂ l ∈ Icc (0 : ℝ) 1, {p | z p.1 ≤ z (p.1 + l * (p.2 - p.1))} := by
    ext p
    simp only [relOf, Sfc.treeRel, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => ?_
    rw [← segment_eq_uIcc, segment_eq_image']
    simp only [smul_eq_mul]
    exact ⟨fun h l hl => h _ ⟨l, hl, rfl⟩, fun h u ⟨l, hl, hu⟩ => hu ▸ h l hl⟩
  rw [e]
  refine (isClosed_eq (zc.comp continuous_fst) (zc.comp continuous_snd)).inter (isClosed_biInter fun l _ => ?_)
  exact isClosed_le (zc.comp continuous_fst)
    (zc.comp (continuous_fst.add (continuous_const.mul (continuous_snd.sub continuous_fst))))

lemma relOf_subset (hAc : ∀ c, Continuous (A c)) {c c' : Contour} (h : code A c = code A c') (i : Side) :
    relOf A i c ⊆ relOf A i c' := by
  intro p hp
  rw [← (isClosed_relOf hAc i c').closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have box : ∀ x : ℝ, ∃ a b : ℚ, x ∈ Icc (a : ℝ) b ∧ ∀ y ∈ Icc (a : ℝ) b, dist x y < ε := by
    intro x
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
    refine ⟨a, b, ⟨ha2.le, hb1.le⟩, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  obtain ⟨a1, b1, m1, d1⟩ := box p.1
  obtain ⟨a2, b2, m2, d2⟩ := box p.2
  have hk : code A c (i, (a1, b1), (a2, b2)) := ⟨p, hp, m1, m2⟩
  rw [h] at hk
  obtain ⟨q, hq, n1, n2⟩ := hk
  refine ⟨q, hq, ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (d1 _ n1) (d2 _ n2)

lemma ae_relOf (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) (hAc : ∀ c, Continuous (A c)) :
    ∀ᵐ p ∂Q, ∀ i, relOf A i p.1 = relOf A i p.2 := by
  filter_upwards [ae_code hγ hQ] with p hp i
  exact (relOf_subset hAc hp i).antisymm (relOf_subset hAc hp.symm i)

/-! ## A curve in area time -/

lemma hit_spec {c : Contour} (ha : c.atArea) (x : ℂ) : c.η (hit c x) = x :=
  MoT.Pf.S21_O3.through_spec ha.1 ha.2.1 x

lemma eta_origin {c : Contour} (ha : c.atArea) (hc : c.centered) : c.η 0 = 0 :=
  MoT.Pf.S19_N1.eta_zero ha hc

/-- A curve in area time leaves every compact set. -/
lemma tendsto_cocompact {c : Contour} (ha : c.atArea) : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
  have h : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
    intro l hl
    rw [← coclosedCompact_eq_cocompact]
    refine (hasBasis_coclosedCompact.tendsto_right_iff).2 fun K hK => ?_
    have mem : (pt '' K)ᶜ ∈ 𝓝 pole :=
      (OnePoint.isOpen_compl_image_coe.2 hK).mem_nhds fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty x hx
    filter_upwards [hl.eventually mem] with t ht htK
    exact ht ⟨c.η t, htK, rfl⟩
  rw [cocompact_eq_atBot_atTop]
  exact Tendsto.sup (h _ ha.1.2.1) (h _ ha.1.2.2)

lemma isProperMap_curve {c : Contour} (ha : c.atArea) : IsProperMap c.η :=
  isProperMap_iff_tendsto_cocompact.2 ⟨ha.1.1, tendsto_cocompact ha⟩

/-- The time of first visit keeps Lebesgue measure: multiple points have no area. -/
lemma volume_map_eta {c : Contour} (ha : c.atArea) : volume.map c.η = (volume : Measure ℂ) := by
  have hc := ha.1.1
  have hcl : ∀ s : Set ℝ, IsClosed s → IsClosed (c.η '' s) := fun s hs => (isProperMap_curve ha).isClosedMap s hs
  have area := ha.2.2
  have overlap : ∀ a b d : ℝ, a ≤ b → b ≤ d → volume (c.interval a b ∩ c.interval b d) = 0 := by
    intro a b d hab hbd
    have hu : c.interval a b ∪ c.interval b d = c.interval a d := by
      simp only [Contour.interval, ← image_union, Icc_union_Icc_eq_Icc hab hbd]
    have h := measure_union_add_inter (μ := (volume : Measure ℂ)) (c.interval a b)
      (show MeasurableSet (c.interval b d) from (hcl _ isClosed_Icc).measurableSet)
    rw [hu, area _ _ (hab.trans hbd), area _ _ hab, area _ _ hbd,
      ← ENNReal.ofReal_add (by linarith) (by linarith)] at h
    have e : b - a + (d - b) = d - a := by ring
    rw [e] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
  set σ : ℂ → ℝ := fun z => hit c z with hσ
  have hsec : ∀ z, c.η (σ z) = z := fun z => hit_spec ha z
  have hbdd : ∀ z, BddBelow {t | c.η t = z} := by
    intro z
    have h : ∀ᶠ t in cocompact ℝ, c.η t ∈ ({z} : Set ℂ)ᶜ :=
      (tendsto_cocompact ha).eventually (isCompact_singleton.compl_mem_cocompact)
    rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot] at h
    obtain ⟨a, ha'⟩ := h.1
    exact ⟨a, fun t ht => le_of_lt (lt_of_not_ge fun hta => ha' t hta ht)⟩
  have hle : ∀ z t, σ z ≤ t ↔ z ∈ c.η '' Iic t := by
    intro z t
    constructor
    · exact fun h => ⟨σ z, h, hsec z⟩
    · rintro ⟨u, hu, hz⟩
      exact (csInf_le (hbdd z) hz).trans hu
  have σm : Measurable σ := by
    refine measurable_of_Iic fun t => ?_
    have : σ ⁻¹' Iic t = c.η '' Iic t := by
      ext z
      exact hle z t
    rw [this]
    exact (hcl _ isClosed_Iic).measurableSet
  have σmap : volume.map σ = (volume : Measure ℝ) := by
    have pre : ∀ a b : ℝ, σ ⁻¹' Ioc a b = c.interval a b \ c.η '' Iic a := by
      intro a b
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨σ z, ⟨h1.le, h2⟩, hsec z⟩, fun h => h1.not_ge ((hle z a).2 h)⟩
      · rintro ⟨⟨u, hu, hz⟩, h⟩
        exact ⟨lt_of_not_ge fun h' => h ((hle z a).1 h'), (hle z b).2 ⟨u, hu.2, hz⟩⟩
    have val : ∀ a b : ℝ, a < b → volume.map σ (Ioc a b) = ENNReal.ofReal (b - a) := by
      intro a b hab
      have null : volume (c.interval a b ∩ c.η '' Iic a) = 0 := by
        have sub : c.interval a b ∩ c.η '' Iic a ⊆ ⋃ n : ℕ, c.interval (-n) a ∩ c.interval a b := by
          rintro z ⟨h1, u, hu, hz⟩
          obtain ⟨n, hn⟩ := exists_nat_ge (-u)
          exact mem_iUnion.2 ⟨n, ⟨u, ⟨by linarith, hu⟩, hz⟩, h1⟩
        refine measure_mono_null sub (measure_iUnion_null fun n => ?_)
        by_cases h : -(n : ℝ) ≤ a
        · exact overlap _ _ _ h hab.le
        · simp [Contour.interval, Icc_eq_empty h]
      rw [Measure.map_apply σm measurableSet_Ioc, pre, measure_sdiff_null' null, area _ _ hab.le]
    refine Measure.ext_of_Ioc' _ _ (fun a b hab => ?_) (fun a b hab => ?_)
    · rw [val a b hab]
      exact ENNReal.ofReal_ne_top
    · rw [val a b hab, Real.volume_Ioc]
  calc volume.map c.η = (volume.map σ).map c.η := by rw [σmap]
    _ = volume.map (c.η ∘ σ) := Measure.map_map hc.measurable σm
    _ = volume := by
      have : c.η ∘ σ = id := funext hsec
      rw [this, Measure.map_id]

/-! ## The map -/

/-- Two curves in area time which identify the same times differ by an area preserving homeomorphism. -/
lemma homeo_of_fibres {c c' : Contour} (ha : c.atArea) (ha' : c'.atArea) (hc : c.centered) (hc' : c'.centered)
    (h : ∀ s t : ℝ, c.η s = c.η t ↔ c'.η s = c'.η t) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ t, φ (c.η t) = c'.η t) ∧ (∀ x, φ x = c'.η (hit c x)) ∧ φ 0 = 0 ∧
      volume.map φ = volume := by
  set f : ℂ → ℂ := fun x => c'.η (hit c x) with hf
  set g : ℂ → ℂ := fun x => c.η (hit c' x) with hg
  have fc : ∀ t, f (c.η t) = c'.η t := fun t => (h _ _).1 (hit_spec ha _)
  have gc : ∀ t, g (c'.η t) = c.η t := fun t => (h _ _).2 (hit_spec ha' _)
  have cont : ∀ (d d' : Contour), d.atArea → d'.atArea → ∀ F : ℂ → ℂ, (∀ t, F (d.η t) = d'.η t) → Continuous F := by
    intro d d' hd hd' F hF
    have q : IsQuotientMap d.η := (isProperMap_curve hd).isClosedMap.isQuotientMap hd.1.1 hd.2.1
    rw [q.continuous_iff, show F ∘ d.η = d'.η from funext hF]
    exact hd'.1.1
  have lf : Function.LeftInverse g f := fun x => by
    obtain ⟨t, rfl⟩ := ha.2.1 x
    rw [fc, gc]
  have rf : Function.RightInverse g f := fun x => by
    obtain ⟨t, rfl⟩ := ha'.2.1 x
    rw [gc, fc]
  have fcont : Continuous f := cont c c' ha ha' f fc
  have gcont : Continuous g := cont c' c ha' ha g gc
  refine ⟨⟨⟨f, g, lf, rf⟩, fcont, gcont⟩, fc, fun x => rfl, ?_, ?_⟩
  · change f 0 = 0
    have := fc 0
    rwa [eta_origin ha hc, eta_origin ha' hc'] at this
  · change volume.map f = volume
    have fm : Measurable f := fcont.measurable
    conv_lhs => rw [← volume_map_eta ha]
    rw [Measure.map_map fm ha.1.1.measurable, show f ∘ c.η = c'.η from funext fc]
    exact volume_map_eta ha'

/-- The plane map, from the statement on time fibres. -/
theorem map_of_fibres (hγ : γ ∈ Ioo 0 2) (hAc : ∀ c, Continuous (A c))
    (hfib : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ s t : ℝ,
      c.η s = c.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.linkRel ⟨A c, hAc c⟩ univ)
    (hQ : IsResample γ A Q) :
    ∀ᵐ p ∂Q, ∃ φ : ℂ ≃ₜ ℂ, (∀ t, φ (p.1.η t) = p.2.η t) ∧ (∀ x, φ x = p.2.η (hit p.1 x)) ∧ φ 0 = 0 ∧
      volume.map φ = volume := by
  have good := MoT.Sfc.curveLaw_good hγ
  filter_upwards [ae_fst hγ hQ good, ae_snd hγ hQ good, ae_fst hγ hQ hfib, ae_snd hγ hQ hfib,
    ae_relOf hγ hQ hAc] with p g1 g2 f1 f2 hr
  refine homeo_of_fibres g1.1 g2.1 g1.2 g2.2 fun s t => ?_
  rw [f1, f2]
  have l : ∀ I : Set ℝ, MoT.Pf.S21_H4.link ⟨A p.1, hAc p.1⟩ I = MoT.Pf.S21_H4.link ⟨A p.2, hAc p.2⟩ I := by
    intro I
    ext q
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i => ?_
    exact Set.ext_iff.1 (hr i) q
  have ch : ∀ n, MoT.Pf.S21_H4.chain ⟨A p.1, hAc p.1⟩ univ n = MoT.Pf.S21_H4.chain ⟨A p.2, hAc p.2⟩ univ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [MoT.Pf.S21_H4.chain, ih, l]
  simp only [MoT.Pf.S21_H4.linkRel, ch]

end MoT.N23.PlaneMap
