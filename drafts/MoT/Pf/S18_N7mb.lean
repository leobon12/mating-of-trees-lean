/-
The walk at a time of the curve in the clock of the quantum area is a measurable function of the sample and the time,
almost surely.

The curve is the curve in Lebesgue area time with another clock. So the walk at the time `t` is the walk of the curve in
area time at a time which depends measurably on the sample and on `t`, and in area time the walk is read by one Borel
function of the re-rooted curve.
-/
import MoT.Pf.S17_N17_3
import MoT.SfcTest
import IGBlueprint.Lib.N27_5SitesBorel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N7m

section

attribute [-instance] curveTopology

theorem measurable_ofRaw : Measurable (Curve.ofRaw : RawCurve → Curve) := by
  let _ := IGBlueprint.Lib.CurveBorel.sphMetric
  exact IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable

end

/-- A full set can be chosen measurable. -/
theorem exists_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ x ∈ G, p x) ∧ ∀ᵐ x ∂P, x ∈ G := by
  obtain ⟨t, ht, htm, htz⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨tᶜ, htm.compl, fun x hx => ?_, measure_eq_zero_iff_ae_notMem.1 htz⟩
  by_contra h'
  exact hx (ht h')

theorem measurable_contour {Z : Type*} [MeasurableSpace Z] (c : Z → Contour) (hc : ∀ z, Continuous (c z).η)
    (hm : ∀ r, Measurable fun z => (c z).η r) : Measurable c := by
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk (measurable_pi_iff.2 hm) ?_
  have e : (fun z => decide (Continuous (c z).η)) = fun _ => true := by
    funext z
    exact decide_eq_true (hc z)
  change Measurable fun z => decide (Continuous (c z).η)
  rw [e]
  exact measurable_const

/-- A path which is continuous in time and measurable in the parameter is jointly measurable. -/
theorem measurable_path {Z : Type*} [MeasurableSpace Z] (η : Z → ℝ → ℂ) (hc : ∀ z, Continuous (η z))
    (hm : ∀ r, Measurable fun z => η z r) : Measurable fun p : Z × ℝ => η p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (r : ℝ) (z : Z) => η z r) hc hm
  exact h.comp measurable_swap

/-- The visited set up to rational times is measurable jointly with the parameter. -/
theorem measurableSet_visit {Z : Type*} [MeasurableSpace Z] (η : Z → ℝ → ℂ) (hc : ∀ z, Continuous (η z))
    (hm : ∀ r, Measurable fun z => η z r) (a b : ℚ) :
    MeasurableSet {p : Z × ℂ | p.2 ∈ η p.1 '' Icc (a : ℝ) b} := by
  set T : Set ℚ := {r | a ≤ r ∧ r ≤ b}
  have hT : closure (((↑) : ℚ → ℝ) '' T) = Icc (a : ℝ) b := by
    refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    · intro s hs
      rcases lt_trichotomy (a : ℝ) b with h | h | h
      · have hsub : Ioo (a : ℝ) b ⊆ closure (((↑) : ℚ → ℝ) '' T) := by
          refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_mono ?_)
          rintro _ ⟨h1, r, rfl⟩
          exact ⟨r, ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩, rfl⟩
        have h2 := closure_minimal hsub isClosed_closure
        rw [closure_Ioo h.ne] at h2
        exact h2 hs
      · have : s = a := le_antisymm (h ▸ hs.2) hs.1
        refine subset_closure ⟨a, ⟨le_rfl, ?_⟩, this.symm⟩
        exact_mod_cast h.le
      · exact absurd (hs.1.trans hs.2) (not_le.2 h)
  have e : {p : Z × ℂ | p.2 ∈ η p.1 '' Icc (a : ℝ) b} =
      ⋂ n : ℕ, ⋃ r ∈ T, {p : Z × ℂ | dist p.2 (η p.1 (r : ℝ)) < 1 / (n + 1)} := by
    ext ⟨z, w⟩
    have himg : η z '' Icc (a : ℝ) b = closure (η z '' (((↑) : ℚ → ℝ) '' T)) := by
      rw [← hT]
      exact image_closure_of_isCompact (hT ▸ isCompact_Icc) (hc z).continuousOn
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [himg, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hd⟩ := h _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
      exact ⟨r, hr, hd⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨r, hr, hd⟩ := h n
      exact ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hd.trans hn⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion (to_countable T) fun r _ => ?_
  exact measurableSet_lt (measurable_snd.dist ((hm _).comp measurable_fst)) measurable_const

/-- The inverse of an increasing bijection of the line, read on rational times. -/
def invRat (f : ℚ → ℝ) (t : ℝ) : ℝ := (⨅ q : ℚ, if t ≤ f q then ((q : ℝ) : EReal) else ⊤).toReal

theorem invRat_eq (τ : ℝ ≃o ℝ) (f : ℚ → ℝ) (hf : ∀ q : ℚ, f q = τ q) (t : ℝ) : invRat f t = τ.symm t := by
  have h : (⨅ q : ℚ, if t ≤ f q then ((q : ℝ) : EReal) else ⊤) = ((τ.symm t : ℝ) : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hy
      have hq : t ≤ f q := by
        rw [hf]
        exact τ.symm_apply_le.1 (EReal.coe_lt_coe_iff.1 h1).le
      exact (iInf_le_of_le q (by rw [if_pos hq])).trans h2.le
    · split_ifs with hq
      · rw [hf] at hq
        exact EReal.coe_le_coe_iff.2 (τ.symm_apply_le.2 hq)
      · exact le_top
  rw [invRat, h, EReal.toReal_coe]

theorem measurable_invRat {Z : Type*} [MeasurableSpace Z] (f : Z → ℚ → ℝ) (hf : ∀ q, Measurable fun z => f z q) :
    Measurable fun p : Z × ℝ => invRat (f p.1) p.2 := by
  refine Measurable.ereal_toReal (Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le measurable_snd ((hf q).comp measurable_fst)

/-- In area time the walk is read from the re-rooted curve. -/
theorem walk_area (k : ℝ) {c : Contour} (h : c.areaTime) (t : ℝ) (i : Side) :
    walk k c t i = Curve.ofRaw (IGBlueprint.Lib.N27_5.translatedRep
      (i.select (rootWalks k (reroot c t)).1 (rootWalks k (reroot c t)).2, c.η t)) := by
  have h' : clocked volume (reroot c t) = reroot c t := clocked_self (μ := volume) (areaTime_reroot h t)
  simp only [walk, h']
  exact IGBlueprint.Lib.N27_5.map_translate_eq _ _

/-- **The walk is a measurable function of the sample and the time**, up to a null set of samples. -/
theorem exists_walkMap {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (i : Side) :
    ∃ W : Ω × ℝ → Curve, Measurable W ∧
      ∀ᵐ x ∂P, ∀ t, walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t i = W (x, t) := by
  have hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ) := (MoT.Anc.anc_3_1 hγ).2.2.1 deletedPlane
  obtain ⟨κ, hκ, hκe⟩ := MoT.Pf.S17_N17_3b.sfinite hm
  have hh : AEMeasurable h P := hC.field.1
  have hξ : AEMeasurable ξ P := hC.curve.1
  set h₁ := hh.mk h with hh₁
  set ξ₁ := hξ.mk ξ with hξ₁
  have hgood : ∀ᵐ x ∂P, (h x = h₁ x ∧ ξ x = ξ₁ x) ∧ (Continuous (ξ x).η ∧ (ξ x).areaTime) ∧
      (let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ) := by
    have hc : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered := by
      refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ c.centered) hξ ?_
      rw [hC.curve.2]
      exact curveLaw_good hγ
    filter_upwards [hh.ae_eq_mk, hξ.ae_eq_mk, hc, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, ⟨h3.1.1.1, h3.1.2.2⟩, h4⟩
  obtain ⟨G, hGm, hG, hG1⟩ := exists_good hgood
  set η : G → ℝ → ℂ := fun z => (ξ₁ z.1).η with hη
  have hηc : ∀ z, Continuous (η z) := fun z => by
    change Continuous (ξ₁ z.1).η
    rw [← (hG z.1 z.2).1.2]
    exact (hG z.1 z.2).2.1.1
  have hηm : ∀ r, Measurable fun z => η z r := fun r => by
    have h1 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
    have h2 : Measurable fun c : Contour => c.η r := (measurable_pi_apply r).comp (measurable_fst.comp h1)
    exact h2.comp (hξ.measurable_mk.comp measurable_subtype_coe)
  have hηA : ∀ z : G, (⟨η z⟩ : Contour).areaTime := fun z => by
    change (ξ₁ z.1).areaTime
    rw [← (hG z.1 z.2).1.2]
    exact (hG z.1 z.2).2.1.2
  -- the clock of the quantum area at rational times
  set c : G → ℚ → ℝ := fun z q => clock (planeArea γ (h₁ z.1)) ⟨η z⟩ q with hc
  have hmass : ∀ a b : ℚ, Measurable fun z : G => (planeArea γ (h₁ z.1) (η z '' Icc (a : ℝ) b)).toReal := by
    intro a b
    have hz : Measurable fun z : G => h₁ z.1 := hh.measurable_mk.comp measurable_subtype_coe
    have e : ∀ z : G, planeArea γ (h₁ z.1) = (κ.comap (fun z : G => h₁ z.1) hz) z := fun z => (hκe _).symm
    simp only [e]
    exact (Kernel.measurable_kernel_prodMk_left (measurableSet_visit η hηc hηm a b)).ennreal_toReal
  have hcm : ∀ q, Measurable fun z => c z q := fun q => by
    simp only [hc, clock, MoT.Sfc.clock]
    by_cases hq : (0 : ℝ) ≤ q
    · simp only [if_pos hq]
      have := hmass 0 q
      rw [Rat.cast_zero] at this
      exact this
    · simp only [if_neg hq]
      have := hmass q 0
      rw [Rat.cast_zero] at this
      exact this.neg
  set s : G × ℝ → ℝ := fun p => invRat (c p.1) p.2 with hs
  have hsm : Measurable s := measurable_invRat c hcm
  -- the re-rooted curve
  have hpath : Measurable fun p : G × ℝ => η p.1 p.2 := measurable_path η hηc hηm
  have hηs : Measurable fun p : G × ℝ => η p.1 (s p) := hpath.comp (measurable_fst.prodMk hsm)
  have hR : Measurable fun p : G × ℝ => reroot ⟨η p.1⟩ (s p) := by
    refine measurable_contour _ (fun p => ?_) fun r => ?_
    · exact ((hηc p.1).comp (continuous_const.add continuous_id)).sub continuous_const
    · exact (hpath.comp (measurable_fst.prodMk (hsm.add_const r))).sub hηs
  set Ws : G × ℝ → Curve := fun p => Curve.ofRaw (IGBlueprint.Lib.N27_5.translatedRep
    (i.select (rootWalks (γ ^ 2) (reroot ⟨η p.1⟩ (s p))).1 (rootWalks (γ ^ 2) (reroot ⟨η p.1⟩ (s p))).2,
      η p.1 (s p))) with hWs
  have hWsm : Measurable Ws := by
    have h0 := (rootWalks_spec (flowing_sq hγ)).1.comp hR
    have h1 : Measurable fun p : G × ℝ =>
        i.select (rootWalks (γ ^ 2) (reroot ⟨η p.1⟩ (s p))).1 (rootWalks (γ ^ 2) (reroot ⟨η p.1⟩ (s p))).2 := by
      cases i
      exacts [h0.fst, h0.snd]
    exact measurable_ofRaw.comp (IGBlueprint.Lib.N27_5.measurable_translatedRep.comp (h1.prodMk hηs))
  set W : Ω × ℝ → Curve := fun p =>
    if hp : p.1 ∈ G then Ws (⟨p.1, hp⟩, p.2) else Curve.ofRaw (ContinuousMap.const _ pole) with hW
  have hWm : Measurable W := by
    refine Measurable.dite (s := {p : Ω × ℝ | p.1 ∈ G})
      (f := fun p => Ws (⟨p.1.1, p.2⟩, p.1.2)) (g := fun _ => Curve.ofRaw (ContinuousMap.const _ pole)) ?_
      measurable_const (measurable_fst hGm)
    exact hWsm.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  refine ⟨W, hWm, hG1.mono fun x hx t => ?_⟩
  obtain ⟨⟨e1, e2⟩, -, hq⟩ := hG x hx
  obtain ⟨-, -, -, -, -, τ, hτ, -, hξτ⟩ := hq
  set z : G := ⟨x, hx⟩
  have hηx : (⟨η z⟩ : Contour) = ξ x := by
    change (⟨(ξ₁ x).η⟩ : Contour) = ξ x
    rw [← e2]
  have hcτ : ∀ q : ℚ, c z q = τ q := fun q => by
    change clock (planeArea γ (h₁ x)) ⟨η z⟩ q = τ q
    rw [hτ, ← e1, hηx]
  have hst : s (z, t) = τ.symm t := invRat_eq τ (c z) hcτ t
  have hq : quantumCurve γ (h x) (ξ x) = retime (ξ x) τ.symm := by
    have h1 : (ξ x).η = (quantumCurve γ (h x) (ξ x)).η ∘ τ := congrArg Contour.η hξτ
    have h2 : (retime (ξ x) τ.symm).η = (quantumCurve γ (h x) (ξ x)).η := by
      change (ξ x).η ∘ τ.symm = _
      rw [h1]
      funext r
      simp
    exact (congrArg Contour.mk h2).symm
  have hA : (ξ x).areaTime := (hG x hx).2.1.2
  have hWx : W (x, t) = Ws (z, t) := dif_pos hx
  rw [hWx, hq, walk_retime (γ ^ 2) hA τ.symm t i, walk_area (γ ^ 2) hA, hWs]
  simp only [hst, hηx]
  have : η z (τ.symm t) = (ξ x).η (τ.symm t) := congrFun (congrArg Contour.η hηx) _
  rw [this]

end MoT.Pf.S18_N7m
