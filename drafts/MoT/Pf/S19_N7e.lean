import MoT.Pf.S19_N7d
import MoT.Pf.S17_N17_2b
import MoT.Pf.S17_N17_3

/-!
# 19.N19.7, fifth part: the two colours have the same variance

The walks of the reversed curve, from the time `-t`, are the walks of the curve from the time `t` with the colours
exchanged. At the time `0` this is 17.N17.2. The law of the curve is unchanged when it is re-anchored at a fixed point, so
it holds at the first visit of almost every point of any given measure, hence at almost every quantum time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Pf.S19_N6
open IGBlueprint.Lib.N32_3Fin (Gd cur meas_cur)
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {γ : ℝ}

/-! ### A measurable first visit -/

/-- The curve re-anchored at the time `p.2`, measurably in the curve and the time. -/
def anchor (p : Contour × ℝ) : Contour := ⟨fun u => cur (p.2 + u) p.1 - cur p.2 p.1⟩

theorem continuous_cur (c : Contour) : Continuous fun t => cur t c := by
  by_cases hc : c ∈ Gd
  · simpa only [cur, ite_eq_left hc] using hc.1.1
  · simpa only [cur, ite_eq_right hc] using continuous_const

theorem measurable_anchor : Measurable anchor := by
  have hc : ∀ f : Contour × ℝ → ℝ, Measurable f → Measurable fun p : Contour × ℝ => cur (f p) p.1 :=
    fun f hf => meas_cur.comp (hf.prodMk measurable_fst)
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun u => (hc _ (measurable_snd.add_const u)).sub (hc _ measurable_snd)) ?_
  have e : ∀ p : Contour × ℝ, Continuous (anchor p).η := fun p =>
    ((continuous_cur p.1).comp (continuous_const.add continuous_id)).sub continuous_const
  simp only [e, decide_true]
  exact measurable_const

theorem anchor_eq {c : Contour} (hc : c ∈ Gd) (s : ℝ) : anchor (c, s) = reroot c s := by
  have e : ∀ t, cur t c = c.η t := fun t => ite_eq_left hc
  show (⟨_⟩ : Contour) = ⟨_⟩
  congr 1
  funext u
  simp only [e]

/-- The curve comes near `z` between `-n` and `q`, for one `n`. -/
def Near (p : Contour × ℂ) (q : ℚ) : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, ∃ s : ℚ, -(n : ℚ) ≤ s ∧ s ≤ q ∧ dist (cur (s : ℝ) p.1) p.2 < 1 / (m + 1)

def firstVisit (p : Contour × ℂ) : ℝ := (⨅ q : ℚ, if Near p q then (((q : ℝ)) : EReal) else ⊤).toReal

theorem measurable_firstVisit : Measurable firstVisit := by
  have hn : ∀ q : ℚ, MeasurableSet {p : Contour × ℂ | Near p q} := by
    intro q
    have e : {p : Contour × ℂ | Near p q} = ⋃ n : ℕ, ⋂ m : ℕ, ⋃ s : ℚ,
        {p : Contour × ℂ | -(n : ℚ) ≤ s ∧ s ≤ q ∧ dist (cur (s : ℝ) p.1) p.2 < 1 / (m + 1)} := by
      ext p
      simp only [Near, mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun s => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
    have hm : Measurable fun p : Contour × ℂ => cur (s : ℝ) p.1 :=
      meas_cur.comp (measurable_const.prodMk measurable_fst)
    exact measurableSet_lt (hm.dist measurable_snd) measurable_const
  exact measurable_ereal_toReal.comp
    (Measurable.iInf fun q => Measurable.ite (hn q) measurable_const measurable_const)

theorem firstVisit_eq {c : Contour} (hG : c ∈ Gd) (hc : c.atArea) (z : ℂ) : firstVisit (c, z) = c.through z := by
  have e : ∀ t, cur t c = c.η t := fun t => ite_eq_left hG
  have hcont : Continuous c.η := hc.1.1
  have hne : (c.η ⁻¹' {z}).Nonempty := by
    obtain ⟨s, hs⟩ := hc.2.1 z
    exact ⟨s, hs⟩
  have hbdd : BddBelow (c.η ⁻¹' {z}) := by
    have hev : ∀ᶠ s in atBot, c.η s ≠ z := by
      have hU : {q : OnePoint ℂ | q ≠ pt z} ∈ 𝓝 pole :=
        isOpen_ne.mem_nhds (OnePoint.infty_ne_coe z)
      refine Filter.Eventually.mono (hc.1.2.1 hU) fun s hs h => hs ?_
      show pt (c.η s) = pt z
      rw [h]
    obtain ⟨a, ha⟩ := eventually_atBot.1 hev
    exact ⟨a, fun s hs => not_lt.1 fun h => ha s h.le hs⟩
  set s0 := c.through z with hs0
  have hmem : c.η s0 = z :=
    (IsClosed.csInf_mem (isClosed_singleton.preimage hcont) hne hbdd : sInf (c.η ⁻¹' {z}) ∈ c.η ⁻¹' {z})
  have hmin : ∀ s, c.η s = z → s0 ≤ s := fun s hs => csInf_le hbdd hs
  have hnear : ∀ q : ℚ, Near (c, z) q ↔ s0 ≤ q := by
    intro q
    constructor
    · rintro ⟨n, hn⟩
      have hcl : z ∈ closure (c.η '' Icc (-(n : ℝ)) q) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, h1, h2, h3⟩ := hn m
        refine ⟨c.η s, ⟨s, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, rfl⟩, ?_⟩
        rw [dist_comm, ← e]
        exact h3.trans hm
      rw [(isCompact_Icc.image hcont).isClosed.closure_eq] at hcl
      obtain ⟨s, hs, hsz⟩ := hcl
      exact (hmin s hsz).trans hs.2
    · intro hq
      obtain ⟨n, hn⟩ := exists_nat_gt (-s0)
      refine ⟨n, fun m => ?_⟩
      have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hcont s0 _ hm
      obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show max (-(n : ℝ)) (s0 - δ) < s0 from
        max_lt (by linarith) (by linarith))
      refine ⟨s, ?_, ?_, ?_⟩
      · have := (le_max_left (-(n : ℝ)) (s0 - δ)).trans h1.le
        exact_mod_cast this
      · exact_mod_cast h2.le.trans hq
      · show dist (cur (s : ℝ) c) z < _
        rw [e, ← hmem]
        refine hδ' _ ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 h2)]
        have := (le_max_right (-(n : ℝ)) (s0 - δ)).trans_lt h1
        linarith
  have hinf : (⨅ q : ℚ, if Near (c, z) q then (((q : ℝ)) : EReal) else ⊤) = (s0 : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hy
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ((hnear q).2 (by exact_mod_cast h1.le))]
      exact h2.le
    · split_ifs with h
      · exact_mod_cast (hnear q).1 h
      · exact le_top
  unfold firstVisit
  rw [hinf, EReal.toReal_coe]

/-! ### Reversal of the walks -/

/-- The walks from the origin of the reversed curve are those of the curve, the colours exchanged. -/
def RevAt (γ : ℝ) (c : Contour) : Prop :=
  rootWalks (γ ^ 2) (retime c fun t => -t) = ((rootWalks (γ ^ 2) c).2, (rootWalks (γ ^ 2) c).1)

theorem ae_good_curve (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c ∈ Gd ∧ c.atArea ∧ c.η 0 = 0 := by
  have h1 : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  filter_upwards [h1, curveLaw_good hγ] with c hc hc' using ⟨hc.1.1, hc'.1, hc.1.2.1⟩

/-- Reversal holds at the first visit of almost every point of a given measure. -/
theorem ae_revAt (hγ : γ ∈ Ioo 0 2) (μ : Measure ℂ) [SFinite μ] (E : Set Contour) (hE : MeasurableSet E)
    (hconull : ∀ᵐ c ∂curveLaw γ, c ∈ E) [SFinite (curveLaw γ)] :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ z ∂μ, anchor (c, firstVisit (c, z)) ∈ E := by
  have hA : MeasurableSet {p : Contour × ℂ | anchor (p.1, firstVisit p) ∈ E} :=
    (measurable_anchor.comp (measurable_fst.prodMk measurable_firstVisit)) hE
  refine (Measure.ae_ae_comm (p := fun c z => anchor (c, firstVisit (c, z)) ∈ E) hA).2
    (Eventually.of_forall fun z => ?_)
  have hm := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have h1 : ∀ᵐ c ∂(curveLaw γ).map (fun c => reroot c (c.through z)), c ∈ E := by
    rw [hm.2]
    exact hconull
  filter_upwards [ae_of_ae_map hm.1 h1, ae_good_curve hγ] with c hc hg
  rw [firstVisit_eq hg.1 hg.2.1, anchor_eq hg.1]
  exact hc

theorem walk_area (k : ℝ) {c : Contour} (h : c.areaTime) (s : ℝ) (i : Side) :
    walk k c s i = (i.select (rootWalks k (reroot c s)).1 (rootWalks k (reroot c s)).2).map (translate (c.η s)) := by
  unfold walk
  rw [clocked_self (μ := volume) (areaTime_reroot h s)]

/-- Reversal at the area time `τ.symm t` gives it at the time `t` of the curve reparametrized. -/
theorem walk_rev {c : Contour} (hc : c.areaTime) (τ : ℝ ≃o ℝ) (t : ℝ) (hid : RevAt γ (reroot c (τ.symm t)))
    (i : Side) : walk (γ ^ 2) (retime (retime c τ.symm) fun s => -s) (-t) i
      = walk (γ ^ 2) (retime c τ.symm) t i.opp := by
  set ρ : Contour := retime c fun s => -s with hρ
  have hρa : ρ.areaTime := by
    intro a b hab
    have e : ρ.interval a b = c.interval (-b) (-a) := by
      show (c.η ∘ fun t => -t) '' Icc a b = c.η '' Icc (-b) (-a)
      rw [image_comp, image_neg_eq_neg, neg_Icc]
    rw [e, hc _ _ (neg_le_neg hab)]
    congr 1; ring
  let σ : ℝ ≃o ℝ :=
    { toFun := fun x => -τ.symm (-x)
      invFun := fun y => -τ (-y)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_rel_iff' := by
        intro a b
        show -τ.symm (-a) ≤ -τ.symm (-b) ↔ a ≤ b
        rw [neg_le_neg_iff, τ.symm.le_iff_le, neg_le_neg_iff] }
  have e1 : (retime (retime c τ.symm) fun s => -s) = retime ρ σ := by
    show (⟨_⟩ : Contour) = ⟨_⟩
    congr 1
    funext u
    show c.η (τ.symm (-u)) = c.η (- - τ.symm (-u))
    rw [neg_neg]
  have hσ : σ (-t) = -τ.symm t := by
    show -τ.symm (- -t) = _
    rw [neg_neg]
  have e2 : reroot ρ (-τ.symm t) = retime (reroot c (τ.symm t)) fun s => -s := by
    show (⟨_⟩ : Contour) = ⟨_⟩
    congr 1
    funext u
    show c.η (-(-τ.symm t + u)) - c.η (- -τ.symm t) = c.η (τ.symm t + -u) - c.η (τ.symm t)
    rw [neg_neg, neg_add, neg_neg]
  have e3 : ρ.η (-τ.symm t) = c.η (τ.symm t) := by
    show c.η (- -τ.symm t) = _
    rw [neg_neg]
  rw [e1, walk_retime (γ ^ 2) hρa σ, hσ, walk_retime (γ ^ 2) hc τ.symm, walk_area _ hρa, walk_area _ hc, e2, e3,
    hid]
  cases i <;> rfl

/-- At almost every quantum time the increments of the reversed curve are those of the curve, exchanged. -/
theorem ae_Dx_rev (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ (P0 γ) Prod.fst Prod.snd) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ᵐ c ∂curveLaw γ, ∀ᵐ t : ℝ,
      Dx γ Prod.fst (fun y => retime y.2 fun s => -s) 0 (-t) (h, c) = (Dx γ Prod.fst Prod.snd 0 t (h, c)).swap := by
  have := hC.prob
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hcurve : IsProbabilityMeasure (curveLaw γ) :=
    hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hrev : ∀ᵐ c ∂curveLaw γ, RevAt γ c := MoT.Pf.S17_N17_2b.walks_reverse γ hγ
  set N := toMeasurable (curveLaw γ) {c | ¬RevAt γ c} with hN
  have hN0 : curveLaw γ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hrev
  have hE : ∀ c ∈ Nᶜ, RevAt γ c := fun c hc => by
    by_contra h
    exact hc (subset_toMeasurable _ _ h)
  have hconull : ∀ᵐ c ∂curveLaw γ, c ∈ Nᶜ := by
    refine ae_iff.2 ?_
    simpa using hN0
  have hfacts := (MoT.Pf.S17_N17_3.quantum_clock γ hγ (P0 γ) Prod.fst Prod.snd hC).and
    (MoT.Pf.S17_N17_3.n17_3_area γ hγ (P0 γ) Prod.fst Prod.snd hC)
  filter_upwards [Measure.ae_ae_of_ae_prod hfacts] with h hh
  obtain ⟨c₀, hc₀⟩ := hh.exists
  have hsf : SFinite (planeArea γ h) := by
    have e := hc₀.2.1
    rw [e]
    infer_instance
  filter_upwards [hh, ae_revAt hγ (planeArea γ h) Nᶜ (measurableSet_toMeasurable _ _).compl hconull,
    ae_good_curve hγ, hrev] with c hc hat hg h0
  obtain ⟨⟨-, hpr, -, -, -, τ, hτ, hτ0, hcη⟩, harea, -, hmult, -⟩ := hc
  set η := quantumCurve γ h c with hη
  have hηc : η = retime c τ.symm := by
    conv_rhs => rw [hcη]
    show η = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    have : (η.η ∘ τ) ∘ τ.symm = η.η := funext fun s => congrArg η.η (τ.apply_symm_apply s)
    rw [this]
  have hηm : AEMeasurable η.η volume := hpr.1.aemeasurable
  rw [harea] at hat hmult
  have h1 : ∀ᵐ t : ℝ, anchor (c, firstVisit (c, η.η t)) ∈ Nᶜ := ae_of_ae_map hηm hat
  have h2 : ∀ᵐ t : ℝ, ¬(η.η ⁻¹' {η.η t}).Nontrivial := by
    have := measure_eq_zero_iff_ae_notMem.1 hmult
    exact ae_of_ae_map hηm this
  filter_upwards [h1, h2] with t ht1 ht2
  have hthr : c.through (η.η t) = τ.symm t := by
    have hcs : ∀ s, c.η s = η.η (τ s) := fun s => congrArg (fun d : Contour => d.η s) hcη
    have hset : c.η ⁻¹' {η.η t} = {τ.symm t} := by
      ext s
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, hcs]
      constructor
      · intro hs
        have : τ s = t := by
          by_contra hne
          exact ht2 ⟨τ s, hs, t, rfl, hne⟩
        rw [← this, τ.symm_apply_apply]
      · rintro rfl
        rw [τ.apply_symm_apply]
    unfold Contour.through
    rw [hset, csInf_singleton]
  rw [firstVisit_eq hg.1 hg.2.1, hthr, anchor_eq hg.1] at ht1
  have hrt := walk_rev hg.2.1.2.2 τ t (hE _ ht1)
  have hr0 := walk_rev hg.2.1.2.2 τ 0 (by
    have e0 : τ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, hτ0]
    have e1 : reroot c (τ.symm 0) = c := by
      rw [e0]
      have hc0 : c.η 0 = 0 := hg.2.2
      show (⟨_⟩ : Contour) = ⟨c.η⟩
      congr 1
      funext u
      rw [zero_add, hc0, sub_zero]
    rw [e1]
    exact h0)
  rw [← hηc] at hrt hr0
  have e : quantumCurve γ h (retime c fun s => -s) = retime η fun s => -s := clocked_rev _ _ τ hτ hτ0
  have key : ∀ i, increment γ h (retime η fun s => -s) i 0 (-t) = increment γ h η i.opp 0 t := by
    intro i
    unfold increment
    rw [neg_zero] at hr0
    rw [hrt i, hr0 i]
  show D γ h (quantumCurve γ h (retime c fun s => -s)) 0 (-t) = (D γ h η 0 t).swap
  rw [e]
  exact Prod.ext (key .left) (key .right)

/-- The two colours have the same variance, in the canonical setting. -/
theorem var_eq (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ (P0 γ) Prod.fst Prod.snd) :
    ∫ x, (Dx γ Prod.fst Prod.snd 0 1 x).1 ^ 2 ∂P0 γ = ∫ x, (Dx γ Prod.fst Prod.snd 0 1 x).2 ^ 2 ∂P0 γ := by
  have hC' := coupled_rev hγ hC
  obtain ⟨Y, -, -, -, -, -, -, -, -, Yc, Yz, Ym, Yv, Yinc, -⟩ :=
    n19_6 (P0 γ) (Dx γ Prod.fst Prod.snd) (statIncr hγ hC)
  obtain ⟨Z, -, -, -, -, -, -, -, -, Zc, -, Zm, Zv, -⟩ :=
    n19_6 (P0 γ) (Dx γ Prod.fst fun y => retime y.2 fun s => -s) (statIncr hγ hC')
  have := hC.prob
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hcurve : IsProbabilityMeasure (curveLaw γ) :=
    hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hZY : ∀ᵐ x ∂P0 γ, Z 1 x = (Y (-1) x).swap := by
    have it : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ᵐ c ∂curveLaw γ, Z 1 (h, c) = (Y (-1) (h, c)).swap := by
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_ae_eq hγ hC Y Yc Ym Yv),
        Measure.ae_ae_of_ae_prod (ae_ae_eq hγ hC' Z Zc Zm Zv), ae_Dx_rev hγ hC] with h a1 a2 a3
      filter_upwards [a1, a2, a3] with c h1 h2 h3
      have h2' := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h2
      have e : (fun t => Z (-t) (h, c)) = fun t => (Y t (h, c)).swap := by
        refine (Continuous.ae_eq_iff_eq volume ((Zc (h, c)).comp continuous_neg)
          (continuous_swap.comp (Yc (h, c)))).1 ?_
        filter_upwards [h1, h2', h3] with t a b d
        show Z (-t) (h, c) = (Y t (h, c)).swap
        rw [b, d, a]
      have := congrFun e (-1)
      simpa only [neg_neg] using this
    have mZ := (Zm 1).ae_eq_mk
    have mY := (Ym (-1)).ae_eq_mk
    have hs : MeasurableSet {x | (Zm 1).mk (Z 1) x = ((Ym (-1)).mk (Y (-1)) x).swap} :=
      measurableSet_eq_fun (Zm 1).measurable_mk (measurable_swap.comp (Ym (-1)).measurable_mk)
    have hm : ∀ᵐ x ∂P0 γ, (Zm 1).mk (Z 1) x = ((Ym (-1)).mk (Y (-1)) x).swap := by
      refine (Measure.ae_prod_iff_ae_ae hs).2 ?_
      filter_upwards [it, Measure.ae_ae_of_ae_prod mZ, Measure.ae_ae_of_ae_prod mY] with h a1 a2 a3
      filter_upwards [a1, a2, a3] with c h1 h2 h3
      rw [← h2, ← h3, h1]
    filter_upwards [hm, mZ, mY] with x h1 h2 h3
    rw [h2, h3, h1]
  have h1 := (identDistrib_Dx hγ hC' hC (s := 0) (t := 1) (s' := 0) (t' := 1) zero_le_one rfl).comp
    (u := fun p : ℝ × ℝ => p.1 ^ 2) (by fun_prop)
  have h2 := (identDistrib_Dx hγ hC hC (s := -1) (t := 0) (s' := 0) (t' := 1) (by norm_num) (by norm_num)).comp
    (u := fun p : ℝ × ℝ => p.2 ^ 2) (by fun_prop)
  have i1 := h1.integral_eq
  have i2 := h2.integral_eq
  simp only [Function.comp_apply] at i1 i2
  rw [← i1, ← i2]
  refine integral_congr_ae ?_
  filter_upwards [hZY, Zv 1, Yinc (-1) 0] with x a b c
  rw [← b, a, c, Yz x, zero_sub, Prod.fst_swap, Prod.snd_neg, neg_sq]

end MoT.Pf.S19_N7
