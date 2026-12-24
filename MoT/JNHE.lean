import MoT.S17BSB
import MoT.S19BRBC
import MoT.S19BRBD

/-!
# 19.N19.7, the scaling of the increments

`n19_7_scale`, from Lemma 18.1 and the change of the field by a constant (17.N17.7, `S17BS.n17_7`): with `e^{γb} = c²` the pair of increments of
the new coupling over `[0, c²]` is `c` times that of the old one over `[0, 1]`; and the law of the increments is the same for all couplings, since
they are one function of the field and the curve, which is almost surely measurable (Lemma 18.1).

Nothing of Theorem 19.3, of Lemma 19.2 or of 1.9, 1.10 is used. `prefixLen`, `diffLen` are copied from `Pf/S19_N7c.lean`, which imports
the file with 1.10.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc MoT.S19BRB MoT.S26TRA IGBlueprint.Lib

/-- The length of `[0, m]`, in a form which is Borel in the measure and in `m`. -/
def prefixLen (ν : Measure ℝ) (m : ℝ) : ℝ≥0∞ := ⨅ q : ℚ, if m < q then ν (Icc 0 (q : ℝ)) else ⊤

theorem measurable_prefixLen : Measurable fun p : Measure ℝ × ℝ => prefixLen p.1 p.2 :=
  Measurable.iInf fun _ => Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    ((Measure.measurable_coe measurableSet_Icc).comp measurable_fst) measurable_const

theorem prefixLen_eq {ν : Measure ℝ} {m : ℝ} (hfin : ∀ b < (1 : ℝ), ν (Iic b) < ⊤) (hm : m < 1) :
    prefixLen ν m = ν (Icc 0 m) := by
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · obtain ⟨u, hu, humem, hlim⟩ := exists_seq_strictAnti_tendsto' hm
    have hI : ⋂ n, Icc (0 : ℝ) (u n) = Icc 0 m := by
      ext y
      simp only [mem_iInter, mem_Icc]
      exact ⟨fun hy => ⟨(hy 0).1, ge_of_tendsto' hlim fun n => (hy n).2⟩,
        fun hy n => ⟨hy.1, hy.2.trans (humem n).1.le⟩⟩
    have ht := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => Icc (0 : ℝ) (u n))
      (fun _ => measurableSet_Icc.nullMeasurableSet) (fun a b hab => Icc_subset_Icc_right (hu.antitone hab))
      ⟨0, ((measure_mono Icc_subset_Iic_self).trans_lt (hfin _ (humem 0).2)).ne⟩
    rw [hI] at ht
    refine ge_of_tendsto' ht fun n => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (humem n).1
    refine iInf_le_of_le q ?_
    rw [ite_eq_left hq1]
    exact measure_mono (Icc_subset_Icc_right hq2.le)
  · split_ifs with hq
    · exact measure_mono (Icc_subset_Icc_right hq.le)
    · exact le_top

/-- (19.1) as a Borel function of the two walks and their lengths. -/
def diffLen (p : (Curve × Measure ℝ) × (Curve × Measure ℝ)) : ℝ :=
  (prefixLen p.1.2 (p.1.1.merger p.2.1).1).toReal - (prefixLen p.2.2 (p.1.1.merger p.2.1).2).toReal

theorem measurable_diffAt : Measurable fun q : (Measure ℝ × Measure ℝ) × (ℝ × ℝ) =>
    (prefixLen q.1.1 q.2.1).toReal - (prefixLen q.1.2 q.2.2).toReal := by
  have a : Measurable fun q : (Measure ℝ × Measure ℝ) × (ℝ × ℝ) => (q.1.1, q.2.1) := by fun_prop
  have b : Measurable fun q : (Measure ℝ × Measure ℝ) × (ℝ × ℝ) => (q.1.2, q.2.2) := by fun_prop
  exact (Measurable.comp (g := fun p : Measure ℝ × ℝ => prefixLen p.1 p.2) measurable_prefixLen a).ennreal_toReal.sub
    (Measurable.comp (g := fun p : Measure ℝ × ℝ => prefixLen p.1 p.2) measurable_prefixLen b).ennreal_toReal

attribute [local irreducible] IGBlueprint.Curve.merger prefixLen in
theorem measurable_diffLen : Measurable diffLen := by
  have hpair : Measurable fun p : (Curve × Measure ℝ) × (Curve × Measure ℝ) => (p.1.1, p.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hm : Measurable fun p : (Curve × Measure ℝ) × (Curve × Measure ℝ) => p.1.1.merger p.2.1 :=
    Measurable.comp (g := fun q : Curve × Curve => q.1.merger q.2) IGBlueprint.Lib.CurveMeas.measurable_merger hpair
  have hν : Measurable fun p : (Curve × Measure ℝ) × (Curve × Measure ℝ) => (p.1.2, p.2.2) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  exact Measurable.comp (g := fun q : (Measure ℝ × Measure ℝ) × (ℝ × ℝ) =>
    (prefixLen q.1.1 q.2.1).toReal - (prefixLen q.1.2 q.2.2).toReal) measurable_diffAt (hν.prodMk hm)

/-- The walk of colour `i` at the time `t`, with its length. -/
def wd (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Curve × Measure ℝ :=
  (walk (γ ^ 2) c t i, wallLen γ h (walk (γ ^ 2) c t i))

/-- At a time `u ≠ 0` the net length (19.1) is `diffLen`. -/
theorem increment_eq {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) (h0 : (0 : ℝ) ∈ S)
    {u : ℝ} (hu : u ∈ S) (hu0 : u ≠ 0) (i : Side) :
    increment γ h c i 0 u = diffLen (wd γ h c u i, wd γ h c 0 i) := by
  have hm := hG.merge u hu 0 h0 hu0 i
  have f1 : ∀ b < (1 : ℝ), wallLen γ h (walk (γ ^ 2) c u i) (Iic b) < ⊤ := (hG.common u hu i).2.2.2.1
  have f2 : ∀ b < (1 : ℝ), wallLen γ h (walk (γ ^ 2) c 0 i) (Iic b) < ⊤ := (hG.common 0 h0 i).2.2.2.1
  unfold increment netLen diffLen wd
  rw [ite_eq_right (ne_of_least hm), prefixLen_eq f1 hm.1.1.2, prefixLen_eq f2 hm.1.2.1.2]

/-- The pair of increments over `[0, t]`. -/
def Dt (γ t : ℝ) (p : PlaneField × Contour) : ℝ × ℝ :=
  (increment γ p.1 (quantumCurve γ p.1 p.2) .left 0 t, increment γ p.1 (quantumCurve γ p.1 p.2) .right 0 t)

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem aem_Dt (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {t : ℝ} (ht : t ≠ 0) : AEMeasurable (fun x => Dt γ t (h x, ξ x)) P := by
  have hL := (MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).2.1
  have h1 : ∀ i, AEMeasurable (fun x => diffLen (wd γ (h x) (quantumCurve γ (h x) (ξ x)) t i, wd γ (h x) (quantumCurve γ (h x) (ξ x)) 0 i)) P :=
    fun i => measurable_diffLen.comp_aemeasurable ((hL t i).prodMk (hL 0 i))
  refine ((h1 .left).prodMk (h1 .right)).congr ?_
  filter_upwards [ae_goodfix hγ hC t] with x hx
  obtain ⟨S, h0, h2, hG⟩ := hx
  exact Prod.ext (increment_eq hG h0 h2 ht .left).symm (increment_eq hG h0 h2 ht .right).symm

/-- **The law of the increments over `[0, t]` is the same for all couplings.** -/
theorem law_Dt (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {t : ℝ} (ht : t ≠ 0) :
    P.map (fun x => Dt γ t (h x, ξ x)) = (S17BR.pairLaw γ).map (Dt γ t) := by
  have := S17BR.pair_prob hγ
  have hl := S17BR.pair_law hC
  have hc : Coupled γ (S17BR.pairLaw γ) Prod.fst Prod.snd :=
    S17BR.coupled_of_law hγ (P := S17BR.pairLaw γ) (h := Prod.fst) (ξ := Prod.snd) ⟨aemeasurable_id, Measure.map_id⟩
  have h1 : AEMeasurable (Dt γ t) (P.map fun x => (h x, ξ x)) := by rw [hl.2]; exact aem_Dt hγ hc ht
  rw [← hl.2, AEMeasurable.map_map_of_aemeasurable h1 hl.1]
  rfl

/-- **Scaling of the increments.** -/
theorem n19_7_scale : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (c : ℝ) (hc : 0 < c),
    let D := fun (t : ℝ) x =>
      let η := quantumCurve γ (h x) (ξ x)
      ((increment γ (h x) η .left 0 t, increment γ (h x) η .right 0 t) : ℝ × ℝ)
    IdentDistrib (D (c ^ 2)) (fun x => c • D 1 x) P P := by
  intro γ hγ Ω _ P h ξ hC c hc
  have := hC.prob
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hc2 : 0 < c ^ 2 := by positivity
  set b : ℝ := 2 * Real.log c / γ with hb
  have eb : Real.exp (γ * b / 2) = c := by
    rw [hb, show γ * (2 * Real.log c / γ) / 2 = Real.log c by field_simp, Real.exp_log hc]
  have eκ : Real.exp (-(γ * b)) * c ^ 2 = 1 := by
    rw [← eb, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := S17BS.n17_7 γ hγ P h ξ hC (fun _ => b) aemeasurable_const (indepFun_const_left _ _)
  have hE := ae_eqv hγ
  have key : (fun x => c • Dt γ 1 (h x, ξ x)) =ᵐ[P] fun x => Dt γ (c ^ 2) (h' x, ξ' x) := by
    filter_upwards [H, ae_clockable hγ hC, ae_clockable hγ hC', ae_goodfix hγ hC 1, ae_goodfix hγ hC' (c ^ 2), ae_fix hγ hC 0 hE, ae_fix hγ hC 1 hE,
      ae_fix hγ hC' 0 hE, ae_fix hγ hC' (c ^ 2) hE] with x hx c1 c2 g1 g2 e0 e1 e0' e1'
    obtain ⟨H1, H2⟩ := hx
    set η := quantumCurve γ (h x) (ξ x) with hη
    set η' := quantumCurve γ (h' x) (ξ' x) with hη'
    set κ := Real.exp (-(γ * b)) with hκd
    have hκ : 0 < κ := Real.exp_pos _
    have hs0 := ne_of (hs x)
    have hf : shift (h x) b = chg γ ⊤ (fn (s x : ℂ)⁻¹ (ib (s x) 0)) (h' x) := by
      refine (congrArg Prod.fst H2).trans ?_
      show chg γ ⊤ _ _ = chg γ ⊤ _ _
      congr 1; funext z; simp [fn, ib]
    have hd : retime η (fun t => κ * t) = dilate (s x) η' := H1.symm.trans (congrArg Prod.snd H2)
    have w : ∀ t, Eqv (γ ^ 2) (clocked volume (reroot η (κ * t))) → Eqv (γ ^ 2) (clocked volume (reroot η' t)) → ∀ i,
        walk (γ ^ 2) (retime η fun t => κ * t) t i = (walk (γ ^ 2) η' t i).map (af (s x) 0) := fun t k1 k2 i => by
      rw [← dl_af]; exact walk_dilate hκ (hs x) hd (c1 _) (c2 _) k1 k2 i
    have w' : ∀ t i, walk (γ ^ 2) (retime η fun t => κ * t) t i = walk (γ ^ 2) η (κ * t) i := fun t i =>
      walk_rt (γ ^ 2) (OrderIso.mulLeft₀ κ hκ) t (c1 _) i
    obtain ⟨S, h0S, h1S, hG⟩ := g1
    obtain ⟨S', h0S', h1S', hG'⟩ := g2
    have q : ∀ i, c * increment γ (h x) η i 0 1 = increment γ (h' x) η' i 0 (c ^ 2) := fun i => by
      rw [← increment_af hs0 hG' h0S' h1S' i (w 0 (by rw [mul_zero]; exact e0) e0' i) (w (c ^ 2) (by rw [eκ]; exact e1) e1' i), ← hf]
      have e2 : increment γ (shift (h x) b) (retime η fun t => κ * t) i 0 (c ^ 2) = increment γ (shift (h x) b) η i 0 1 := by
        unfold increment; rw [w', w', mul_zero, eκ]
      rw [e2, increment_shift hG h0S h1S, eb]
    exact Prod.ext (q .left) (q .right)
  have m1 := aem_Dt hγ hC (one_ne_zero (α := ℝ))
  refine ⟨aem_Dt hγ hC hc2.ne', m1.const_smul c, ?_⟩
  calc P.map (fun x => Dt γ (c ^ 2) (h x, ξ x)) = (S17BR.pairLaw γ).map (Dt γ (c ^ 2)) := law_Dt hγ hC hc2.ne'
    _ = P.map (fun x => Dt γ (c ^ 2) (h' x, ξ' x)) := (law_Dt hγ hC' hc2.ne').symm
    _ = P.map (fun x => c • Dt γ 1 (h x, ξ x)) := (Measure.map_congr key).symm

end MoT.JNH
