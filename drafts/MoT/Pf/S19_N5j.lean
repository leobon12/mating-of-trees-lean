import MoT.Pf.S19_AtTime
import MoT.Pf.S19_N5a
import MoT.Pf.S18_main
import IGBlueprint.Lib.CurveMeasBase

/-!
# Below 19.N19.5: the length processes are measurable in the sample and the time

`length_joint`: there is a pair `z`, measurable in the sample and the time together, whose increments between two times are
`D(a, b)`, and which is continuous in probability. Nothing of Lemma 19.2 is used: the increments are stationary by Theorem
17.1 (re-rooting), continuity in probability follows from stationarity and the continuity of translations in `L¹`, and a
process which is continuous in probability has a measurable version.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-! ### The increments of a setting -/

/-- The pair of increments between the times `s` and `t`. -/
def D (γ : ℝ) (h : PlaneField) (c : Contour) (s t : ℝ) : ℝ × ℝ :=
  (increment γ h c .left s t, increment γ h c .right s t)

theorem coord_D (γ : ℝ) (h : PlaneField) (c : Contour) (i : Side) (s t : ℝ) :
    coord i (D γ h c s t) = increment γ h c i s t := by
  cases i <;> rfl

/-- The curve of the setting. -/
abbrev eta (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (x : Ω) : Contour := quantumCurve γ (h x) (ξ x)

/-- The increments of the setting. -/
abbrev Dx (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (s t : ℝ) (x : Ω) : ℝ × ℝ :=
  D γ (h x) (eta γ h ξ x) s t

theorem good_mono {h : PlaneField} {c : Contour} {S S' : Set ℝ} (hG : GoodWalks γ h c S') (hS : S ⊆ S') :
    GoodWalks γ h c S where
  single t ht := hG.single t (hS ht)
  ends t ht := hG.ends t (hS ht)
  frontier t ht := hG.frontier t (hS ht)
  merge s hs t ht := hG.merge s (hS hs) t (hS ht)
  between s hs t ht := hG.between s (hS hs) t (hS ht)
  common t ht := hG.common t (hS ht)
  simple t ht := hG.simple t (hS ht)
  other s hs t ht := hG.other s (hS hs) t (hS ht)
  same s hs t ht := hG.same s (hS hs) t (hS ht)
  tails s hs t ht := hG.tails s (hS hs) t (hS ht)
  low hk s hs t ht := hG.low hk s (hS hs) t (hS ht)
  lowMerge hk s hs t ht := hG.lowMerge hk s (hS hs) t (hS ht)
  weyl f hf t ht := hG.weyl f hf t (hS ht)

/-- At countably many fixed times the conclusions of Lemma 18.1 hold together. -/
theorem ae_good (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, GoodWalks γ (h x) (eta γ h ξ x) (range T) := by
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) T 1).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact good_mono hs fun y hy => Or.inl (Or.inr hy)

/-- Additivity of the increments at three fixed times. -/
theorem ae_add (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (s t u : ℝ) :
    ∀ᵐ x ∂P, Dx γ h ξ s u x = Dx γ h ξ s t x + Dx γ h ξ t u x := by
  filter_upwards [ae_good hγ hC fun n => if n = 0 then s else if n = 1 then t else u] with x hx
  have hs : s ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨0, by simp⟩
  have ht : t ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨1, by simp⟩
  have hu : u ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨2, by simp⟩
  exact Prod.ext (Pf.S19_N5a.increment_add hx hs ht hu .left) (Pf.S19_N5a.increment_add hx hs ht hu .right)

/-! ### A version of `D(0, t)` -/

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

/-- At a time `u ≠ 0` the merger of the two walks of one colour is inside both, and (19.1) is `diffLen`. -/
theorem merger_mem {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) (h0 : (0 : ℝ) ∈ S) {u : ℝ}
    (hu : u ∈ S) (hu0 : u ≠ 0) (i : Side) :
    let A := walk (γ ^ 2) c u i
    let B := walk (γ ^ 2) c 0 i
    A ≠ B ∧ (A.merger B).1 ∈ Ioo (0 : ℝ) 1 ∧ (A.merger B).2 ∈ Ioo (0 : ℝ) 1 := by
  intro A B
  have hm := (hG.merge u hu 0 h0 hu0 i).1
  refine ⟨fun hAB => hu0 ?_, hm.1, hm.2.1⟩
  have e1 : A.start = pt (c.η u) := (hG.ends u hu i).1
  have e2 : B.start = pt (c.η 0) := (hG.ends 0 h0 i).1
  have e : c.η u = c.η 0 := by
    have : pt (c.η u) = pt (c.η 0) := by rw [← e1, ← e2, hAB]
    exact OnePoint.coe_injective this
  have : u ∈ c.η ⁻¹' {c.η 0} := e
  rwa [hG.single 0 h0] at this

theorem increment_eq_diffLen {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) (h0 : (0 : ℝ) ∈ S)
    {u : ℝ} (hu : u ∈ S) (hu0 : u ≠ 0) (i : Side) :
    increment γ h c i 0 u = diffLen (wd γ h c u i, wd γ h c 0 i) := by
  obtain ⟨hne, hm1, hm2⟩ := merger_mem hG h0 hu hu0 i
  have f1 : ∀ b < (1 : ℝ), wallLen γ h (walk (γ ^ 2) c u i) (Iic b) < ⊤ := (hG.common u hu i).2.2.2.1
  have f2 : ∀ b < (1 : ℝ), wallLen γ h (walk (γ ^ 2) c 0 i) (Iic b) < ⊤ := (hG.common 0 h0 i).2.2.2.1
  unfold increment netLen diffLen wd
  rw [ite_eq_right hne, prefixLen_eq f1 hm1.2, prefixLen_eq f2 hm2.2]

/-- The times `0` and `u`, for almost every `u`. -/
theorem ae_good_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, GoodWalks γ (h x) (eta γ h ξ x) {0, u} := by
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1] with x hx
  have := (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hx
  filter_upwards [this] with u hu
  refine good_mono hu ?_
  rintro y (rfl | rfl)
  · exact Or.inl (Or.inr ⟨0, rfl⟩)
  · exact Or.inr ⟨0, rfl⟩

/-- A version of `D(0, t)` which is measurable in the setting and the time together. -/
def jointD (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (p : Ω × ℝ) : ℝ × ℝ :=
  let c := eta γ h ξ p.1
  (diffLen (wd γ (h p.1) c p.2 .left, wd γ (h p.1) c 0 .left),
    diffLen (wd γ (h p.1) c p.2 .right, wd γ (h p.1) c 0 .right))

theorem aemeasurable_jointD (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    AEMeasurable (jointD γ h ξ) (P.prod volume) := by
  have := hC.prob
  have hL := MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1
  have key : ∀ i : Side, AEMeasurable (fun p : Ω × ℝ =>
      diffLen (wd γ (h p.1) (eta γ h ξ p.1) p.2 i, wd γ (h p.1) (eta γ h ξ p.1) 0 i)) (P.prod volume) := by
    intro i
    have a1 : AEMeasurable (fun p : Ω × ℝ => wd γ (h p.1) (eta γ h ξ p.1) p.2 i) (P.prod volume) := hL.2.2 i
    have a2 : AEMeasurable (fun x => wd γ (h x) (eta γ h ξ x) 0 i) P := hL.2.1 0 i
    exact measurable_diffLen.comp_aemeasurable (a1.prodMk (a2.comp_fst (ν := volume)))
  exact (key .left).prodMk (key .right)

theorem ae_jointD (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, jointD γ h ξ (x, u) = Dx γ h ξ 0 u x := by
  filter_upwards [ae_good_ae hγ hC] with x hx
  filter_upwards [hx, Measure.ae_ne volume (0 : ℝ)] with u hG hu0
  have h0 : (0 : ℝ) ∈ ({0, u} : Set ℝ) := Or.inl rfl
  have hu : u ∈ ({0, u} : Set ℝ) := Or.inr rfl
  exact Prod.ext (increment_eq_diffLen hG h0 hu hu0 .left).symm (increment_eq_diffLen hG h0 hu hu0 .right).symm

theorem ae_jointD_fixed (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {u : ℝ} (hu0 : u ≠ 0) :
    ∀ᵐ x ∂P, jointD γ h ξ (x, u) = Dx γ h ξ 0 u x := by
  filter_upwards [ae_good hγ hC fun n => if n = 0 then 0 else u] with x hG
  have h0 : (0 : ℝ) ∈ range fun n : ℕ => if n = 0 then 0 else u := ⟨0, by simp⟩
  have hu : u ∈ range fun n : ℕ => if n = 0 then 0 else u := ⟨1, by simp⟩
  exact Prod.ext (increment_eq_diffLen hG h0 hu hu0 .left).symm (increment_eq_diffLen hG h0 hu hu0 .right).symm

end MoT.Pf.S19_N7

namespace MoT.Pf.S19_N5j

open MoT.Pf.S19_N7 MoT.Pf.S19_AtTime

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h h' : Ω → PlaneField} {ξ ξ' : Ω → Contour}

/-! ### Stationarity -/

theorem aemeasurable_Dx0 (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (u : ℝ) : AEMeasurable (Dx γ h ξ 0 u) P := by
  by_cases hu : u = 0
  · have e : Dx γ h ξ 0 u = fun _ => 0 := funext fun x => by
      subst hu
      simp [Dx, MoT.Pf.S19_N7.D, increment, netLen]
    rw [e]
    exact aemeasurable_const
  have := hC.prob
  have hL := MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1
  have key : ∀ i, AEMeasurable (fun x => diffLen (wd γ (h x) (eta γ h ξ x) u i, wd γ (h x) (eta γ h ξ x) 0 i)) P :=
    fun i => measurable_diffLen.comp_aemeasurable ((hL.2.1 u i).prodMk (hL.2.1 0 i))
  exact ((key .left).prodMk (key .right)).congr (ae_jointD_fixed hγ hC hu)

/-- The increments of the re-rooted and dilated pair are the increments from the time `t`. -/
theorem ae_Dx_moved {a : Ω → ℝ} {t : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x))
    (u : ℝ) : Dx γ h ξ t (t + u) =ᵐ[P] Dx γ h' ξ' 0 u := by
  have hg := (MoT.Pf.S18_main.lemma18_1 γ hγ P h' ξ' hC' (fun _ => 0) (fun k => if k = 0 then 0 else u) 1).1
  filter_upwards [M, hg, walk_fixed hγ hC hC' M u, walk_fixed hγ hC hC' M 0, wallLen_fixed hγ hC hC' M u,
    wallLen_fixed hγ hC hC' M 0] with x m g wu w0 lu l0
  obtain ⟨σ, G⟩ := g.exists
  have key : ∀ i, increment γ (h x) (quantumCurve γ (h x) (ξ x)) i t (t + u) =
      increment γ (h' x) (quantumCurve γ (h' x) (ξ' x)) i 0 u := fun i => by
    obtain ⟨es, Hs, -, ls⟩ := lu i
    obtain ⟨e0, H0, -, l0⟩ := l0 i
    have hw0 := w0 i
    rw [add_zero] at hw0
    rw [wu i] at ls
    rw [add_zero, hw0] at l0
    unfold increment
    rw [wu i, hw0]
    refine netLen_move Hs H0 ls l0 fun hne => ?_
    exact G.merge u (Or.inl (Or.inr ⟨1, by simp⟩)) 0 (Or.inl (Or.inr ⟨0, by simp⟩))
      (fun h => hne (by rw [h])) i
  exact Prod.ext (key .left) (key .right)

/-- **Stationarity of the increments** (17.1). -/
theorem identDistrib_inc (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (s u : ℝ) :
    IdentDistrib (Dx γ h ξ s (s + u)) (Dx γ h ξ 0 u) P P := by
  obtain ⟨h', ξ', a, hC', -, M⟩ := exists_moved hγ hC s
  have e := ae_Dx_moved hγ hC hC' M u
  have := hC.prob
  set μh := coneField γ (4 - γ ^ 2) with hμh
  set μc := curveLaw γ with hμc
  have : IsProbabilityMeasure μh := by
    rw [hμh, ← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have : IsProbabilityMeasure μc := by
    rw [hμc, ← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hprod : Coupled γ (μh.prod μc) Prod.fst Prod.snd :=
    ⟨inferInstance, ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩,
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩,
      indepFun_prod measurable_id measurable_id⟩
  set G : PlaneField × Contour → ℝ × ℝ := fun p => MoT.Pf.S19_N7.D γ p.1 (quantumCurve γ p.1 p.2) 0 u with hG
  have hGm : AEMeasurable G (μh.prod μc) := aemeasurable_Dx0 hγ hprod u
  have hlaw : ∀ (g : Ω → PlaneField) (c : Ω → Contour), Coupled γ P g c →
      IdentDistrib (Dx γ g c 0 u) G P (μh.prod μc) := fun g c hc => by
    have hm : AEMeasurable (fun x => (g x, c x)) P := hc.field.1.prodMk hc.curve.1
    have he : P.map (fun x => (g x, c x)) = μh.prod μc := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hc.field.1 hc.curve.1).1 hc.indep, hc.field.2, hc.curve.2]
    refine ⟨aemeasurable_Dx0 hγ hc u, hGm, ?_⟩
    change P.map (G ∘ fun x => (g x, c x)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [he]; exact hGm) hm, he]
  have h2 := (hlaw h' ξ' hC').trans (hlaw h ξ hC).symm
  exact (IdentDistrib.of_ae_eq (aemeasurable_Dx0 hγ hC' u) e.symm).symm.trans h2

theorem measurable_coord (i : Side) : Measurable (coord i) := by
  cases i
  exacts [measurable_fst, measurable_snd]

theorem coord_sub (i : Side) (p q : ℝ × ℝ) : coord i (p - q) = coord i p - coord i q := by
  cases i <;> rfl

/-- An increment from the time `a` over `s` is as large as often as one from the time `0`. -/
theorem measure_inc (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a s ε : ℝ) (i : Side) (Y : Ω → ℝ)
    (hY : ∀ᵐ x ∂P, Y x = coord i (Dx γ h ξ a (a + s) x)) :
    P {x | ε < |Y x|} = P {x | ε < |coord i (Dx γ h ξ 0 s x)|} := by
  have h1 : P {x | ε < |Y x|} = P {x | ε < |coord i (Dx γ h ξ a (a + s) x)|} :=
    measure_congr (hY.mono fun x hx => by
      change (ε < |Y x|) = (ε < |coord i (Dx γ h ξ a (a + s) x)|)
      rw [hx])
  rw [h1]
  exact (identDistrib_inc hγ hC a s).measure_mem_eq (s := {p | ε < |coord i p|})
    (measurableSet_lt measurable_const (measurable_coord i).abs)

/-! ### Small increments are small -/

/-- Translations are continuous in `L¹`. -/
theorem tendsto_translate {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun u : ℝ => ∫ s, ‖f (s + u) - f s‖) (𝓝 0) (𝓝 0) := by
  set F : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.2 hf).toLp f with hF
  let τ : ℝ → C(ℝ, ℝ) := fun u => ⟨fun s => s + u, by fun_prop⟩
  have hτ : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × ℝ => p.2 + p.1
    fun_prop)
  have hmp : ∀ u, MeasurePreserving (τ u) volume volume := fun u => measurePreserving_add_right volume u
  have h1 : Continuous fun u => Lp.compMeasurePreserving (τ u) (hmp u) F :=
    continuous_const.compMeasurePreservingLp hτ hmp ENNReal.one_ne_top
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (h1.tendsto 0)
  have e : ∀ u, ‖Lp.compMeasurePreserving (τ u) (hmp u) F - Lp.compMeasurePreserving (τ 0) (hmp 0) F‖ =
      ∫ s, ‖f (s + u) - f s‖ := fun u => by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hfe : (F : ℝ → ℝ) =ᵐ[volume] f := MemLp.coeFn_toLp _
    have k : ∀ v, (Lp.compMeasurePreserving (τ v) (hmp v) F : ℝ → ℝ) =ᵐ[volume] fun s => f (s + v) := fun v =>
      (Lp.coeFn_compMeasurePreserving F (hmp v)).trans ((hmp v).quasiMeasurePreserving.ae_eq_comp hfe)
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (τ u) (hmp u) F)
      (Lp.compMeasurePreserving (τ 0) (hmp 0) F), k u, k 0] with s h0 hu h00
    rw [h0, Pi.sub_apply, hu, h00, add_zero]
  simpa only [e] using h2

/-- `arctan` separates points which are far apart, one of them in a bounded set. -/
theorem arctan_sep {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ a b : ℝ, |b| ≤ M → ε < |a - b| → δ ≤ |Real.arctan a - Real.arctan b| := by
  set φ : ℝ → ℝ := fun b =>
    min (Real.arctan (b + ε) - Real.arctan b) (Real.arctan b - Real.arctan (b - ε)) with hφ
  have hc : Continuous φ := by
    have := Real.continuous_arctan
    fun_prop
  obtain ⟨b0, -, hmin⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hc.continuousOn
  refine ⟨φ b0, lt_min (sub_pos.2 (Real.arctan_strictMono (by linarith)))
    (sub_pos.2 (Real.arctan_strictMono (by linarith))), fun a b hb hab => ?_⟩
  have h1 : φ b0 ≤ φ b := hmin (abs_le.1 hb)
  rcases lt_abs.1 hab with h | h
  · have h2 := Real.arctan_strictMono.monotone (show b + ε ≤ a by linarith)
    have h3 : φ b ≤ Real.arctan (b + ε) - Real.arctan b := min_le_left _ _
    exact le_trans (by linarith) (le_abs_self _)
  · have h2 := Real.arctan_strictMono.monotone (show a ≤ b - ε by linarith)
    have h3 : φ b ≤ Real.arctan b - Real.arctan (b - ε) := min_le_right _ _
    exact le_trans (by linarith) (neg_le_abs _)

theorem abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ π := by
  have h1 := Real.arctan_lt_pi_div_two a
  have h2 := Real.neg_pi_div_two_lt_arctan a
  have h3 := Real.arctan_lt_pi_div_two b
  have h4 := Real.neg_pi_div_two_lt_arctan b
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A real function on `Ω × ℝ` moves little on average under a small shift of the time. -/
theorem tendsto_shift [IsProbabilityMeasure P] {Y : Ω × ℝ → ℝ} (hY : Measurable Y) :
    Tendsto (fun u : ℝ => ∫⁻ p, ENNReal.ofReal |Real.arctan (Y (p.1, p.2 + u)) - Real.arctan (Y p)|
      ∂P.prod (volume.restrict (Icc (0 : ℝ) 1))) (𝓝 0) (𝓝 0) := by
  set f : Ω × ℝ → ℝ := fun p => Real.arctan (Y p) with hf
  have hfm : Measurable f := Real.continuous_arctan.measurable.comp hY
  have hmeas : ∀ u : ℝ, Measurable fun p : Ω × ℝ => ENNReal.ofReal |f (p.1, p.2 + u) - f p| := fun u =>
    ((hfm.comp (measurable_fst.prodMk (measurable_snd.add_const u))).sub hfm).abs.ennreal_ofReal
  have hrw : ∀ u : ℝ, ∫⁻ p, ENNReal.ofReal |f (p.1, p.2 + u) - f p| ∂P.prod (volume.restrict (Icc (0 : ℝ) 1)) =
      ∫⁻ x, (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |f (x, s + u) - f (x, s)|) ∂P := fun u =>
    lintegral_prod _ (hmeas u).aemeasurable
  show Tendsto (fun u : ℝ => ∫⁻ p, ENNReal.ofReal |f (p.1, p.2 + u) - f p|
    ∂P.prod (volume.restrict (Icc (0 : ℝ) 1))) (𝓝 0) (𝓝 0)
  simp only [hrw]
  have key : ∀ x, Tendsto (fun u : ℝ => ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |f (x, s + u) - f (x, s)|)
      (𝓝 0) (𝓝 0) := by
    intro x
    set g : ℝ → ℝ := (Icc (-1 : ℝ) 2).indicator fun s => f (x, s) with hg
    have hgi : Integrable g := by
      refine (integrable_indicator_iff measurableSet_Icc).2 ?_
      refine Measure.integrableOn_of_bounded (M := π) measure_Icc_lt_top.ne
        (hfm.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs]
      have := abs_arctan_sub_le (Y (x, s)) 0
      rwa [Real.arctan_zero, sub_zero] at this
    have ht : Tendsto (fun u : ℝ => ENNReal.ofReal (∫ s, ‖g (s + u) - g s‖)) (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_translate hgi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hi : Integrable fun s => ‖g (s + u) - g s‖ := ((hgi.comp_add_right u).sub hgi).norm
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => norm_nonneg _)]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_)) (setLIntegral_le_lintegral _ _)
    have h1 : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : s + u ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
    simp only [hg, indicator_of_mem h1, indicator_of_mem h2, Real.norm_eq_abs]
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := 𝓝 (0 : ℝ))
    (F := fun u x => ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |f (x, s + u) - f (x, s)|) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal π)
    (Eventually.of_forall fun u => (hmeas u).lintegral_prod_right')
    (Eventually.of_forall fun u => Eventually.of_forall fun x => by
      refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (abs_arctan_sub_le _ _)).trans (le_of_eq ?_)
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one])
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
    (Eventually.of_forall key)
  simpa using this

/-- The increments from the time `0` tend to `0` in probability. -/
theorem tendsto_small (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (i : Side) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun u : ℝ => P {x | ε < |coord i (Dx γ h ξ 0 u x)|}) (𝓝 0) (𝓝 0) := by
  have := hC.prob
  obtain ⟨G, hGm, hGe⟩ := aemeasurable_jointD hγ hC
  set Y : Ω × ℝ → ℝ := fun p => coord i (G p) with hYdef
  have hY : Measurable Y := (measurable_coord i).comp hGm
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hgood : ∀ᵐ s : ℝ, ∀ᵐ x ∂P, Y (x, s) = coord i (Dx γ h ξ 0 s x) := by
    have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := P)).quasiMeasurePreserving.ae hGe
    filter_upwards [Measure.ae_ae_of_ae_prod h1, Measure.ae_ne volume (0 : ℝ)] with s hs hs0
    filter_upwards [hs, ae_jointD_fixed hγ hC hs0] with x a1 a2
    change coord i (G (x, s)) = _
    rw [← a2]
    exact congrArg (coord i) a1.symm
  have hE : ∀ u : ℝ, MeasurableSet {p : Ω × ℝ | ε < |Y (p.1, p.2 + u) - Y p|} := fun u =>
    measurableSet_lt measurable_const
      ((hY.comp (measurable_fst.prodMk (measurable_snd.add_const u))).sub hY).abs
  have heq : ∀ u : ℝ, P {x | ε < |coord i (Dx γ h ξ 0 u x)|} =
      (P.prod ν) {p | ε < |Y (p.1, p.2 + u) - Y p|} := by
    intro u
    have h1 : ∀ᵐ s ∂ν, P ((fun x => (x, s)) ⁻¹' {p : Ω × ℝ | ε < |Y (p.1, p.2 + u) - Y p|}) =
        P {x | ε < |coord i (Dx γ h ξ 0 u x)|} := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hgood, (measurePreserving_add_right volume u).quasiMeasurePreserving.ae hgood] with s g1 g2
      refine measure_inc hγ hC s u ε i (fun x => Y (x, s + u) - Y (x, s)) ?_
      have hadd := ae_add hγ hC 0 s (s + u)
      filter_upwards [g1, g2, hadd] with x a1 a2 a3
      rw [a1, a2, a3, ← coord_sub, add_sub_cancel_left]
    rw [Measure.prod_apply_symm (hE u), lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have htail : Tendsto (fun n : ℕ => (P.prod ν) {p | (n : ℝ) < |Y p|}) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P.prod ν) (s := fun n : ℕ => {p | (n : ℝ) < |Y p|})
      (fun n => (measurableSet_lt measurable_const hY.abs).nullMeasurableSet)
      (fun a b hab p (hp : (b : ℝ) < |Y p|) =>
        show (a : ℝ) < |Y p| from lt_of_le_of_lt (Nat.cast_le.2 hab) hp) ⟨0, measure_ne_top _ _⟩
    have e : ⋂ n : ℕ, {p | (n : ℝ) < |Y p|} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |Y p|
      exact absurd (mem_iInter.1 hp n) (not_lt.2 hn)
    rwa [e, measure_empty] at h1
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 htail (η / 2) hη2).exists
  obtain ⟨δ, hδ, hsep⟩ := arctan_sep (M := n) (ε := ε) (Nat.cast_nonneg n) hε
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have hsmall := ENNReal.tendsto_nhds_zero.1 (tendsto_shift (P := P) hY) (ENNReal.ofReal δ * (η / 2))
    (ENNReal.mul_pos hδ0 hη2.ne')
  filter_upwards [hsmall] with u hu
  rw [heq u]
  set F : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal |Real.arctan (Y (p.1, p.2 + u)) - Real.arctan (Y p)| with hF
  have hFm : Measurable F :=
    (((Real.continuous_arctan.measurable.comp hY).comp (measurable_fst.prodMk (measurable_snd.add_const u))).sub
      (Real.continuous_arctan.measurable.comp hY)).abs.ennreal_ofReal
  have hsub : {p | ε < |Y (p.1, p.2 + u) - Y p|} ⊆ {p | (n : ℝ) < |Y p|} ∪ {p | ENNReal.ofReal δ ≤ F p} := by
    intro p hp
    by_cases h1 : (n : ℝ) < |Y p|
    · exact Or.inl h1
    · exact Or.inr (ENNReal.ofReal_le_ofReal (hsep _ _ (not_lt.1 h1) hp))
  have hM : (P.prod ν) {p | ENNReal.ofReal δ ≤ F p} ≤ η / 2 := by
    refine (ENNReal.mul_le_mul_iff_right hδ0 ENNReal.ofReal_ne_top).1 ?_
    exact (mul_meas_ge_le_lintegral hFm _).trans hu
  calc (P.prod ν) {p | ε < |Y (p.1, p.2 + u) - Y p|}
      ≤ (P.prod ν) {p | (n : ℝ) < |Y p|} + (P.prod ν) {p | ENNReal.ofReal δ ≤ F p} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add hn hM
    _ = η := ENNReal.add_halves η

/-! ### A measurable version -/

/-- A process which is uniformly continuous in probability has a version which is measurable in the sample and the time
together. -/
theorem measurable_version [IsFiniteMeasure P] (X : ℝ → Ω → ℝ × ℝ) (hm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ a s : ℝ, |s| < δ →
      P {x | ε < dist (X (a + s) x) (X a x)} ≤ η) :
    ∃ z : Ω × ℝ → ℝ × ℝ, Measurable z ∧ ∀ t, ∀ᵐ x ∂P, z (x, t) = X t x := by
  have h2 : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
  choose δ hδ hsmall using fun n : ℕ => hc ((1 / 2) ^ n) (by positivity) ((2⁻¹) ^ n) (ENNReal.pow_pos h2 n)
  have hex : ∀ (n : ℕ) (k : ℤ), ∃ g : Ω → ℝ × ℝ, Measurable g ∧ X ((k : ℝ) * δ n) =ᵐ[P] g := fun n k => hm _
  choose V hV1 hV2 using hex
  set W : ℕ → Ω × ℝ → ℝ × ℝ := fun n p => V n ⌊p.2 / δ n⌋ p.1 with hW
  have hWm : ∀ n, Measurable (W n) := fun n => by
    have h1 : Measurable fun q : ℤ × Ω => V n q.1 q.2 := measurable_from_prod_countable_right fun k => hV1 n k
    exact Measurable.comp (g := fun q : ℤ × Ω => V n q.1 q.2) h1
      (((measurable_snd.div_const _).floor).prodMk measurable_fst)
  refine ⟨fun p => limUnder atTop fun n => W n p,
    (StronglyMeasurable.limUnder fun n => (hWm n).stronglyMeasurable).measurable, fun t => ?_⟩
  have hgrid : ∀ n, P {x | (1 / 2 : ℝ) ^ n < dist (X t x) (X ((⌊t / δ n⌋ : ℝ) * δ n) x)} ≤ (2⁻¹) ^ n := by
    intro n
    set a := (⌊t / δ n⌋ : ℝ) * δ n with ha
    have h1 : a ≤ t := (le_div_iff₀ (hδ n)).1 (Int.floor_le _)
    have h3 : t < a + δ n := by
      have := (div_lt_iff₀ (hδ n)).1 (Int.lt_floor_add_one (t / δ n))
      rwa [add_mul, one_mul] at this
    have := hsmall n a (t - a) (abs_lt.2 ⟨by linarith [hδ n], by linarith⟩)
    rwa [add_sub_cancel] at this
  have hsum : ∑' n, P {x | (1 / 2 : ℝ) ^ n < dist (X t x) (X ((⌊t / δ n⌋ : ℝ) * δ n) x)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hgrid)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hV : ∀ᵐ x ∂P, ∀ (n : ℕ) (k : ℤ), X ((k : ℝ) * δ n) x = V n k x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => hV2 n k
  filter_upwards [ae_eventually_notMem hsum, hV] with x hx hv
  refine Tendsto.limUnder_eq ?_
  have e : (fun n => W n (x, t)) = fun n => X ((⌊t / δ n⌋ : ℝ) * δ n) x := funext fun n => (hv n _).symm
  rw [e, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [hx] with n hn
  rw [dist_comm]
  exact not_lt.1 hn

/-! ### The length processes -/

/-- **The increments of length are those of a jointly measurable pair, continuous in probability.** -/
lemma length_joint (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∃ z : Ω × ℝ → ℝ × ℝ, Measurable z ∧
    (∀ a : ℝ, ∀ᵐ x ∂P, ∀ᵐ t : ℝ, ∀ i,
      coord i (z (x, t)) - coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a t) ∧
    (∀ a b : ℝ, ∀ᵐ x ∂P, ∀ i,
      coord i (z (x, b)) - coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a b) ∧
    ∀ (a : ℝ) (i : Side) (ε : ℝ), 0 < ε →
      Tendsto (fun s : ℝ => P {x | ε < |coord i (z (x, a + s)) - coord i (z (x, a))|}) (𝓝 0) (𝓝 0) := by
  have := hC.prob
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ a s : ℝ, |s| < δ →
      P {x | ε < dist (Dx γ h ξ 0 (a + s) x) (Dx γ h ξ 0 a x)} ≤ η := by
    intro ε hε η hη
    have h1 := (tendsto_small hγ hC .left hε).add (tendsto_small hγ hC .right hε)
    rw [add_zero] at h1
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (ENNReal.tendsto_nhds_zero.1 h1 η hη)
    refine ⟨δ, hδ, fun a s hs => ?_⟩
    refine le_trans ?_ (H (y := s) (by rwa [Real.dist_eq, sub_zero]))
    have hsub : ∀ᵐ x ∂P, x ∈ {x | ε < dist (Dx γ h ξ 0 (a + s) x) (Dx γ h ξ 0 a x)} →
        x ∈ {x | ε < |coord .left (Dx γ h ξ a (a + s) x)|} ∪ {x | ε < |coord .right (Dx γ h ξ a (a + s) x)|} := by
      filter_upwards [ae_add hγ hC 0 a (a + s)] with x hx hd
      change ε < dist (Dx γ h ξ 0 (a + s) x) (Dx γ h ξ 0 a x) at hd
      rw [hx, Prod.dist_eq, lt_max_iff] at hd
      simp only [Prod.fst_add, Prod.snd_add, Real.dist_eq, add_sub_cancel_left] at hd
      exact hd
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
    exact congrArg₂ (· + ·) (measure_inc hγ hC a s ε .left _ (Eventually.of_forall fun _ => rfl))
      (measure_inc hγ hC a s ε .right _ (Eventually.of_forall fun _ => rfl))
  obtain ⟨z, hz, hfix⟩ := measurable_version (P := P) (fun t => Dx γ h ξ 0 t) (aemeasurable_Dx0 hγ hC) hunif
  have hcoord : ∀ a b : ℝ, ∀ᵐ x ∂P, ∀ i,
      coord i (z (x, b)) - coord i (z (x, a)) = coord i (Dx γ h ξ a b x) := by
    intro a b
    filter_upwards [hfix a, hfix b, ae_add hγ hC 0 a b] with x ha hb hab i
    rw [ha, hb, hab, ← coord_sub, add_sub_cancel_left]
  have hae : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, z (x, t) = Dx γ h ξ 0 t x := by
    obtain ⟨G, hGm, hGe⟩ := aemeasurable_jointD hγ hC
    have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := P)).quasiMeasurePreserving.ae hGe
    have h2 : ∀ᵐ t : ℝ, ∀ᵐ x ∂P, z (x, t) = G (x, t) := by
      filter_upwards [Measure.ae_ae_of_ae_prod h1, Measure.ae_ne volume (0 : ℝ)] with t ht ht0
      filter_upwards [ht, hfix t, ae_jointD_fixed hγ hC ht0] with x a1 a2 a3
      rw [a2, ← a3]
      exact a1
    have h3 : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, z (x, t) = G (x, t) :=
      (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) (p := fun t x => z (x, t) = G (x, t))
        (measurableSet_eq_fun (hz.comp measurable_swap) (hGm.comp measurable_swap))).1 h2
    filter_upwards [h3, Measure.ae_ae_of_ae_prod hGe, ae_jointD hγ hC] with x a1 a2 a3
    filter_upwards [a1, a2, a3] with t b1 b2 b3
    rw [b1, ← b2, b3]
  refine ⟨z, hz, fun a => ?_, fun a b => ?_, fun a i ε hε => ?_⟩
  · have hg := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun k => if k = 0 then 0 else a) 1).1
    filter_upwards [hg, hae, hfix a] with x g hx ha
    have g' := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae g
    filter_upwards [g', hx] with t G ht i
    have hadd := MoT.Pf.S19_N5a.increment_add (s := 0) (t := a) (u := t) G
      (Or.inl (Or.inr ⟨0, by simp⟩)) (Or.inl (Or.inr ⟨1, by simp⟩)) (Or.inr ⟨0, rfl⟩) i
    have h1 : coord i (z (x, t)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 t := by
      rw [ht]; exact coord_D _ _ _ _ _ _
    have h2 : coord i (z (x, a)) = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i 0 a := by
      rw [ha]; exact coord_D _ _ _ _ _ _
    rw [h1, h2, hadd]
    ring
  · filter_upwards [hcoord a b] with x hx i
    rw [hx i]
    exact coord_D _ _ _ _ _ _
  · have e : (fun s : ℝ => P {x | ε < |coord i (z (x, a + s)) - coord i (z (x, a))|}) =
        fun s => P {x | ε < |coord i (Dx γ h ξ 0 s x)|} :=
      funext fun s => measure_inc hγ hC a s ε i _ ((hcoord a (a + s)).mono fun x hx => hx i)
    rw [e]
    exact tendsto_small hγ hC i hε

end MoT.Pf.S19_N5j
