import MoT.Pf.S19_N7b
import IGBlueprint.Lib.CurveMeasBase

/-!
# 19.N19.7, third part: the increments are measurable in the time and the setting together

For almost every setting, the continuous version of 19.N19.6 equals `D(0, t)` at almost every time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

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
    rw [if_pos hq1]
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
  rw [if_neg hne, prefixLen_eq f1 hm1.2, prefixLen_eq f2 hm2.2]

/-- The times `0` and `u`, for almost every `u`. -/
theorem ae_good_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, GoodWalks γ (h x) (eta γ h ξ x) {0, u} := by
  filter_upwards [(lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1] with x hx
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
  have hL := lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1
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

/-- A process with continuous paths is measurable in the setting and the time together. -/
theorem aemeasurable_uncurry_of_cont [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ × ℝ)
    (hc : ∀ x, Continuous fun t => Y t x) (hm : ∀ t, AEMeasurable (Y t) P) :
    AEMeasurable (fun p : Ω × ℝ => Y p.2 p.1) (P.prod volume) := by
  have hex : ∀ (n : ℕ) (k : ℤ), ∃ g : Ω → ℝ × ℝ, Measurable g ∧ Y ((k : ℝ) / (n + 1)) =ᵐ[P] g :=
    fun n k => hm _
  choose Z hZ1 hZ2 using hex
  have hZm : ∀ n : ℕ, Measurable fun p : Ω × ℝ => Z n ⌊p.2 * (n + 1)⌋ p.1 := by
    intro n
    have h1 : Measurable fun q : ℤ × Ω => Z n q.1 q.2 := measurable_from_prod_countable_right fun k => hZ1 n k
    have h2 : Measurable fun p : Ω × ℝ => (⌊p.2 * (n + 1)⌋, p.1) :=
      ((measurable_snd.mul_const _).floor).prodMk measurable_fst
    exact Measurable.comp (g := fun q : ℤ × Ω => Z n q.1 q.2) h1 h2
  have hae : ∀ᵐ x ∂P, ∀ (n : ℕ) (k : ℤ), Y ((k : ℝ) / (n + 1)) x = Z n k x :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => hZ2 n k
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hZm n).aemeasurable) ?_
  have hae' : ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ (n : ℕ) (k : ℤ), Y ((k : ℝ) / (n + 1)) p.1 = Z n k p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hae
  filter_upwards [hae'] with p hp
  have e : (fun n : ℕ => Z n ⌊p.2 * (n + 1)⌋ p.1) = fun n : ℕ => Y (⌊p.2 * (n + 1)⌋ / (n + 1)) p.1 :=
    funext fun n => (hp n _).symm
  rw [e]
  refine ((hc p.1).tendsto p.2).comp ?_
  have hl : Tendsto (fun n : ℕ => p.2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.2) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub p.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
    exact (Int.sub_one_lt_floor _).le
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    exact Int.floor_le _

/-- The continuous version equals `D(0, t)` at almost every time. -/
theorem ae_ae_eq (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (Y : ℝ → Ω → ℝ × ℝ)
    (hc : ∀ x, Continuous fun t => Y t x) (hm : ∀ t, AEMeasurable (Y t) P) (hY : ∀ t, Y t =ᵐ[P] Dx γ h ξ 0 t) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x = Dx γ h ξ 0 t x := by
  have := hC.prob
  have hG := aemeasurable_jointD hγ hC
  have hYm := aemeasurable_uncurry_of_cont (P := P) Y hc hm
  obtain ⟨G', hGm, hGe⟩ := hG
  obtain ⟨Y', hYm', hYe⟩ := hYm
  have eG : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, jointD γ h ξ (x, t) = G' (x, t) := Measure.ae_ae_of_ae_prod hGe
  have eY : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Y t x = Y' (x, t) := Measure.ae_ae_of_ae_prod hYe
  have hswap : ∀ {p : Ω × ℝ → Prop}, (∀ᵐ z ∂P.prod (volume : Measure ℝ), p z) → ∀ᵐ t : ℝ, ∀ᵐ x ∂P, p (x, t) := by
    intro p hp
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := P)).quasiMeasurePreserving.ae hp
    exact Measure.ae_ae_of_ae_prod this
  have hS : MeasurableSet {z : Ω × ℝ | Y' z = G' z} :=
    measurableSet_eq_fun hYm' hGm
  have hYG : ∀ᵐ z ∂P.prod (volume : Measure ℝ), Y' z = G' z := by
    have h1 : ∀ᵐ t : ℝ, ∀ᵐ x ∂P, Y' (x, t) = G' (x, t) := by
      filter_upwards [hswap hGe, hswap hYe, Measure.ae_ne volume (0 : ℝ)] with t h1 h2 ht
      filter_upwards [h1, h2, hY t, ae_jointD_fixed hγ hC ht] with x a1 a2 a3 a4
      rw [← a2, ← a1, a3, a4]
    have hS' : MeasurableSet {w : ℝ × Ω | Y' w.swap = G' w.swap} := measurable_swap hS
    have h2 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, Y' w.swap = G' w.swap := (Measure.ae_prod_iff_ae_ae hS').2 h1
    have := (Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
    simpa using this
  filter_upwards [eG, eY, Measure.ae_ae_of_ae_prod hYG, ae_jointD hγ hC] with x a1 a2 a3 a4
  filter_upwards [a1, a2, a3, a4] with t b1 b2 b3 b4
  rw [b2, b3, ← b1, b4]

end MoT.Pf.S19_N7
