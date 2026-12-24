import MoT.Num.N24_10Bead
import MoT.Num.N24_10Scales
import MoT.S27OCJ
import MoT.S24ADDA
import MoT.S34ZAC
import MoT.S24N12A

/-!
# 24.10: the tagged bead of the experiment

`exists_tagged`: the field of the tagged bead, the place of the tag, and the filling. Under the law of the experiment they satisfy the two comparisons of `Setup`, and
almost surely they are read from the space-filling curve (`Tagged`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t MoT.S26TR9
open MoT.S26B (Lift)
open MoT.S26TR11 (entry_spec tv_int finite_cond)
open MoT.S27OC (Nic)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- Field, tag and filling `x` are those of the tagged bead of the experiment `q`. -/
structure Tagged (γ : ℝ) (h : Ω → PlaneField) (η : Ω → Contour) (m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Exper Ω)
    (x : (HField × ℝ) × (Fin 1 → Curve)) : Prop where
  pos : 0 < x.1.2
  nic : Nic γ x.1.1
  bank : bankLen γ x.1.1 .right (Ioc 0 x.1.2) = ENNReal.ofReal (q.2 * bankY Z q.1 - bankY Z (q.1.1, tagOpen m Z q))
  lift : ∃ F β, Lift γ (h q.1.1) (η q.1.1) (tagOpen m Z q) (tagClose m Z q) F x.1.1 β ∧ β (tagOpen m Z q) = pt 0 ∧ β (tagClose m Z q) = pole ∧
    x.2 0 = Curve.ofFun fun s => β (tagOpen m Z q + s * ((tagClose m Z q : ℝ) - tagOpen m Z q))
  once : ∀ᵐ t : ℝ, (η q.1.1).η ⁻¹' {(η q.1.1).η t} = {t}

/-- Almost every tagged bead has its tag at a positive place and good boundary lengths. -/
theorem ae_nic (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ q ∂tagBead γ, 0 < q.2 ∧ Nic γ q.1 := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hR : Zip.Range γ := hγ
  have hc : 0 < cDr γ := MoT.S24N12.cDr_pos hR
  have hac : tagBead γ ≪ markBead γ (cDr γ) :=
    Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  have h1 := hac.ae_le (MoT.S24N12.ae_mark hγ' hc)
  have h2 := hac.ae_le (MoT.S24N15B.ae_mark (MoT.S24N12.ae_reads hγ' hc))
  filter_upwards [h1, h2, (MoT.S24ADD.thm24_6_finite hR).1] with q a b c
  refine ⟨a.1, S16RB.len_of_readings b, b.diffuse, fun s x => ?_⟩
  exact (measure_mono (subset_univ _)).trans_lt (by have := c.2.2 s; rwa [a.2 s] at this)

/-- The boundary length up to the quantile of `t` is `t`. -/
theorem quant_eq {k : HField} (H : Nic γ k) (hf : bankTotal γ k .right ≠ ⊤) {t : ℝ} (ht : 0 < t) (ht' : ENNReal.ofReal t < bankTotal γ k .right) :
    bankLen γ k .right (Ioc 0 (sInf {x | 0 < x ∧ ENNReal.ofReal t ≤ bankLen γ k .right (Ioc 0 x)})) = ENNReal.ofReal t := by
  have hfin : IsFiniteMeasure (bankLen γ k .right) := ⟨hf.lt_top⟩
  have h1 : t < (bankLen γ k .right univ).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hf).1 ht'
  have h0 : bankLen γ k .right (Iic 0) = 0 := MoT.S34ZA.bank_zero k .right
  have hq := fun x => S24N6C.quant_le (x := x) h0 ht h1
  set x := sInf {x | 0 < x ∧ ENNReal.ofReal t ≤ bankLen γ k .right (Ioc 0 x)} with hx
  have hx0 : 0 < x := (hq 0).1
  have hge : ENNReal.ofReal t ≤ bankLen γ k .right (Ioc 0 x) := ((hq x).2 hx0).1 le_rfl
  refine le_antisymm ?_ hge
  by_contra hlt
  obtain ⟨y, hy, hye⟩ := H.reach .right (ENNReal.ofReal_pos.2 ht) (not_le.1 hlt)
  have h2 : x ≤ y := ((hq y).2 hy).2 hye.ge
  exact hlt ((measure_mono (Ioc_subset_Ioc_right h2)).trans hye.le)

/-- **The tagged bead of the experiment**: a law `Q` and a variable `X` which satisfy `Setup` for the laws of the experiment, and `X q` is almost surely read from the curve. -/
theorem exists_tagged (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) :
    ∃ (Q : Measure (Exper Ω)) (X : Exper Ω → (HField × ℝ) × (Fin 1 → Curve)), Setup γ Q X (expLaw P m (futZ γ h ξ)) ∧
      ∀ᵐ q ∂Q, Tagged γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) q (X q) := by
  have hk : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
    have h1 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    exact ⟨h1 ▸ pow_lt_pow_left₀ hγ.1 h0.le two_ne_zero, by nlinarith [hγ.1, hγ.2]⟩
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hP := hS.coupled.prob
  have hσ := hS.pos
  have hZ0 := hS.bm
  have hp : expo (-Real.cos (π * γ ^ 2 / 4)) = 4 / γ ^ 2 := expo_eq ⟨by linarith [hk.1], hk.2.le⟩
  have hρ := S26TRH.corr_mem hγ
  generalize -Real.cos (π * γ ^ 2 / 4) = ρ at hZ0 hp hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z1, 𝓕, hZ1, h𝓕1, hae1⟩ := Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ0
  obtain ⟨Z, hZ, h𝓕, hZc, hae2⟩ := Pf.S02_C5.exists_good_version hZ1 h𝓕1
  obtain ⟨⟨b0, b1⟩, m', hm'⟩ := Pf.S24_N1.simMin_localTime hσ hρ hZ h𝓕
  have hβ : 0 < 1 - expo ρ / 2 ∧ 1 - expo ρ / 2 ≤ 1 := ⟨b0, by linarith⟩
  have hpath : ∀ᵐ x ∂P, path Z x = path (futZ γ h ξ) x := by
    filter_upwards [hae1, hae2] with x h1 h2
    exact h2.symm.trans (funext h1)
  have hsame : ∀ᵐ x ∂P, Same m' m Z (futZ γ h ξ) x := by
    filter_upwards [hpath, hm'.gaps (by linarith), hm.count] with x h1 h2 h3
    refine ⟨S07E.clock_unique h2 ?_, h1⟩
    rw [h1, hp, show 1 - 4 / γ ^ 2 / 2 = 1 - 2 / γ ^ 2 by ring]
    exact h3
  have hfut : IsFuture γ P h ξ Z := hpath.mono fun x h1 t => congrFun h1 t
  obtain ⟨C, hC, H⟩ := S24N1D.labels_poisson γ hγ' hk.1
  obtain ⟨r, hr, hLB, hPo⟩ := H P h ξ hS.coupled hfut h𝓕 hβ hm'
  have hLi := hLB.mono fun _ h => h.1
  have hT := MoT.S24N6C.tagged_bead γ hγ' hk.1 hσ hρ hZ h𝓕 hβ hm' hr hLi hC hPo
  have hL := S24N6D.n24_N6b2 γ hγ' hσ hρ hZ h𝓕 hβ hm' hLi hT
  have := hT.prob
  have hu : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hμ : IsProbabilityMeasure (tagExp P m' Z) := by unfold tagExp; infer_instance
  set X : Exper Ω → (HField × ℝ) × (Fin 1 → Curve) := fun q => (((tagEntry m' Z r q).1, tagPos γ m' Z r q), (tagEntry m' Z r q).2) with hX
  have om : AEMeasurable X (tagExp P m' Z) := hT.law.1
  have ol : (tagExp P m' Z).map X = (tagBead γ).prod (fillLaw γ) := hT.law.2
  have hprob : IsProbabilityMeasure (tagBead γ) := by
    have h1 : IsProbabilityMeasure ((tagBead γ).prod (fillLaw γ)) := by rw [← ol]; exact (Measure.isProbabilityMeasure_map_iff om).2 inferInstance
    have h2 := h1.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := fillLaw γ), mul_one] at h2
    exact ⟨h2⟩
  have hae' : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → ∀ᵐ q ∂tagExp P m' Z, p q.1.1 := fun {p} hp =>
    tagExp_recPot (S24N6D.recPot_fst hm' hp)
  have hbank : ∀ᵐ q ∂tagExp P m' Z, bankTotal γ (X q).1.1 .right = ENNReal.ofReal (tagY m' Z q) := by
    filter_upwards [hae' hLi, hT.inside] with q h1 h2
    obtain ⟨n, hn⟩ := entry_spec h1 h2.1
    have h3 := h1.bank n _ _ hn .right
    rw [Real.toNNReal_coe] at h3
    exact h3
  have hnic : ∀ᵐ q ∂tagExp P m' Z, 0 < (X q).1.2 ∧ Nic γ (X q).1.1 := by
    refine ae_of_ae_map (p := fun x : (HField × ℝ) × (Fin 1 → Curve) => 0 < x.1.2 ∧ Nic γ x.1.1) om ?_
    rw [ol]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_nic hγ)
  refine ⟨tagExp P m' Z, X, ⟨hμ, om, ol, fun R₁ => ?_, fun ε hε => ?_⟩, ?_⟩
  rotate_left 2
  · filter_upwards [hae' hsame, hae' hLB, hae' (entry_fill hγ hS.coupled), hT.inside, hnic, hbank,
      hae' (Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hS.coupled), hae' (Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hS.coupled)]
      with q h1 h2 h3 h4 h5 h6 hA hQ
    have e1 := tagOpen_congr h1
    have e2 := tagClose_congr h1
    refine ⟨h5.1, h5.2, ?_, ?_, ?_⟩
    · rw [← e1, ← bankY_congr (q := q.1) h1.2, ← bankY_congr (q := (q.1.1, tagOpen m' Z q)) h1.2]
      have h7 : (0 : ℝ) < q.2 * bankY Z q.1 - bankY Z (q.1.1, tagOpen m' Z q) := sub_pos.2 h4.2.2.1
      have h8 : q.2 * bankY Z q.1 - bankY Z (q.1.1, tagOpen m' Z q) < tagY m' Z q := by
        have h9 := h4.2.2.2
        show _ < (Z (tagOpen m' Z q) q.1.1).2 - (Z (tagClose m' Z q) q.1.1).2
        show q.2 * bankY Z q.1 - -(Z (tagOpen m' Z q) q.1.1).2 < _
        have h10 : q.2 * bankY Z q.1 < -(Z (tagClose m' Z q) q.1.1).2 := h9
        linarith
      exact quant_eq h5.2 (by rw [h6]; exact ENNReal.ofReal_ne_top) h7 (by rw [h6]; exact (ENNReal.ofReal_lt_ofReal_iff (h7.trans h8)).2 h8)
    · obtain ⟨k, hn⟩ := entry_spec h2.1 h4.1
      obtain ⟨V, hV, hb, h7, h8⟩ := h2.2 k _ _ hn
      rw [Real.toNNReal_coe] at h7 h8
      have h9 := h3 V _ (tagOpen m' Z q) (tagClose m' Z q) hV hb h7 h8
      rw [e1, e2] at h9
      exact h9
    · have a1 : ∀ᵐ z ∂volume.map (quantumCurve γ (h q.1.1) (ξ q.1.1)).η, ¬ ((quantumCurve γ (h q.1.1) (ξ q.1.1)).η ⁻¹' {z}).Nontrivial := by
        rw [← hA.1, ae_iff]; simpa only [not_not] using hA.2.2.1
      filter_upwards [ae_of_ae_map hQ.2.1.1.measurable.aemeasurable a1] with t ht
      exact (not_nontrivial_iff.1 ht).eq_singleton_of_mem rfl
  · have h1 : tagExp P m' Z {q | R₁ < bankY Z q.1} ≠ 0 := fun h0 => by
      have h2 := (MoT.Sk24t.thm24_6 (show Zip.Range γ from hγ)).2.1 (max R₁ 0)
      have hA : MeasurableSet (longBead γ (max R₁ 0) ×ˢ (univ : Set (Fin 1 → Curve))) :=
        (measurableSet_lt measurable_const ((S24N12.measurable_bank γ .right).comp measurable_fst)).prod MeasurableSet.univ
      have h3 : tagExp P m' Z (X ⁻¹' (longBead γ (max R₁ 0) ×ˢ univ)) = 0 := by
        refine measure_mono_null_ae ?_ h0
        filter_upwards [hbank, ae_facts (Pf.S02_C0.ae_eval_zero hZ) hm' (hT.inside.mono fun _ h => ⟨h.1, h.2.1⟩)] with q a1 a2 a3
        have a4 : ENNReal.ofReal (max R₁ 0) < bankTotal γ (X q).1.1 .right := a3.1
        rw [a1, ENNReal.ofReal_lt_ofReal_iff'] at a4
        have a5 : tagY m' Z q ≤ bankY Z q.1 := a2.tagY_le
        exact (le_max_left _ _).trans_lt (a4.1.trans_le a5)
      rw [← Measure.map_apply_of_aemeasurable om hA, ol, Measure.prod_prod, measure_univ, mul_one] at h3
      exact h2.ne' h3
    refine ⟨(tagExp P m' Z {q | R₁ < bankY Z q.1})⁻¹, ENNReal.inv_ne_top.2 h1, fun R hR S => ?_⟩
    rw [expLaw_congr hm' hsame R, Sk26.expLaw, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 (measure_mono fun q hq => lt_of_le_of_lt hR hq)) (Measure.restrict_apply_le _ _)
  · have h1 : ∀ᶠ s : ℝ in atTop, tvDist (cond (tagExp P m' Z) {q | s < tagY m' Z q}) (cond (tagExp P m' Z) {q | s < bankY Z q.1}) < ε / 2 :=
      hL.close.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 h1
    refine ⟨max R₁ 1, by positivity, fun R hR W hW => ?_⟩
    have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
    have htv := hR₁ R ((le_max_left _ _).trans hR)
    rw [expLaw_congr hm' hsame R]
    have hA : MeasurableSet (longBead γ R ×ˢ (univ : Set (Fin 1 → Curve))) :=
      (measurableSet_lt measurable_const ((S24N12.measurable_bank γ .right).comp measurable_fst)).prod MeasurableSet.univ
    have h2 : ({q | R < tagY m' Z q} : Set (Exper Ω)) =ᵐ[tagExp P m' Z] X ⁻¹' (longBead γ R ×ˢ univ) := by
      refine Filter.eventuallyEqSet_iff.2 (hbank.mono fun q hq => ?_)
      show R < tagY m' Z q ↔ ENNReal.ofReal R < bankTotal γ (X q).1.1 .right ∧ True
      rw [hq, ENNReal.ofReal_lt_ofReal_iff', and_true]
      exact ⟨fun h => ⟨h, hR0.trans h⟩, fun h => h.1⟩
    have h3 : cond (tagExp P m' Z) {q | R < tagY m' Z q} {q | X q ∈ W} = ((cond (tagBead γ) (longBead γ R)).prod (fillLaw γ)) W := by
      have e : cond ((tagBead γ).prod (fillLaw γ)) (longBead γ R ×ˢ univ) = (cond (tagBead γ) (longBead γ R)).prod (fillLaw γ) := by
        rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, mul_one, ← Measure.prod_restrict,
          Measure.restrict_univ, Measure.prod_smul_left]
      rw [← e, ← ol, Sk24t.cond_congr h2, ← Sk24t.map_cond om hA, Measure.map_apply_of_aemeasurable (om.mono_ac cond_absolutelyContinuous) hW]
      rfl
    have hWn : NullMeasurableSet {q | X q ∈ W} (tagExp P m' Z) := om.nullMeasurableSet_preimage hW
    have hfa := finite_cond (μ := tagExp P m' Z) {q | R < tagY m' Z q}
    have hfb := finite_cond (μ := tagExp P m' Z) {q | R < bankY Z q.1}
    have h4 := tv_int (μ := tagExp P m' Z) {q | R < tagY m' Z q} {q | R < bankY Z q.1} (g := {q | X q ∈ W}.indicator 1)
      ((aemeasurable_const (b := (1 : ℝ))).indicator₀ hWn) (fun q => by by_cases h : q ∈ {q | X q ∈ W} <;> simp [h])
    have hint : ∀ A, ∫ q, {q | X q ∈ W}.indicator (1 : Exper Ω → ℝ) q ∂cond (tagExp P m' Z) A = (cond (tagExp P m' Z) A).real {q | X q ∈ W} := fun A =>
      by rw [integral_indicator₀ (hWn.mono_ac cond_absolutelyContinuous)]; simp
    rw [hint, hint] at h4
    show cond (tagExp P m' Z) {q | R < bankY Z q.1} {q | X q ∈ W} ≤ _
    rw [← h3]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (cond (tagExp P m' Z) {q | R < bankY Z q.1}) {q | X q ∈ W})]
    have h5 := (abs_le.1 h4).1
    have h6 : (cond (tagExp P m' Z) {q | R < bankY Z q.1} {q | X q ∈ W}).toReal ≤ (cond (tagExp P m' Z) {q | R < tagY m' Z q} {q | X q ∈ W}).toReal +
        2 * (tvDist (cond (tagExp P m' Z) {q | R < tagY m' Z q}) (cond (tagExp P m' Z) {q | R < bankY Z q.1})).toReal := by
      simp only [Measure.real] at h5; linarith
    refine (ENNReal.ofReal_le_ofReal h6).trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_toReal_le ?_))
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    refine (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans ?_
    refine (mul_le_mul_right htv.le _).trans ?_
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

end MoT.Num.N24_10
