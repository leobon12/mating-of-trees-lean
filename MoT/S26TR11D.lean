import MoT.S26TR11C
import MoT.S26TR11G
import MoT.S26TR9D
import MoT.S26TRH
import MoT.S24N6D
import MoT.S24N1D
import MoT.S24N6C
import MoT.S26TR11LC

/-!
# 26.Tr11, part D: the tagged beads of the coupling

`exists_tagData`: on the coupling there are fields with a tag, `O n`, which are the blocks of the tagged beads (part C); what is almost sure for the law
`Sk24.tagBead` holds for them, and limits under `Sk24.tagBead` given `y > R` are limits on the coupling (24.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26 MoT.S26TR9
open MoT.S26B (Lift)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- The tagged beads of the coupling, in the charts of a list: field and position of the tag. -/
structure TagData (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (m : ℝ≥0 → Ω → ℝ≥0) (R : ℕ → ℝ≥0) (Q : Measure (Joint Ω))
    (O : ℕ → Joint Ω → HField × ℝ) : Prop where
  meas : ∀ n, AEMeasurable (O n) Q
  prop : ∀ {p : HField × ℝ → Prop}, (∀ᵐ q ∂tagBead γ, p q) → ∀ᵐ w ∂Q, ∀ n, p (O n w)
  lim : ∀ (f : ℝ → HField × ℝ → ℝ) (a : ℝ), (∀ r, AEMeasurable (f r) (tagBead γ)) → (∀ r x, |f r x| ≤ 1) →
    Tendsto (fun r => ∫ q, f r q ∂cond (tagBead γ) (longBead γ r)) atTop (𝓝 a) → Tendsto (fun n => ∫ w, f (R n) (O n w) ∂Q) atTop (𝓝 a)
  bank : ∀ᵐ w ∂Q, ∀ n, (bankTotal γ (O n w).1 .right).toReal = tagY m (futZ γ h ξ) (w.2 n)
  time : ∀ n, AEMeasurable (fun w : Joint Ω => tagOpen m (futZ γ h ξ) (w.2 n)) Q ∧ AEMeasurable (fun w : Joint Ω => tagClose m (futZ γ h ξ) (w.2 n)) Q
  lift : ∀ᵐ w ∂Q, ∀ n, ∃ F β, Lift γ (h (w.2 n).1.1) (quantumCurve γ (h (w.2 n).1.1) (ξ (w.2 n).1.1)) (tagOpen m (futZ γ h ξ) (w.2 n))
    (tagClose m (futZ γ h ξ) (w.2 n)) F (O n w).1 β ∧ β (tagOpen m (futZ γ h ξ) (w.2 n)) = pt 0 ∧ β (tagClose m (futZ γ h ξ) (w.2 n)) = pole

theorem finite_cond {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (A : Set X) : IsFiniteMeasure (cond μ A) := by
  by_cases hA : μ A = 0
  · rw [cond_eq_zero_of_meas_eq_zero hA]; infer_instance
  · have := cond_isProbabilityMeasure hA; infer_instance

/-- Two conditions which are close in total variation, for functions which are only almost everywhere measurable. -/
theorem tv_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (A B : Set X) {g : X → ℝ} (hg : AEMeasurable g μ)
    (hb : ∀ x, |g x| ≤ 1) : |∫ x, g x ∂cond μ A - ∫ x, g x ∂cond μ B| ≤ 2 * (tvDist (cond μ A) (cond μ B)).toReal := by
  have := finite_cond (μ := μ) A
  have := finite_cond (μ := μ) B
  set k : X → ℝ := fun x => max (-1) (min 1 (hg.mk g x)) with hk
  have hkm : Measurable k := measurable_const.max (measurable_const.min hg.measurable_mk)
  have hkb : ∀ x, |k x| ≤ 1 := fun x => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hke : g =ᵐ[μ] k := hg.ae_eq_mk.mono fun x hx => by
    have := abs_le.1 (hb x)
    show g x = max (-1) (min 1 (hg.mk g x))
    rw [← hx, min_eq_right this.2, max_eq_right this.1]
  have e : ∀ A, ∫ x, g x ∂cond μ A = ∫ x, k x ∂cond μ A := fun A => integral_congr_ae (cond_absolutelyContinuous.ae_le hke)
  rw [e, e]
  exact QuantumZipper.TV.abs_integral_sub_le hkm hkb

omit [MeasurableSpace Ω] in
/-- The entry of the tagged bead is in the list. -/
theorem entry_spec {Z : ℝ≥0 → Ω → ℝ × ℝ} {r : Ω → RawChain (Dec hWin 1)} {q : Exper Ω}
    (hL : Lists γ (path m q.1.1) (path Z q.1.1) (r q.1.1)) (hs : tagLab m Z q ∈ gapLabels (path m q.1.1)) :
    ∃ n, r q.1.1 n = some ((tagLab m Z q : ℝ), tagEntry m Z r q) := by
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := hL.each _ hs
  have h4 : entryAt (r q.1.1) (tagLab m Z q) = n := by
    have hne : {n | (r q.1.1 n).isSome ∧ lab (r q.1.1) n = (tagLab m Z q : ℝ)}.Nonempty := ⟨n, h1, h2⟩
    exact h3 _ (Nat.sInf_mem hne)
  refine ⟨n, ?_⟩
  unfold tagEntry
  rw [h4]
  obtain ⟨⟨s, p⟩, hp⟩ := Option.isSome_iff_exists.1 h1
  have h5 : s = (tagLab m Z q : ℝ) := by rw [← h2]; simp [lab, hp]
  rw [hp, h5]; rfl

theorem exists_tagData (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {N : Measure (Ω × ℝ≥0)}
    {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) : ∃ O, TagData γ h ξ m R Q O := by
  have hk : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
    have h1 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    exact ⟨h1 ▸ pow_lt_pow_left₀ hγ.1 h0.le two_ne_zero, by nlinarith [hγ.1, hγ.2]⟩
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hP := hS.coupled.prob
  have hQp := hQ.prob
  have hσ := hS.pos
  have hZ0 := hS.bm
  have hp : expo (-Real.cos (π * γ ^ 2 / 4)) = 4 / γ ^ 2 := expo_eq ⟨by linarith [hk.1], hk.2.le⟩
  have hρ := S26TRH.corr_mem hγ
  generalize -Real.cos (π * γ ^ 2 / 4) = ρ at hZ0 hp hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  -- a good version with its local time, as in 26.Tr9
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
  -- the law of the tagged bead
  set o : Exper Ω → HField × ℝ := fun q => ((tagEntry m' Z r q).1, tagPos γ m' Z r q) with ho
  have om : AEMeasurable o (tagExp P m' Z) := measurable_fst.comp_aemeasurable hT.law.1
  have ol : (tagExp P m' Z).map o = tagBead γ := by
    have h1 := congrArg (Measure.map Prod.fst) hT.law.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hT.law.1, Measure.map_fst_prod, measure_univ, one_smul] at h1
  have hms : ∀ n, Measurable fun w : Joint Ω => w.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
  have hQ2 : ∀ n, Q.map (fun w => w.2 n) = expLaw P m' Z (R n) := fun n => (hQ.exper n).trans (expLaw_congr hm' hsame _)
  have hae : ∀ {p : Exper Ω → Prop}, (∀ᵐ q ∂tagExp P m' Z, p q) → ∀ᵐ w ∂Q, ∀ n, p (w.2 n) := fun {p} hp => ae_all_iff.2 fun n =>
    ae_of_ae_map (hms n).aemeasurable (by rw [hQ2 n]; exact (expLaw_ac _).ae_le hp)
  have hae' : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 := fun {p} hp =>
    hae (p := fun q => p q.1.1) (tagExp_recPot (S24N6D.recPot_fst hm' hp))
  have hbank : ∀ᵐ q ∂tagExp P m' Z, bankTotal γ (o q).1 .right = ENNReal.ofReal (tagY m' Z q) := by
    filter_upwards [tagExp_recPot (S24N6D.recPot_fst hm' hLi), hT.inside] with q h1 h2
    obtain ⟨n, hn⟩ := entry_spec h1 h2.1
    have h3 := h1.bank n _ _ hn .right
    rw [Real.toNNReal_coe] at h3
    exact h3
  refine ⟨fun n w => o (w.2 n), ⟨fun n => ?_, fun {p} hp => ?_, fun f a hf hb hlim => ?_, ?_, fun n => ?_, ?_⟩⟩
  · refine AEMeasurable.comp_measurable (g := o) ?_ (hms n)
    rw [hQ2 n]; exact om.mono_ac (expLaw_ac _)
  · exact hae (ae_of_ae_map om (by rw [ol]; exact hp))
  · -- limits
    have h1 : ∀ s : ℝ, 0 ≤ s → ∫ x, f s x ∂cond (tagBead γ) (longBead γ s) = ∫ q, f s (o q) ∂cond (tagExp P m' Z) {q | s < tagY m' Z q} := by
      intro s hs
      have hA : MeasurableSet (longBead γ s) := measurableSet_lt measurable_const ((Lim.measurable_bank γ .right).comp measurable_fst)
      have h2 : ({q | s < tagY m' Z q} : Set (Exper Ω)) =ᵐ[tagExp P m' Z] o ⁻¹' longBead γ s := by
        refine Filter.eventuallyEqSet_iff.2 (hbank.mono fun q hq => ?_)
        show s < tagY m' Z q ↔ ENNReal.ofReal s < bankTotal γ (o q).1 .right
        rw [hq, ENNReal.ofReal_lt_ofReal_iff']
        exact ⟨fun h => ⟨h, hs.trans_lt h⟩, fun h => h.1⟩
      have hfs : AEMeasurable (f s) (cond ((tagExp P m' Z).map o) (longBead γ s)) := by
        rw [ol]; exact (hf s).mono_ac cond_absolutelyContinuous
      rw [Lim.cond_congr h2, ← ol, ← Lim.map_cond om hA, integral_map (om.mono_ac cond_absolutelyContinuous)]
      rw [Lim.map_cond om hA]; exact hfs.aestronglyMeasurable
    have h3 : ∀ s : ℝ, |∫ q, f s (o q) ∂cond (tagExp P m' Z) {q | s < tagY m' Z q} - ∫ q, f s (o q) ∂expLaw P m' Z s| ≤
        2 * (tvDist (cond (tagExp P m' Z) {q | s < tagY m' Z q}) (cond (tagExp P m' Z) {q | s < bankY Z q.1})).toReal := fun s =>
      tv_int _ _ ((ol ▸ hf s : AEMeasurable (f s) ((tagExp P m' Z).map o)).comp_aemeasurable om) fun q => hb s _
    have h4 : Tendsto (fun s : ℝ => 2 * (tvDist (cond (tagExp P m' Z) {q | s < tagY m' Z q}) (cond (tagExp P m' Z) {q | s < bankY Z q.1})).toReal)
        atTop (𝓝 0) := by
      have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL.close).const_mul 2
      simpa using this
    have h5 := squeeze_zero_norm (fun s => by rw [Real.norm_eq_abs]; exact h3 s) h4
    have h6 : Tendsto (fun s : ℝ => ∫ q, f s (o q) ∂expLaw P m' Z s) atTop (𝓝 a) := by
      have h7 := (hlim.congr' ((eventually_ge_atTop 0).mono h1)).sub h5
      simpa using h7
    refine (h6.comp (NNReal.tendsto_coe_atTop.2 hQ.scale.2.1)).congr fun n => ?_
    show ∫ q, f (R n) (o q) ∂expLaw P m' Z (R n) = _
    rw [← hQ2 n, integral_map (hms n).aemeasurable]
    rw [hQ2 n]
    exact (((ol ▸ hf _ : AEMeasurable (f (R n)) ((tagExp P m' Z).map o)).comp_aemeasurable om).mono_ac (expLaw_ac _)).aestronglyMeasurable
  · filter_upwards [hae hbank, hae' hsame, hae (ae_facts (Pf.S02_C0.ae_eval_zero hZ) hm' (hT.inside.mono fun _ h => ⟨h.1, h.2.1⟩)), hQ.bead]
      with w h1 h2 h3 h4 n
    have h5 : (0 : ℝ) ≤ tagY m' Z (w.2 n) := by
      have h6 := ((h3 n).gap.right (tagOpen m' Z (w.2 n)) (h3 n).gap.lt.le).2
      exact sub_nonneg.2 h6
    rw [h1 n, ENNReal.toReal_ofReal h5, tagY_congr (h2 n)]
  · -- the times
    have h1 : (tagExp P m' Z).map (fun q => q.1.1) ≪ P := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [Measure.map_apply (show Measurable fun q : Exper Ω => q.1.1 from measurable_fst.comp measurable_fst) hA]
      exact measure_eq_zero_iff_ae_notMem.2 (tagExp_recPot (S24N6D.recPot_fst hm' (measure_eq_zero_iff_ae_notMem.1 h0)))
    have hZm : Measurable fun p : Ω × ℝ≥0 => Z p.2 p.1 :=
      (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : Ω) => Z t ω) hZc
        fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl).comp measurable_swap
    obtain ⟨-, h2, h3⟩ := aem_tagLab hZm (fun t => ((hm'.adapted t).mono (𝓕.le t) le_rfl).aemeasurable) hm'.clock h1 (hT.inside.mono fun q hq => hq.2.2.2.le)
    have h4 : ∀ᵐ w ∂Q, Same m' m Z (futZ γ h ξ) (w.2 n).1.1 := (hae' hsame).mono fun w hw => hw n
    have h5 : ∀ {f : Exper Ω → ℝ≥0}, AEMeasurable f (tagExp P m' Z) → AEMeasurable (fun w : Joint Ω => f (w.2 n)) Q := fun {f} hf =>
      AEMeasurable.comp_measurable (g := f) (by rw [hQ2 n]; exact hf.mono_ac (expLaw_ac _)) (hms n)
    exact ⟨(h5 h2).congr (h4.mono fun w hw => tagOpen_congr hw), (h5 h3).congr (h4.mono fun w hw => tagClose_congr hw)⟩
  · filter_upwards [hae' hsame, hae' hLB, hae' (entry_lift hγ hS.coupled), hae hT.inside] with w h1 h2 h3 h4 n
    obtain ⟨k, hn⟩ := entry_spec (h2 n).1 (h4 n).1
    obtain ⟨V, hV, hb, h5, h6⟩ := (h2 n).2 k _ _ hn
    rw [Real.toNNReal_coe] at h5 h6
    have h7 := h3 n V _ (tagOpen m' Z (w.2 n)) (tagClose m' Z (w.2 n)) hV hb h5 h6
    rw [tagOpen_congr (h1 n), tagClose_congr (h1 n)] at h7
    exact h7

end MoT.S26TR11
