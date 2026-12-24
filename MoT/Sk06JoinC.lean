import MoT.S03F5
import MoT.S06O3
import MoT.S06O4
import MoT.S06P1BJ1
import MoT.S06P1BO4s

/-!
# The join of Lemma 6.2 from 3.F5, 6.O3, 6.O4, `S06P1B.modes_random`, `S06P1B.seen_nullMeasurable`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc6 S05M6

/-- Independence of a σ-algebra from two others together, all of them measurable up to null sets. -/
theorem indep_sup {Ω : Type} {𝒮 ℒ ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h1 : ∀ A, MeasurableSet[𝒮] A → NullMeasurableSet A P) (h2 : ∀ A, MeasurableSet[ℒ] A → NullMeasurableSet A P)
    (h3 : ∀ A, MeasurableSet[ℛ] A → NullMeasurableSet A P)
    (h : ∀ A B C, MeasurableSet[𝒮] A → MeasurableSet[ℒ] B → MeasurableSet[ℛ] C → P (A ∩ B ∩ C) = P (A ∩ B) * P C) :
    Indep ℛ (𝒮 ⊔ ℒ) P := by
  let N : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let Q : @Measure Ω N := P.completion
  have hQ : ∀ s, Q s = P s := fun s => congrFun (Measure.coe_completion P) s
  have : @IsProbabilityMeasure Ω N Q := ⟨by rw [hQ]; exact measure_univ⟩
  let T : Set (Set Ω) := {s | ∃ A B, MeasurableSet[𝒮] A ∧ MeasurableSet[ℒ] B ∧ s = A ∩ B}
  have hT : IsPiSystem T := by
    rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ -
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', by ext; simp only [mem_inter_iff]; tauto⟩
  have hg : 𝒮 ⊔ ℒ = MeasurableSpace.generateFrom T := by
    refine le_antisymm (sup_le (fun A hA => ?_) fun B hB => ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, MeasurableSet.univ, by simp⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, B, MeasurableSet.univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : 𝒮 ≤ 𝒮 ⊔ ℒ) _ hA) ((le_sup_right : ℒ ≤ 𝒮 ⊔ ℒ) _ hB)
  have key : @Indep Ω (𝒮 ⊔ ℒ) ℛ N Q := by
    refine @IndepSets.indep Ω (𝒮 ⊔ ℒ) ℛ N Q _ T {s | MeasurableSet[ℛ] s} (sup_le h1 h2) h3 hT (@MeasurableSpace.isPiSystem_measurableSet Ω ℛ) hg
      (@MeasurableSpace.generateFrom_measurableSet Ω ℛ).symm ?_
    rw [IndepSets_iff]
    rintro _ C ⟨A, B, hA, hB, rfl⟩ hC
    rw [hQ, hQ, hQ]; exact h A B C hA hB hC
  rw [Indep_iff] at key ⊢
  intro C E hC hE
  have := key E C hE hC
  rw [hQ, hQ, hQ] at this
  rw [inter_comm, this, mul_comm]

theorem regular_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [Lib.N25_2.regular_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]
  simp

/-- The component field of Lemma 6.2 has the properties of Lemma 6.1. -/
theorem good_6_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (D : Anc6.Frame) {Ω : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld D.win} {F : Ω → ℂ → ℂ} {U V : Ω → ℂ} (hh : FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h)
    (hF : ∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) (hU : Measurable[𝒟] U) (hV : Measurable[𝒟] V)
    (hE : ∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω)) : ∀ᵐ ω ∂P, GoodModes (chg γ quantumStrip (F ω) (h ω)) := by
  let cD : ℝ := match D with
    | .half => 0
    | .disk => -(Q γ - (w + 2 - 2) / (2 * γ))
  let p : Ω → Fin 3 → ℂ := fun ω => ![U ω, V ω, 0]
  let c : Ω → Fin 3 → ℝ := fun _ => ![2 / γ, -((w + 2) / γ), cD]
  have hm : (fun ω => D.mean γ (w + 2) (U ω) (V ω)) = fun ω z => ∑ j, c ω j * Real.log ‖z - p ω j‖ := by
    funext ω z
    cases D <;> simp [Frame.mean, Fin.sum_univ_three, c, p, cD] <;> ring
  rw [hm] at hh
  have hk : ∀ {α : Type} [MeasurableSpace α] [Zero α] {f : Ω → α}, Measurable[𝒟] f → KnownBy 𝒟 P (univ.indicator f) :=
    fun {_ _ _ f} h => ⟨f, h, by simp⟩
  have hout : ∀ {z : ℂ}, z ∈ frontier (points D.win) → z ∉ points D.win := fun {z} hz h' => by
    have := D.win.isOpen.frontier_eq ▸ hz
    exact this.2 h'
  have hj := MoT.S06P1B.modes_random hγ D.model (m' := 0) (p' := fun _ _ => 0) (c' := fun _ _ => 0) hh (fun z hz => hk (hF z hz))
    (fun j => hk (by fin_cases j <;> simp only [p] <;> first | exact hU | exact hV | exact measurable_const))
    (fun j => hk measurable_const) (fun j => j.elim0) (fun j => j.elim0) ?_
  · filter_upwards [hj] with ω h1
    have h2 := h1 (mem_univ _) 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, regular_zero] at h2
    exact S06O3.goodModes_of_modeGood h2
  · filter_upwards [hE] with ω h1 _
    refine ⟨h1.conf, fun j => ?_, fun j => j.elim0⟩
    rintro ⟨z, hz, hzj⟩
    have hz' : F ω z ∈ points D.win := h1.conf.maps hz
    fin_cases j
    · have e : F ω z = U ω := by simpa [p] using hzj
      exact hout h1.tip (e ▸ hz')
    · have e : F ω z = V ω := by simpa [p] using hzj
      exact hout h1.force (e ▸ hz')
    · have h0 : F ω z = 0 := by simpa [p] using hzj
      cases hD : D with
      | half =>
        subst hD
        have := S03F1.mem_half.1 (show F ω z ∈ points hWin from hz')
        rw [h0] at this; simp at this
      | disk => exact h1.zero hD ⟨z, hz, h0⟩

/-- **Lemma 6.2.** -/
theorem lemma_6_2 : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w),
    IsGaussField rightStrip mixKer mixField ∧
    ∀ (D : Anc6.Frame) (Ω : Type) (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
      (h : Ω → Fld D.win) (F : Ω → ℂ → ℂ) (U V : Ω → ℂ),
      FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h →
      (∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) →
      Measurable[𝒟] U → Measurable[𝒟] V →
      (∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω)) →
      ∀ _hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) A,
      let H : Ω → Fld quantumStrip := fun ω => chg γ quantumStrip (F ω) (h ω)
      let d := wedgeDrift γ w
      let rad : ℝ≥0 → Ω → ℝ := fun t ω => (mode 0 (H ω) t - mode 0 (H ω) 0 - d * t) / √2
      let lat : Ω → ℕ → ℝ≥0 → ℝ := fun ω n t =>
        mode (n + 1) (H ω) t - Real.exp (-((n + 1 : ℕ) : ℝ) * t) * mode (n + 1) (H ω) 0
      (∀ᵐ ω ∂P, GoodModes (H ω)) ∧
      (∀ n, ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧ (fun ω => mode n (H ω) 0) =ᵐ[P] a) ∧
      HasLawOn P (fun ω => fresh d (H ω)) mixField ∧
      Indep (seen 𝒟 D F h) (MeasurableSpace.comap (fun ω => fresh d (H ω)) inferInstance) P ∧
      IsBrownianReal rad P ∧
      Indep (MeasurableSpace.comap (fun ω t => rad t ω) inferInstance)
        (seen 𝒟 D F h ⊔ MeasurableSpace.comap lat inferInstance) P := by
  intro γ w hγ hw
  refine ⟨S03F5.isGaussField_mixField, ?_⟩
  intro D Ω 𝒟 mΩ P h F U V hh hF hU hV hE hpin H d rad lat
  have hP := hh.prob
  have hgood : ∀ᵐ ω ∂P, GoodModes (H ω) := good_6_2 hγ D hh hF hU hV hE
  obtain ⟨h2, h3, h4⟩ := S06O4.beyond_cut_univ hγ D hh hF hE hgood hpin
  obtain ⟨Ψ, mΨ, hΨ⟩ := S03F5.fresh_paths
  obtain ⟨-, hread⟩ := hΨ hgood h3
  have hlaw : HasLawOn mixField Ψ S03F5.mixPaths := by
    have h5 := (hΨ hgood h3).1
    refine ⟨mΨ.aemeasurable, ?_⟩
    rw [← h5.2, ← h3.2]
    exact (AEMeasurable.map_map_of_aemeasurable mΨ.aemeasurable h3.1)
  let a0' : Fld rightStrip → ℝ≥0 → ℝ := fun G t => (Ψ G).1 t / √2
  let a1 : Fld rightStrip → ℕ → ℝ≥0 → ℝ := fun G n t => (Ψ G).2 n t
  have hfm : AEMeasurable (fun ω => fresh d (H ω)) P := h3.1
  have hfl : P.map (fun ω => fresh d (H ω)) = mixField := h3.2
  have key : ∀ᵐ ω ∂P, (∀ t, rad t ω = a0' (fresh d (H ω)) t) ∧ ∀ n t, lat ω n t = a1 (fresh d (H ω)) n t := by
    filter_upwards [hread] with ω h1
    exact ⟨fun t => congrArg (· / √2) (h1 t).1, fun n t => (h1 t).2 n⟩
  have ev : ∀ t : ℝ≥0, Measurable fun b : HalfPath => b t := fun t => (continuous_eval_const t).measurable
  have p0 : Measurable fun (b : HalfPath) (t : ℝ≥0) => b t / √2 := measurable_pi_iff.2 fun t => (ev t).div_const _
  have p1 : Measurable fun (b : ℕ → HalfPath) (n : ℕ) (t : ℝ≥0) => b n t :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun t => (ev t).comp (measurable_pi_apply n)
  have m0 : Measurable a0' := p0.comp (measurable_fst.comp mΨ)
  have m1 : Measurable a1 := p1.comp (measurable_snd.comp mΨ)
  have hind : IndepFun a0' a1 mixField := by
    have : IsProbabilityMeasure mixField := by unfold mixField; infer_instance
    have h5 : IndepFun (fun G => (Ψ G).1) (fun G => (Ψ G).2) mixField := by
      refine (indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp mΨ).aemeasurable (measurable_snd.comp mΨ).aemeasurable).2 ?_
      have e1 : mixField.map (fun G => (Ψ G).1) = S03F5.mixRad := by
        rw [show (fun G => (Ψ G).1) = Prod.fst ∘ Ψ from rfl, ← Measure.map_map measurable_fst mΨ, hlaw.2]
        exact measurePreserving_fst.map_eq
      have e2 : mixField.map (fun G => (Ψ G).2) = Measure.infinitePi fun n : ℕ => S03F5.mixMode (n + 1) := by
        rw [show (fun G => (Ψ G).2) = Prod.snd ∘ Ψ from rfl, ← Measure.map_map measurable_snd mΨ, hlaw.2]
        exact measurePreserving_snd.map_eq
      show mixField.map (fun G => ((Ψ G).1, (Ψ G).2)) = (mixField.map fun G => (Ψ G).1).prod (mixField.map fun G => (Ψ G).2)
      rw [e1, e2]; exact hlaw.2
    exact h5.comp p0 p1
  have hr : (fun ω t => rad t ω) =ᵐ[P] fun ω => a0' (fresh d (H ω)) :=
    key.mono fun ω h => funext h.1
  have hl : lat =ᵐ[P] fun ω => a1 (fresh d (H ω)) :=
    key.mono fun ω h => funext fun n => funext (h.2 n)
  refine ⟨hgood, h2, h3, h4, ?_, ?_⟩
  · have hB : IsBrownianReal (fun t ω => a0' (fresh d (H ω)) t) P := by
      refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ω => ((Ψ (fresh d (H ω))).1.continuous.div_const _)⟩
      have hg : Measurable fun b : HalfPath => I.restrict fun t : ℝ≥0 => b t / √2 := (Finset.measurable_restrict I).comp p0
      have hX : HasLaw (fun ω => (Ψ (fresh d (H ω))).1) S03F5.mixRad P := by
        refine ⟨(measurable_fst.comp mΨ).comp_aemeasurable hfm, ?_⟩
        have h5 : P.map (fun ω => Ψ (fresh d (H ω))) = S03F5.mixPaths := (hΨ hgood h3).1.2
        have h6 : (P.map fun ω => Ψ (fresh d (H ω))).map Prod.fst = P.map fun ω => (Ψ (fresh d (H ω))).1 :=
          AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (mΨ.comp_aemeasurable hfm)
        rw [← h6, h5]
        exact measurePreserving_fst.map_eq
      have hY : HasLaw (fun b : HalfPath => I.restrict fun t : ℝ≥0 => b t / √2) (BrownianReal.projectiveFamily I) S03F5.mixRad := by
        have hs : Measurable fun w : HalfPath => √2 • w := (continuous_const_smul _).measurable
        refine ⟨hg.aemeasurable, ?_⟩
        unfold S03F5.mixRad
        rw [Measure.map_map hg hs, ← (isWiener_wiener.hasLaw I).map_eq]
        refine congrArg (fun f => wiener.map f) (funext fun w => funext fun t => ?_)
        show √2 * w t / √2 = w t
        field_simp
      exact hY.comp hX
    refine ⟨hB.toIsPreBrownianReal.congr fun t => key.mono fun ω h => (h.1 t).symm, ?_⟩
    filter_upwards [key, hB.cont] with ω h1 h5
    simpa only [h1.1] using h5
  · have hnull : ∀ {β : Type} [MeasurableSpace β] {f : Ω → β} {g : Fld rightStrip → β}, Measurable g → (f =ᵐ[P] fun ω => g (fresh d (H ω))) →
        ∀ A, MeasurableSet[MeasurableSpace.comap f inferInstance] A → NullMeasurableSet A P := by
      rintro β _ f g hg hfg _ ⟨B, hB, rfl⟩
      exact ((hg.comp_aemeasurable hfm).congr hfg.symm).nullMeasurable hB
    refine indep_sup (fun A hA => MoT.S06P1B.seen_nullMeasurable D hh.le (by simpa using hh.meas) (fun z hz => ⟨_, hF z hz, ae_eq_rfl⟩) (hE.mono fun ω h => h.conf) hA)
      (hnull m1 hl) (hnull m0 hr) ?_
    rintro A _ _ hA ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
    have hmap : ∀ G, MeasurableSet G → P ((fun ω => fresh d (H ω)) ⁻¹' G) = mixField G := fun G hG => by
      rw [← hfl, Measure.map_apply_of_aemeasurable hfm hG]
    have hsp : ∀ G, MeasurableSet G → P (A ∩ (fun ω => fresh d (H ω)) ⁻¹' G) = P A * mixField G := fun G hG => by
      rw [(Indep_iff _ _ _).1 h4 A _ hA ⟨G, hG, rfl⟩, hmap G hG]
    have eC : (fun ω t => rad t ω) ⁻¹' C =ᵐ[P] (fun ω => fresh d (H ω)) ⁻¹' (a0' ⁻¹' C) := by
      filter_upwards [hr] with ω h; exact congrArg (· ∈ C) h
    have e3 := (indepFun_iff_measure_inter_preimage_eq_mul.1 hind) C B hC hB
    have eAB : A ∩ lat ⁻¹' B =ᵐ[P] A ∩ (fun ω => fresh d (H ω)) ⁻¹' (a1 ⁻¹' B) := by
      filter_upwards [hl] with ω h; exact congrArg (fun x => ω ∈ A ∧ x ∈ B) h
    have eABC : A ∩ lat ⁻¹' B ∩ (fun ω t => rad t ω) ⁻¹' C =ᵐ[P] A ∩ (fun ω => fresh d (H ω)) ⁻¹' (a1 ⁻¹' B) ∩
        (fun ω => fresh d (H ω)) ⁻¹' (a0' ⁻¹' C) := by
      filter_upwards [hl, hr] with ω h h'; exact congrArg₂ (fun x y => (ω ∈ A ∧ x ∈ B) ∧ y ∈ C) h h'
    rw [measure_congr eABC, measure_congr eAB, measure_congr eC, inter_assoc, ← preimage_inter,
      hsp _ ((m1 hB).inter (m0 hC)), hsp _ (m1 hB), hmap _ (m0 hC), mul_assoc, inter_comm]
    congr 1
    rw [mul_comm]
    exact e3

end MoT.Sk06
