import MoT.S26TR15D
import MoT.S26DU
import MoT.S02C10C
import MoT.Pf.S27_G1
import MoT.Sk26a

/-!
# 26.Tr15: given the sampled path the rooted disks at the jumps are independent, with the law of the disk of the size of the jump

For the second one: the marks `(e, ζ)` are independent given the sampled path (2.C10c), the
decoder of 26.Tr7 turns them into the timed disks, and the kernel is `S26TR15.n26_Tr15a`. The null set of sizes of `S26TR15.n26_Tr15a` is not met by any jump
(`good_sizes`), since the sizes have a density under the gap measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR15

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.Pf.S02_C0
open MoT.S02C9 (Mk endp pts measurable_endp)
open MoT.Sk02x (axPt IsShape shapeLaw)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The points of the two open axes whose size is not in `E`. -/
def offNull (E : Set ℝ) : Set (ℝ × ℝ) := {w | (0 < w.1 ∧ w.2 = 0 ∧ w.1 ∉ E) ∨ (w.1 = 0 ∧ 0 < w.2 ∧ w.2 ∉ E)}

theorem measurableSet_offNull {E : Set ℝ} (hE : MeasurableSet E) : MeasurableSet (offNull E) :=
  ((measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_eq_fun measurable_snd measurable_const).inter (measurable_fst hE.compl))).union
    ((measurableSet_eq_fun measurable_fst measurable_const).inter ((measurableSet_lt measurable_const measurable_snd).inter (measurable_snd hE.compl)))

theorem axPt_offNull {E : Set ℝ} (b : Bool) {l : ℝ} (hl : 0 < l) (hE : l ∉ E) : axPt b l ∈ offNull E := by
  cases b
  · exact Or.inr ⟨rfl, hl, hE⟩
  · exact Or.inl ⟨hl, rfl, hE⟩

theorem exists_of_offNull {E : Set ℝ} {w : ℝ × ℝ} (hw : w ∈ offNull E) : ∃ (b : Bool) (l : ℝ), 0 < l ∧ l ∉ E ∧ w = axPt b l := by
  rcases hw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨true, w.1, h1, h3, Prod.ext rfl h2⟩
  · exact ⟨false, w.2, h2, h3, Prod.ext h1 rfl⟩

/-- **No jump has a size in a given null set.** -/
theorem good_sizes {ρ c : ℝ} {n : Measure Mk} [SigmaFinite n] {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hn : IsPoisson (fun ω => pts (path Z ω) (path ℓ ω)) (leb.prod n) P)
    (hg : ∀ᵐ ω ∂P, Continuous (path Z ω) ∧ ∃ F, IsClock F (path ℓ ω)) {E : Set ℝ} (hE : MeasurableSet E) (h0 : volume E = 0) :
    ∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), sampledJump (path ℓ ω) (path Z ω) v ∈ offNull E := by
  have hB : MeasurableSet {q : Mk | endp q ∉ offNull E} := measurable_endp (measurableSet_offNull hE).compl
  have hnB : n {q : Mk | endp q ∉ offNull E} = 0 := by
    rw [← lintegral_indicator_one hB, hμ.decomp _ (measurable_one.indicator hB)]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h1 : ∀ᵐ l : ℝ ∂volume.restrict (Ioi 0), l ∉ E := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with l h2 h3
    rw [lintegral_indicator_one hB]
    have h4 : shapeLaw μ (axPt b l) {q : Mk | endp q ∉ offNull E} = 0 := by
      refine ae_iff.1 ((S02C10C.endp_shape hμ b h3).mono fun q hq => ?_)
      rw [hq]; exact axPt_offNull b h3 h2
    rw [h4, mul_zero]
  have hf : Measurable fun x : ℝ≥0 × Mk => {q : Mk | endp q ∉ offNull E}.indicator (1 : Mk → ℝ≥0∞) x.2 := (measurable_one.indicator hB).comp measurable_snd
  have h2 : ∫⁻ ω, ∫⁻ x, {q : Mk | endp q ∉ offNull E}.indicator (1 : Mk → ℝ≥0∞) x.2 ∂pts (path Z ω) (path ℓ ω) ∂P = 0 := by
    rw [POIA.lintegral_lintegral hn hf]
    have h3 := lintegral_prod_mul (μ := leb) (ν := n) (f := fun _ => 1) (g := {q : Mk | endp q ∉ offNull E}.indicator 1) aemeasurable_const
      (measurable_one.indicator hB).aemeasurable
    simp only [one_mul] at h3
    rw [h3, lintegral_indicator_one hB, hnB, mul_zero]
  have h3 := (lintegral_eq_zero_iff' ((Measure.measurable_lintegral hf).comp_aemeasurable (POIA.aemeasurable hn))).1 h2
  filter_upwards [h3, hg] with ω h4 ⟨h5, F, h6⟩ v hv
  have h4 : ∫⁻ x, {q : Mk | endp q ∉ offNull E}.indicator (1 : Mk → ℝ≥0∞) x.2 ∂pts (path Z ω) (path ℓ ω) = 0 := h4
  rw [pts, S32L5.lintegral_markMeasure _ _ hf, ENNReal.tsum_eq_zero] at h4
  have h7 := h4 ⟨v, hv⟩
  rw [← S02C9.mark_endp h5 h6]
  by_contra hne
  rw [indicator_of_mem (show gapMark (path ℓ ω) (path Z ω) v ∈ {q : Mk | endp q ∉ offNull E} from hne)] at h7
  exact one_ne_zero h7

/-- The gap at a label. -/
theorem gap_of_label {z : ℝ≥0 → ℝ × ℝ} {ℓ : ℝ≥0 → ℝ≥0} (H : IsClock (ancFree z) ℓ) {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) :
    IsGap (ancFree z) (invL ℓ v) (invR ℓ v) := by
  have h0 : (0 : ℝ≥0) ∈ ancFree z := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
  refine (SGAP.isGap_iff H h0 _ _).2 ?_
  rw [Pf.S27_G1.clock_invR H v]
  exact ⟨hv, rfl, rfl⟩

/-- **26.Tr15, independence** . -/
theorem n26_Tr15b : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (D : ℝ≥0 → Ω → TDisk)
    (hD : ∀ᵐ x ∂P, ∀ v ∈ gapLabels (path ℓ x),
      IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (invL (path ℓ x) v) (invR (path ℓ x) v) (D v x)),
    let Z : Ω → ℝ≥0 → ℝ × ℝ := path (futZ γ h ξ)
    CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun x => Z x (invR (path ℓ x) v)) inferInstance)
      (fun x => gapLabels (path ℓ x)) (fun v x => (D v x).disk γ) (fun v x => For.rootedAt γ (gapSize (path ℓ x) (Z x) v)) := by
  intro γ σ Ω _ P h ξ ℓ hγ hS D hD Z
  have := hS.coupled.prob
  have hσ := hS.pos
  have hρ := corr_mem hγ
  have hρ' : -1 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Ψ, hΨm, hΨ⟩ := Sk26.n26_Tr7 γ hγ
  have hdec : Sk26t.Decodes γ P h ξ Ψ := ⟨hΨm, (hΨ P h ξ hS.coupled).mono fun x hx a b hab => (hx a b hab).1⟩
  have hdm : Measurable fun q => (Ψ q).disk γ := (measurable_disk γ).comp hΨm
  -- versions adapted to a filtration
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := exists_isIncrFilt hσ hρ' hS.bm
  obtain ⟨β, h0, h1, ℓ', hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, hβ, hst⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨c, hc, hs⟩ := S02C9.sampled_stable hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  have hs1 : IsPosStablePair (expo (Sk26t.corr γ)) c (fun v ω => Z' (invR (path ℓ' ω) v) ω) P := by
    have := hs 1 one_pos
    simp only [NNReal.coe_one, div_one, one_mul] at this
    exact this
  obtain ⟨μ, hμ⟩ := S02C10A.n2_C10a hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hst.hn hc hs1
  have Hc := S02C10C.n2_C10c hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hst.hn hc hμ
  have hsame : ∀ᵐ x ∂P, path Z' x = Z x ∧ path ℓ' x = path ℓ x := by
    filter_upwards [hae, hS.count, hℓ.gaps hst.h1] with x h2 h3 h4
    have e : path Z' x = Z x := funext h2
    rw [hβ, e, expo_corr hγ, show 4 / γ ^ 2 / 2 = 2 / γ ^ 2 by ring] at h4
    exact ⟨e, S31B1.gapClock_unique h4 h3⟩
  -- the null set of sizes
  have hbad : ∀ᵐ l : ℝ, 0 < l → ∀ j : Side, (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ l := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 (n26_Tr15a hγ hS .left hdec), (ae_restrict_iff' measurableSet_Ioi).1 (n26_Tr15a hγ hS .right hdec)]
      with l a1 a2 hl j
    cases j
    · exact a1 hl
    · exact a2 hl
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_measurable_superset_of_null (ae_iff.1 hbad)
  have hker : ∀ w ∈ offNull E, (shapeLaw μ w).map (fun q => (Ψ q).disk γ) = For.rootedAt γ (w.1 + w.2) := fun w hw => by
    obtain ⟨b, l, hl, hlE, rfl⟩ := exists_of_offNull hw
    have h5 : 0 < l → ∀ j : Side, (coneExc σ (Sk26t.corr γ) (jumpVec j l)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ l := by
      by_contra h6; exact hlE (hE1 h6)
    have h7 := S24J.coneExc_eq hσ hρ (Sk02x.axPt_mem b hl) (S02C10B.n2_C10b hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hst.hn hc hμ b hl)
    rw [← h7]
    cases b
    · rw [show (axPt false l).1 + (axPt false l).2 = l from zero_add l]; exact h5 hl .right
    · rw [show (axPt true l).1 + (axPt true l).2 = l from add_zero l]; exact h5 hl .left
  have hoff := good_sizes hμ hst.hn (hst.good.mono fun x hx => ⟨hx.1, _, hx.2.1⟩) hE2 hE3
  -- what is needed of one sample
  have hall : ∀ᵐ x ∂P, path Z' x = Z x ∧ path ℓ' x = path ℓ x ∧ ∀ v ∈ gapLabels (path ℓ x),
      (D v x).disk γ = (Ψ (gapMark (path ℓ' x) (path Z' x) v)).disk γ ∧
      (shapeLaw μ (sampledJump (path ℓ' x) (path Z' x) v)).map (fun q => (Ψ q).disk γ) = For.rootedAt γ (gapSize (path ℓ x) (Z x) v) := by
    filter_upwards [hsame, hoff, hD, hdec.reads, hS.clock] with x a1 a2 a3 a4 a5
    refine ⟨a1.1, a1.2, fun v hv => ⟨?_, ?_⟩⟩
    · rw [a1.1, a1.2]
      exact congrArg (TDisk.disk γ) (S26DU.n26_D2 γ _ _ _ _ _ _ (a3 v hv) (a4 _ _ (gap_of_label a5 hv)))
    · have h6 := hker _ (a2 v (a1.2.symm ▸ hv))
      rw [h6, a1.1, a1.2]; rfl
  -- the σ-algebras of the two versions
  rw [S02C9.iSup_comap_eq (Ω := Ω) fun v x => Z' (invR (path ℓ' x) v) x] at Hc
  rw [S02C9.iSup_comap_eq (Ω := Ω) fun v x => Z x (invR (path ℓ x) v)]
  set Φ : Ω → ℝ≥0 → ℝ × ℝ := fun x v => Z x (invR (path ℓ x) v) with hΦ
  set Φ' : Ω → ℝ≥0 → ℝ × ℝ := fun x v => Z' (invR (path ℓ' x) v) x with hΦ'
  have hΦe : ∀ᵐ x ∂P, Φ' x = Φ x := hsame.mono fun x hx => funext fun v => by
    show path Z' x (invR (path ℓ' x) v) = Z x (invR (path ℓ x) v)
    rw [hx.1, hx.2]
  intro r V hV hVJ hVi G hG A hA
  choose u hu hVu using fun i => (hV i).exists_eq_measurable_comp
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  have hVe : ∀ i x, V i x = u i (Φ x) := fun i x => congrFun (hVu i) x
  have key := Hc r (fun i x => u i (Φ' x)) (fun i => (hu i).comp (comap_measurable Φ')) ?_ ?_ (Φ' ⁻¹' G₀) ⟨G₀, hG₀, rfl⟩
    (fun i => (fun q => (Ψ q).disk γ) ⁻¹' A i) fun i => hdm (hA i)
  · have e1 : P (Φ ⁻¹' G₀ ∩ {x | ∀ i, (D (V i x) x).disk γ ∈ A i}) =
        P (Φ' ⁻¹' G₀ ∩ {x | ∀ i, gapMark (path ℓ' x) (path Z' x) (u i (Φ' x)) ∈ (fun q => (Ψ q).disk γ) ⁻¹' A i}) := by
      refine measure_congr ?_
      filter_upwards [hall, hΦe, hVJ] with x a1 a2 a3
      refine propext (and_congr (by rw [mem_preimage, mem_preimage, a2]) (forall_congr' fun i => ?_))
      rw [a2, ← hVe, mem_preimage, (a1.2.2 _ (a3 i)).1]
    have e2 : ∫⁻ x in Φ ⁻¹' G₀, ∏ i, For.rootedAt γ (gapSize (path ℓ x) (Z x) (V i x)) (A i) ∂P =
        ∫⁻ x in Φ' ⁻¹' G₀, ∏ i, shapeLaw μ (sampledJump (path ℓ' x) (path Z' x) (u i (Φ' x))) ((fun q => (Ψ q).disk γ) ⁻¹' A i) ∂P := by
      rw [setLIntegral_congr (show Φ ⁻¹' G₀ =ᵐ[P] Φ' ⁻¹' G₀ from hΦe.mono fun x hx => propext (by
        show Φ x ∈ G₀ ↔ Φ' x ∈ G₀; rw [hx]))]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hall, hΦe, hVJ] with x a1 a2 a3
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [a2, ← hVe, ← (a1.2.2 _ (a3 i)).2, Measure.map_apply hdm (hA i)]
    exact e1.trans (key.trans e2.symm)
  · filter_upwards [hVJ, hΦe, hsame] with x a1 a2 a3 i
    rw [a2, a3.2, ← hVe]; exact a1 i
  · filter_upwards [hVi, hΦe] with x a1 a2 i j hij
    refine a1 ?_
    simp only [hVe]
    simpa only [a2] using hij

end MoT.S26TR15
