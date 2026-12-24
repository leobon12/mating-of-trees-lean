import MoT.S02C10CA
import MoT.S02C9

/-!
# 2.C10c: given the sampled path the marks of the gaps are independent, with the laws `(S_l)_* μ_b`

Text 04-cone 238-246, 330-337.

Proof. The points ((label, jump), mark) are Poisson with intensity `M ⊗ₘ shapeLaw μ` (`intensity`). `POIA.marks_apply` gives the claim for
labels chosen by the point measure of (label, jump); this one and the sampled path are functions of each other (`S02C9.sampled_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Sk02x
open scoped NNReal ENNReal

namespace MoT.S02C10C

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Almost surely the blocks `blk b k` contain finitely many points. -/
lemma blk_finite {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk} [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) :
    ∀ᵐ ω ∂P, ∀ b k, jmp (path Z ω) (path ℓ ω) (blk b k) ≠ ⊤ := by
  have h1 : ∀ᵐ ω ∂P, ∀ b k, pts (path Z ω) (path ℓ ω) (Prod.map id endp ⁻¹' blk b k) ≠ ⊤ := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun k => ?_
    have hB := (measurable_id.prodMap measurable_endp) (measurableSet_blk b k)
    have hfin : (leb.prod n) (Prod.map id endp ⁻¹' blk b k) ≠ ⊤ := by
      have e : Prod.map (id : ℝ≥0 → ℝ≥0) endp ⁻¹' blk b k = Iic (k : ℝ≥0) ×ˢ {q : Mk | ((1 / (k + 1) : ℝ≥0) : ℝ) < cr b (endp q)} := rfl
      rw [e, Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ (far_lt_top h b (by positivity)).ne
      rw [leb_apply measurableSet_Iic]
      refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := (0 : ℝ)) (b := k)).ne (measure_mono fun x hx => ⟨hx.2, ?_⟩)
      have := Real.toNNReal_le_iff_le_coe.1 hx.1
      simpa using this
    filter_upwards [POIA.ae_natCast h.hn hB hfin] with ω ⟨m, hm⟩
    rw [hm]
    exact ENNReal.natCast_ne_top m
  filter_upwards [h1, h.good] with ω a1 a2 b k
  rw [jmp_eq a2.2.1 a2.1, Measure.map_apply (measurable_id.prodMap measurable_endp) (measurableSet_blk b k)]
  exact a1 b k

/-- **2.C10, third part: conditional independence.** Given `𝓢 = σ(Z(T_v) : v ≥ 0)` the marks of the gaps are independent, the one with the
jump `J_v = l e_b` has the law `(S_l)_* μ_b`. -/
theorem n2_C10c (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) :
    CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance)
      (fun ω => gapLabels (path ℓ ω)) (fun v ω => gapMark (path ℓ ω) (path Z ω) v)
      (fun v ω => shapeLaw μ (sampledJump (path ℓ ω) (path Z ω) v)) := by
  have h := (sett_of hσ hρ hZ h𝓕 hβ hℓ hn).2
  have := sigmaFinite_J hμ
  obtain ⟨Φ, Ψ, hΦ, -, hsame⟩ := S02C9.sampled_same hσ hρ hZ h𝓕 hβ hℓ
  rw [iSup_comap_eq (Ω := Ω) fun v ω => Z (invR (path ℓ ω) v) ω]
  intro r V hV hVJ hVi G hG A hA
  choose u hu hVu using fun i => (hV i).exists_eq_measurable_comp
  obtain ⟨G', hG', rfl⟩ := hG
  -- the points
  let N : Ω → Measure ((ℝ≥0 × (ℝ × ℝ)) × Mk) := fun ω => (pts (path Z ω) (path ℓ ω)).map mk3
  have hN : IsPoisson N ((leb.prod (n.map endp)) ⊗ₘ ker hμ) P := intensity hμ ▸ POIA.isPoisson_map h.hn measurable_mk3
  have hNm : AEMeasurable N P := (Measure.measurable_map _ measurable_mk3).comp_aemeasurable h.aem
  -- the choice of the points
  let w : Fin r → Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0 := fun i m => u i (Φ m)
  have hw : ∀ i, Measurable (w i) := fun i => (hu i).comp hΦ
  let v : Fin r → Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0 × (ℝ × ℝ) := fun i m => (w i m, (sel (w i) true m, sel (w i) false m))
  have hv : ∀ i, Measurable (v i) := fun i => (hw i).prodMk ((measurable_sel (hw i) true).prodMk (measurable_sel (hw i) false))
  have hfst : ∀ᵐ ω ∂P, (N ω).map Prod.fst = jmp (path Z ω) (path ℓ ω) := by
    filter_upwards [h.good] with ω a
    rw [jmp_eq a.2.1 a.1, Measure.map_map measurable_fst measurable_mk3]
    rfl
  have hvV : ∀ᵐ ω ∂P, ∀ i, v i ((N ω).map Prod.fst) = (V i ω, sampledJump (path ℓ ω) (path Z ω) (V i ω)) := by
    filter_upwards [hfst, hsame, blk_finite h, hVJ, jumps h] with ω a1 a2 a3 a4 a5 i
    have e : w i (jmp (path Z ω) (path ℓ ω)) = V i ω := by
      rw [hVu i]
      exact congrArg (u i) a2.1.symm
    have e2 : ∀ b, sel (w i) b (jmp (path Z ω) (path ℓ ω)) = cr b (sampledJump (path ℓ ω) (path Z ω) (V i ω)) := fun b => by
      have h1 := sel_eq (hw i) b (J := gapLabels (path ℓ ω)) (j := sampledJump (path ℓ ω) (path Z ω)) (a3 b)
      change w i (jmp (path Z ω) (path ℓ ω)) ∈ _ → 0 ≤ cr b (sampledJump _ _ (w i (jmp (path Z ω) (path ℓ ω)))) →
        sel (w i) b (jmp (path Z ω) (path ℓ ω)) = cr b (sampledJump _ _ (w i (jmp (path Z ω) (path ℓ ω)))) at h1
      rw [e] at h1
      exact h1 (a4 i) (cr_axes ((a5 _).2.1 (a4 i)) b).1
    rw [a1]
    exact Prod.ext e (Prod.ext (e2 true) (e2 false))
  -- the measure of the points at a label
  have hpt : ∀ᵐ ω ∂P, ∀ i, ∀ C : Set Mk, MeasurableSet C →
      N ω ({v i ((N ω).map Prod.fst)} ×ˢ C) = C.indicator 1 (gapMark (path ℓ ω) (path Z ω) (V i ω)) := by
    filter_upwards [hvV, hVJ, h.good] with ω a1 a2 a3 i C hC
    rw [a1 i]
    have hD : MeasurableSet ({q : Mk | endp q = sampledJump (path ℓ ω) (path Z ω) (V i ω)} ∩ C) :=
      (measurable_endp (measurableSet_singleton _)).inter hC
    have e : mk3 ⁻¹' ({(V i ω, sampledJump (path ℓ ω) (path Z ω) (V i ω))} ×ˢ C) =
        {V i ω} ×ˢ ({q : Mk | endp q = sampledJump (path ℓ ω) (path Z ω) (V i ω)} ∩ C) := by
      ext x
      simp only [mk3, mem_preimage, mem_prod, mem_singleton_iff, Prod.mk.injEq, mem_inter_iff, mem_ofPred_eq, and_assoc]
    show ((pts (path Z ω) (path ℓ ω)).map mk3) _ = _
    rw [Measure.map_apply measurable_mk3 ((measurableSet_singleton _).prod hC), e, pts, POIA.markMeasure_singleton (a2 i) hD]
    have hend := mark_endp a3.1 a3.2.1 (V i ω)
    by_cases hx : gapMark (path ℓ ω) (path Z ω) (V i ω) ∈ C
    · rw [indicator_of_mem hx]
      have hm : gapMark (path ℓ ω) (path Z ω) (V i ω) ∈
          {q : Mk | endp q = sampledJump (path ℓ ω) (path Z ω) (V i ω)} ∩ C := ⟨hend, hx⟩
      exact indicator_of_mem hm _
    · rw [indicator_of_notMem hx]
      exact indicator_of_notMem (fun hy => hx (mem_of_mem_inter_right hy)) _
  have hGG : ∀ᵐ ω ∂P, ((N ω).map Prod.fst ∈ Φ ⁻¹' G' ↔ (fun v => Z (invR (path ℓ ω) v) ω) ∈ G') := by
    filter_upwards [hfst, hsame] with ω a1 a2
    rw [a1, a2.1]
    rfl
  have key := POIA.marks_apply hN hNm hv ?_ ?_ (hΦ hG') hA
  · refine (measure_congr ?_).trans (key.trans ?_)
    · filter_upwards [hpt, hGG] with ω a1 a2
      refine propext (and_congr a2.symm (forall_congr' fun i => ?_))
      show gapMark (path ℓ ω) (path Z ω) (V i ω) ∈ A i ↔ N ω ({v i ((N ω).map Prod.fst)} ×ˢ (A i)ᶜ) = 0
      rw [a1 i _ (hA i).compl]
      by_cases hx : gapMark (path ℓ ω) (path Z ω) (V i ω) ∈ A i <;> simp [hx]
    · have hs : ({ω | (N ω).map Prod.fst ∈ Φ ⁻¹' G'} : Set Ω) =ᵐ[P] (fun ω v => Z (invR (path ℓ ω) v) ω) ⁻¹' G' :=
        hGG.mono fun ω hω => propext hω
      rw [Measure.restrict_congr_set hs]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hvV] with ω a
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [a i, ker_apply]
  · filter_upwards [hpt] with ω a i
    rw [Measure.map_apply measurable_fst (measurableSet_singleton _), ← prod_univ, a i _ MeasurableSet.univ]
    simp
  · filter_upwards [hvV, hVi] with ω a1 a2 i j hij
    refine a2 ?_
    have h1 : v i ((N ω).map Prod.fst) = v j ((N ω).map Prod.fst) := hij
    rw [a1 i, a1 j] at h1
    exact congrArg Prod.fst h1

end MoT.S02C10C
