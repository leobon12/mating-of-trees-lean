import MoT.S27GD

/-!
# 27.U3, part B: the two forests are read from the chain (`41-unforest` 48: "`A` is read from `C`")

`forests_read`: for the constant `κ` of 27.C4 one Borel map `G` of chains gives the two forests of the half from the chain of the half with its chords.
The half is cut along its chord (`HalfCut`, from 27.C1, 27.C2, 26.Tr5), so it is welded (27.G2, 27.G3), the pair is unique (27.G4), Borel
(`S27GD.g4_borel`), and does not see the presentation (28.J1, 28.J2: `S16RA`, `S16RB`).

The lemmas `scalar_cut`, `half_cut`, `sample_welded`, `exists_half`, `borel_on_chains` are those of the join files `Sk27JoinA`, `Sk27JoinB`, `Sk27Join`,
copied because a join file must not be imported here (`Sk27Join` uses 27.U3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk28 MoT.Sk27
open MoT.Sec27G1 (Linked recPath IsCut)

variable {γ : ℝ}

theorem range_pos (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-! ## The scalar part -/

/-- The interval of a gap label is a gap. -/
theorem gap_of_label {S : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock S ℓ) (h0 : (0 : ℝ≥0) ∈ S) {v : ℝ≥0} (hv : invL ℓ v < invR ℓ v) :
    IsGap S (invL ℓ v) (invR ℓ v) := by
  have e := Pf.S27_G1.clock_invR h v
  exact (Pf.S02_Gap.isGap_iff h h0 _ _).2 ⟨by rw [e]; exact hv, by rw [e], by rw [e]⟩

/-- What 26.Tr5 says about one path. -/
def GapShape (z : ℝ≥0 → ℝ × ℝ) : Prop :=
  ∀ a b, IsGap (ancFree z) a b → ∃ j, IsJumpGap z j a b ∧ coord j.opp (z b) = coord j.opp (z a) ∧
    (∀ i, ∀ s ∈ Ioo a b, coord i (z a) < coord i (z s)) ∧ ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (z u) < coord j (z b)

theorem opp_or (i j : Side) : i = j ∨ i = j.opp := by cases i <;> cases j <;> simp [Side.opp]

theorem opp_opp (j : Side) : j.opp.opp = j := by cases j <;> rfl

theorem coord_cont (j : Side) : Continuous (coord j) := by
  cases j
  · exact continuous_fst
  · exact continuous_snd

theorem scalar_cut {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (hg : GapShape z) {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock (ancFree z) ℓ)
    (good : ∀ j, IsGoodPath (recPath (sidePath z) ℓ j)) : IsCut (sidePath z) (ancFree z) ℓ ∧ SuffixBelow z ℓ := by
  have h0 : (0 : ℝ≥0) ∈ ancFree z := Pf.S02_C4.zero_mem_ancFree
  refine ⟨⟨fun j => (coord_cont j).comp hz, h, h0, fun v j u hu => ?_, fun v hv => ?_, good⟩, fun i v w hw hs => ?_⟩
  · obtain ⟨-, -, -, h3, -⟩ := hg _ _ (gap_of_label h h0 (hu.1.trans hu.2))
    exact h3 j u hu
  · obtain ⟨j, h1, h2, -, -⟩ := hg _ _ (gap_of_label h h0 hv)
    exact ⟨j.opp, h2, by rw [opp_opp]; exact h1.2⟩
  · obtain ⟨j, -, h2, h3, h4⟩ := hg _ _ (gap_of_label h h0 (hw.1.trans hw.2))
    rcases opp_or i j with rfl | rfl
    · obtain ⟨u, hu, hlt⟩ := h4 w hw
      exact (hs u hu).trans_lt hlt
    · have h5 := hs (invR ℓ v) ⟨hw.2.le, le_rfl⟩
      rw [h2] at h5
      exact absurd (h3 _ w hw) (not_lt.2 h5)

/-! ## One sample -/

/-- The product law of the two forests. -/
abbrev twoForests (γ : ℝ) : Measure (Forest γ .left × Forest γ .right) := (forestLaw γ .left).prod (forestLaw γ .right)

theorem ae_both {p : ∀ s, Forest γ s → Prop} (hp : ∀ s, ∀ᵐ F ∂forestLaw γ s, p s F) : ∀ᵐ q ∂twoForests γ, p .left q.1 ∧ p .right q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (hp .left)).and (Measure.quasiMeasurePreserving_snd.ae (hp .right))

theorem pairOf_half (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    pairOf (halfPair γ κ h η ℓ) = halfForest γ h η (slow κ ℓ) := by
  funext s; cases s <;> rfl

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **The half is cut along its chord**, almost surely, for every list of the half; from 27.C1, 27.C2, 27.C4, 26.Tr5, 27.F4, 27.F6. -/
theorem half_cut (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      (∀ s, (F s).Good) ∧ ∀ r, IsHalf γ (h x) η 0 .right r →
        ∃ b α idx emb, HalfCut γ (halfChain r) F (futPath γ (h x) η) (slow κ (path ℓ x)) b α idx emb := by
  have hC := hS.coupled
  have := hC.prob
  obtain ⟨σ', ρ, hσ', hρ, H⟩ := S31B1.exists_pair hγ
  have hB := H P h ξ hC
  have hb : IsPlanarBM σ' ρ (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P :=
    S31B1.planar_of_pair hB (abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩)
  filter_upwards [MoT.S27CA.n27_C1 hγ P h ξ hC, MoT.S27CB.n27_C2 hγ P h ξ hC, hB.cont, S26TR5.n26_Tr5 hσ' hρ hb, hS.clock,
    Zip.HasLawOn.ae hl (ae_both fun s => (ae_good (s := s) hγ).and (S27F6.ae_reg hγ))] with x h1 h2 h3 h4 h5 h6
  intro η F
  have hz : Continuous (futPath γ (h x) η) := h3.comp NNReal.continuous_coe
  have hcl := slow_isClock hκ h5
  have hG : ∀ s, (F s).Good ∧ S27F6.Reg (F s) := fun s => by
    cases s
    · exact h6.1
    · exact h6.2
  refine ⟨fun s => (hG s).1, fun r hr => ?_⟩
  obtain ⟨⟨b, hb⟩, hT⟩ := h1 r hr
  obtain ⟨α, idx, emb, hD⟩ := h2 r hr b hb _ hcl
  obtain ⟨k1, k2⟩ := scalar_cut hz h4 hcl fun j => (hG j).1.1
  exact ⟨b, α, idx, emb, k1, k2, fun _ => rfl, fun s => (hG s).2, hT b hb _ hcl, hD⟩

/-- The two forests of the half are those which are welded into its chain with chords. -/
theorem sample_forests (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r, IsHalf γ (h x) η 0 .right r → forestsOf γ (halfChain r) = pairOf (halfPair γ κ (h x) η (path ℓ x)) := by
  filter_upwards [half_cut hγ hS hκ hl, Zip.HasLawOn.ae hl (MoT.S27GC.n27_G4 hγ)] with x h1 h2
  intro η r hr
  obtain ⟨hg, h3⟩ := h1
  obtain ⟨b, α, idx, emb, H⟩ := h3 r hr
  obtain ⟨φ, hφ, hW⟩ := MoT.S27GA.n27_G2 H
  have W := hW (MoT.S27GB.n27_G3 H hφ)
  rw [← pairOf_half] at W hg
  exact forestsOf_eq ⟨hg, φ, W⟩ (h2 (halfChain r) φ W)

/-- A list of the half at the time zero; with its chords it has the chain law of the critical wedge. -/
theorem exists_half (hγ : γ ∈ Ioo (√2) 2) (hC : Coupled γ P h ξ) : ∃ r : Ω → RawChain (Dec hWin 1),
    (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x)) ∧
      HasLawOn P (fun x => beads γ (Sk25.chorded (r x))) ((critWedge γ).map (beads γ)) := by
  obtain ⟨r, hr, hh, hl⟩ := MoT.SkB.prop19_1 γ (range_pos hγ) P h ξ hC 0
  obtain ⟨C, hC1, hC2, -, hC3⟩ := MoT.S25BRB.n25_Fl2_read hγ
  have hP := hC.prob
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw; infer_instance
  have hlaw : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have := congrArg (Measure.map Prod.snd) hl
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _))] at this
    rw [show (fun x => beads γ (r .right x)) = Prod.snd ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) from rfl, this,
      ← Measure.snd, Measure.snd_prod]
  have hread : (fun x => C (beads γ (r .right x))) =ᵐ[P] fun x => beads γ (Sk25.chorded (r .right x)) := by
    filter_upwards [hh, hC3 P h ξ hC 0] with x h1 h2 using h2 _ (h1 .right)
  refine ⟨r .right, hh.mono fun x hx => hx .right, (hC1.comp_aemeasurable (hm _)).congr hread, ?_⟩
  rw [← Measure.map_congr hread, ← hC2, ← hlaw, AEMeasurable.map_map_of_aemeasurable hC1.aemeasurable (hm _)]
  rfl

end Sample

/-! ## The wedge with inward chords -/

/-- 28.J2 for the wedge with inward chords: the forests are a function of the chain. -/
theorem forests_any (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r →
    forestsOf γ (outwards r') = forestsOf γ (outwards r) := by
  have h := S16RB.weld_presentation γ hγ
  have e : (critWedge γ).map outwards = critOut γ := by
    rw [← (S31B1.critOut_eq hγ).2, Measure.map_map S31B1.measurable_outwards S31B1.measurable_outwards]
    have : outwards ∘ outwards = id := funext S31B1.outwards_outwards
    rw [this, Measure.map_id]
  rw [← e] at h
  filter_upwards [ae_of_ae_map S31B1.measurable_outwards.aemeasurable h] with r hr r' h'
  have h1 : beads γ (outwards r') = beads γ (outwards r) := by rw [← S31B1.chainMap_turn, ← S31B1.chainMap_turn, h']
  have h2 : IsWelded γ (outwards r') = IsWelded γ (outwards r) := funext fun F => propext (hr _ h1 F)
  unfold forestsOf
  simp only [h2]

/-- A measurable function `A` of collections which almost surely is a function `V` of the chain alone is a measurable function of the chain. -/
theorem borel_on_chains {W : ℝ} {n : ℕ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (μ : Measure (Fin n → Curve)) {T : Type} [MeasurableSpace T] [Inhabited T]
    {A V : RawChain (Dec hWin n) → T} (hA : Measurable A) (hAV : ∀ᵐ r ∂rawDecorated γ W μ, A r = V r)
    (hV : ∀ᵐ r ∂rawDecorated γ W μ, ∀ r', beads γ r' = beads γ r → V r' = V r) :
    ∃ G : Chain (DBead γ n) → T, Measurable G ∧ ∀ᵐ r ∂rawDecorated γ W μ, G (beads γ r) = V r := by
  have := S16RA.std_rawDec n
  have : Nonempty (RawChain (Dec hWin n)) := ⟨fun _ => none⟩
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  have hB := measurable_beads γ n
  have h2 := ae_of_ae_map hB.aemeasurable h1
  have h3 := S16RA.ae_fibre (μ := rawDecorated γ W μ) hB hΨ (hAV.and (hV.and h2))
  set κ := condDistrib id (beads γ) (rawDecorated γ W μ)
  have h4 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ ∀ᵐ r ∂κ c, A r = V (Ψ c) := by
    filter_upwards [h1, h3] with c hc hr
    refine ⟨hc.1, hr.mono fun r h => ?_⟩
    have e : beads γ (Ψ c) = beads γ r := by rw [← h.1.2.2.1, h.2]
    rw [h.1.1, h.1.2.1 _ e]
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  have hG : ∀ c ∉ N, beads γ (Ψ c) = c ∧ ∀ᵐ r ∂κ c, A r = V (Ψ c) := fun c hc => not_not.1 fun h => hc (hN h)
  refine ⟨fun c => if c ∈ N then default else V (Ψ c), fun S hS => ?_, ?_⟩
  · have e : (fun c => if c ∈ N then default else V (Ψ c)) ⁻¹' S = (N ∩ {c | (default : T) ∈ S}) ∪ (Nᶜ ∩ {c | κ c (A ⁻¹' S) = 1}) := by
      ext c
      by_cases hc : c ∈ N
      · simp [hc]
      · have h5 := (hG c hc).2
        simp only [mem_preimage, hc, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
        constructor
        · intro h6
          have h8 : ∀ᵐ r ∂κ c, r ∈ A ⁻¹' S := h5.mono fun r h7 => by show A r ∈ S; rw [h7]; exact h6
          exact (prob_compl_eq_zero_iff (hA hS)).1 h8
        · intro h6
          have h7 : ∀ᵐ r ∂κ c, A r ∈ S := (prob_compl_eq_zero_iff (hA hS)).2 h6
          obtain ⟨r, h8, h9⟩ := (h7.and h5).exists
          exact h9 ▸ h8
    rw [e]
    refine (hNm.inter (MeasurableSet.const _)).union (hNm.compl.inter ?_)
    exact (Kernel.measurable_coe κ (hA hS)) (measurableSet_singleton 1)
  · have h5 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [ae_of_ae_map hB.aemeasurable h5, hV] with r h6 h7
    rw [ite_eq_right h6]
    exact h7 _ (hG _ h6).1

/-- **The forests are read from the chain**: one Borel map, for almost every collection of the wedge and all its presentations. -/
theorem wedge_read (hγ : γ ∈ Ioo (√2) 2) : ∃ G : Chain (DBead γ 1) → Forest γ .left × Forest γ .right, Measurable G ∧
    ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r → pairOf (G (beads γ r')) = forestsOf γ (outwards r') := by
  let V : RawChain (Dec hWin 1) → Forest γ .left × Forest γ .right := fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right)
  obtain ⟨A, hA, h1⟩ := MoT.S27GD.g4_borel γ hγ
  have hA' : Measurable fun r => (A r .left, A r .right) := (measurable_pi_iff.1 hA .left).prodMk (measurable_pi_iff.1 hA .right)
  have hV : ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r → V r' = V r :=
    (forests_any hγ).mono fun r hr r' h' => by simp only [V, hr r' h']
  have hAV : ∀ᵐ r ∂critWedge γ, (A r .left, A r .right) = V r := h1.mono fun r hr => by rw [hr]
  obtain ⟨G, hG, h2⟩ := borel_on_chains (range_pos hγ) (midW_pos (range_pos hγ)) _ hA' hAV hV
  refine ⟨G, hG, ?_⟩
  filter_upwards [h2, hV] with r h3 h4 r' h'
  rw [h', h3, ← h4 r' h']
  funext s; cases s <;> rfl

/-- **`A` is read from `C`**, for the constant of 27.C4. -/
theorem forests_read (hγ : γ ∈ Ioo (√2) 2) : ∃ κ : ℝ≥0, 0 < κ ∧ ∃ G : Chain (DBead γ 1) → Forest γ .left × Forest γ .right, Measurable G ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}, Sample γ σ P h ξ ℓ →
      ∀ r : Ω → RawChain (Dec hWin 1), (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x)) →
        HasLawOn P (fun x => beads γ (Sk25.chorded (r x))) ((critWedge γ).map (beads γ)) →
        ∀ᵐ x ∂P, halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (beads γ (Sk25.chorded (r x))) := by
  obtain ⟨κ, hκ, hlaw⟩ := MoT.S27CD.n27_C4 hγ
  obtain ⟨G, hG, h1⟩ := wedge_read hγ
  refine ⟨κ, hκ, G, hG, fun {Ω _ P h ξ σ ℓ} hS r hr hl => ?_⟩
  have := hS.coupled.prob
  have h2 : ∀ᵐ x ∂P, pairOf (G (beads γ (Sk25.chorded (r x)))) = forestsOf γ (outwards (Sk25.chorded (r x))) :=
    S16RA.every_presentation (range_pos hγ) (midW_pos (range_pos hγ)) _ P (fun x => Sk25.chorded (r x)) hl
      (fun r => pairOf (G (beads γ r)) = forestsOf γ (outwards r)) h1
  filter_upwards [hr, h2, sample_forests hγ hS hκ (hlaw P h ξ σ ℓ hS)] with x h3 h4 h5
  have h6 : pairOf (G (beads γ (Sk25.chorded (r x)))) = pairOf (halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) := h4.trans (h5 _ h3)
  exact (Prod.ext (congrFun h6 .left) (congrFun h6 .right)).symm

end MoT.S27UD
