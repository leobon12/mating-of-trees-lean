import MoT.S27CA
import MoT.S27CB

/-!
# 31.B1c, part A: one sample at the time zero

What the join of Section 27 says about one sample (`Sk27JoinA`, `Sk27Join`), once more, because these files import the statement file of 31.B1c,
and the short lemmas on reversed chords of `Sk28JoinA` (no join file is imported):
`exists_clock` (a coupling carries a clock), `exists_half` (a list of the half, with the chain law), `half_cut` (the half is a `HalfCut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk28
open MoT.Sec27G1 (Linked recPath IsCut)
open MoT.Pf.S27_G1 (invL_mem invR_mem clock_of_mem_Ioo)

variable {γ : ℝ}

/-! ## Chains with reversed chords -/

theorem measurable_turn (γ : ℝ) : Measurable (turn γ) := by
  have h : Measurable fun p : Dec hWin 1 => DBead.mk γ (p.1, fun j => (p.2 j).rev) :=
    (DBead.measurable_mk γ 1).comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
      Lib.N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))
  intro A hA
  exact h hA

theorem measurable_chainMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) :
    Measurable (chainMap f) := by
  intro A hA
  exact (Chain.measurable_mk.comp (RawChain.measurable_map hf)) hA

theorem rawMap_map {X Y Z : Type} (f : X → Y) (g : Y → Z) (r : RawChain X) : (r.map f).map g = r.map (g ∘ f) := by
  funext n; simp [RawChain.map, Function.comp_def]

theorem chainMap_turn (r : RawChain (Dec hWin 1)) : chainMap (turn γ) (beads γ r) = beads γ (outwards r) := by
  show Chain.mk ((r.map (DBead.mk γ)).map (turn γ)) = Chain.mk ((r.map fun q => (q.1, fun j => (q.2 j).rev)).map (DBead.mk γ))
  rw [rawMap_map, rawMap_map]; rfl

theorem outwards_outwards (r : RawChain (Dec hWin 1)) : outwards (outwards r) = r := by
  have h : ((fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) ∘ fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) = id := by
    funext q; exact Prod.ext rfl (funext fun j => Lib.N14_1.rev_rev_curve _)
  unfold outwards
  rw [rawMap_map, h]
  funext n; simp [RawChain.map]

theorem measurable_outwards : Measurable outwards :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
    Lib.N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))

theorem gt_of_range (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The middle with outward chords is the wedge of 27.3 with its chords reversed. -/
theorem critOut_eq (hγ : γ ∈ Ioo (√2) 2) : HasLawOn (critOut γ) outwards (critWedge γ) := by
  have h0 := gt_of_range hγ
  have hK : narrow (dual (γ ^ 2)) := Zip.ctr_range hγ
  have hrev : (critical (dual (γ ^ 2))).map (fun c => c.rev) = inwardCrit γ := (n17_3 _ _ _ hK le_rfl le_rfl).1.1
  refine ⟨measurable_outwards.aemeasurable, ?_⟩
  let R : (Fin 1 → Curve) → Fin 1 → Curve := fun c j => (c j).rev
  have hR : Measurable R := measurable_pi_iff.2 fun j => Lib.N15_8Fin.measurable_rev.comp (measurable_pi_apply j)
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h1 : (oneCurve (critical (dual (γ ^ 2)))).map R = oneCurve (inwardCrit γ) := by
    rw [← hrev]; unfold oneCurve
    rw [Measure.map_map hR hc, Measure.map_map hc Lib.N15_8Fin.measurable_rev]; rfl
  have h2 : (asProb (oneCurve (critical (dual (γ ^ 2))))).map R = asProb (oneCurve (inwardCrit γ)) := by
    have e : asProb (oneCurve (critical (dual (γ ^ 2)))) = oneCurve (critical (dual (γ ^ 2))) := asProb_chord h0 le_rfl le_rfl
    rw [e, (asProb_inwardCrit h0).2, h1]
  have h3 : outwards ∘ attach = attach ∘ Prod.map (id : RawChain HField → _) fun (c : ℕ → Fin 1 → Curve) i => R (c i) := by
    funext ⟨r, c⟩; funext n
    simp [outwards, attach, RawChain.map, R, Function.comp_def]
  have h4 : Measurable fun (c : ℕ → Fin 1 → Curve) i => R (c i) :=
    measurable_pi_iff.2 fun i => hR.comp (measurable_pi_apply i)
  unfold critOut critWedge rawDecorated
  rw [Measure.map_map measurable_outwards Zip.measurable_attach, h3, ← Measure.map_map Zip.measurable_attach (measurable_id.prodMap h4),
    ← Measure.map_prod_map _ _ measurable_id h4, Measure.map_id, Measure.infinitePi_map_pi (μ := fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2))))) (fun _ => hR)]
  simp only [h2]

/-! ## The scalar part -/

/-- The interval of a gap label is a gap. -/
theorem gap_of_label {S : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock S ℓ) (h0 : (0 : ℝ≥0) ∈ S) {v : ℝ≥0} (hv : invL ℓ v < invR ℓ v) :
    IsGap S (invL ℓ v) (invR ℓ v) := by
  have e := Pf.S27_G1.clock_invR h v
  exact (Pf.S02_Gap.isGap_iff h h0 _ _).2 ⟨by rw [e]; exact hv, by rw [e], by rw [e]⟩

/-- What `S26TR5.n26_Tr5` says about one path. -/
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

/-! ## Samples -/

theorem range_pos (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The path of the half is a Brownian motion with positive correlation. -/
theorem exists_bm (hγ : γ ∈ Ioo (√2) 2) : ∃ σ : ℝ, 0 < σ ∧ (0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      (∀ᵐ x ∂P, Continuous fun t => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) ∧
      IsPlanarBM σ (-Real.cos (π * γ ^ 2 / 4)) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
  have hs : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2, (range_pos hγ).1]⟩
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ (range_pos hγ)
  have h4 : 4 * π / kappa' γ = π * γ ^ 2 / 4 := by
    have := (range_pos hγ).1
    unfold kappa'; field_simp; ring
  have hc : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
    constructor
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := π * γ ^ 2 / 4) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    · have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π * γ ^ 2 / 4) (y := π) (by positivity) le_rfl (by nlinarith [Real.pi_pos])
      rw [Real.cos_pi] at h5; linarith
  refine ⟨1 * √v⁻¹, by positivity, hc, fun P h ξ hC => ?_⟩
  have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
  rw [h4] at h3
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  exact ⟨h3.cont, S31B1.planar_of_pair h3 (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)⟩

/-- Every coupling carries a clock, so it is a `Sample`. -/
theorem exists_clock (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∃ σ ℓ, Sample γ σ P h ξ ℓ := by
  have := hC.prob
  have h0 := (range_pos hγ).1
  obtain ⟨σ, hσ, -, H⟩ := exists_bm hγ
  have hb := (H P h ξ hC).2
  have hK : 4 < 16 / γ ^ 2 ∧ 16 / γ ^ 2 < 8 := Sk25.narrow_bigK hγ
  have e : 4 * π / (16 / γ ^ 2) = π * γ ^ 2 / 4 := by field_simp; ring
  have e' : 16 / γ ^ 2 / 8 = 2 / γ ^ 2 := by field_simp; ring
  obtain ⟨ℓ, h1, h2, h3, -⟩ := MoT.Sk02x.join1_13 hK hσ (by rw [e]; exact hb)
  rw [e'] at h3
  exact ⟨σ, ℓ, hC, hσ, hb, h1, h2, h3⟩

/-- A list of the half at the time zero; with its chords it has the chain law of the critical wedge. -/
theorem exists_half (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : ∃ r : Ω → RawChain (Dec hWin 1), (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x)) ∧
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

/-! ## The cut -/

theorem critWedge_turn (hγ : γ ∈ Ioo (√2) 2) : (critWedge γ).map outwards = critOut γ := by
  rw [← (critOut_eq hγ).2, Measure.map_map measurable_outwards measurable_outwards]
  have : outwards ∘ outwards = id := funext outwards_outwards
  rw [this, Measure.map_id]

/-- The product law of the two forests. -/
abbrev twoForests (γ : ℝ) : Measure (Forest γ .left × Forest γ .right) := (forestLaw γ .left).prod (forestLaw γ .right)

theorem ae_both {p : ∀ s, Forest γ s → Prop} (hp : ∀ s, ∀ᵐ F ∂forestLaw γ s, p s F) : ∀ᵐ q ∂twoForests γ, p .left q.1 ∧ p .right q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (hp .left)).and (Measure.quasiMeasurePreserving_snd.ae (hp .right))

theorem pairOf_half (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    pairOf (halfPair γ κ h η ℓ) = halfForest γ h η (slow κ ℓ) := by
  funext s; cases s <;> rfl

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **The half is cut along its chord** (`HalfCut`), almost surely, for every list of the half; from C1, C2, C4, 26.Tr5, 27.F4, 27.F6. -/
theorem half_cut (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      (∀ s, (F s).Good) ∧ ∀ r, IsHalf γ (h x) η 0 .right r →
        ∃ b α idx emb, Lift γ (h x) η r b ∧ HalfCut γ (halfChain r) F (futPath γ (h x) η) (slow κ (path ℓ x)) b α idx emb := by
  have hC := hS.coupled
  have := hC.prob
  obtain ⟨σ', hσ', hρ, H⟩ := exists_bm hγ
  obtain ⟨hc, hb⟩ := H P h ξ hC
  filter_upwards [MoT.S27CA.n27_C1 hγ P h ξ hC, MoT.S27CB.n27_C2 hγ P h ξ hC, hc, MoT.S26TR5.n26_Tr5 hσ' hρ hb, hS.clock,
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
  exact ⟨b, α, idx, emb, hb, k1, k2, fun _ => rfl, fun s => (hG s).2, hT b hb _ hcl, hD⟩

end Sample

end MoT.S31CH
