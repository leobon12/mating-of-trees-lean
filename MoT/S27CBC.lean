import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.Sk26a
import MoT.S26TR5
import MoT.S26DU
import MoT.Pf.S02_Gap
import MoT.S26TR15D
import MoT.Sk02xJoin
import MoT.Sk22Join
import MoT.Sk25Def

/-!
# 27.C2, part C: the boundary length of the disks in the gaps

`ae_nice_gap`: almost surely the timed disk of every gap has a good boundary length (`S33P1.Nice`), in every chart: by 26.Tr6 and 26.Tr15 the disk of
the selected gap is a disk of its perimeter, and every gap is selected (the argument of `Sk26JoinB.of_selected`). `bdryPt_aff`: then the point of the
circle at a given length moves with the affine charts (as in `Sk27JoinD`). `exists_clock`: a coupling carries a clock (as in `Sk27JoinA`). The three join
files are not imported.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CB

open MoT.Anc MoT.For MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t
open MoT.S02C9 (Mk)

variable {γ : ℝ}

/-! ## Affine charts -/

/-- `Nice` is a property of the rooted disk. -/
theorem nice_same (hγ : γ ∈ Ioo 0 2) {g g' : HField} (H : SameRooted γ g g') : S33P1.Nice γ g ↔ S33P1.Nice γ g' := by
  have key : ∀ {g g' : HField}, SameRooted γ g g' → S33P1.Nice γ g → S33P1.Nice γ g' := by
    rintro g _ ⟨a, b, ha, rfl⟩ H
    exact H.aff hγ b ha
  exact ⟨key H, key (S35S4B.same_equiv.symm H)⟩

/-- The chosen chart of a rooted disk. -/
theorem same_rep (g : HField) : SameRooted γ g (RDisk.mk γ g).rep := S35S4B.same_of_mk (RDisk.mk_rep _).symm

/-- The boundary point follows the affine charts. -/
theorem bdryPt_aff {h : HField} (hγ : γ ∈ Ioo 0 2) (H : S33P1.Nice γ h) {a : ℝ} (b : ℝ) (ha : 0 < a) (v : ℝ) :
    bdryPt γ h v = atInfinity (affChart a b) (bdryPt γ (chg γ hWin (affChart a b) h) v) := by
  have : IsFiniteMeasure (rootLen γ h) := ⟨H.fin⟩
  have e := (S33P1.root_aff hγ H.ev b ha).2
  have hm : Measurable fun x : ℝ => (x - b) / a := by fun_prop
  have e1 : rootLen γ (chg γ hWin (affChart a b) h) univ = rootLen γ h univ := by
    rw [e, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  have e2 : ∀ x, rootLen γ (chg γ hWin (affChart a b) h) (Iic x) = rootLen γ h (Iic (a * x + b)) := fun x => by
    rw [e, Measure.map_apply hm measurableSet_Iic]
    congr 1; ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  unfold bdryPt
  rw [e1]
  by_cases hv : 0 < v ∧ ENNReal.ofReal v < rootLen γ h univ
  · rw [ite_eq_left hv, ite_eq_left hv]
    set S := {x : ℝ | ENNReal.ofReal v ≤ rootLen γ h (Iic x)} with hS
    have hn : S.Nonempty := by
      obtain ⟨x, hx⟩ := ((tendsto_measure_Iic_atTop (rootLen γ h)).eventually (eventually_gt_nhds hv.2)).exists
      exact ⟨x, hx.le⟩
    have hb : BddBelow S := by
      have h0 : Tendsto (fun x : ℝ => rootLen γ h (Iic x)) atBot (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atBot (μ := rootLen γ h) (s := fun x : ℝ => Iic x) (fun _ => measurableSet_Iic.nullMeasurableSet)
          (fun _ _ hxy => Iic_subset_Iic.2 hxy) ⟨0, measure_ne_top _ _⟩
        rwa [show (⋂ x : ℝ, Iic x) = ∅ from eq_empty_iff_forall_notMem.2 fun y hy => by
          have := mem_iInter.1 hy (y - 1); rw [mem_Iic] at this; linarith, measure_empty] at h1
      obtain ⟨x, hx⟩ := (h0.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 hv.1))).exists
      exact ⟨x, fun y hy => le_of_not_gt fun hyx => absurd (hy.trans (measure_mono (Iic_subset_Iic.2 hyx.le))) (not_le.2 hx)⟩
    have e3 : {x : ℝ | ENNReal.ofReal v ≤ rootLen γ (chg γ hWin (affChart a b) h) (Iic x)} = (fun y => (y - b) / a) '' S := by
      ext x
      simp only [e2, mem_ofPred_eq, mem_image, hS]
      constructor
      · exact fun hx => ⟨a * x + b, hx, by field_simp; ring⟩
      · rintro ⟨y, hy, rfl⟩
        have : a * ((y - b) / a) + b = y := by field_simp; ring
        rwa [this]
    have hmono : Monotone fun y : ℝ => (y - b) / a := fun x y hxy => by
      show (x - b) / a ≤ (y - b) / a
      gcongr
    have e4 := hmono.map_csInf_of_continuousAt (f := fun y : ℝ => (y - b) / a) (A := S) (by fun_prop) hn hb
    rw [e3, ← e4]
    show realPt _ = ((affChart a b (((sInf S - b) / a : ℝ) : ℂ) : ℂ) : Sph)
    rw [S35S4B.aff_real, mul_div_cancel₀ _ ha.ne', sub_add_cancel]
    rfl
  · rw [ite_eq_right hv, ite_eq_right hv]; rfl

/-! ## The sample -/

theorem exists_clock (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : (0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1) ∧ ∃ σ ℓ, Sample γ σ P h ξ ℓ := by
  have := hC.prob
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hs : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2]⟩
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ ⟨h0, hγ.2⟩
  have h4 : 4 * π / kappa' γ = π * γ ^ 2 / 4 := by unfold kappa'; field_simp; ring
  have hc : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := by
    constructor
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := π * γ ^ 2 / 4) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      show 0 < -_; linarith
    · have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π * γ ^ 2 / 4) (y := π) (by positivity) le_rfl (by nlinarith [Real.pi_pos])
      rw [Real.cos_pi] at h5
      show -_ < _; linarith
  have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
  rw [h4] at h3
  simp only [mul_inv_cancel_left₀ hv.ne'] at h3
  have hb := S31B1.planar_of_pair h3 (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩)
  have hK : 4 < 16 / γ ^ 2 ∧ 16 / γ ^ 2 < 8 := Sk25.narrow_bigK hγ
  have e : 4 * π / (16 / γ ^ 2) = π * γ ^ 2 / 4 := by field_simp; ring
  have e' : 16 / γ ^ 2 / 8 = 2 / γ ^ 2 := by field_simp; ring
  have hσ : 0 < 1 * √v⁻¹ := by positivity
  obtain ⟨ℓ, h1, h2, h3, -⟩ := MoT.Sk02x.join1_13 hK hσ (by rw [e]; exact hb)
  rw [e'] at h3
  exact ⟨hc, _, ℓ, hC, hσ, hb, h1, h2, h3⟩

/-! ## All gaps are selected -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- What is almost sure under `ℚ_{m,δ}` holds almost surely for all jumps above `δ` with label at most `m`. -/
theorem of_selected {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {j : Side} {δ : ℝ} {m : ℝ≥0} {N : Measure (Ω × ℝ≥0)}
    (hN : IsSelected P ℓ Z j δ m N) (hδ : 0 < δ)
    (hmeas : ∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → AEMeasurable (fun ω => ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m,
      ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)) P)
    {p : Ω × ℝ≥0 → Prop} (hp : ∀ᵐ q ∂N, p q) : ∀ᵐ ω ∂P, ∀ v ∈ selLabels (path ℓ ω) (path Z ω) j δ m, p (ω, v) := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := hN.int (A.indicator 1) (measurable_one.indicator hAm)
  rw [lintegral_indicator_one hAm, hA0, zero_mul] at h1
  have h2 := (lintegral_eq_zero_iff' (hmeas _ (measurable_one.indicator hAm))).1 h1.symm
  filter_upwards [h2] with ω hω v hv
  by_contra h
  have h3 := (ENNReal.tsum_eq_zero.1 hω) ⟨v, hv⟩
  rw [indicator_of_mem (hA h), Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h3
  exact (hδ.trans hv.2.2).not_ge h3

variable {σ : ℝ} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- For almost every size the decoded disk is good. -/
theorem nice_size (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ) :
    ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coneExc σ (Sk26t.corr γ) (jumpVec j l) {q | ¬ S33P1.Nice γ (Ψ q).1} = 0 := by
  have hγ' : γ ∈ Ioo 0 2 := S33P1.range_mem hγ
  have hB : MeasurableSet {d : RDisk γ | ¬ S33P1.Nice γ d.rep} := by
    show MeasurableSet (RDisk.mk γ ⁻¹' _)
    have e : RDisk.mk γ ⁻¹' {d : RDisk γ | ¬ S33P1.Nice γ d.rep} = {g | S33P1.Nice γ g}ᶜ := by
      ext g; exact not_congr (nice_same hγ' (same_rep g)).symm
    rw [e]; exact (S33P1.measurable_nice γ).compl
  filter_upwards [MoT.S26TR15.n26_Tr15a hγ hS j hΨ, S33P1.ae_reg hγ', ae_restrict_mem measurableSet_Ioi] with l h1 h2 h3
  have h4 := congrArg (fun μ => μ {d : RDisk γ | ¬ S33P1.Nice γ d.rep}) h1
  have hm : Measurable fun q => (Ψ q).disk γ := (RDisk.measurable_mk γ).comp (measurable_fst.comp hΨ.meas)
  simp only [rootedAt] at h4
  rw [Measure.map_apply hm hB, Measure.map_apply (RDisk.measurable_mk γ) hB] at h4
  have h5 : diskAt γ 2 l (RDisk.mk γ ⁻¹' {d : RDisk γ | ¬ S33P1.Nice γ d.rep}) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 (S33P1.ae_nice hγ h3 h2))
    exact fun hn => hg ((nice_same hγ' (same_rep g)).1 hn.1)
  rw [h5] at h4
  exact measure_mono_null (fun q hq => mt (nice_same hγ' (same_rep _)).2 hq) h4

/-- **The disks in all gaps have a good boundary length.** -/
theorem ae_nice_gap (hγ : γ ∈ Ioo (√2) 2) (hρ : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1) (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ q, IsTimedDisk γ (h x) η a b q → S33P1.Nice γ q.1 := by
  have := hS.coupled.prob
  obtain ⟨Ψ, hΨ, HΨ⟩ := n26_Tr7 γ hγ
  have hd : Decodes γ P h ξ Ψ := ⟨hΨ, (HΨ P h ξ hS.coupled).mono fun x hx a b hab => (hx a b hab).1⟩
  have hexpo : expo (Sk26t.corr γ) / 2 = 2 / γ ^ 2 := by
    have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
    rw [show Sk26t.corr γ = -Real.cos (π * γ ^ 2 / 4) from rfl, expo_eq ⟨by positivity, by nlinarith [hγ.2]⟩]; ring
  have hE : MeasurableSet {q : ℝ × Mk | ¬ S33P1.Nice γ (Ψ q.2).1} :=
    ((S33P1.measurable_nice γ).preimage (measurable_fst.comp (hΨ.comp measurable_snd))).compl
  have key : ∀ (j : Side) (m n : ℕ), ∀ᵐ x ∂P, ∀ v ∈ selLabels (path ℓ x) (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) j (1 / ((n : ℝ) + 1)) (m + 1),
      S33P1.Nice γ (Ψ (gapMark (path ℓ x) (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) v)).1 := by
    intro j m n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨h1, -, -, ⟨N, hN⟩, h2⟩ := S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock (by rw [hexpo]; exact hS.count) j hδ
      (show (0 : ℝ≥0) < m + 1 by positivity)
    refine of_selected (p := fun q => S33P1.Nice γ (Ψ (gapMark (path ℓ q.1) (futPath γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1))) q.2)).1) hN hδ h1 ?_
    obtain ⟨g1, g2⟩ := h2 N hN
    have g3 := g2 _ (measurable_one.indicator hE)
    have g4 : limInt σ (Sk26t.corr γ) j (1 / ((n : ℝ) + 1)) ({q : ℝ × Mk | ¬ S33P1.Nice γ (Ψ q.2).1}.indicator 1) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioi_subset_Ioi hδ.le) le_rfl) (nice_size hγ hS j hd)] with l hl
      have g5 : ∫⁻ q, {q : ℝ × Mk | ¬ S33P1.Nice γ (Ψ q.2).1}.indicator (1 : ℝ × Mk → ℝ≥0∞) (l, q) ∂coneExc σ (Sk26t.corr γ) (jumpVec j l) = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hl] with q hq
        exact indicator_of_notMem (show (l, q) ∉ {q : ℝ × Mk | ¬ S33P1.Nice γ (Ψ q.2).1} from hq) _
      show _ * _ = _
      rw [g5, mul_zero]; rfl
    rw [g4] at g3
    replace g3 := (lintegral_eq_zero_iff' ((measurable_one.indicator hE).comp_aemeasurable g1)).1 g3
    filter_upwards [g3] with q hq
    by_contra hn
    have g6 := (indicator_of_mem (show (jumpSize (path ℓ q.1) (path (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) q.1) j q.2,
      gapMark (path ℓ q.1) (path (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) q.1) q.2) ∈ {q : ℝ × Mk | ¬ S33P1.Nice γ (Ψ q.2).1} from hn)
      (1 : ℝ × Mk → ℝ≥0∞)).symm.trans hq
    exact one_ne_zero g6
  have hall : ∀ᵐ x ∂P, ∀ j, ∀ m n : ℕ, ∀ v ∈ selLabels (path ℓ x) (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) j (1 / ((n : ℝ) + 1)) (m + 1),
      S33P1.Nice γ (Ψ (gapMark (path ℓ x) (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) v)).1 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun n => key j m n
  filter_upwards [hall, hd.reads, hS.clock, S26TR5.n26_Tr5 hS.pos hρ hS.bm] with x h1 h2 h3 h5
  intro η a b hab q hq
  obtain ⟨j, hj, -⟩ := h5 a b hab
  obtain ⟨hv, ea, eb⟩ := (Pf.S02_Gap.isGap_iff h3 Pf.S02_C4.zero_mem_ancFree a b).1 hab
  set v := path ℓ x b
  have hjs : 0 < jumpSize (path ℓ x) (futPath γ (h x) η) j v := by
    have h6 := hj.2
    show 0 < coord j (futPath γ (h x) η (invR (path ℓ x) v) - futPath γ (h x) η (invL (path ℓ x) v))
    rw [← ea, ← eb]
    cases j <;> exact sub_pos.2 h6
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hjs
  obtain ⟨m, hm⟩ := exists_nat_ge v
  have h7 := h1 j m n v ⟨hv, hm.trans (le_add_of_nonneg_right zero_le_one), hn⟩
  rw [gapExc_eq_gapMark, ← ea, ← eb] at h7
  rwa [S26DU.n26_D2 γ (h x) η a b q _ hq (h2 a b hab)]

end MoT.S27CB
