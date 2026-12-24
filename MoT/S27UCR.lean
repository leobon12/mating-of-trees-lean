import MoT.S27UCA
import MoT.S27UCO
import MoT.S27UCQ
import MoT.S27UCI
import MoT.S27UCK
import MoT.S27UCM

/-!
# 27.U3a, part R: the fillings of one sample on a standard Borel space

`canon_case`: the forests are read from the chain `D` of the half with its chords, and the mean of a function of the fillings over events of `D` is that
of a function of the two lists of disks. The sample is compared with the model by `transfer` (part B) and `same_lists` (part O); in the model the mean is
`model_total` (part Q).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.Sk27 MoT.POIA
open MoT.S27UD (range_pos)

variable {γ : ℝ}

theorem measurable_twoOf : Measurable (twoOf (γ := γ)) :=
  ((S27CD.measurable_seen.comp measurable_fst).fst.snd).prodMk ((S27CD.measurable_seen.comp measurable_snd).fst.snd)

variable {X : Type} [MeasurableSpace X] {P : Measure X} {h : X → PlaneField} {ξ : X → Contour} {σ : ℝ} {ℓ : ℝ≥0 → X → ℝ≥0}

/-- The chain of the half and the chain of the half with chords. -/
theorem exists_chains (hγ : γ ∈ Ioo (√2) 2) (hC : Coupled γ P h ξ) : ∃ (r : X → RawChain (Dec hWin 1)) (C : Chain (DBead γ 1) → Chain (DBead γ 1)), Measurable C ∧
    AEMeasurable (fun x => beads γ (r x)) P ∧ P.map (fun x => beads γ (r x)) = halfLaw γ ∧
    (∀ᵐ x ∂P, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x)) ∧
    (∀ᵐ x ∂P, C (beads γ (r x)) = beads γ (chorded (r x))) ∧
    HasLawOn P (fun x => beads γ (chorded (r x))) ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, C (beads γ (modelHalf γ q)) = chainOf γ (wc γ q) := by
  obtain ⟨r, hr, hh, hl⟩ := MoT.SkB.prop19_1 γ (range_pos hγ) P h ξ hC 0
  obtain ⟨C, hC1, hC2, hC4, hC3⟩ := MoT.S25BRB.n25_Fl2_read hγ
  have hP := hC.prob
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have : IsProbabilityMeasure (halfLaw γ) := by unfold halfLaw; infer_instance
  have hlaw : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have := congrArg (Measure.map Prod.snd) hl
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _))] at this
    rw [show (fun x => beads γ (r .right x)) = Prod.snd ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) from rfl, this,
      ← Measure.snd, Measure.snd_prod]
  have hread : (fun x => C (beads γ (r .right x))) =ᵐ[P] fun x => beads γ (chorded (r .right x)) := by
    filter_upwards [hh, hC3 P h ξ hC 0] with x h1 h2 using h2 _ (h1 .right)
  refine ⟨r .right, C, hC1, hm _, hlaw, hh.mono fun x hx => hx .right, hread, ⟨(hC1.comp_aemeasurable (hm _)).congr hread, ?_⟩, ?_⟩
  · rw [← Measure.map_congr hread, ← hC2, ← hlaw, AEMeasurable.map_map_of_aemeasurable hC1.aemeasurable (hm _)]
    rfl
  · filter_upwards [hC4, (MoT.S25BRA.n25_Fl2_law γ hγ).2.2] with q h1 h2
    rw [h1, h2]; rfl

/-- **One sample on a standard Borel space.** -/
theorem canon_case [StandardBorelSpace X] [Nonempty X] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ (D : X → Chain (DBead γ 1)) (G : Chain (DBead γ 1) → Forest γ .left × Forest γ .right), AEMeasurable D P ∧ Measurable G ∧
      (∀ᵐ x ∂P, ∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right r ∧ D x = beads γ (chorded r)) ∧
      (∀ᵐ x ∂P, halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (D x)) ∧
      ∀ f : Measure (ℝ≥0 × TDisk) → ℝ≥0∞, Measurable f → ∃ k : Two γ → ℝ≥0∞, Measurable k ∧ ∀ S, MeasurableSet S →
        ∫⁻ x in D ⁻¹' S, f (fillings γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) ∂P =
          ∫⁻ x in D ⁻¹' S, k (twoOf (halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x))) ∂P := by
  have hP := hS.coupled.prob
  obtain ⟨r, C, hCm, h0, hlaw, hr, hread, hch, hmod⟩ := exists_chains hγ hS.coupled
  obtain ⟨κ₀, hκ₀, G₀, hG₀, H₀⟩ := S27UD.forests_read hγ
  let ρ := S27UD.mulIso (div_pos hκ hκ₀)
  let G : Chain (DBead γ 1) → Forest γ .left × Forest γ .right := fun c => Prod.map (S27UD.resc ρ) (S27UD.resc ρ) (G₀ c)
  have hG : Measurable G := ((S27UD.measurable_resc _).prodMap (S27UD.measurable_resc _)).comp hG₀
  set D : X → Chain (DBead γ 1) := fun x => C (beads γ (r x)) with hD
  have hDm : AEMeasurable D P := hCm.comp_aemeasurable h0
  have hAG : ∀ᵐ x ∂P, halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (D x) := by
    filter_upwards [H₀ hS r hr hch, hread] with x h1 h2
    rw [S27UD.halfPair_slow hκ₀ hκ, h1]
    show _ = Prod.map _ _ (G₀ (C (beads γ (r x))))
    rw [h2]
  refine ⟨D, G, hDm, hG, ?_, hAG, ?_⟩
  · filter_upwards [hr, hread] with x h1 h2 using ⟨r x, h1, h2⟩
  -- the lists
  have hB := fillings_meas hγ hS hκ
  have hAm : AEMeasurable (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) P := (hG.comp_aemeasurable hDm).congr (hAG.mono fun _ h => h.symm)
  have hM : AEMeasurable (fun x => twoOf (halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x))) P := measurable_twoOf.comp_aemeasurable hAm
  obtain ⟨T, hT, hTr⟩ := exists_clockmap hγ hS hκ
  obtain ⟨z, hz⟩ := Lib.N51_3Fin.exists_inHalf
  obtain ⟨R, hR⟩ := ae_goodN hγ hz
  have hR' : ∀ᵐ q ∂modelLaw γ, ∀ n, GoodN γ z R (q.2 n) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ => noise γ), GoodN γ z R (g n) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => noise γ) n).quasiMeasurePreserving.ae hR
    exact Measure.quasiMeasurePreserving_snd.ae h1
  -- the model
  let A : RawChain HField × (ℕ → Curve) → (s : Side) → Forest γ s := fun w => Sk28.pairOf (G (chainOf γ w))
  let Φ : RawChain HField × (ℕ → HField) → Two γ × Measure (ℝ≥0 × TDisk) := fun q =>
    ((listM z (A (wc γ q)) R (wc γ q) .left, listM z (A (wc γ q)) R (wc γ q) .right),
      listB z T (A (wc γ q)) R (wc γ q) fun i => (modelComp γ q i.1 (z i.2)).unsigned)
  have hcm : HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) := (MoT.S25BRA.n25_Fl2_law γ hγ).1
  have := S16RA.std_rawDec 1
  obtain ⟨J, hJ, hJ1⟩ := S05M5.record_borel (range_pos hγ) (W := 2 - γ ^ 2 / 2) (by nlinarith [hγ.2, (range_pos hγ).1]) (fillLaw γ)
  have htr : ∀ {g : Two γ × Measure (ℝ≥0 × TDisk) → ℝ≥0∞}, Measurable g → AEMeasurable (fun q => g (Φ q)) (modelLaw γ) ∧ ∀ S, MeasurableSet S →
      ∫⁻ x in (fun x => beads γ (r x)) ⁻¹' S, g (twoOf (halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)),
        fillings γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) ∂P = ∫⁻ q in (fun q => beads γ (modelHalf γ q)) ⁻¹' S, g (Φ q) ∂modelLaw γ := fun {g} hg => by
    refine transfer (R := J) (R' := beads γ) h0 hcm.1 (hlaw.trans hcm.2.symm) hJ (by rw [hcm.2]; exact hJ1.mono fun c hc => hc.1) (hM.prodMk hB)
      (GX := fun x => IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right (r x) ∧
        (∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right r → ∃ lb, Match γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) r lb) ∧
        Distinct (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x))) ∧
        (∀ s, jumps (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) s).path ⊆ gapLabels (slow κ (path ℓ x))) ∧
        (∀ v ∈ gapLabels (slow κ (path ℓ x)), ∀ g c, IsFilled γ g c (gapDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) v) →
          T (g, c) = gapDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) v) ∧
        halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (D x))
      (GY := fun q => (∀ n, GoodN γ z R (q.2 n)) ∧ C (beads γ (modelHalf γ q)) = chainOf γ (wc γ q)) ?_ (hR'.and hmod) ?_ hg
    · filter_upwards [hr, ae_match hγ hS hκ, ae_distinct_half hγ hS hκ, jumps_sub hγ hS hκ, hTr, hAG] with x a1 a2 a3 a4 a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    · rintro x q ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2⟩ hxy
      have e : halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (chainOf γ (wc γ q)) := by
        rw [a6, ← b2]; exact congrArg (fun c => G (C c)) hxy
      have h1 := same_lists a1 a2 a3 a4 a5 b1 hxy
      rw [e] at h1
      refine Eq.trans ?_ h1
      rw [e]; rfl
  intro f hf
  refine exists_kernel hDm hM hB (fun F hF => ?_) hf
  have hhat := measurable_hat (narrow_bigK hγ) hT hF
  refine ⟨ker T F, measurable_ker hhat, fun S hS H hH => ?_⟩
  have g1 : Measurable fun p : Two γ × Measure (ℝ≥0 × TDisk) => nexp (∫⁻ e, F e ∂p.2) * H p.1 :=
    (measurable_nexp.comp ((Measure.measurable_lintegral hF).comp measurable_snd)).mul (hH.comp measurable_fst)
  have g2 : Measurable fun p : Two γ × Measure (ℝ≥0 × TDisk) => ker T F p.1 * H p.1 :=
    ((measurable_ker hhat).comp measurable_fst).mul (hH.comp measurable_fst)
  obtain ⟨k1, k2⟩ := htr g1
  obtain ⟨k3, k4⟩ := htr g2
  have hS' := hCm hS
  refine (k2 _ hS').trans (Eq.trans ?_ (k4 _ hS').symm)
  have hSn : NullMeasurableSet ((fun q => beads γ (modelHalf γ q)) ⁻¹' (C ⁻¹' S)) (modelLaw γ) := hcm.1.nullMeasurableSet_preimage hS'
  have hind : ∀ u : RawChain HField × (ℕ → HField) → ℝ≥0∞, (fun q => ((fun q => beads γ (modelHalf γ q)) ⁻¹' (C ⁻¹' S)).indicator u q) =ᵐ[modelLaw γ]
      fun q => (chainOf γ ⁻¹' S).indicator 1 (wc γ q) * u q := fun u => by
    filter_upwards [hmod] with q hq
    have e : q ∈ (fun q => beads γ (modelHalf γ q)) ⁻¹' (C ⁻¹' S) ↔ wc γ q ∈ chainOf γ ⁻¹' S := by
      show C (beads γ (modelHalf γ q)) ∈ S ↔ _
      rw [hq]; rfl
    by_cases hx : wc γ q ∈ chainOf γ ⁻¹' S
    · rw [indicator_of_mem (e.2 hx), indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem fun h => hx (e.1 h), indicator_of_notMem hx, zero_mul]
  rw [← lintegral_indicator₀ hSn, ← lintegral_indicator₀ hSn, lintegral_congr_ae (hind _), lintegral_congr_ae (hind _)]
  exact model_total hγ hz hR' A hT hF (chainOf γ ⁻¹' S) H ((k1.indicator₀ hSn).congr (hind _)) ((k3.indicator₀ hSn).congr (hind _))

end MoT.S27UC
