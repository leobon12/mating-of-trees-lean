import MoT.S15O1C
import MoT.Pf.S25_Fl2
import MoT.Sk25Test

/-!
# 25.Fl2, bridge, part B: the laws of the chain

* `S25BRA.n25_Fl2_law`: the laws, from `Pf.S25_Fl2.fill_version` (law of the filling read outwards) and `Pf.S25_Fl2.hasLaw_chord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRA

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

/-! ## Laws -/

theorem ae_noise {γ : ℝ} {p : HField → Prop} (h : ∀ᵐ g ∂noise γ, p g) : ∀ᵐ q ∂modelLaw γ, ∀ n, p (q.2 n) := by
  have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => noise γ), ∀ n, p (x n) :=
    ae_all_iff.2 fun n => (measurePreserving_eval_infinitePi (fun _ : ℕ => noise γ) n).quasiMeasurePreserving.ae h
  exact Measure.quasiMeasurePreserving_snd.ae h2

/-- Independent copies of a decoration of one bead give the decorated wedge. -/
theorem hasLaw_attach {γ : ℝ} {E : HField → Fin 1 → Curve} {μ : Measure (Fin 1 → Curve)} (h : HasLawOn (noise γ) E μ) :
    HasLawOn (modelLaw γ) (fun q => attach (q.1, fun n => E (q.2 n))) (rawDecorated γ (midW γ) μ) := by
  obtain ⟨hE, hμ⟩ := h
  have hp : IsProbabilityMeasure μ := hμ ▸ (Measure.isProbabilityMeasure_map_iff hE).2 inferInstance
  have hF : Measurable (hE.mk E) := hE.measurable_mk
  have hFμ : (noise γ).map (hE.mk E) = μ := (Measure.map_congr hE.ae_eq_mk).symm.trans hμ
  have hae : (fun q : RawChain HField × (ℕ → HField) => attach (q.1, fun n => E (q.2 n))) =ᵐ[modelLaw γ]
      fun q => attach (q.1, fun n => hE.mk E (q.2 n)) := by
    filter_upwards [ae_noise hE.ae_eq_mk] with q hq
    exact congrArg (fun c => attach (q.1, c)) (funext hq)
  have hm : Measurable fun (x : ℕ → HField) n => hE.mk E (x n) := measurable_pi_iff.2 fun n => hF.comp (measurable_pi_apply n)
  have hm' : Measurable fun q : RawChain HField × (ℕ → HField) => attach (q.1, fun n => hE.mk E (q.2 n)) :=
    S15O1.measurable_attach.comp (measurable_id.prodMap hm)
  refine ⟨hm'.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae]
  unfold rawDecorated modelLaw
  rw [asProb_eq, ← hFμ, ← Measure.infinitePi_map_pi (μ := fun _ : ℕ => noise γ) (f := fun _ => hE.mk E) fun _ => hF]
  nth_rewrite 2 [← Measure.map_id (μ := rawWedge γ (midW γ))]
  rw [Measure.map_prod_map _ _ measurable_id hm, Measure.map_map S15O1.measurable_attach (measurable_id.prodMap hm)]
  rfl

theorem hasLaw_beads {γ : ℝ} {X : RawChain HField × (ℕ → HField) → RawChain (Dec hWin 1)} {ν : Measure (RawChain (Dec hWin 1))}
    (h : HasLawOn (modelLaw γ) X ν) : HasLawOn (modelLaw γ) (fun q => beads γ (X q)) (ν.map (beads γ)) := by
  refine ⟨(measurable_beads γ 1).comp_aemeasurable h.1, ?_⟩
  rw [← h.2, AEMeasurable.map_map_of_aemeasurable (measurable_beads γ 1).aemeasurable h.1]
  rfl

/-- **25.Fl2, laws.** -/
theorem n25_Fl2_law : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (attach (q.1, fun n _ => (modelChords γ q n).map exchange)))
      ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange) := by
  intro γ hγ
  have hK := narrow_bigK hγ
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hO : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨F, hFm, hF, hlaw⟩ := Pf.S25_Fl2.fill_version γ hγ' hK
    have h1 : HasLawOn (noise γ) (fun g (_ : Fin 1) => turnEnds (pairedFill (bigK γ) g)) (fillLaw γ) := by
      have e : (fun g (_ : Fin 1) => F g) =ᵐ[noise γ] fun g _ => turnEnds (pairedFill (bigK γ) g) :=
        hF.mono fun g hg => funext fun _ => hg
      exact ⟨(hO.comp hFm).aemeasurable.congr e, (Measure.map_congr e).symm.trans hlaw.symm⟩
    exact hasLaw_beads (hasLaw_attach h1)
  · have h0 := Pf.S25_Fl2.chord_law (bigK γ) hK
    have h1 : HasLawOn (noise γ) (fun g (_ : Fin 1) => (graphPath (bigK γ) (criticalPair (bigK γ)) g).map exchange)
        (oneCurve (inwardCrit γ)) := by
      have hE := N64_3Fin.measurable_exchange_map
      refine ⟨(hO.comp hE).comp_aemeasurable h0.1, ?_⟩
      unfold oneCurve inwardCrit inChart critical
      rw [← h0.2, Measure.map_map hO hE, AEMeasurable.map_map_of_aemeasurable (hO.comp hE).aemeasurable h0.1]
      rfl
    exact hasLaw_beads (hasLaw_attach h1)
  · filter_upwards [ae_noise (n48_3 (bigK γ) hK).1] with q hq
    funext n
    show Option.map _ (Option.map _ (q.1 n)) = Option.map _ (q.1 n)
    rw [Option.map_map]
    refine congrArg (fun f => Option.map f (q.1 n)) (funext fun x => ?_)
    have e : chordOf (readIn (x.2, fun _ => turnEnds (pairedFill (bigK γ) (q.2 n)))) = modelChords γ q n := by
      rw [readIn_turnEnds]; exact chordOf_eq (hq n).1
    show (x.1, x.2, fun _ : Fin 1 => (chordOf (readIn (x.2, fun _ => turnEnds (pairedFill (bigK γ) (q.2 n))))).map exchange) = _
    rw [e]

end MoT.S25BRA
