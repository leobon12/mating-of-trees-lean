import MoT.S35S2F
import MoT.S35S2G
import MoT.S35J2A
import MoT.S34Z1PB
import MoT.Sk33Join

/-!
# Piece 35.S2: (slidetime), the fibres of the contour of the two-sided path

On almost every sample both sides
are as in `OneSide` (`ae_side`); then `side_fibres`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → Forest γ e.opp}

/-- What is known of almost every forest. -/
theorem ae_forest (hγ : Range γ) (s : Side) :
    ∀ᵐ F : Forest γ s ∂forestLaw γ s, Lev.IsGoodPath F.path ∧ S29N2.Same F ∧ Sizes F := by
  have hg := S33J1.range_mem hγ
  filter_upwards [MoT.S27F4.ae_isGoodPath (index_range hγ) one_pos (MoT.S27FO.path_isPosStable (s := s) hγ), S29N2.ae_same hγ, S35J2.forest_perim hγ s] with F h1 h2 h3
  refine ⟨h1, h2, fun v hv => ?_⟩
  have h4 := h3 v hv _ (RDisk.mk_rep (F.disk v))
  have h5 : 0 < Lev.jump F.path v := hv
  have h6 : (rootLen γ (F.disk v).rep univ).toReal = Lev.jump F.path v := h4
  rw [← h6, ENNReal.ofReal_toReal fun h7 => by rw [h7] at h6; simp at h6; linarith]

/-- The added forest of the side `e`. -/
theorem low_law (H : Full γ P h c F) (hγ : Range γ) (e : Side) : HasLawOn P (F e) (forestLaw γ e.opp) := by
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 := HasLawOn.trans' (g := Prod.snd) H.law ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  cases e
  · exact HasLawOn.trans' (g := Prod.fst) h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' (g := Prod.snd) h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- The exterior beads are good, read from either bank. -/
theorem good_opp (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → GoodExt γ e.opp r := by
  have h3 := HasLawOn.trans' (g := Prod.fst) (S33J1.side_law hγ H e) ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  filter_upwards [HasLawOn.ae h3 (MoT.S33P1.good_ext_aux hγ e.opp).2] with ω hω r hr
  exact hω r hr

/-- **Almost every sample is as in `OneSide`**, on both sides and for every exterior list. -/
theorem ae_side (hγ : Range γ) (H : Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, IsExtList γ (h ω, c ω) e d →
      OneSide γ e d.out (forestOf γ (h ω, c ω) e) (F e ω) ∧
        netPath γ (h ω, c ω) e = sideProc γ e d.out (forestOf γ (h ω, c ω) e) := by
  have hg := S33J1.range_mem hγ
  have hcr := S33J1.crit_nonpos hγ
  have hS := H.setting
  have := H.prob
  have hp := (pIdx_eq hγ).2
  obtain ⟨-, k2, -, -⟩ := MoT.S28C4.n28_C4 γ 0 0 hg hcr hcr
  have f1 : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r :=
    ae_all_iff.2 fun e => S33P4.side_facts hγ hS e
  have f2 := ae_all_iff.2 fun e => good_opp hγ hS e
  have f3 := ae_all_iff.2 fun e => HasLawOn.ae (S33J1.forest_law hγ hS e) (ae_forest hγ e)
  have f4 := ae_all_iff.2 fun e => HasLawOn.ae (low_law H hγ e) (ae_forest hγ e.opp)
  have f5 := ae_all_iff.2 fun e => MoT.S34Z1PB.n34_Z1'b hp ((MoT.Sk33.n33_2 hγ hS).1 e)
  have f6 := ae_all_iff.2 fun e => ae_osc hp ((MoT.Sk33.n33_2 hγ hS).1 e)
  filter_upwards [HasLawOn.ae (one_law hγ hS) k2, f1, f2, f3, f4, f5, f6, MoT.S33J1.chord_match hγ hS] with ω h2 g1 g2 g3 g4 g5 g6 h7 e d hd
  have hr := ((h2.2.2 e).2 d hd).symm
  obtain ⟨hSh, hG⟩ := g1 e d.out hr
  obtain ⟨j1, j2, j3⟩ := h7 e
  have hN := S33P4.net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) hSh
  refine ⟨⟨hSh, hG, g2 e d.out hr, (g3 e).1, (g4 e).1, (g3 e).2.1, (g4 e).2.1, (g3 e).2.2, (g4 e).2.2, ?_, ?_⟩, hN⟩
  · rw [← hN]; exact g5 e
  · rw [← hN]; exact g6 e

/-- **35.S2, (slidetime).** -/
theorem fibres : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : Zip.Range γ) (H : Zip.Full γ P h c F),
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d →
      let s := (MoT.Sk35.figOf h c F ω).code e
      let Q := Zip.skel γ d.out (Zip.forestOf γ (h ω, c ω) e) (F e ω)
      ∀ t t', t < t' → (Q t = Q t' ↔ s.path t = s.path t' ∧ s.path t' = InfSet.sInf (s.path '' Ico t t')) := by
  intro γ Ω _ P h c F hγ H
  filter_upwards [ae_side hγ H] with ω hω e d hd
  obtain ⟨O, hN⟩ := hω e d hd
  intro s Q
  refine side_fibres O (fun t ht => ?_) fun t ht => ?_
  · rw [← hN]; exact ite_eq_left ht
  · cases e <;> exact ite_eq_right (not_le.2 ht)

end MoT.S35S2
