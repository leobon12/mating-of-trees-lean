import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S24N15AC
import MoT.Sk24tJoinA
import MoT.Sk24tJoinB

/-! RN24: what 24.3, 24.4, 24.6 leave unsaid, compiled. Nothing here is a new assumption. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S24ADD

open MoT.Lev MoT.Sk24 MoT.Sk24t

/-- 24.4, last sentence: the clause on area and length (from 24.N8, dropped by `thm24_4`). -/
theorem thm24_4_measures {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (v : ℝ) :
    ∀ᵐ G ∂freeH, (∀ s, 0 < bankTotal γ (tagFld γ a v G 0) s ∧ bankTotal γ (tagFld γ a v G 0) s < ⊤) ∧
      0 < qArea γ (tagFld γ a v G 0) univ ∧ qArea γ (tagFld γ a v G 0) univ < ⊤ ∧
      diffuseSupport {0}ᶜ (qLen γ (tagFld γ a v G 0)) ∧ diffuseSupport (points hWin) (qArea γ (tagFld γ a v G 0)) :=
  (MoT.S24BRB.n8 hγ ha).2 v

/-- 24.6: the totals are finite, so no default value enters `tagObs`. -/
theorem thm24_6_finite {γ : ℝ} (hγ : Zip.Range γ) :
    (∀ᵐ q ∂tagBead γ, 0 < q.2 ∧ qArea γ (atTag γ 1 q) univ < ⊤ ∧ ∀ s, bankTotal γ (atTag γ 1 q) s < ⊤) ∧
    ∀ᵐ h ∂diskField γ 2, qArea γ h univ < ⊤ := by
  have hγ' := range_two hγ
  obtain ⟨-, -, ⟨hmm, hTm, hTe⟩, hban, hinv⟩ := MoT.S24N12.n12 hγ
  have hPac : IGBlueprint.normalize (tagMod γ) ≪ tagMod γ := Measure.smul_absolutelyContinuous
  have hm := hmm.mono_ac hPac
  have hA := S24N15A.ae_fin hγ ⟨hmm, hTm, hTe⟩ (hinv.mono fun _ h => h.1)
  have h1 : ∀ᵐ k ∂(tagBead γ).map (atTag γ 1), qArea γ k univ < ⊤ := by
    rw [hTe]
    exact (ae_map_iff hm (measurableSet_lt (S04C1.measurable_area γ) measurable_const)).2 hA
  have h2 : ∀ᵐ k ∂(tagBead γ).map (atTag γ 1), ∀ s, bankTotal γ k s < ⊤ := by
    rw [hTe]
    refine ae_all_iff.2 fun s => (ae_map_iff hm (measurableSet_lt (measurable_bank γ s) measurable_const)).2 ?_
    filter_upwards [hPac.ae_le hban] with p hp
    obtain ⟨-, x0, -, -, y1, l, r⟩ := hp
    cases s
    · rw [l]; exact ENNReal.ofReal_lt_top
    · rw [r]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top y1.ne x0.ne')
  refine ⟨?_, ?_⟩
  · filter_upwards [hinv, ae_of_ae_map hTm h1, ae_of_ae_map hTm h2] with q a b c
    exact ⟨a.1, b, c⟩
  · show ∀ᵐ h ∂beadMeasure γ (dDr γ), qArea γ h univ < ⊤
    have hq : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by have := hγ'.1; positivity)
    obtain ⟨q, hq0, hq1⟩ := exists_between hq
    exact ((S04C1.size_area hγ' (dDr γ)).ae hq0 (S04C1.area_fin hγ' (dDr_pos hγ') ⟨hq0, hq1⟩)).1.mono fun h a => a.2

end MoT.S24ADD
