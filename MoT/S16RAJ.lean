import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S53Dual
import MoT.S16RAA
import MoT.S05M5

/-!
# 28.J1: a fact on the raw sample holds in every presentation of the same surfaces

The Borel normal form of the chain is the record of 5.M5b (`S05M5.record_borel`); the sample `r` with the chain of `m` is drawn from the conditional law of the
sample given its chain (`ae_fibre`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace MoT.S16RA

/-- The space of labelled chains of decorated beads is standard Borel. -/
theorem std_rawDec (n : ℕ) : StandardBorelSpace (RawChain (Dec hWin n)) := by
  have := S05M5.std_dec (n := n)
  have : StandardBorelSpace (Option (ℝ × Dec hWin n)) := Lib.N79_1Std.option_standard
  infer_instance

open scoped NNReal ENNReal Real Classical in
/-- **28.J1**: what holds for almost every sample of the decorated wedge and all labelled collections with the same chain of surfaces, holds for every random collection whose chain has the law of the
chain of the sample. -/
theorem every_presentation : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin n))
    (hm : HasLawOn P (fun ω => beads γ (m ω)) ((rawDecorated γ W μ).map (beads γ))) (Q : RawChain (Dec hWin n) → Prop)
    (hQ : ∀ᵐ r ∂rawDecorated γ W μ, ∀ r', beads γ r' = beads γ r → Q r'), ∀ᵐ ω ∂P, Q (m ω) := by
  intro γ W hγ hW n μ Ω _ P _ m hm Q hQ
  have := std_rawDec n
  have : Nonempty (RawChain (Dec hWin n)) := ⟨fun _ => none⟩
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  have hB := measurable_beads γ n
  have h2 := ae_of_ae_map hB.aemeasurable h1
  have h3 := ae_fibre (μ := rawDecorated γ W μ) hB hΨ (hQ.and h2)
  have h4 : ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), ∃ r, (∀ r', beads γ r' = beads γ r → Q r') ∧ beads γ r = c := by
    filter_upwards [h1, h3] with c hc hr
    obtain ⟨r, hr⟩ := hr.exists
    exact ⟨r, hr.1.1, by rw [← hr.1.2.1, hr.2, hc.1]⟩
  rw [← hm.2] at h4
  filter_upwards [ae_of_ae_map hm.1 h4] with ω ⟨r, hr, he⟩
  exact hr _ he.symm

end MoT.S16RA
