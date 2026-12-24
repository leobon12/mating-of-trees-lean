import MoT.S31B1R
import MoT.S31B1Z
import MoT.S31B1X

/-!
# Piece 31.B1: the middle restarts

Text: `45-stationary.tex` lines 174 to 182. `ae_both`: almost surely the two samples are as in `Both`; the rest is deterministic (`Both.exists_paste`, `Pasted.mid_map`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {h h' : Ω → HField} {c c' : Ω → Curve}

/-- `S33J1.ae_smp` with quantum natural time as the clock. -/
theorem ae_clock (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∃ d φ, S33J1.Smp γ (h ω, c ω) (Zip.qnt γ (h ω, c ω)) (natClock γ (h ω, c ω)) d φ := by
  filter_upwards [S33J1.ae_smp hγ H, S33P4.clock_iff hγ H, S31B3.ae_ready hγ H 0] with ω ⟨d, φ, h1⟩ h2 h3
  have e : cTime γ (h ω, c ω) = Zip.qnt γ (h ω, c ω) := funext fun v => by
    have h4 := h1.left v
    rw [← h2.1] at h4
    rw [← h3.clock.2.2.2 (cTime γ (h ω, c ω) v), h4]
  rw [← h2.1, e] at h1
  exact ⟨d, φ, h1⟩

theorem ae_both (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0)
    (hF : ∀ᵐ ω ∂P, ∀ e, Zip.forestOf γ (h' ω, c' ω) e = shiftForest u (Zip.forestOf γ (h ω, c ω) e)) :
    ∀ᵐ ω ∂P, Fair (forestOf γ (h' ω, c' ω)) ∧ ∃ d d' φ φ', Both γ (h ω, c ω) (h' ω, c' ω) u d d' φ φ' := by
  filter_upwards [ae_clock hγ H, ae_clock hγ H', S29N1.ae_pre hγ H, S29N1.ae_pre hγ H', S31B3.ae_ready hγ H u, S31B3.ae_ready hγ H' u, hF,
    ae_inside hγ H H' u hF] with ω ⟨d, φ, h1⟩ ⟨d', φ', h2⟩ h3 h4 h5 h6 h7 h8
  exact ⟨h8.1.2, d, d', φ, φ', h1, h2, h3.1, h4.1, h5, h6, h7, h8.2 φ φ' h1.glue.weld h2.glue.weld⟩

/-- **31.B1.** If the forests of a second sample are the shifted forests of the first one, then the closed middle of the second sample, with its
chord, is the part of the closed middle of the first one which is traversed after `u`. -/
theorem middle_restarts : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (H' : Zip.Setting γ P h' c') (u : ℝ≥0)
    (hF : ∀ᵐ ω ∂P, ∀ e, Zip.forestOf γ (h' ω, c' ω) e = shiftForest u (Zip.forestOf γ (h ω, c ω) e)),
    ∀ᵐ ω ∂P, ∃ q, MidMap γ (h ω, c ω) (h' ω, c' ω) u q := by
  intro γ Ω _ P h h' c c' hγ H H' u hF
  filter_upwards [ae_both hγ H H' u hF] with ω ⟨K, d, d', φ, φ', B⟩
  obtain ⟨q, h1, h2, h3⟩ := B.exists_paste
  exact ⟨q, Pasted.mid_map B ⟨h1, h2, h3⟩ K⟩

end MoT.S31B1
