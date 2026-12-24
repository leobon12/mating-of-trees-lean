import MoT.S34J1F
import MoT.S33P4FDef

/-!
# Pieces 34.J1 and 35.S3b, part K: the times of visit

`before_bead`: before the disconnection of an exterior bead `Y` is above its new minimum by at least the length of the real bank.
`visit_circle`, `visit_bead`: 35.S3b on one sample, for a circle disk and for an exterior bead. `visit_times'`: 35.S3b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33

variable {γ : ℝ} {e : Side}

variable {x : HField × Curve} {d : CutData} {U : Set ℂ} {b : Sweep}

/-! ## Almost every sample -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ae_visits (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∀ e, ∃ d, Visits γ (h ω, c ω) e d := by
  have hf : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r :=
    ae_all_iff.2 fun e => S33P4.side_facts hγ H e
  have hg : ∀ᵐ ω ∂P, ∀ e, (forestOf γ (h ω, c ω) e).Good := ae_all_iff.2 fun e => by
    have : IsProbabilityMeasure (wedge γ (γ ^ 2 - 2)) := (MoT.S33P1.good_ext_aux hγ e).1
    exact HasLawOn.ae (side_law hγ H e) (Measure.quasiMeasurePreserving_snd.ae (ae_good (γ := γ) (s := e) ⟨hγ.1, hγ.2⟩))
  filter_upwards [hf, hg, S33P4.clock_iff hγ H, MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H, MoT.S33J1.chord_match hγ H, ext_list hγ H, chord_nice hγ H]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 e
  obtain ⟨⟨d, hd⟩, hd'⟩ := h7 e
  obtain ⟨hS, -⟩ := h1 e d.out (hd' d hd)
  obtain ⟨j1, j2, j3⟩ := h6 e
  exact ⟨d, by rw [h3.1]; exact h4.1 e, by rw [h3.1]; exact h5.1 e,
    fun U b b' hb hb' => ⟨(j1 U b b' hb hb').2.1, (j1 U b b' hb hb').2.2.2⟩, j2, j3 d hd, hS,
    S33P4.net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) hS, (h2 e).1, h8 e⟩

/-- **35.S3b.** -/
theorem visit_times' : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e U b, Zip.IsBubble (Zip.capOf x.2) e U b →
        let z := Zip.zCoord γ e (Zip.bubbleField γ x.1 b)
        let Y := Zip.netReal γ x e
        let r : ℝ := Zip.closeNat γ x U
        (∀ᵐ y ∂For.rootLen γ (Zip.bubbleField γ x.1 b),
          (((Zip.along e y : ℝ) : EReal) < b.op ∧ ∀ v ∈ Ico 0 r, Y r + z y ≤ Y v) ∨
          (b.op < (Zip.along e y : ℝ) ∧ (Zip.natClock γ x (b.T y) : ℝ) = SupSet.sSup {v | 0 ≤ v ∧ v < r ∧ Y v < Y r + z y})) ∧
        ∀ z₀ : ℝ, For.rootLen γ (Zip.bubbleField γ x.1 b) {y | z y = z₀} = 0 := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_visits hγ H] with ω hω
  intro x e U b hb
  obtain ⟨d, V⟩ := hω e
  have hN := V.nice U b hb
  refine ⟨?_, hN.z_atom⟩
  simp only [netReal, Real.toNNReal_coe]
  by_cases ho : b.op = ⊥
  · filter_upwards [visit_circle V hb ho] with y hy
    exact Or.inr ⟨by rw [ho]; exact EReal.bot_lt_coe _, sup_real hy⟩
  · filter_upwards [visit_bead V hb ho] with y hy
    refine hy.imp (fun h => ⟨h.1, fun v hv => h.2 _ ?_⟩) fun h => ⟨h.1, sup_real h.2⟩
    exact (Real.toNNReal_lt_iff_lt_coe hv.1).2 hv.2

end MoT.S34J1
