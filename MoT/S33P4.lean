import MoT.S33P4FDef
import MoT.S33J1K

/-!
# Piece 33.P4: the length of the original bank removed by the time `u`

Almost surely `Sample` holds on both sides (`ae_sample`); then `one_sample` gives the length as the sum of the
real banks of the completed beads, and this sum is `-inf Y` by 33.P3c (`SideShape.removed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ae_sample (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, ∃ d : CutData, Sample γ (h ω) (c ω) e d (forestOf γ (h ω, c ω) e) ∧ SideShape γ e d.out (forestOf γ (h ω, c ω) e) ∧
      netPath γ (h ω, c ω) e = sideProc γ e d.out (forestOf γ (h ω, c ω) e) := by
  have hg := range_mem hγ
  have hcr := crit_nonpos hγ
  have hW : 0 < sideW γ 0 := by have := (sq_range hγ).2.1; unfold sideW; linarith
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have hc1 : ∀ᵐ ω ∂P, S28C1.WallShape (c ω) ∧ ∃ a, Drives a (c ω) :=
    HasLawOn.ae H.law (Measure.quasiMeasurePreserving_snd.ae
      ((S28C1.walls γ 0 0 hg hcr hcr).1.and (ae_drives (ctr_range hγ).1)))
  obtain ⟨-, k2, -, k4⟩ := MoT.S28C4.n28_C4 γ 0 0 hg hcr hcr
  have hf : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r :=
    ae_all_iff.2 fun e => side_facts hγ H e
  filter_upwards [hc1, HasLawOn.ae (one_law hγ H) k2, HasLawOn.ae (one_law hγ H) k4, hf, clock_iff hγ H, MoT.S29N3B.exterior_beads hγ H, MoT.S33J1.chord_match hγ H]
    with ω h1 h2 h3 h4 h5 h6 h7 e
  obtain ⟨⟨d, hd⟩, hd'⟩ := h2.2.2 e
  obtain ⟨hS, hG⟩ := h4 e d.out (hd' d hd).symm
  obtain ⟨j1, j2, j3⟩ := h7 e
  obtain ⟨-, l2, l3⟩ := h3 0 _ _ _ (one_zero (h ω) (c ω))
  refine ⟨d, ⟨capOf_spec h1.2, h1.1, hd, hG.bead, fun m hm => ?_, ?_, fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.2.2⟩, j2, j3 d hd,
    fun U b hb hop => ?_, fun U hU hO => h6.2 U hU e hO, h5.2, hS.bead_inj⟩, hS,
    net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) hS⟩
  · obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', hh, -⟩ := hd.1 m l g hq
    have := l3 e d hd m l g hq (one_some hh).1 (Ioi 0) Subset.rfl measurableSet_Ioi
    unfold fieldAt; rw [hq]
    refine Eq.trans ?_ this
    unfold bankTotal bankLen
    simp
  · exact l2 e (by cases e <;> exact hW)
  · obtain ⟨-, -, A, -, -, hA⟩ := h6.1 e U b hb hop
    filter_upwards [hA] with y hy hlt
    exact (hy hlt).1.1

/-- **33.P4, the length removed.** Almost surely for all `u` the length of the original bank from the origin to the outermost visit by the time `u`
is `-inf_[0,u] Y`. -/
theorem removed (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e u, bankLen γ (h ω) e (Ioc 0 (outer (capOf (c ω)) e (qnt γ (h ω, c ω) u))) =
      ENNReal.ofReal (-Lev.infOn (netPath γ (h ω, c ω) e) 0 u) := by
  filter_upwards [ae_sample hγ H] with ω h1 e u
  obtain ⟨d, hS, hF, hN⟩ := h1 e
  have h2 := hF.removed u
  rw [one_sample hS u, hN, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (f := fun i : {i // (d.out i).isSome ∧
    Lev.lineTime (forestOf γ (h ω, c ω) e).path (gluedEnd γ e d.out i) ≤ u} => bankD γ e (fieldAt d.out i)) (fun i => ENNReal.toReal_nonneg) h2.summable]
  exact (tsum_subtype_eq_of_support_subset
    (s := {i | (d.out i).isSome ∧ Lev.lineTime (forestOf γ (h ω, c ω) e).path (gluedEnd γ e d.out i) ≤ u}) (fun i hi => by
      by_contra h3; exact hi (ite_eq_right h3))).symm.trans (tsum_congr fun i => ite_eq_left i.2)

end MoT.S33P4
