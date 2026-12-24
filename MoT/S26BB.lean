import MoT.S26BA
import MoT.S16C3BE
import MoT.S16RAJ
import MoT.S22C1D
import MoT.SfcCone

/-!
# 26.B, part B: all beads of the actual half are fine

`Fine₂` holds for all beads of a wedge, hence (Proposition 19.1, with a Borel labelled version of the chain, 5.M5) for all entries of a list of
the half (`ae_half_fine`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26B

open MoT.Sfc MoT.Anc

variable {γ : ℝ}

/-- All beads of a wedge are fine. -/
theorem ae_wedge {W : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ r ∂rawWedge γ W, ∀ i l g, r i = some (l, g) → Fine₂ γ g := by
  unfold rawWedge
  split_ifs with hw
  · have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
    filter_upwards [S16C3B.ae_map_exists (RawChain.measurable_single (X := HField)) (ae_fine₂ hγ (S03S2.thick γ W).1)] with r ⟨g, hg, hr⟩ i l h hi
    rw [← hr] at hi
    exact (S13C0.single_eq hi).2 ▸ hg
  · have hw' := not_le.1 hw
    have hc : 0 < -wedgeDrift γ W := by
      have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this
    have := SRO3.sigmaFinite_beadMeasure hγ hc
    have h3 : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)), Fine₂ γ q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_fine₂ hγ (S03S2.bead γ _).1)
    filter_upwards [S16C3B.ae_poisson h3] with r hr i l h hi using hr i (l, h) hi

/-- What holds almost surely for the labelled wedge with curves holds for some labelled version of almost every chain of its law. -/
theorem ae_rep {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) {p : RawChain (Dec hWin n) → Prop}
    (h : ∀ᵐ r ∂rawDecorated γ W μ, p r) : ∀ᵐ x ∂(rawDecorated γ W μ).map (beads γ), ∃ r, p r ∧ beads γ r = x := by
  have := S16RA.std_rawDec n
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  have hm := measurable_beads γ n
  have h2 : ∀ᵐ x ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ x) = x := h1.mono fun x hx => hx.1
  have h3 : ∀ᵐ r ∂rawDecorated γ W μ, p r ∧ beads γ (Ψ (beads γ r)) = beads γ r := h.and (ae_of_ae_map hm.aemeasurable h2)
  have h4 := S16C3B.ae_map_exists (hΨ.comp hm) h3
  rw [← Measure.map_map hΨ hm] at h4
  filter_upwards [h2, ae_of_ae_map hΨ.aemeasurable h4] with x hx ⟨r, ⟨hr, hr'⟩, he⟩
  exact ⟨r, hr, by rw [← hr', ← hx]; exact congrArg _ he⟩

/-- Equal chains of surfaces: each field of one is a dilation of a field of the other. -/
theorem entry_of_beads {n : ℕ} {r r' : RawChain (Dec hWin n)} (h : beads γ r = beads γ r') {m : ℕ} {l : ℝ} {p : Dec hWin n}
    (hm : r' m = some (l, p)) : ∃ (i : ℕ) (l' : ℝ) (q : Dec hWin n) (a : ℝ), r i = some (l', q) ∧ 0 < a ∧ p.1 = chg γ hWin (mulChart a) q.1 := by
  obtain ⟨e, h1, -⟩ : SameChain (r.map (DBead.mk γ)) (r'.map (DBead.mk γ)) := Quotient.exact h
  have hm' : (r'.map (DBead.mk γ) m).isSome := by simp [RawChain.map, hm]
  obtain ⟨⟨i, hi⟩, he⟩ := e.surjective ⟨m, hm'⟩
  have h3 : ∀ y, e ⟨i, hi⟩ = y → ((r.map (DBead.mk γ) i).get hi).2 = ((r'.map (DBead.mk γ) y).get y.2).2 := by
    rintro _ rfl; exact h1 ⟨i, hi⟩
  obtain ⟨⟨l', q⟩, hq⟩ : ∃ x, r i = some x := Option.isSome_iff_exists.1 (by simpa [RawChain.map] using hi)
  have h4 : DBead.mk γ q = DBead.mk γ p := by simpa [RawChain.map, hm, hq] using h3 _ he
  obtain ⟨a, ha, h5⟩ := (DBead.mk_eq_iff γ _ _).1 h4
  exact ⟨i, l', q, a, hq, ha, congrArg Prod.fst h5⟩

/-- **All entries of a list of the half are fine.** The list of Proposition 19.1. -/
theorem ae_half_fine (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) : ∀ᵐ x ∂P, ∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r ∧
      ∀ i l p, r i = some (l, p) → Fine₂ γ p.1 := by
  have := hC.prob
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.Sfc.prop19_1 γ hγ P h ξ hC a
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  have hmap : P.map (fun x => beads γ (r e x)) = halfLaw γ := by
    cases e
    · have h1 := congrArg (Measure.map Prod.fst) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hm _).prodMk (hm _)), Measure.map_fst_prod, measure_univ, one_smul] at h1
    · have h1 := congrArg (Measure.map Prod.snd) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _)), Measure.map_snd_prod, measure_univ, one_smul] at h1
  have hW : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  have h1 := ae_rep hγ hW (fillLaw γ) (S22C1.ae_forget γ _ (fillLaw γ) (ae_wedge (W := 2 - γ ^ 2 / 2) hγ))
  change ∀ᵐ x ∂halfLaw γ, _ at h1
  rw [← hmap] at h1
  filter_upwards [hr, ae_of_ae_map (hm e) h1] with x h2 ⟨s, hs, he⟩
  refine ⟨r e x, h2 e, fun i l p hi => ?_⟩
  obtain ⟨j, l', q, b, hj, hb, hp⟩ := entry_of_beads he hi
  rw [hp]
  exact (hs j l' q.1 (by simp [forget, RawChain.map, hj])).dil hγ hb

end MoT.S26B
