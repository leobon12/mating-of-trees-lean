import MoT.S35S3AC
import MoT.S35J2

/-!
# Piece 35.S3a: (slidepass) for all disks at almost every `z`

Almost surely `Side1` holds for both sides and for every list of the exterior beads (`ae_side`); then
`Side1.pass` is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S3A

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- The law of the forest below the real line. -/
theorem low_law (H : Zip.Full γ P h c F) (hγ : Zip.Range γ) (e : Side) : HasLawOn P (F e) (forestLaw γ e.opp) := by
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 : HasLawOn P (fun ω => (F .left ω, F .right ω)) ((forestLaw γ Side.left.opp).prod (forestLaw γ Side.right.opp)) :=
    HasLawOn.trans' H.law ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  cases e
  · exact HasLawOn.trans' (g := Prod.fst) h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' (g := Prod.snd) h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

omit [MeasurableSpace Ω] in
/-- The path of the code of a figure, for each side. -/
theorem code_path (ω : Ω) (e : Side) : (∀ t : ℝ, 0 ≤ t → ((figOf h c F ω).code e).path t = netPath γ (h ω, c ω) e t.toNNReal) ∧
    ∀ t < 0, ((figOf h c F ω).code e).path t = Function.leftLim (F e ω).path (-t).toNNReal := by
  refine ⟨fun t ht => ite_eq_left ht, fun t ht => ?_⟩
  cases e <;> exact ite_eq_right (not_le.2 ht)

/-- Almost every sample, for every list of the exterior beads. -/
theorem ae_side (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d →
      Side1 γ e d.out (forestOf γ (h ω, c ω) e) (F e ω) ((figOf h c F ω).code e).path := by
  have hs := H.setting
  have a1 : ∀ᵐ ω ∂P, ∀ e, Lev.IsGoodPath (forestOf γ (h ω, c ω) e).path :=
    ae_all_iff.2 fun e => HasLawOn.ae (S33J1.forest_law hγ hs e) ((S33J1.ae_path hγ e).mono fun _ h => h.path)
  have a2 : ∀ᵐ ω ∂P, ∀ e, Lev.IsGoodPath (F e ω).path :=
    ae_all_iff.2 fun e => HasLawOn.ae (low_law H hγ e) ((S33J1.ae_path hγ e.opp).mono fun _ h => h.path)
  filter_upwards [a1, a2, ae_all_iff.2 fun e => S33P4.side_facts hγ hs e, S34J1.ext_list hγ hs, S33J1.matched hγ hs, MoT.S35J2.marked_jumps hγ H]
    with ω k1 k2 k3 k4 k5 k6 e d hd
  obtain ⟨m1, m2⟩ := k3 e d.out ((k4 e).2 d hd)
  obtain ⟨j1, j2, j3⟩ := k5 e
  have hn : netPath γ (h ω, c ω) e = sideProc γ e d.out (forestOf γ (h ω, c ω) e) :=
    S33P4.net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) m1
  exact ⟨k1 e, k2 e, m1, m2, fun t ht => by rw [(code_path ω e).1 t ht, hn], (code_path ω e).2, fun r φ g hD => ((k6 e d hd).2 r φ g hD).2.2.1⟩

theorem pass_ae : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : Zip.Range γ) (H : Zip.Full γ P h c F),
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d →
      let s := (figOf h c F ω).code e
      let X := Zip.forestOf γ (h ω, c ω) e
      ∀ r φ g, Zip.DiskAt γ d.out X (F e ω) r φ g → ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (-Lev.jump s.path r)),
        φ (Zip.zPt γ e g z) = Zip.skel γ d.out X (F e ω) (SupSet.sSup {v | v < r ∧ s.path v < s.path r + z}) := by
  intro γ Ω _ P h c F hγ H
  filter_upwards [ae_side hγ H] with ω hω e d hd s X r φ g hD
  exact (hω e d hd).pass r φ g hD

end MoT.S35S3A
