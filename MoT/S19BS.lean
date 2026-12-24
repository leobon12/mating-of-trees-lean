import MoT.S19BSA
import MoT.S19BRA

/-!
# S19BS: 19.N19.5, the increments inside a bead, from the other form (bridge)

From `list_reading` (part A) and the clock of the half (`S19BRA.n19_3_read`): the filled area at a time of a
bead is the time since its opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BS

open MoT MoT.Sfc MoT.Anc MoT.SkB MoT.Pf.S19_N5f MoT.Pf.S19_N5g

/-- The traversal interval of a bead is in the half: no negative times. -/
lemma beadTimes_nonneg {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
    {b : ℕ → ℝ → Sph} (H : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) : beadTimes c a e (V n) ⊆ Ici 0 := by
  rcases lt_or_ge 2 (γ ^ 2) with hk | hk
  · obtain ⟨o, d, ho, -, heq⟩ := (H.thin hk).1 n hn
    rw [heq]
    exact fun u hu => ho.le.trans hu.1
  · obtain ⟨m, -, hall, heq⟩ := H.thick hk
    rw [hall n hn, heq]

/-- **19.N19.5.** -/
theorem n19_5 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2),
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          (∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
            ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
              ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                  coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1))) ∧
          ∀ r V F b, HalfLift γ (h x) η a e r V F b → ∀ n l p, r n = Option.some (l, p) → ∀ᵐ u, u ∈ beadTimes η a e (V n) →
            ∀ i, Anc.prefixLen γ (forget r) (bankOf e i) n < ⊤ ∧ increment γ (h x) η i a (a + e.sign * u) =
              coord i (g e (DBead.mk γ p, u - InfSet.sInf (beadTimes η a e (V n)))) -
                (Anc.prefixLen γ (forget r) (bankOf e i) n).toReal := by
  intro γ hγ
  by_cases hex : Coupled γ (m0 γ) hZ ξZ
  swap
  · exact ⟨fun _ _ => 0, fun _ => measurable_const, fun P h ξ hC => absurd (canonical hγ hC).1 hex⟩
  obtain ⟨H, hHm, hH⟩ := list_reading γ hγ hex
  refine ⟨fun e d => (H e .left d, H e .right d), fun e => (hHm e .left).prodMk (hHm e .right), ?_⟩
  intro Ω _ P h ξ hC a e
  have hcoord : ∀ i d, coord i (H e .left d, H e .right d) = H e i d := fun i d => by cases i <;> rfl
  simp only [hcoord]
  refine pull hγ hC (Φ := fun h ξ => let η := quantumCurve γ h ξ
    (∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ h (outward η a e) V p →
      ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
        ∀ i, increment γ h η i (a + e.sign * q.1) (a + e.sign * q.2) =
          H e i (DBead.mk γ p, filledIn γ h η a e V q.2) - H e i (DBead.mk γ p, filledIn γ h η a e V q.1)) ∧
    ∀ r V F b, HalfLift γ h η a e r V F b → ∀ n l p, r n = some (l, p) → ∀ᵐ u, u ∈ beadTimes η a e (V n) →
      ∀ i, Anc.prefixLen γ (forget r) (bankOf e i) n < ⊤ ∧ increment γ h η i a (a + e.sign * u) =
        H e i (DBead.mk γ p, u - sInf (beadTimes η a e (V n))) - (Anc.prefixLen γ (forget r) (bankOf e i) n).toReal) ?_
  have hadd := (MoT.SkB.lemma18_1 γ hγ (m0 γ) hZ ξZ hex (fun _ => 0) (fun _ => a) 2).1
  filter_upwards [hH a e, MoT.Pf.S19_N5.clock_props γ hγ (m0 γ) hZ ξZ hex, hadd,
    S19BRA.n19_3_read γ hγ (m0 γ) hZ ξZ hex a e] with z hz hclock hG hR
  intro η
  obtain ⟨⟨r₀, hr₀⟩, hread⟩ := hz
  refine ⟨fun V p hV hp => ?_, fun r V F b hL n l p hn => ?_⟩
  · -- (a): two times of one bead, read in one list, and the increments add up
    obtain ⟨hpr, hsu, hbl⟩ := hclock
    obtain ⟨U, h1, h2⟩ := id hr₀
    obtain ⟨n, ⟨hsome, hUn⟩, -⟩ := h2 V hV
    obtain ⟨⟨l, q'⟩, hn⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨-, hl, hblk⟩ := h1 n l q' hn
    rw [hUn] at hl hblk
    have hmk : DBead.mk γ p = DBead.mk γ q' := Quot.sound
      (MoT.Pf.S19_N19_U.isBlock_sameDisk (pole_notMem hV)
        (MoT.Pf.S19_N19_U.enters_inBlock hpr hsu hbl a e (MoT.Pf.S19_N19_U.trace_inBlock hp)) hp hblk)
    have hv := hread r₀ hr₀ n l q' V hn hV hl hblk
    have hmp : ∀ᵐ q : ℝ × ℝ, GoodWalks γ (hZ z) η
        (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => a) ∪ range ![a + e.sign * q.1, a + e.sign * q.2]) := by
      have h1 := MeasureTheory.QuasiMeasurePreserving.prodMap (qmp_side a e) (qmp_side a e)
      have h2 := ((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving
      have h3 := (h2.comp h1).ae hG
      filter_upwards [h3] with q hq
      exact hq
    have hv1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hv
    have hv2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hv
    rw [← Measure.volume_eq_prod] at hv1 hv2
    filter_upwards [hmp, hv1, hv2] with q hg f1 f2 hq1 hq2 hm1 hm2 i
    have hinc := MoT.Pf.S19_N5a.increment_add hg (s := a) (t := a + e.sign * q.1) (u := a + e.sign * q.2)
      (Or.inl (Or.inr ⟨0, rfl⟩)) (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩) i
    rw [(f1 hq1 hm1 i).2, (f2 hq2 hm2 i).2] at hinc
    rw [hmk]
    linarith
  · -- (b): the clock of the half
    have hsome : (r n).isSome := by rw [hn]; rfl
    have hRd := hR r V F b hL
    obtain ⟨hl, hB⟩ := hL.entry n l p hn
    have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff]
    filter_upwards [hread r hL.isHalf n l p (V n) hn hB.comp hl hB.isBlock, h0,
      measure_eq_zero_iff_ae_notMem.1 (hRd.inside n hsome)] with u hu hu0 hin hmem i
    have hpos : 0 < u := lt_of_le_of_ne (beadTimes_nonneg hRd hsome hmem) (Ne.symm hu0)
    have hV : outPath η a e u ∈ V n := by
      by_contra hc
      exact hin ⟨hmem, hc⟩
    have h := hu hpos hV i
    rw [hRd.local' n hsome u hmem] at h
    exact h

end MoT.S19BS
