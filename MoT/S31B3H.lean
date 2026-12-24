import MoT.S31B3G
import MoT.S31B5BA
import MoT.S34J1I
import MoT.S34J1K
import MoT.S35J3E

/-!
# Piece 31.B3, part H: the map `Π` on one sample

`glue_real`: a real point does not go into the remaining domain. `glue_onto`: every open disk there is an image. `glue_det`: 31.B3 on one sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.Sk31 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {q : ℂ → ℂ} {ι : Type} {B V : ι → Set ℂ} {e : ι → Side} {ψ : ι → ℂ → ℂ} {Q : ℂ → ℂ}

/-- The boundary of a circle disk is visited everywhere. -/
theorem circle_edge {s : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x'.2) s U b) (ho : b.op = ⊥) {t : ℝ}
    (ht : (t : ℂ) ∈ closure U) : (t : ℂ) ∈ range (capOf x'.2).η := by
  have h1 : pt (t : ℂ) ∈ closure (pt '' U) := mem_shut ht
  rw [N77_3Fin.closure_eq hb.chart] at h1
  obtain ⟨p, hp, hpt⟩ := h1
  rcases S35S4B.closed_cases hp with ⟨w, hw, rfl⟩ | ⟨y, rfl⟩ | rfl
  · obtain ⟨w', hw', e'⟩ : b.F (pt w) ∈ pt '' U := hb.chart.1.2.2.1.mapsTo (mem_image_of_mem _ hw)
    obtain rfl := S33P4.pt_inj (e'.trans hpt)
    have : 0 < ((t : ℂ)).im := bubble_sub hb hw'
    simp at this
  · exact ⟨_, S33P4.pt_inj ((hb.swept y (by rw [ho]; exact EReal.bot_lt_coe _)).symm.trans hpt)⟩
  · exact ⟨_, S33P4.pt_inj (hb.root.symm.trans hpt)⟩

/-- **A real point does not go into the remaining domain.** -/
theorem glue_real (R : Ready γ x u) (R' : Ready γ x' u) (hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U)
    (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i)) (hQ : ContinuousOn Q {z | 0 ≤ z.im}) (hQb : ∀ i, EqOn Q (ψ i) (closure (B i))) (t : ℝ) :
    Q t ∉ remains γ x u := fun h => by
  have ht0 : (t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  have hc : Continuous fun s : ℝ => Q (s : ℂ) := by
    refine continuousOn_univ.1 (hQ.comp Complex.continuous_ofReal.continuousOn fun s _ => ?_)
    simp
  have ho : IsOpen ((fun s : ℝ => Q (s : ℂ)) ⁻¹' remains γ x u) := (S29N0.rest_open R.drives _).preimage hc
  have hpos : 0 < volume ((fun s : ℝ => Q (s : ℂ)) ⁻¹' remains γ x u) := ho.measure_pos _ ⟨t, h⟩
  obtain ⟨s, h1, h2⟩ : ∃ s : ℝ, Q (s : ℂ) ∈ remains γ x u ∧ s ∉ x'.2.realTrace := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' (measure_mono_null (fun s hs => hcon s hs) (real_null R'))
  have h3 : (s : ℂ) ∉ range (capOf x'.2).η := fun h => h2 ((S33P4.real_trace R'.drives).2 h)
  obtain ⟨N, hN, hsN, -⟩ := near R' (z := (s : ℂ)) (by simp) h3
  rcases kinds R' hN with ⟨s', b, hb, hop, -⟩ | ⟨s', b, hb⟩
  · exact h3 (circle_edge hb hop hsN)
  · obtain ⟨i, rfl⟩ := hs s' N b hb
    have h4 := (hP i).real s hsN h3
    rw [hQb i hsN] at h1
    exact h4 h1

/-- **Every disk in the remaining domain is an image.** -/
theorem glue_onto (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (M : MidMap γ x x' u q)
    (hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U) (hP : ∀ i, Paired γ x x' u q (e i) (B i) (V i) (ψ i))
    (hQm : EqOn Q q (closure (midOpen x'.2))) (hQb : ∀ i, EqOn Q (ψ i) (closure (B i)))
    {N : Set ℂ} (hN : IsComp (IGBlueprint.H \ range (capOf x.2).η) N) (hr : N ⊆ remains γ x u) :
    ∃ N', IsComp (IGBlueprint.H \ range (capOf x'.2).η) N' ∧ Q '' N' = N := by
  obtain ⟨s, b, hb⟩ := R.fine.side N hN
  obtain ⟨U', b', hb', ht⟩ := T.back s N b hb ((late R hb).1 hr)
  refine ⟨U', hb'.comp, ?_⟩
  by_cases ho : b'.op = ⊥
  · have hU : U' ⊆ midOpen x'.2 := by
      rcases kinds R' hb'.comp with ⟨-, -, -, -, h⟩ | ⟨s', c, hc⟩
      · exact h
      · exact absurd (S33J1.open_outer R'.drives hc.1 hc.2) (S33J1.circle_inner R'.drives hb' ho _)
    obtain ⟨c, hc, -, h1⟩ := M.disk s U' b' hb' ho
    rw [(hQm.mono (hU.trans subset_closure)).image_eq]
    exact R.fine.one s _ _ _ _ hc hb (h1.trans ht.symm)
  · obtain ⟨i, rfl⟩ := hs s U' b' ⟨hb', ho⟩
    obtain ⟨c, hc⟩ := (hP i).bub
    have h1 : closeNat γ x (V i) = closeNat γ x N := (hP i).time.trans ht.symm
    have h2 := R.sides.apart _ _ _ _ _ _ hc hb h1
    rw [((hQb i).mono subset_closure).image_eq, (hP i).bij.image_eq]
    exact R.fine.one s _ _ _ _ (h2 ▸ hc) hb h1

/-- **31.B3 on one sample.** -/
theorem glue_det (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (M : MidMap γ x x' u q) : ∃ Q, GlueMap γ x x' u Q := by
  let ι : Type := {U : Set ℂ // ∃ e b, Bead x' e U b}
  let B : ι → Set ℂ := fun i => i.1
  have hB : Function.Injective B := Subtype.val_injective
  choose e b hb using fun i : ι => i.2
  have hb' : ∀ i, ∃ b', Bead x' (e i) (B i) b' := fun i => ⟨b i, hb i⟩
  have hs : ∀ s U b, Bead x' s U b → ∃ i, B i = U := fun s U b h => ⟨⟨U, s, b, h⟩, rfl⟩
  choose V ψ hP using fun i => pair_bead R R' T M (hb i)
  have hQm : EqOn (paste (closure (midOpen x'.2)) q (fun i => closure (B i)) ψ) q (closure (midOpen x'.2)) := paste_mid
  have hQb : ∀ i, EqOn (paste (closure (midOpen x'.2)) q (fun i => closure (B i)) ψ) (ψ i) (closure (B i)) :=
    paste_bead (fun i z h1 h2 => (hP i).agree z h1 h2) fun i j z hz h1 h2 => bead_uniq R' hB hb' hz h1 h2
  have hQ := glue_cont R R' M hB hb' hs hP
  exact ⟨_, hQ, fun v => (hQm (trace_mid R' (mem_range_self _))).trans (M.follows v), glue_conf R R' M hB hb' hs hP hQm hQb,
    glue_real R R' hs hP hQ hQb, fun N hN hr => glue_onto R R' T M hs hP hQm hQb hN hr, wall_once R R' T⟩

/-! ## Almost every sample -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The walls are flow lines, so their real traces are null sets. -/
theorem ae_null (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∀ s, volume (wall (c ω) s).realTrace = 0 := by
  obtain ⟨h0, h1, h2⟩ := _root_.MoT.Zip.sq_range hγ
  have hk : ordinary (γ ^ 2) := ⟨by linarith, h2.le⟩
  have hW : 0 < sideW γ 0 := by unfold sideW; linarith
  have hw : 0 < midW γ := by unfold midW; linarith
  obtain ⟨hL, hR, -⟩ := S28C2.walls_outward γ 0 0 (S31B4.range_two hγ) (S31B4.crit_le hγ) (S31B4.crit_le hγ)
  have nul : ∀ {a b : ℝ} {s : Side}, -2 < a → -2 < b →
      HasLawOn (adjLaw (dual (γ ^ 2)) 0 0) (fun c => wall c s) (adjLaw (γ ^ 2) a b) →
      ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) 0 0, volume (wall c s).realTrace = 0 := fun ha hb hl =>
    HasLawOn.ae hl (N14_2.ordinary_null hk (N7_1.legal_adj ha hb))
  have h3 : ∀ᵐ c ∂adjLaw (ctr γ) 0 0, ∀ s, volume (wall c s).realTrace = 0 := by
    filter_upwards [nul (by linarith) (by linarith) (hL hW), nul (by linarith) (by linarith) (hR hW)] with c g2 g3 s
    cases s; exacts [g2, g3]
  have := isProb_chord (K := ctr γ) (by linarith [(ctr_range hγ).1])
  exact HasLawOn.ae H.law (Measure.quasiMeasurePreserving_snd.ae h3)

theorem ae_ready (hγ : Zip.Range γ) (H : Setting γ P h c) (u : ℝ≥0) : ∀ᵐ ω ∂P, Ready γ (h ω, c ω) u := by
  have hf : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) →
      Sk33.SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ Sk33.GoodExt γ e r := ae_all_iff.2 fun e => S33P4.side_facts hγ H e
  filter_upwards [ae_tame hγ H, ae_visits hγ H, S31B4.ae_walls hγ H, S31B5B.ae_sides hγ H u, S35J3.ae_fine hγ H (chord_nice hγ H), ae_null hγ H,
    hf, ext_list hγ H, MoT.S33J1.chord_match hγ H, S33P4.clock_iff hγ H, MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨⟨_, _, h1⟩, fun e => ?_, h3.1, h4, h5, h6⟩
  obtain ⟨⟨d, hd⟩, hd'⟩ := h8 e
  obtain ⟨hS, hG⟩ := h7 e d.out (hd' d hd)
  obtain ⟨d₀, V⟩ := h2 e
  obtain ⟨j1, j2, j3⟩ := h9 e
  exact ⟨d, ⟨V.circ, V.ext, V.chart, V.close, j3 d hd, hS,
    S33P4.net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) hS, V.good, V.nice⟩, hG⟩

end MoT.S31B3
