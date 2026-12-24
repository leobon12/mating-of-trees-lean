import IGBlueprint.S17Reversal
import MoT.S31B1D
import MoT.S29N2
import MoT.S29N1L
import MoT.S29N3AEDef
import MoT.S16RAJ
import MoT.S35J3C
import MoT.ForTest
import MoT.S16RBD

/-! # Definitions and lemmas for `S31B1J` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1

variable {γ : ℝ}

/-! ## The law of the chain with outward chords -/

theorem rawMap_map {X Y Z : Type} (f : X → Y) (g : Y → Z) (r : RawChain X) : (r.map f).map g = r.map (g ∘ f) := by
  funext n; simp [RawChain.map, Function.comp_def]

theorem outwards_outwards (r : RawChain (Dec hWin 1)) : outwards (outwards r) = r := by
  have h : ((fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) ∘ fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) = id := by
    funext q; exact Prod.ext rfl (funext fun j => N14_1.rev_rev_curve _)
  unfold outwards
  rw [rawMap_map, h]
  funext n; simp [RawChain.map]

theorem measurable_outwards : Measurable outwards :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
    N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))

theorem chainMap_turn (r : RawChain (Dec hWin 1)) : chainMap (turn γ) (beads γ r) = beads γ (outwards r) := by
  show Chain.mk ((r.map (DBead.mk γ)).map (turn γ)) = Chain.mk ((r.map fun q => (q.1, fun j => (q.2 j).rev)).map (DBead.mk γ))
  rw [rawMap_map, rawMap_map]; rfl

/-- The middle with outward chords is the wedge of 27.3 with its chords reversed. -/
theorem critOut_eq (hγ : Zip.Range γ) : HasLawOn (critOut γ) outwards (critWedge γ) := by
  have h0 := range_mem hγ
  have hK : narrow (dual (γ ^ 2)) := Zip.ctr_range hγ
  have hrev : (critical (dual (γ ^ 2))).map (fun c => c.rev) = inwardCrit γ := (n17_3 _ _ _ hK le_rfl le_rfl).1.1
  refine ⟨measurable_outwards.aemeasurable, ?_⟩
  let R : (Fin 1 → Curve) → Fin 1 → Curve := fun c j => (c j).rev
  have hR : Measurable R := measurable_pi_iff.2 fun j => N15_8Fin.measurable_rev.comp (measurable_pi_apply j)
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h1 : (oneCurve (critical (dual (γ ^ 2)))).map R = oneCurve (inwardCrit γ) := by
    rw [← hrev]; unfold oneCurve
    rw [Measure.map_map hR hc, Measure.map_map hc N15_8Fin.measurable_rev]; rfl
  have h2 : (asProb (oneCurve (critical (dual (γ ^ 2))))).map R = asProb (oneCurve (inwardCrit γ)) := by
    have e : asProb (oneCurve (critical (dual (γ ^ 2)))) = oneCurve (critical (dual (γ ^ 2))) := asProb_chord h0 le_rfl le_rfl
    rw [e, (asProb_inwardCrit h0).2, h1]
  have h3 : outwards ∘ attach = attach ∘ Prod.map (id : RawChain HField → _) fun (c : ℕ → Fin 1 → Curve) i => R (c i) := by
    funext ⟨r, c⟩; funext n
    simp [outwards, attach, RawChain.map, R, Function.comp_def]
  have h4 : Measurable fun (c : ℕ → Fin 1 → Curve) i => R (c i) := measurable_pi_iff.2 fun i => hR.comp (measurable_pi_apply i)
  unfold critOut critWedge rawDecorated
  rw [Measure.map_map measurable_outwards Zip.measurable_attach, h3, ← Measure.map_map Zip.measurable_attach (measurable_id.prodMap h4),
    ← Measure.map_prod_map _ _ measurable_id h4, Measure.map_id,
    Measure.infinitePi_map_pi (μ := fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2))))) (fun _ => hR)]
  simp only [h2]

/-! ## Fair forests -/

/-- Almost every pair of forests is fair. -/
theorem ae_fair (hγ : Zip.Range γ) : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), Fair (pairOf q) := by
  have hN := S29N2.single_visits hγ
  have both : ∀ {p : (s : Side) → Forest γ s → Prop}, (∀ s, ∀ᵐ F ∂forestLaw γ s, p s F) →
      ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ s, p s (pairOf q s) := fun {p} h => by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h .left), Measure.quasiMeasurePreserving_snd.ae (h .right)] with q h1 h2 s
    cases s
    · exact h1
    · exact h2
  have hd : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ n : ℕ, 0 < TopologicalSpace.denseSeq ℝ≥0 n →
      OneVisit (pairOf q) (TopologicalSpace.denseSeq ℝ≥0 n) := ae_all_iff.2 fun n => by
    by_cases h : 0 < TopologicalSpace.denseSeq ℝ≥0 n
    · filter_upwards [hN.1 _ h] with q hq _ using hq.1
    · exact ae_of_all _ fun q h' => absurd h' h
  filter_upwards [both fun s => ae_good (s := s) hγ, both fun s => ae_path hγ s, both fun s => S29N3A.ae_perim hγ s, hd, hN.2.1]
    with q h1 h2 h3 h4 h5
  refine ⟨h1, fun s => S27F6.core (h1 s).1, fun a c hac => ?_, fun a c hac => ?_, fun e v hv u hu => (h2 e).root v hv u hu,
    fun e r hr => (h5 e r hr).mono fun u hu => hu.1, fun e v hv => (h3 e v hv).1, fun e v hv => (h3 e v hv).2⟩
  · obtain ⟨n, h6⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hac)
    exact ⟨_, h6, h4 n (zero_le.trans_lt h6.1)⟩
  · obtain ⟨a', h6, h7⟩ := exists_between hac
    obtain ⟨v, hv, h8, h9⟩ := S29N1.exists_jump (h1 .left).2 h7
    exact ⟨.left, v, hv, h6.trans_le h8, h9⟩

/-! ## The ends of the chords -/

/-- The curves of the chain run from `0` to `∞`. -/
def Ends (m : RawChain (Dec hWin 1)) : Prop := ∀ k l p, m k = some (l, p) → (p.2 0).start = pt 0 ∧ (p.2 0).finish = pole

theorem ends_of_drives {a : Stage} {c : Curve} (h : Zip.Drives a c) : c.start = pt 0 ∧ c.finish = pole := by
  refine ⟨Zip.start_eq h, ?_⟩
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun (N4_3Start.fromTime_continuousOn h.gen)
  have h2 : a.path.finish = a.fromTime 1 := by
    have h3 := hψ.run 1 ⟨zero_le_one, le_rfl⟩
    have h4 : ψ 1 = 1 := by
      obtain ⟨s, hs, e⟩ := hψ.surj (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
      have h5 := hψ.mono hs (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩) hs.2
      exact le_antisymm (hψ.maps ⟨zero_le_one, le_rfl⟩).2 (e ▸ h5)
    rwa [h4] at h3
  rw [h.path] at h2
  rw [h2, N4_5I.fromTime_one h.life]

theorem ae_crit_ends (hγ : Zip.Range γ) : ∀ᵐ c ∂critical (dual (γ ^ 2)), c.start = pt 0 ∧ c.finish = pole := by
  have hK : 4 < dual (γ ^ 2) := (Zip.ctr_range hγ).1
  have hc : -2 < crit (dual (γ ^ 2)) := by unfold crit; linarith
  have hw : (Word.adjacent (crit (dual (γ ^ 2))) (crit (dual (γ ^ 2)))).legal := N7_1.legal_adj hc hc
  obtain ⟨hm, hl⟩ := N9_4Fin.field_chord (show 0 < dual (γ ^ 2) by linarith) hw.1
  unfold critical adjLaw
  rw [← hl]
  have := N15_8Fin.isProb_field (dual (γ ^ 2)) (.adjacent (crit (dual (γ ^ 2))) (crit (dual (γ ^ 2))))
  refine AeFactor.ae_map_of_ae hm ?_
  filter_upwards [N72_7Fin.Ksi.chord_stage hK hw] with g ⟨a, h1, h2, h3, h4, h5⟩
  exact ends_of_drives ⟨h1, h4, h2, h3, h5.symm⟩

theorem ae_ends (hγ : Zip.Range γ) : ∀ᵐ r ∂critOut γ, Ends r := by
  have h0 := range_mem hγ
  have hp : IsProbabilityMeasure (critical (dual (γ ^ 2))) := isProb_chord h0 le_rfl le_rfl
  have : IsProbabilityMeasure (oneCurve (critical (dual (γ ^ 2)))) := by unfold oneCurve; infer_instance
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h1 : ∀ᵐ b ∂oneCurve (critical (dual (γ ^ 2))), (b 0).start = pt 0 ∧ (b 0).finish = pole :=
    AeFactor.ae_map_of_ae hc (ae_crit_ends hγ)
  exact (S13S2.ae_decorate h1).mono fun r hr k l p hk => hr k l p.1 p.2 hk

theorem mulDec_curve {a : ℝ} (p : Dec hWin 1) (i : Fin 1) : (mulDec γ (a : ℂ) p).2 i = (p.2 i).map (dilation a⁻¹) := by
  show (p.2 i).map (atInfinity (mulChart ((a : ℂ)⁻¹))) = _
  rw [← Complex.ofReal_inv]; rfl

theorem Ends.move {r r' : RawChain (Dec hWin 1)} (h : Ends r) (e : beads γ r' = beads γ r) : Ends r' := fun k l p hk => by
  obtain ⟨K⟩ := S16RB.exists_link e
  obtain ⟨n, hn⟩ := K.e.surjective ⟨k, by rw [hk]; rfl⟩
  obtain ⟨⟨l₀, x⟩, hx⟩ := Option.isSome_iff_exists.1 n.2
  obtain ⟨l', h1⟩ := K.obj n l₀ x hx
  rw [hn, show ((⟨k, _⟩ : S05M5.Occ r') : ℕ) = k from rfl, hk] at h1
  obtain rfl : p = mulDec γ (K.a n : ℂ) x := (Prod.ext_iff.1 (Option.some.inj h1)).2
  obtain ⟨h2, h3⟩ := h _ _ _ hx
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = (K.a n)⁻¹ := ⟨⟨_, (inv_pos.2 (K.pos n)).le⟩, rfl⟩
  have hs0 : 0 < s := NNReal.coe_pos.1 (hs ▸ inv_pos.2 (K.pos n))
  rw [mulDec_curve, ← hs, S35J3.start_dl hs0, S35J3.finish_dl hs0, h2, h3]
  exact ⟨S35J3.dil_zero _, rfl⟩

/-! ## The chain -/

/-- What is used of a labelled collection `m` of the critical chain. -/
structure Mid (γ : ℝ) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)) (m : RawChain (Dec hWin 1)) : Prop where
  fair : Fair (forestsOf γ m)
  weld : ∃ φ, Welding γ m (forestsOf γ m) φ
  back : B (lineSurf (forestsOf γ m .left), lineSurf (forestsOf γ m .right)) = beads γ m
  ends : Ends m
  lens : S16RB.Lens γ m

theorem stdAe_raw (P : Measure (RawChain (Dec hWin 1))) : N22_1Fin.StdAe P :=
  ⟨_, _, S16RA.std_rawDec 1, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- Almost every chain is neat: the record `Psi` presents it. -/
theorem ae_neat (hγ : Zip.Range γ) : ∀ᵐ r ∂critOut γ, beads γ r ∈ S05M5.Neat γ 1 := by
  have h0 := range_mem hγ
  have hW : 0 < midW γ := by unfold midW; nlinarith [h0.1, h0.2]
  exact (S05M5.ae_fit_all h0 hW _).mono fun r hr => hr.neat

theorem stdAe_chain (hγ : Zip.Range γ) : N22_1Fin.StdAe ((critOut γ).map (beads γ)) := by
  refine ⟨_, _, S16RA.std_rawDec 1, S05M5.Psi γ, beads γ, S05M5.measurable_psi, measurable_beads γ 1, ?_⟩
  exact ((ae_map_iff (measurable_beads γ 1).aemeasurable S05M5.measurableSet_neat).2 (ae_neat hγ)).mono fun c hc => (S05M5.psi_spec hc).1

end MoT.S31B1
