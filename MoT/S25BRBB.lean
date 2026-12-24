import MoT.S25BRBA
import MoT.S13XE
import MoT.Pf.S19_N19_U
import MoT.S25FL3C
import MoT.Sk25Test

/-!
# 25.Fl2, `_transfer` and `_read`, part B: the chain and the actual half

The good beads (`Smear S`, part A) give a Borel event `AllIn` of ordered chains. The model has it by the scale invariance of the paired filling, so
the law of the half has it (`S25BRA.n25_Fl2_law`), so the actual half at each time (19.1), for all its lists (19.N19.U).
On it the chords are read bead by bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRB

open MoT.Sfc MoT.For MoT.Sk25 IGBlueprint.Lib

variable {γ : ℝ} {Q : HField → Prop} {S : Set Curve} {Ψ : Curve → Curve}

/-! ## All beads of a chain -/

/-- All entries are good. -/
def AllIn (γ : ℝ) (S : Set Curve) : Set (Chain (DBead γ 1)) :=
  {c | ∃ r : RawChain (DBead γ 1), Chain.mk r = c ∧ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear S}

theorem mk_mem {r : RawChain (DBead γ 1)} : Chain.mk r ∈ AllIn γ S ↔ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear S := by
  refine ⟨?_, fun h => ⟨r, rfl, h⟩⟩
  rintro ⟨s, hs, h⟩ n q hn
  obtain ⟨e, h1, -⟩ : SameChain r s := (Quotient.exact hs).symm
  have ho : (r n).isSome := by rw [hn]; rfl
  have h2 := h1 ⟨n, ho⟩
  have h3 := h (e ⟨n, ho⟩) _ (Option.some_get (e ⟨n, ho⟩).2).symm
  rw [← h2] at h3
  have h4 : (r n).get ho = q := by simp [hn]
  exact h4 ▸ h3

theorem bead_mem {p : Dec hWin 1} : DBead.mk γ p ∈ DBead.mk γ '' Smear S ↔ p ∈ Smear S :=
  ⟨fun ⟨_, hq, h⟩ => smear_same h.symm hq, fun h => ⟨p, h, rfl⟩⟩

theorem beads_mem {r : RawChain (Dec hWin 1)} : beads γ r ∈ AllIn γ S ↔ ∀ n l p, r n = some (l, p) → p ∈ Smear S := by
  unfold beads
  rw [mk_mem]
  constructor
  · intro h n l p hn
    exact bead_mem.1 (h n (l, DBead.mk γ p) (by show (r n).map _ = _; rw [hn]; rfl))
  · intro h n q hq
    obtain ⟨⟨l, p⟩, hn, rfl⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hq)
    exact bead_mem.2 (h n l p hn)

theorem meas_all (γ : ℝ) (hS : MeasurableSet S) : MeasurableSet (AllIn γ S) := by
  have h1 : MeasurableSet (DBead.mk γ '' Smear S) := by
    show MeasurableSet (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Smear S))
    have e : (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Smear S)) = Smear S := by ext p; exact bead_mem
    rw [e]; exact meas_smear hS
  refine measurableSet_quotient.2 ?_
  have e : (Quotient.mk'' ⁻¹' AllIn γ S : Set (RawChain (DBead γ 1))) = {r | ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Smear S} := by
    ext r; exact mk_mem
  exact e ▸ S25FL3.meas_entry h1

/-! ## The model -/

theorem Nice.ae_smear (H : Nice γ Q S Ψ) : ∀ᵐ g ∂noise γ, ∀ᵐ a : ℝ, (pairedFill (bigK γ) g).map (dilation (Real.exp a)) ∈ S := by
  have h : Measurable fun q : HField × ℝ => (pairedFill (bigK γ) q.1).map (dilation (Real.exp q.2)) :=
    N72_7Fin.Acs.dil_meas (N := fun q : HField × ℝ => pairedFill (bigK γ) q.1) (H.measFill.comp measurable_fst)
      (Real.measurable_exp.comp measurable_snd) fun _ => Real.exp_pos _
  have hm : MeasurableSet {q : HField × ℝ | (pairedFill (bigK γ) q.1).map (dilation (Real.exp q.2)) ∈ S} := h H.meas
  exact (Measure.ae_ae_comm (p := fun (g : HField) (a : ℝ) => (pairedFill (bigK γ) g).map (dilation (Real.exp a)) ∈ S) hm).2
    (Eventually.of_forall fun a => H.full _ (Real.exp_pos a))

/-- In the model all beads are good. -/
theorem Nice.ae_model (H : Nice γ Q S Ψ) : ∀ᵐ q ∂modelLaw γ, beads γ (modelHalf γ q) ∈ AllIn γ S := by
  have h1 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => noise γ), ∀ n, ∀ᵐ a : ℝ, (pairedFill (bigK γ) (x n)).map (dilation (Real.exp a)) ∈ S :=
    ae_all_iff.2 fun n => (measurePreserving_eval_infinitePi (fun _ : ℕ => noise γ) n).quasiMeasurePreserving.ae H.ae_smear
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1] with q hq
  refine beads_mem.2 fun n l p hn => ?_
  obtain ⟨⟨l', g⟩, -, e⟩ := Option.map_eq_some_iff.1 (show (q.1 n).map _ = _ from hn)
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  show ∀ᵐ a : ℝ, (readIn (g, fun _ => turnEnds (pairedFill (bigK γ) (q.2 n)))).map (dilation (Real.exp a)) ∈ S
  rw [readIn_turnEnds]
  exact hq n

/-- **In the actual half at the time `a` all beads are good**, for all lists of the half at once. -/
theorem Nice.ae_half (H : Nice γ Q S Ψ) (hl : (∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (attach (q.1, fun n _ => (modelChords γ q n).map exchange)))
      ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange))) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, (∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right r) ∧
      ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right r → ∀ n l p, r n = some (l, p) → p ∈ Smear S := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨r, hrm, hr, hlaw⟩ := Sfc.prop19_1 γ hγ' P h ξ hC a
  have hb : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  obtain ⟨hl1, hl2⟩ := (hl γ hγ).1
  have hprob : IsProbabilityMeasure (halfLaw γ) := by unfold halfLaw; infer_instance
  have h1 : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have h2 := congrArg (Measure.map Prod.snd) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hb _).prodMk (hb _)), ← Measure.snd, Measure.snd_prod] at h2
    exact h2
  have h2 : ∀ᵐ x ∂P, beads γ (r .right x) ∈ AllIn γ S := by
    refine ae_of_ae_map (hb .right) (p := fun c => c ∈ AllIn γ S) ?_
    rw [h1, ← hl2]
    exact (ae_map_iff hl1 (meas_all γ H.meas)).2 H.ae_model
  filter_upwards [h2, hr, Pf.S19_N19_U.isHalf_unique γ hγ' P h ξ hC a .right] with x hx hrx hux
  refine ⟨⟨_, hrx .right⟩, fun r' hr' => ?_⟩
  rw [hux _ _ (hrx .right) hr'] at hx
  exact beads_mem.1 hx

/-- A block can be put into the list of its half. (As `S25FL3.put_block`, which cannot be imported: that file uses `S25BRB.n25_Fl2_read`.) -/
theorem put_block {h : PlaneField} {c : Contour} {a : ℝ} {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c a .right r) {D : Region}
    {p : Dec hWin 1} (hD : IsComp (openHalf c a) D) (hp : Sfc.IsBlock γ h (outward c a .right) D p) :
    ∃ r' n l, IsHalf γ h c a .right r' ∧ r' n = some (l, p) := by
  obtain ⟨V, h1, h2⟩ := hr
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := h2 D hD
  refine ⟨Function.update r n (some ((outward c a .right).firstIn (V n), p)), n, _, ⟨V, fun m l q hm => ?_, fun U hU => ?_⟩,
    Function.update_self _ _ _⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [Function.update_self] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
      exact ⟨hD, rfl, hp⟩
    · rw [Function.update_of_ne hmn] at hm
      exact h1 m l q hm
  · have hs : ∀ m, (Function.update r n (some ((outward c a .right).firstIn (V n), p)) m).isSome ↔ (r m).isSome := fun m => by
      by_cases hmn : m = n
      · subst hmn; rw [Function.update_self]; exact ⟨fun _ => hn, fun _ => rfl⟩
      · rw [Function.update_of_ne hmn]
    obtain ⟨m, ⟨hm, hVm⟩, hu⟩ := h2 U hU
    exact ⟨m, ⟨(hs m).2 hm, hVm⟩, fun m' hm' => hu m' ⟨(hs m').1 hm'.1, hm'.2⟩⟩

/-- **25.Fl2, transfer.** -/
theorem transfer_of (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (hl : (∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (attach (q.1, fun n _ => (modelChords γ q n).map exchange)))
      ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange))) :
    (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (Q : HField → Prop) (hQ : ∀ᵐ g ∂noise γ, Q g),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c)) := by
  intro γ Ω _ hγ P h ξ hC a Q hQ
  obtain ⟨S, Ψ, H⟩ := exists_nice hc hγ hQ
  filter_upwards [H.ae_half hl hγ P h ξ hC a] with x hx
  intro η D p hD hp
  obtain ⟨⟨r, hr⟩, hall⟩ := hx
  obtain ⟨r', n, l, hr', hn⟩ := put_block hr hD hp
  exact H.source (hall r' hr' n l p hn)

/-! ## The chord is read from the half -/

/-- A Borel map of the objects gives a Borel map of the chains. -/
theorem exists_chain_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) :
    ∃ C : Chain X → Chain Y, Measurable C ∧ ∀ r, C (Chain.mk r) = Chain.mk (r.map f) := by
  have key : ∀ r s : RawChain X, SameChain r s → Chain.mk (r.map f) = Chain.mk (s.map f) := fun _ _ h => Quotient.sound (S13X.sameChain_map f h)
  refine ⟨Quotient.lift (fun r => Chain.mk (r.map f)) key, ?_, fun r => rfl⟩
  exact measurable_from_quotient.2 (Chain.measurable_mk.comp (RawChain.measurable_map hf))

/-- **25.Fl2, the chord is read from the half.** -/
theorem read_of (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (hl : (∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    HasLawOn (modelLaw γ) (fun q => beads γ (modelHalf γ q)) (halfLaw γ) ∧
    HasLawOn (modelLaw γ) (fun q => beads γ (attach (q.1, fun n _ => (modelChords γ q n).map exchange)))
      ((critWedge γ).map (beads γ)) ∧
    ∀ᵐ q ∂modelLaw γ, chorded (modelHalf γ q) = attach (q.1, fun n _ => (modelChords γ q n).map exchange))) : (∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    ∃ C : Chain (DBead γ 1) → Chain (DBead γ 1), Measurable C ∧ (halfLaw γ).map C = (critWedge γ).map (beads γ) ∧
      (∀ᵐ q ∂modelLaw γ, C (beads γ (modelHalf γ q)) = beads γ (chorded (modelHalf γ q))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ → ∀ a : ℝ,
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right r → C (beads γ r) = beads γ (chorded r)) := by
  intro γ hγ
  obtain ⟨S, Ψ, H⟩ := exists_nice hc hγ (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨C₀, hC₀, hC₀'⟩ := H.exists_bead_map
  obtain ⟨C, hCm, hC⟩ := exists_chain_map hC₀
  have key : ∀ r : RawChain (Dec hWin 1), (∀ n l p, r n = some (l, p) → p ∈ Smear S) → C (beads γ r) = beads γ (chorded r) := by
    intro r hr
    unfold beads
    rw [hC]
    refine congrArg Chain.mk (funext fun n => ?_)
    show ((r n).map _).map _ = ((r n).map _).map _
    rcases hn : r n with _ | ⟨l, p⟩
    · rfl
    · show some (l, C₀ (DBead.mk γ p)) = some (l, DBead.mk γ (toChord p))
      rw [hC₀' p (hr n l p hn)]
  have hmod : ∀ᵐ q ∂modelLaw γ, C (beads γ (modelHalf γ q)) = beads γ (chorded (modelHalf γ q)) :=
    H.ae_model.mono fun q hq => key _ (beads_mem.1 hq)
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hc⟩ := hl γ hγ
  refine ⟨C, hCm, ?_, hmod, fun P h ξ hCo a => ?_⟩
  · rw [← a2, ← b2, AEMeasurable.map_map_of_aemeasurable hCm.aemeasurable a1]
    refine Measure.map_congr ?_
    filter_upwards [hmod, hc] with q h1 h2
    show C (beads γ (modelHalf γ q)) = _
    rw [h1, h2]
  · filter_upwards [H.ae_half hl hγ P h ξ hCo a] with x hx r hr
    exact key r (hx.2 r hr)

end MoT.S25BRB
