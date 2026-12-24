import MoT.S25FL3A
import MoT.ForCut
import MoT.S15O1C

/-!
# 25.Fl3, part C: null curves in all beads of a chain

The event `Null` for all entries of a chain, as a Borel event of the ordered chain of surfaces; the wedge with independent critical chords has it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL3

open MoT.For

variable {γ : ℝ}

/-- All entries are null. -/
def AllNull (γ : ℝ) : Set (Chain (DBead γ 1)) :=
  {c | ∃ r : RawChain (DBead γ 1), Chain.mk r = c ∧ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Null γ}

theorem mk_mem {r : RawChain (DBead γ 1)} : Chain.mk r ∈ AllNull γ ↔ ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Null γ := by
  refine ⟨?_, fun h => ⟨r, rfl, h⟩⟩
  rintro ⟨s, hs, h⟩ n q hn
  obtain ⟨e, h1, -⟩ : SameChain r s := (Quotient.exact hs).symm
  have ho : (r n).isSome := by rw [hn]; rfl
  have h2 := h1 ⟨n, ho⟩
  have h3 := h (e ⟨n, ho⟩) _ (Option.some_get (e ⟨n, ho⟩).2).symm
  rw [← h2] at h3
  have h4 : (r n).get ho = q := by simp [hn]
  exact h4 ▸ h3

theorem bead_mem {p : Dec hWin 1} : DBead.mk γ p ∈ DBead.mk γ '' Null γ ↔ p ∈ Null γ :=
  ⟨fun ⟨_, hq, h⟩ => null_same h.symm hq, fun h => ⟨p, h, rfl⟩⟩

theorem beads_mem {r : RawChain (Dec hWin 1)} : beads γ r ∈ AllNull γ ↔ ∀ n l p, r n = some (l, p) → p ∈ Null γ := by
  unfold beads
  rw [mk_mem]
  constructor
  · intro h n l p hn
    exact bead_mem.1 (h n (l, DBead.mk γ p) (by show (r n).map _ = _; rw [hn]; rfl))
  · intro h n q hq
    obtain ⟨⟨l, p⟩, hn, rfl⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hq)
    exact bead_mem.2 (h n l p hn)

theorem meas_bead (γ : ℝ) : MeasurableSet (DBead.mk γ '' Null γ) := by
  show MeasurableSet (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Null γ))
  have e : (Quot.mk (SameDisk γ) ⁻¹' (DBead.mk γ '' Null γ)) = Null γ := by ext p; exact bead_mem
  rw [e]; exact meas_null γ

/-- An event of one entry. -/
theorem meas_entry {X : Type} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {r : RawChain X | ∀ n q, r n = some q → q.2 ∈ A} := by
  have hB : MeasurableSet (some '' {q : ℝ × X | q.2 ∈ Aᶜ}) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hA.compl, rfl⟩)
  have e : {r : RawChain X | ∀ n q, r n = some q → q.2 ∈ A} = ⋂ n, {r | r n ∈ (some '' {q : ℝ × X | q.2 ∈ Aᶜ})ᶜ} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, not_exists, not_and]
    refine forall_congr' fun n => ⟨fun h q hq hn => hq (h q hn.symm), fun h q hn => ?_⟩
    by_contra hc
    exact h q hc hn.symm
  rw [e]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply n) hB.compl

theorem meas_all (γ : ℝ) : MeasurableSet (AllNull γ) := by
  refine measurableSet_quotient.2 ?_
  have e : (Quotient.mk'' ⁻¹' AllNull γ : Set (RawChain (DBead γ 1))) = {r | ∀ n q, r n = some q → q.2 ∈ DBead.mk γ '' Null γ} := by
    ext r; exact mk_mem
  exact e ▸ meas_entry (meas_bead γ)

/-- The critical chord misses a prescribed point of the open half-plane (`n35_4`), read from the closing to the opening point. -/
theorem crit_miss (hγ : γ ∈ Ioo (√2) 2) :
    IsProbabilityMeasure (oneCurve (inwardCrit γ)) ∧ ∀ z ∈ H, ∀ᵐ c ∂oneCurve (inwardCrit γ), pt z ∉ (c 0).trace := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hK4 : 4 < dual (γ ^ 2) := by show 4 < 16 / γ ^ 2; rw [lt_div_iff₀ (by positivity)]; linarith
  have hK8 : dual (γ ^ 2) < 8 := by show 16 / γ ^ 2 < 8; rw [div_lt_iff₀ (by positivity)]; linarith
  have hc : -2 < crit (dual (γ ^ 2)) := by unfold crit; linarith
  have ho := (Lib.N7_1.legal_adj hc hc).1
  have hP : IsProbabilityMeasure (critical (dual (γ ^ 2))) := Lib.StageLaw.isProbabilityMeasure_chordal (by linarith) ho
  have hE : Measurable fun c : Curve => c.map exchange := Lib.N17_1Fin.measurable_ex
  have hO : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hm : oneCurve (inwardCrit γ) = (critical (dual (γ ^ 2))).map fun c _ => c.map exchange := by
    unfold oneCurve inwardCrit inChart
    rw [Measure.map_map hO hE]; rfl
  refine ⟨by rw [hm]; infer_instance, fun z hz => ?_⟩
  rw [hm]
  have hs : MeasurableSet {c : Fin 1 → Curve | pt z ∉ (c 0).trace} :=
    (MeasurableSet.preimage Lib.N35_4FinCho.measurableSet_finite ((measurable_const (a := z)).prodMk (measurable_pi_apply 0))).compl
  refine (ae_map_iff (hO.comp hE).aemeasurable hs).2 ?_
  obtain ⟨w, hw, hwz⟩ : exchange (pt z) ∈ half := Lib.N16_1Fin.mob_exchange.half.mapsTo ⟨z, hz, rfl⟩
  filter_upwards [((n35_4 _ (by linarith) hK8).1 _ ho).1 w hw] with c hc' hz'
  replace hz' : pt z ∈ (c.map exchange).trace := hz'
  rw [Lib.N30_2Trace.trace_map c Lib.N17_2Rev.continuous_exchange] at hz'
  obtain ⟨y, hy, hyz⟩ := hz'
  exact hc' (hwz ▸ hyz ▸ (Lib.N3_2.exchange_exchange y).symm ▸ hy)

/-- **The model.** In the wedge with independent critical chords all chords are null. -/
theorem crit_null (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂critWedge γ, beads γ r ∈ AllNull γ := by
  obtain ⟨hP, hmiss⟩ := crit_miss hγ
  unfold critWedge rawDecorated
  refine (ae_map_iff S15O1.measurable_attach.aemeasurable ((measurable_beads γ 1) (meas_all γ))).2 ?_
  have hS : MeasurableSet {x : RawChain HField × (ℕ → Fin 1 → Curve) | beads γ (attach x) ∈ AllNull γ} :=
    ((measurable_beads γ 1).comp S15O1.measurable_attach) (meas_all γ)
  refine (Measure.ae_prod_iff_ae_ae hS).2 (Eventually.of_forall fun r => ?_)
  have h1 : ∀ n, ∀ᵐ c ∂(Measure.infinitePi fun _ : ℕ => asProb (oneCurve (inwardCrit γ))), ∀ l h, r n = some (l, h) → (h, c n) ∈ Null γ := by
    intro n
    rcases hn : r n with _ | ⟨l, h⟩
    · exact Eventually.of_forall fun c l h e => by simp at e
    · have h2 : ∀ᵐ c ∂(Measure.infinitePi fun _ : ℕ => asProb (oneCurve (inwardCrit γ))).map (fun k => k n), (h, c) ∈ Null γ := by
        rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ => asProb (oneCurve (inwardCrit γ))) n, asProb_eq]
        exact ae_null h hmiss
      filter_upwards [ae_of_ae_map (measurable_pi_apply n).aemeasurable h2] with c hc l' h' e
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj e)
      exact hc
  filter_upwards [ae_all_iff.2 h1] with c hc
  refine beads_mem.2 fun n l p hn => ?_
  obtain ⟨⟨l', h⟩, hr, e⟩ := Option.map_eq_some_iff.1 (show (r n).map _ = _ from hn)
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  exact hc n l' h hr

end MoT.S25FL3
