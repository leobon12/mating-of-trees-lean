import MoT.S24N1DB
import MoT.S24N1DD
import MoT.S04C2B
import MoT.S22G6AB

/-!
# 24.N1b2, part E: the explicit chain; passing from one list of an ordered chain to another; the half in the charts of the radial maximum
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

open MoT.Lev
open S05M5 (len)

variable {γ : ℝ}

/-! ## Functions of the ordered chain -/

section Transfer

variable {A Ω Ω' : Type} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {u : Ω → RawChain A}
  {u' : Ω' → RawChain A}

/-- An almost sure property of the ordered chain depends on its law only. -/
theorem transfer_ae {p : RawChain A → Prop} (hp : MeasurableSet {r | p r}) (hc : ∀ r s, SameChain r s → p r → p s)
    (hu : AEMeasurable (fun x => Chain.mk (u x)) P) (hu' : AEMeasurable (fun x => Chain.mk (u' x)) P')
    (h : P.map (fun x => Chain.mk (u x)) = P'.map fun x => Chain.mk (u' x)) (h' : ∀ᵐ x ∂P', p (u' x)) : ∀ᵐ x ∂P, p (u x) := by
  let E : Set (Chain A) := {C | ∀ r, Chain.mk r = C → p r}
  have e : ∀ r, Chain.mk r ∈ E ↔ p r := fun r => ⟨fun h => h r rfl, fun h s hs => hc r s (SameChain.symm (Quotient.exact hs)) h⟩
  have hE : MeasurableSet E := by
    have : MeasurableSet ((Chain.mk : RawChain A → Chain A) ⁻¹' E) := by
      convert hp using 1
      ext r; exact e r
    exact this
  have h1 : ∀ᵐ C ∂P'.map fun x => Chain.mk (u' x), C ∈ E := (ae_map_iff hu' hE).2 (h'.mono fun x hx => (e _).2 hx)
  rw [← h] at h1
  exact ((ae_map_iff hu hE).1 h1).mono fun x hx => (e _).1 hx

/-- The law of a function of the ordered chain depends on its law only. -/
theorem transfer_law {Z : Type} [MeasurableSpace Z] {Φ : RawChain A → Z} (hΦ : Measurable Φ) (hc : ∀ r s, SameChain r s → Φ r = Φ s)
    (hu : AEMeasurable (fun x => Chain.mk (u x)) P) (hu' : AEMeasurable (fun x => Chain.mk (u' x)) P')
    (h : P.map (fun x => Chain.mk (u x)) = P'.map fun x => Chain.mk (u' x)) : P.map (fun x => Φ (u x)) = P'.map fun x => Φ (u' x) := by
  let Φ' : Chain A → Z := Quotient.lift Φ hc
  have hm : Measurable Φ' := fun B hB => hΦ hB
  have h1 := congrArg (fun μ => μ.map Φ') h
  simp only [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hu, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hu'] at h1
  exact h1

end Transfer

/-! ## The explicit chain -/

/-- The sample space of the thin wedge with its fillings. -/
abbrev model (γ : ℝ) : Measure (RawChain HField × (ℕ → Fin 1 → Curve)) :=
  (rawWedge γ (2 - γ ^ 2 / 2)).prod (Measure.infinitePi fun _ : ℕ => asProb (Sfc.fillLaw γ))

/-- The area of the bead, read in the chart `R`. -/
def ar (γ : ℝ) (R : DBead γ 1 → Dec hWin 1) (b : DBead γ 1) : ℝ≥0∞ := qArea γ (R b).1 univ

theorem measurable_ar {R : DBead γ 1 → Dec hWin 1} (hR : Measurable R) : Measurable (ar γ R) :=
  (S04C2B.measurable_total γ .area).comp (measurable_fst.comp hR)

theorem thin {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) : 0 < 2 - γ ^ 2 / 2 ∧ 2 - γ ^ 2 / 2 < γ ^ 2 / 2 := by
  have := hγ.1; have := hγ.2
  constructor <;> nlinarith

/-- **The labels of the explicit chain are read from the counts of the areas**, and its beads are in the chart of the radial maximum. -/
theorem model_read (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {G : Set (DBead γ 1)} {R : DBead γ 1 → Dec hWin 1} {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hR : ∀ᵐ h ∂beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2)), ∀ b, DBead.mk γ (h, b) ∈ G ∧ R (DBead.mk γ (h, b)) = (h, b))
    (hT : ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2)) {h | ENNReal.ofReal ε < Anc.Gauge.area.total γ h} = ENNReal.ofReal (K * ε ^ (-β)))
    (a : ℝ) :
    ∀ᵐ q ∂model γ, Fine (ar γ R) K β G ((attach q).map (DBead.mk γ)) ∧
      redo (ar γ R) K β a R ((attach q).map (DBead.mk γ)) = fun n => (q.1 n).map fun p => stretch a (p, q.2 n) := by
  obtain ⟨hw, hw'⟩ := thin hγ hthin
  have hsf := S04C2B.sigmaFinite_bead hγ hw'
  have h1 : ∀ᵐ r ∂rawWedge γ (2 - γ ^ 2 / 2),
      (∀ n s y, r n = some (s, y) → 0 < s ∧ ∀ b, DBead.mk γ (y, b) ∈ G ∧ R (DBead.mk γ (y, b)) = (y, b)) ∧ ((∀ ε : ℝ, 0 < ε → ∀ S : ℝ,
        {i | (r i).isSome ∧ lab r i ≤ S ∧ ENNReal.ofReal ε < Anc.Gauge.area.total γ (fieldAt r i)}.Finite) ∧ ∀ S : ℝ, TendstoUniformlyOn
        (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < Anc.Gauge.area.total γ (fieldAt r i)}.ncard : ℝ) / (K * ε ^ (-β)))
        (fun v => v) (𝓝[>] 0) (Icc 0 S)) := by
    unfold rawWedge
    rw [ite_eq_right (not_le.2 hw')]
    exact (S04J0.ae_mark _ hR).and (S04C2B.n4_C2c hγ hw hw' (S04C2B.measurable_total γ .area) hK hβ hT)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q ⟨h2, h3, h4⟩
  set r := (attach q).map (DBead.mk γ) with hr
  have r0 : ∀ i, q.1 i = none → r i = none := fun i h => by simp [hr, RawChain.map, attach, h]
  have r1 : ∀ i s y, q.1 i = some (s, y) → r i = some (s, DBead.mk γ (y, q.2 i)) := fun i s y h => by simp [hr, RawChain.map, attach, h]
  have hlab : ∀ i, lab r i = lab q.1 i := fun i => by
    cases h : q.1 i with
    | none => simp [lab, r0 i h, h]
    | some p => obtain ⟨s, y⟩ := p; simp [lab, r1 i s y h, h]
  have hbig : ∀ n (ε : ℝ), big (ar γ R) r n ε =
      {i | (q.1 i).isSome ∧ lab q.1 i < lab q.1 n ∧ ENNReal.ofReal ε < Anc.Gauge.area.total γ (fieldAt q.1 i)} := fun n ε => by
    ext i
    simp only [big, mem_ofPred_eq, hlab]
    cases h : q.1 i with
    | none => simp [len, r0 i h]
    | some p =>
      obtain ⟨s, y⟩ := p
      have e1 : len (ar γ R) r i = Anc.Gauge.area.total γ (fieldAt q.1 i) := by
        simp only [len, r1 i s y h, fieldAt, h, Option.elim_some, Option.map_some, Option.getD_some]
        show qArea γ (R _).1 univ = _
        rw [((h2 i s y h).2 _).2]; rfl
      rw [e1]; simp
  have hrat : ∀ n s y, q.1 n = some (s, y) → rat (ar γ R) K β r n = ENNReal.ofReal s := fun n s y h => by
    have hs := (h2 n s y h).1
    have hl : lab q.1 n = s := by simp [lab, h]
    refine rat_lim (fun ε hε => ?_) ?_
    · rw [hbig]
      exact (h3 ε hε (lab q.1 n)).subset fun i hi => ⟨hi.1, hi.2.1.le, hi.2.2⟩
    · simp only [hbig, hl]
      exact (h4 s).tendsto_at ⟨hs.le, le_rfl⟩
  refine ⟨fun n x hx => ?_, funext fun n => ?_⟩
  · cases h : q.1 n with
    | none => rw [r0 n h] at hx; simp at hx
    | some p =>
      obtain ⟨s, y⟩ := p
      rw [r1 n s y h, Option.some.injEq] at hx
      subst hx
      rw [hrat n s y h]
      exact ⟨((h2 n s y h).2 _).1, (ENNReal.ofReal_pos.2 (h2 n s y h).1).ne', ENNReal.ofReal_ne_top⟩
  · cases h : q.1 n with
    | none => simp [redo, r0 n h]
    | some p =>
      obtain ⟨s, y⟩ := p
      simp only [redo, r1 n s y h, Option.map_some, hrat n s y h, ENNReal.toReal_ofReal (h2 n s y h).1.le, ((h2 n s y h).2 _).2]
      rfl

/-! ## The half in other charts -/

/-- **A half with each block in a dilated chart.** -/
theorem half_charts {h : PlaneField} {c : Contour} {t : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} (hr : Sfc.IsHalf γ h c t e r)
    {N : Dec hWin 1 → Dec hWin 1} (hN : ∀ n x, r n = some x → ∃ a : ℝ, 0 < a ∧ N x.2 = mulDec γ (a : ℂ) x.2) :
    Sfc.IsHalf γ h c t e fun n => (r n).map fun p => (p.1, N p.2) := by
  obtain ⟨V, h1, h2⟩ := hr
  refine ⟨V, fun n l p hn => ?_, fun U hU => ?_⟩
  · obtain ⟨⟨l', p'⟩, hx, hp⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    obtain ⟨c1, c2, c3⟩ := h1 n _ p' hx
    have hV : pole ∉ V n := fun hx => by
      obtain ⟨z, -, e⟩ := c1
      rw [e] at hx
      obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hx
      exact OnePoint.coe_ne_infty w hw
    obtain ⟨a, ha, e⟩ := hN n _ hx
    refine ⟨c1, c2, ?_⟩
    show Sfc.IsBlock γ h _ (V n) (N p')
    rw [e]
    exact S22G6A.block_mul c3 hV ha
  · simpa only [Option.isSome_map] using h2 U hU

end MoT.S24N1D
