import MoT.S29N3BE
import MoT.S33P2B

/-!
# Piece 29.N3b, part I: the glued intervals as Borel functions of the chain

For a rational `q`, `loQ`, `hiQ` are the ends of the glued interval of the bead which contains `q` (both `0` if there is none). They depend only on the
ordered chain and are measurable (`ends`). So 33.P2 applies to them (`null_indep`): `ends_null`, `ends_mem`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk33
open MoT.S33P1 (wt fin GoodCh GoodF nb nb_eq measurable_nb nb_dil exists_lift goodCh_map measurable_elim measurable_goodCh lab_map some_map wt_map sum_sub fin_end gluedEnd_eq wt_field)

variable {X : Type} {b : X → ℝ≥0∞} {ρ σ : RawChain X} {q : ℚ} {i j : ℕ}

/-- The left end of the interval of the entry `i`. -/
def startAt (b : X → ℝ≥0∞) (ρ : RawChain X) (i : ℕ) : ℝ := fin b ρ i - (wt b (ρ i)).toReal

/-- The interval of the entry `i` contains `q`. -/
def InQ (b : X → ℝ≥0∞) (ρ : RawChain X) (q : ℚ) (i : ℕ) : Prop := (ρ i).isSome ∧ startAt b ρ i < q ∧ (q : ℝ) < fin b ρ i

def loQ (b : X → ℝ≥0∞) (ρ : RawChain X) (q : ℚ) : ℝ := (⨆ i, if InQ b ρ q i then ENNReal.ofReal (startAt b ρ i) else 0).toReal
def hiQ (b : X → ℝ≥0∞) (ρ : RawChain X) (q : ℚ) : ℝ := (⨆ i, if InQ b ρ q i then ENNReal.ofReal (fin b ρ i) else 0).toReal

theorem sup_one {P : ℕ → Prop} {f : ℕ → ℝ} (hi : P i) (hu : ∀ j, P j → j = i) (h0 : 0 ≤ f i) :
    (⨆ j, if P j then ENNReal.ofReal (f j) else 0).toReal = f i := by
  have : (⨆ j, if P j then ENNReal.ofReal (f j) else 0) = ENNReal.ofReal (f i) := by
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i (by rw [ite_eq_left hi]))
    by_cases hj : P j
    · rw [ite_eq_left hj, hu j hj]
    · rw [ite_eq_right hj]; exact zero_le
  rw [this, ENNReal.toReal_ofReal h0]

theorem sup_none {P : ℕ → Prop} {f : ℕ → ℝ} (h : ∀ j, ¬ P j) : (⨆ j, if P j then ENNReal.ofReal (f j) else 0).toReal = 0 := by
  simp [h]

/-- Equal chains have the same intervals. -/
theorem same_vals (h : SameChain ρ σ) (hi : (ρ i).isSome) : ∃ j, (σ j).isSome ∧ fin b σ j = fin b ρ i ∧ wt b (σ j) = wt b (ρ i) := by
  obtain ⟨e, h1, h2⟩ := h
  have hget : ∀ n : {n // (ρ n).isSome}, ρ n = some ((ρ n).get n.2) := fun n => (Option.some_get n.2).symm
  have hget' : ∀ n : {n // (σ n).isSome}, σ n = some ((σ n).get n.2) := fun n => (Option.some_get n.2).symm
  have hw : ∀ n, wt b (σ (e n)) = wt b (ρ n) := fun n => by
    rw [hget n, hget' (e n)]; exact congrArg b (h1 n).symm
  have hl : ∀ n : {n // (ρ n).isSome}, lab ρ n = ((ρ n).get n.2).1 := fun n => by
    unfold lab; conv_lhs => rw [hget n]
    rfl
  have hl' : ∀ n : {n // (σ n).isSome}, lab σ n = ((σ n).get n.2).1 := fun n => by
    unfold lab; conv_lhs => rw [hget' n]
    rfl
  have hlt : ∀ n m, lab σ (e n) < lab σ (e m) ↔ lab ρ n < lab ρ m := fun n m => by rw [hl, hl, hl', hl']; exact (h2 n m).symm
  refine ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2, ?_, hw ⟨i, hi⟩⟩
  have hf : fin b σ (e ⟨i, hi⟩) = fin b ρ (⟨i, hi⟩ : {n // (ρ n).isSome}) := by
    unfold fin
    rw [hw, sum_sub, sum_sub, ← e.tsum_eq]
    simp only [hlt, hw]
  exact hf

theorem inQ_same (h : SameChain ρ σ) (hi : InQ b ρ q i) : ∃ j, InQ b σ q j ∧ startAt b σ j = startAt b ρ i ∧ fin b σ j = fin b ρ i := by
  obtain ⟨j, h1, h2, h3⟩ := same_vals (b := b) h hi.1
  have h4 : startAt b σ j = startAt b ρ i := by unfold startAt; rw [h2, h3]
  exact ⟨j, ⟨h1, by rw [h4]; exact hi.2.1, by rw [h2]; exact hi.2.2⟩, h4, h2⟩

theorem sup_same (h : SameChain ρ σ) (q : ℚ) : loQ b ρ q = loQ b σ q ∧ hiQ b ρ q = hiQ b σ q := by
  have key : ∀ {ρ σ : RawChain X}, SameChain ρ σ →
      (⨆ i, if InQ b ρ q i then ENNReal.ofReal (startAt b ρ i) else 0) ≤ (⨆ i, if InQ b σ q i then ENNReal.ofReal (startAt b σ i) else 0) ∧
      (⨆ i, if InQ b ρ q i then ENNReal.ofReal (fin b ρ i) else 0) ≤ (⨆ i, if InQ b σ q i then ENNReal.ofReal (fin b σ i) else 0) :=
    fun {ρ σ} h => by
      constructor <;>
      · refine iSup_le fun i => ?_
        by_cases hi : InQ b ρ q i
        · obtain ⟨j, h1, h2, h3⟩ := inQ_same h hi
          refine le_iSup_of_le j ?_
          rw [ite_eq_left hi, ite_eq_left h1]
          first | rw [h2] | rw [h3]
        · rw [ite_eq_right hi]; exact zero_le
  exact ⟨congrArg _ (le_antisymm (key h).1 (key h.symm).1), congrArg _ (le_antisymm (key h).2 (key h.symm).2)⟩

theorem measurable_Q [MeasurableSpace X] (hb : Measurable b) (q : ℚ) : Measurable (fun ρ : RawChain X => (loQ b ρ q, hiQ b ρ q)) := by
  have ms : ∀ i, MeasurableSet {ρ : RawChain X | (ρ i).isSome} := fun i => by
    have h1 : Measurable fun o : Option (ℝ × X) => o.elim false fun _ => true := measurable_elim measurable_const _
    have h2 := (h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × X)) i)) (measurableSet_singleton true)
    convert h2 using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Function.comp]
    cases ρ i <;> simp
  have ml : ∀ i, Measurable fun ρ : RawChain X => lab ρ i := fun i => by
    have h1 : Measurable fun o : Option (ℝ × X) => o.elim (0 : ℝ) Prod.fst := measurable_elim measurable_fst _
    have h2 := h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × X)) i)
    convert h2 using 1
    funext ρ
    simp only [Function.comp, lab]
    cases ρ i <;> rfl
  have mw : ∀ i, Measurable fun ρ : RawChain X => wt b (ρ i) := fun i =>
    (measurable_elim (hb.comp measurable_snd) 0).comp (measurable_pi_apply i)
  have mfin : ∀ i, Measurable (fun ρ : RawChain X => fin b ρ i) := fun i =>
    ((Measurable.tsum fun j => Measurable.ite ((ms j).inter (measurableSet_lt (ml j) (ml i))) (mw j) measurable_const).add (mw i)).ennreal_toReal
  have mst : ∀ i, Measurable (fun ρ : RawChain X => startAt b ρ i) := fun i => (mfin i).sub (mw i).ennreal_toReal
  have mQ : ∀ i, MeasurableSet {ρ : RawChain X | InQ b ρ q i} := fun i =>
    (ms i).inter ((measurableSet_lt (mst i) measurable_const).inter (measurableSet_lt measurable_const (mfin i)))
  exact (Measurable.iSup fun i => Measurable.ite (mQ i) (mst i).ennreal_ofReal measurable_const).ennreal_toReal.prodMk
    (Measurable.iSup fun i => Measurable.ite (mQ i) (mfin i).ennreal_ofReal measurable_const).ennreal_toReal

/-- The intervals of a chain, by the rational numbers in them. -/
def ends (b : X → ℝ≥0∞) : Chain X → ℕ → ℝ × ℝ :=
  Quotient.lift (fun ρ n => (loQ b ρ ((Denumerable.eqv ℚ).symm n), hiQ b ρ ((Denumerable.eqv ℚ).symm n)))
    fun _ _ h => funext fun _ => Prod.ext (sup_same h _).1 (sup_same h _).2

theorem measurable_ends [MeasurableSpace X] (hb : Measurable b) : Measurable (ends b) := by
  intro B hB
  have h : Measurable fun (ρ : RawChain X) (n : ℕ) => (loQ b ρ ((Denumerable.eqv ℚ).symm n), hiQ b ρ ((Denumerable.eqv ℚ).symm n)) :=
    Measurable.of_eval fun n => measurable_Q hb _
  exact measurableSet_quotient.2 (h hB)

/-! ## The exterior chain -/

variable {γ : ℝ} {e : Side} {r : RawChain HField} {B : Bead γ → ℝ≥0∞}

theorem fin_beads (hB : ∀ h, B (Bead.of γ h) = nb γ e.opp h) (H : GoodF γ e r) (hi : (r i).isSome) :
    fin B (r.map (Bead.of γ)) i = gluedEnd γ e r i ∧ (wt B ((r.map (Bead.of γ)) i)).toReal = bankA γ e (fieldAt r i) := by
  have hB' : B ∘ Bead.of γ = nb γ e.opp := funext hB
  have h1 : fin B (r.map (Bead.of γ)) i = fin (B ∘ Bead.of γ) r i := by unfold fin; simp only [lab_map, some_map, wt_map]
  exact ⟨by rw [h1, hB', fin_end H.nice e.opp hi, ← gluedEnd_eq], by rw [wt_map, hB', wt_field _ hi, nb_eq (H.nice i hi)]; rfl⟩

/-- The glued banks before an entry of a good chain have finite length. -/
theorem good_before (hG : GoodExt γ e r) (hi : (r i).isSome) : before γ r e.opp i < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hG.summable i hi)
  by_cases hj : (r j).isSome ∧ lab r j < lab r i
  · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩, S33J1.good_perim (e := e) (hG.bead j hj.1),
      ← ENNReal.ofReal_toReal ((hG.bead j hj.1).banks e.opp).2.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · rw [ite_eq_right hj]; exact zero_le

/-- **The rational intervals of a good chain**: their complement is null and contains the ends of all glued intervals. -/
theorem ends_facts (hγ : γ ∈ Ioo 0 2) (hB : ∀ h, B (Bead.of γ h) = nb γ e.opp h) (H : GoodF γ e r) :
    let ξ := ends B (plainBeads γ r)
    volume (S33P2.rest (fun n => (ξ n).1) fun n => (ξ n).2) = 0 ∧
      ∀ i, (r i).isSome → gluedEnd γ e r i ∈ S33P2.rest (fun n => (ξ n).1) fun n => (ξ n).2 := by
  intro ξ
  have hG := H.ext hγ
  have hf : ∀ i, (r i).isSome → before γ r e.opp i < ⊤ := fun i hi => good_before hG hi
  have hs : ∀ {i}, (r i).isSome → startAt B (r.map (Bead.of γ)) i = (before γ r e.opp i).toReal := fun {i} hi => by
    unfold startAt
    rw [(fin_beads hB H hi).1, (fin_beads hB H hi).2]
    unfold gluedEnd bankA
    rw [pos_sup, ENNReal.toReal_add (hf i hi).ne ((hG.bead i hi).banks e.opp).2.ne, add_sub_cancel_right]
  have hend : ∀ {i}, (r i).isSome → gluedEnd γ e r i = (before γ r e.opp i).toReal + bankA γ e (fieldAt r i) := fun {i} hi => by
    unfold gluedEnd bankA
    rw [pos_sup, ENNReal.toReal_add (hf i hi).ne ((hG.bead i hi).banks e.opp).2.ne]
  have hA : ∀ {i}, (r i).isSome → 0 < bankA γ e (fieldAt r i) := fun {i} hi =>
    ENNReal.toReal_pos ((hG.bead i hi).banks e.opp).1.ne' ((hG.bead i hi).banks e.opp).2.ne
  have hord : ∀ {i j}, (r i).isSome → (r j).isSome → lab r i < lab r j → gluedEnd γ e r i ≤ (before γ r e.opp j).toReal := fun {i j} hi hj h => by
    unfold gluedEnd; rw [pos_sup]; exact ENNReal.toReal_mono (hf j hj).ne (before_le hi h)
  have hQ : ∀ {q i}, InQ B (r.map (Bead.of γ)) q i ↔ (r i).isSome ∧ (before γ r e.opp i).toReal < q ∧ (q : ℝ) < gluedEnd γ e r i := fun {q i} => by
    unfold InQ
    rw [some_map]
    refine and_congr_right fun hi => ?_
    rw [hs hi, (fin_beads hB H hi).1]
  have huniq : ∀ {q i j}, InQ B (r.map (Bead.of γ)) q i → InQ B (r.map (Bead.of γ)) q j → j = i := fun {q i j} hi hj => by
    rw [hQ] at hi hj
    rcases lt_trichotomy (lab r j) (lab r i) with h | h | h
    · linarith [hord hj.1 hi.1 h, hi.2.1, hj.2.2]
    · exact hG.labels j i hj.1 hi.1 h
    · linarith [hord hi.1 hj.1 h, hj.2.1, hi.2.2]
  have hval : ∀ {q i}, InQ B (r.map (Bead.of γ)) q i → loQ B (r.map (Bead.of γ)) q = (before γ r e.opp i).toReal ∧
      hiQ B (r.map (Bead.of γ)) q = gluedEnd γ e r i := fun {q i} h => by
    have hi := (hQ.1 h).1
    have h0 : 0 ≤ startAt B (r.map (Bead.of γ)) i := by rw [hs hi]; exact ENNReal.toReal_nonneg
    have h1 : 0 ≤ fin B (r.map (Bead.of γ)) i := ENNReal.toReal_nonneg
    exact ⟨(sup_one h (fun j hj => huniq h hj) h0).trans (hs hi), (sup_one h (fun j hj => huniq h hj) h1).trans (fin_beads hB H hi).1⟩
  have hξ : ∀ n, ξ n = (loQ B (r.map (Bead.of γ)) ((Denumerable.eqv ℚ).symm n), hiQ B (r.map (Bead.of γ)) ((Denumerable.eqv ℚ).symm n)) := fun n => rfl
  have hsub : S33P2.rest (fun n => (ξ n).1) (fun n => (ξ n).2) ⊆
      Ioi (0 : ℝ) \ ⋃ i ∈ {i | (r i).isSome}, Ioo (gluedEnd γ e r i - bankA γ e (fieldAt r i)) (gluedEnd γ e r i) := by
    refine fun y hy => ⟨hy.1, fun h => hy.2 ?_⟩
    obtain ⟨i, hi, hy1, hy2⟩ := mem_iUnion₂.1 h
    have hi : (r i).isSome := hi
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (hy1.trans hy2)
    have hin : InQ B (r.map (Bead.of γ)) q i := hQ.2 ⟨hi, by rw [hend hi, add_sub_cancel_right] at hq; exact hq, hq'⟩
    refine mem_iUnion.2 ⟨Denumerable.eqv ℚ q, ?_⟩
    show y ∈ Ioo (ξ _).1 (ξ _).2
    rw [hξ, Equiv.symm_apply_apply, (hval hin).1, (hval hin).2]
    exact ⟨by rw [hend hi, add_sub_cancel_right] at hy1; exact hy1, hy2⟩
  refine ⟨measure_mono_null hsub hG.null, fun i hi => show _ ∈ Ioi (0 : ℝ) \ _ from ⟨?_, fun h => ?_⟩⟩
  · change 0 < gluedEnd γ e r i; rw [hend hi]; linarith [hA hi, (ENNReal.toReal_nonneg : 0 ≤ (before γ r e.opp i).toReal)]
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    change gluedEnd γ e r i ∈ Ioo (ξ n).1 (ξ n).2 at hn
    rw [hξ] at hn
    set q := (Denumerable.eqv ℚ).symm n
    by_cases hex : ∃ j, InQ B (r.map (Bead.of γ)) q j
    · obtain ⟨j, hj⟩ := hex
      rw [(hval hj).1, (hval hj).2] at hn
      have hj' := (hQ.1 hj).1
      rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
      · exact absurd hn.1 (not_lt.2 (hord hi hj' h))
      · rw [hG.labels i j hi hj' h] at hn; exact lt_irrefl _ hn.2
      · linarith [hord hj' hi h, hn.2, hend hi, hA hi]
    · push Not at hex
      have h1 : loQ B (r.map (Bead.of γ)) q = 0 := sup_none hex
      have h2 : hiQ B (r.map (Bead.of γ)) q = 0 := sup_none hex
      rw [h1, h2] at hn; exact absurd (hn.1.trans hn.2) (lt_irrefl _)

/-- **The chain of the exterior wedge is good**, with nice fields. -/
theorem goodF_law (hγ : Zip.Range γ) (e : Side) : ∀ᵐ C ∂wedge γ (γ ^ 2 - 2), ∀ r, plainBeads γ r = C → GoodF γ e r := by
  have hγ' := S33P1.range_mem hγ
  have hw' : ¬ γ ^ 2 / 2 ≤ γ ^ 2 - 2 := by nlinarith [hγ'.1, hγ'.2]
  obtain ⟨N, hN, hN'⟩ := exists_lift (γ := γ) (G := fun h => S33P1.Nice γ h) (measurableSet_setOfPred.1 (S33P1.measurable_nice γ))
    fun h a ha => propext (S33P1.nice_dil hγ' h ha)
  obtain ⟨B, hB, hB'⟩ := exists_lift (measurable_nb γ e.opp) (nb_dil hγ' e.opp)
  obtain ⟨p, hp, hp'⟩ := exists_lift ((measurable_nb γ .left).add (measurable_nb γ .right))
    fun h a ha => by show nb γ .left _ + nb γ .right _ = nb γ .left _ + nb γ .right _; rw [nb_dil hγ' _ h a ha, nb_dil hγ' _ h a ha]
  set S : Set (Chain (Bead γ)) := {C | ∃ ρ, Chain.mk ρ = C ∧ GoodCh {b | N b} p B ρ} with hS
  have hmk : ∀ ρ, Chain.mk ρ ∈ S ↔ GoodCh {b | N b} p B ρ := fun ρ =>
    ⟨fun ⟨σ, h1, h2⟩ => h2.same (Quotient.exact h1), fun h => ⟨ρ, rfl, h⟩⟩
  have hr : ∀ r, plainBeads γ r ∈ S ↔ GoodF γ e r := fun r => by
    rw [plainBeads, hmk, goodCh_map, GoodF]
    have e1 : Bead.of γ ⁻¹' {b | N b} = {h | S33P1.Nice γ h} := by ext h; exact iff_of_eq (hN' h)
    have e2 : p ∘ Bead.of γ = fun h => nb γ .left h + nb γ .right h := funext hp'
    have e3 : B ∘ Bead.of γ = nb γ e.opp := funext hB'
    rw [e1, e2, e3]
  have hSm : MeasurableSet S := by
    have h1 := measurable_goodCh (G := {b | N b}) (measurableSet_setOfPred.2 hN) hp hB
    have h2 : (Chain.mk : RawChain (Bead γ) → Chain (Bead γ)) ⁻¹' S = {ρ | GoodCh {b | N b} p B ρ} := by ext ρ; exact hmk ρ
    exact measurableSet_quotient.2 (h2 ▸ h1)
  have h1 : ∀ᵐ C ∂wedge γ (γ ^ 2 - 2), C ∈ S := by
    rw [wedge]
    refine (ae_map_iff (measurable_plainBeads γ).aemeasurable hSm).2 ?_
    rw [rawWedge, ite_eq_right hw']
    exact (S33P1.ae_goodF hγ e).mono fun r h => (hr r).2 h
  filter_upwards [h1] with C hC r hrC
  exact (hr r).1 (hrC ▸ hC)

end MoT.S29N3B
