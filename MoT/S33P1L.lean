import MoT.SrfCut

/-!
# 33.P1b, part L: good chains of abstract objects

A chain of objects of `X` with a set `G` of good objects and two sizes `p`, `b` (perimeter, glued bank). `GoodCh` says: all objects are good, the labels
differ, the sizes `p` are locally summable, the intervals of the sizes `b` fill `(0,∞)` up to a null set. It depends only on the ordered chain
(`GoodCh.same`) and is measurable (`measurable_goodCh`), so it can be carried from the law of the fields to the law of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

variable {X Y : Type} {G : Set X} {p b : X → ℝ≥0∞} {ρ σ : RawChain X}

/-- The size of an entry, `0` if there is none. -/
def wt (g : X → ℝ≥0∞) (o : Option (ℝ × X)) : ℝ≥0∞ := o.elim 0 fun q => g q.2

/-- The right end of the interval of the entry `i`. -/
def fin (b : X → ℝ≥0∞) (ρ : RawChain X) (i : ℕ) : ℝ :=
  ((∑' j, if (ρ j).isSome ∧ lab ρ j < lab ρ i then wt b (ρ j) else 0) + wt b (ρ i)).toReal

structure GoodCh (G : Set X) (p b : X → ℝ≥0∞) (ρ : RawChain X) : Prop where
  obj : ∀ i q, ρ i = some q → q.2 ∈ G
  inj : ∀ i j, (ρ i).isSome → (ρ j).isSome → lab ρ i = lab ρ j → i = j
  sum : ∀ i, (ρ i).isSome → (∑' j, if (ρ j).isSome ∧ lab ρ j ≤ lab ρ i then wt p (ρ j) else 0) < ⊤
  null : volume (Ioi (0 : ℝ) \ ⋃ i ∈ {i | (ρ i).isSome}, Ioo (fin b ρ i - (wt b (ρ i)).toReal) (fin b ρ i)) = 0

/-! ## Independence of the enumeration and of the labels -/

theorem sum_sub (ρ : RawChain X) (P : ℕ → Prop) (f : ℕ → ℝ≥0∞) :
    (∑' j, if (ρ j).isSome ∧ P j then f j else 0) = ∑' j : {n // (ρ n).isSome}, if P j then f j else 0 := by
  refine Eq.trans (tsum_congr fun j => ?_) (tsum_subtype {n | (ρ n).isSome} fun j => if P j then f j else 0).symm
  by_cases h : (ρ j).isSome <;> simp [indicator, h]

theorem GoodCh.same (H : GoodCh G p b ρ) (h : SameChain ρ σ) : GoodCh G p b σ := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ i, (σ i).isSome → ∃ n, i = (e n).1 := fun i hi => by
    obtain ⟨n, hn⟩ := e.surjective ⟨i, hi⟩
    exact ⟨n, by rw [hn]⟩
  have hget : ∀ n : {n // (ρ n).isSome}, ρ n = some ((ρ n).get n.2) := fun n => (Option.some_get n.2).symm
  have hget' : ∀ n : {n // (σ n).isSome}, σ n = some ((σ n).get n.2) := fun n => (Option.some_get n.2).symm
  have hw : ∀ (g : X → ℝ≥0∞) n, wt g (σ (e n)) = wt g (ρ n) := fun g n => by
    rw [hget n, hget' (e n)]
    exact congrArg g (h1 n).symm
  have hl : ∀ n : {n // (ρ n).isSome}, lab ρ n = ((ρ n).get n.2).1 := fun n => by
    unfold lab; conv_lhs => rw [hget n]
    rfl
  have hl' : ∀ n : {n // (σ n).isSome}, lab σ n = ((σ n).get n.2).1 := fun n => by
    unfold lab; conv_lhs => rw [hget' n]
    rfl
  have hlt : ∀ n m, lab σ (e n) < lab σ (e m) ↔ lab ρ n < lab ρ m := fun n m => by rw [hl, hl, hl', hl']; exact (h2 n m).symm
  have hle : ∀ n m, lab σ (e n) ≤ lab σ (e m) ↔ lab ρ n ≤ lab ρ m := fun n m => by rw [← not_lt, ← not_lt, hlt]
  have hfin : ∀ n, fin b σ (e n) = fin b ρ n := fun n => by
    unfold fin
    rw [hw, sum_sub, sum_sub, ← e.tsum_eq]
    simp only [hlt, hw]
  refine ⟨fun i q hq => ?_, fun i j hi hj hij => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := hs i (by rw [hq]; rfl)
    have h3 := H.obj n _ (hget n)
    rw [h1 n] at h3
    have h4 := (hget' (e n)).symm.trans hq
    rwa [Option.some.inj h4] at h3
  · obtain ⟨n, rfl⟩ := hs i hi
    obtain ⟨m, rfl⟩ := hs j hj
    have : n = m := Subtype.ext (H.inj n m n.2 m.2 (le_antisymm ((hle _ _).1 hij.le) ((hle _ _).1 hij.ge)))
    rw [this]
  · obtain ⟨n, rfl⟩ := hs i hi
    have h3 := H.sum n n.2
    rw [sum_sub] at h3
    rw [sum_sub, ← e.tsum_eq]
    simpa only [hle, hw] using h3
  · refine (congrArg volume (congrArg (Ioi (0 : ℝ) \ ·) ?_)).trans H.null
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨n, rfl⟩ := hs i hi
      rw [hfin, hw] at hx
      exact ⟨n, n.2, hx⟩
    · rintro ⟨i, hi, hx⟩
      refine ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2, ?_⟩
      rwa [hfin, hw]

/-! ## Change of the objects -/

theorem lab_map (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  unfold lab RawChain.map; cases r i <;> rfl

theorem some_map (f : X → Y) (r : RawChain X) (i : ℕ) : ((r.map f) i).isSome = (r i).isSome := by
  unfold RawChain.map; cases r i <;> rfl

theorem wt_map (g : Y → ℝ≥0∞) (f : X → Y) (r : RawChain X) (i : ℕ) : wt g ((r.map f) i) = wt (g ∘ f) (r i) := by
  unfold RawChain.map; cases r i <;> rfl

theorem goodCh_map (f : X → Y) (r : RawChain X) {G : Set Y} {p b : Y → ℝ≥0∞} :
    GoodCh G p b (r.map f) ↔ GoodCh (f ⁻¹' G) (p ∘ f) (b ∘ f) r := by
  have hfin : ∀ i, fin b (r.map f) i = fin (b ∘ f) r i := fun i => by
    unfold fin; simp only [lab_map, some_map, wt_map]
  have ho : (∀ i q, (r.map f) i = some q → q.2 ∈ G) ↔ ∀ i q, r i = some q → q.2 ∈ f ⁻¹' G := by
    refine forall_congr' fun i => ?_
    unfold RawChain.map
    cases r i <;> simp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [lab_map, some_map, wt_map, hfin] at h2 h3 h4
    exact ⟨ho.1 h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨ho.2 h1, ?_, ?_, ?_⟩ <;> simp only [lab_map, some_map, wt_map, hfin]
    exacts [h2, h3, h4]

/-! ## Measurability -/

theorem measurable_elim [MeasurableSpace X] [MeasurableSpace Y] {g : X → Y} (hg : Measurable g) (c : Y) :
    Measurable fun o : Option X => o.elim c g := by
  intro B hB
  have h1 : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h2 : MeasurableSet (some '' (g ⁻¹' B)) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hg hB, rfl⟩)
  by_cases hc : c ∈ B
  · have : (fun o : Option X => o.elim c g) ⁻¹' B = {none} ∪ some '' (g ⁻¹' B) := by ext o; cases o <;> simp [hc]
    rw [this]; exact h1.union h2
  · have : (fun o : Option X => o.elim c g) ⁻¹' B = some '' (g ⁻¹' B) := by ext o; cases o <;> simp [hc]
    rw [this]; exact h2

theorem measurable_goodCh [MeasurableSpace X] (hG : MeasurableSet G) (hp : Measurable p) (hb : Measurable b) :
    MeasurableSet {ρ : RawChain X | GoodCh G p b ρ} := by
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
  have mw : ∀ {g : X → ℝ≥0∞}, Measurable g → ∀ i, Measurable fun ρ : RawChain X => wt g (ρ i) := fun hg i =>
    (measurable_elim (hg.comp measurable_snd) 0).comp (measurable_pi_apply i)
  have mfin : ∀ i, Measurable (fun ρ : RawChain X => fin b ρ i) := fun i =>
    ((Measurable.tsum fun j => Measurable.ite ((ms j).inter (measurableSet_lt (ml j) (ml i))) (mw hb j) measurable_const).add
      (mw hb i)).ennreal_toReal
  have e : {ρ : RawChain X | GoodCh G p b ρ} = (⋂ i, {ρ | ∀ q, ρ i = some q → q.2 ∈ G}) ∩
      ((⋂ i, ⋂ j, {ρ | (ρ i).isSome → (ρ j).isSome → lab ρ i = lab ρ j → i = j}) ∩
      ((⋂ i, {ρ | (ρ i).isSome → (∑' j, if (ρ j).isSome ∧ lab ρ j ≤ lab ρ i then wt p (ρ j) else 0) < ⊤}) ∩
      {ρ | volume (Ioi (0 : ℝ) \ ⋃ i ∈ {i | (ρ i).isSome}, Ioo (fin b ρ i - (wt b (ρ i)).toReal) (fin b ρ i)) = 0})) := by
    ext ρ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun H => ⟨H.obj, H.inj, H.sum, H.null⟩, fun H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2⟩⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => ?_).inter ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    ((MeasurableSet.iInter fun i => ?_).inter ?_))
  · have h1 : Measurable fun o : Option (ℝ × X) => o.elim (0 : ℝ≥0∞) fun q => Gᶜ.indicator 1 q.2 :=
      measurable_elim ((measurable_one.indicator hG.compl).comp measurable_snd) _
    have h2 := (h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × X)) i)) (measurableSet_singleton 0)
    convert h2 using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Function.comp]
    cases ρ i <;> simp [indicator]
  · exact (ms i).imp ((ms j).imp ((measurableSet_eq_fun (ml i) (ml j)).imp (MeasurableSet.const _)))
  · exact (ms i).imp (measurableSet_lt (Measurable.tsum fun j =>
      Measurable.ite ((ms j).inter (measurableSet_le (ml j) (ml i))) (mw hp j) measurable_const) measurable_const)
  · have hT : MeasurableSet {q : RawChain X × ℝ | q.2 ∈ Ioi (0 : ℝ) ∧ ∀ i, (q.1 i).isSome →
        ¬ (fin b q.1 i - (wt b (q.1 i)).toReal < q.2 ∧ q.2 < fin b q.1 i)} := by
      refine (measurable_snd measurableSet_Ioi).inter ?_
      change MeasurableSet {q : RawChain X × ℝ | ∀ i, (q.1 i).isSome → ¬ (fin b q.1 i - (wt b (q.1 i)).toReal < q.2 ∧ q.2 < fin b q.1 i)}
      have : {q : RawChain X × ℝ | ∀ i, (q.1 i).isSome → ¬ (fin b q.1 i - (wt b (q.1 i)).toReal < q.2 ∧ q.2 < fin b q.1 i)} =
          ⋂ i, {q : RawChain X × ℝ | (q.1 i).isSome → ¬ (fin b q.1 i - (wt b (q.1 i)).toReal < q.2 ∧ q.2 < fin b q.1 i)} := by
        ext q; simp
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      exact (measurable_fst (ms i)).imp ((measurableSet_lt (((mfin i).comp measurable_fst).sub ((mw hb i).ennreal_toReal.comp measurable_fst))
        measurable_snd).inter (measurableSet_lt measurable_snd ((mfin i).comp measurable_fst))).compl
    refine measurableSet_eq_fun ?_ measurable_const
    convert measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hT using 1
    funext ρ
    congr 1
    ext x
    simp
    exact fun _ => forall_congr' fun i => ⟨fun h a b => h b a, fun h a b => h b a⟩

end MoT.S33P1
