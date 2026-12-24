import MoT.S13R1D
import MoT.S16C6B
import MoT.ForSurf

/-!
# Pieces 28.C5 and 28.K2, part N: tools which need neither the fans nor the whole-plane curve

* `rigid`: two decorations of one good chain which are the same chain of decorated surfaces are equal: the order isomorphism between them
  keeps the places on the line of areas, so it is the identity, and the dilations are `1` since they keep the scale of the field.
* `ae_good_wedge`: almost every wedge is good, for all weights. `good_of_law`: so is every representative of a chain with this law.
* `code_wedge`, `code_deco`: Borel records of the chains of surfaces.
* `recovers_of_inj`: an observation which determines `G` on an event of probability one determines it by a Borel map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S13R1

variable {γ : ℝ} {n : ℕ}

/-! ## Rigidity -/

theorem scale_one {h : HField} (h0 : 0 < sc γ h) {a : ℝ} (ha : 0 < a) (e : chg γ hWin (mulChart (a : ℂ)) h = h) : a = 1 := by
  have h1 := sc_dl (γ := γ) h ha
  rw [show dl γ a h = h from e] at h1
  have h2 : a⁻¹ = 1 := by
    have : (a⁻¹ - 1) * sc γ h = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h h0.ne'
  exact inv_eq_one.1 h2

/-- **Rigidity**: the curves in the beads of a good chain can be read off the chain of decorated surfaces, without a choice of charts. -/
theorem rigid {s t : RawChain (Dec hWin n)} (hf : forget s = forget t) (hg : IsGood γ (forget s)) (h : beads γ s = beads γ t) : s = t := by
  obtain ⟨e, h1, h2⟩ := S05M5.exists_iso (Quotient.exact h : SameChain (s.map (DBead.mk γ)) (t.map (DBead.mk γ)))
  let E : S05M5.Occ s ≃ S05M5.Occ t := ((S05M5.occMap _ s).trans e).trans (S05M5.occMap _ t).symm
  have k1 : ∀ j, DBead.mk γ (S05M5.ob s j) = DBead.mk γ (S05M5.ob t (E j)) := fun j => by
    have := h1 (S05M5.occMap _ s j)
    rw [S05M5.ob_map] at this
    rw [this, ← S05M5.ob_map (DBead.mk γ) t]
    simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply]
  have k2 : ∀ i j : S05M5.Occ s, lab s i < lab s j ↔ lab t (E i) < lab t (E j) := fun i j => by
    have h3 := h2 (S05M5.occMap _ s i) (S05M5.occMap _ s j)
    rw [S05M5.lab_map, S05M5.lab_map, S05M5.lab_map, S05M5.lab_map] at h3
    exact h3
  have k3 : ∀ j, ∃ a : ℝ, 0 < a ∧ S05M5.ob t (E j) = mulDec γ (a : ℂ) (S05M5.ob s j) := fun j => (DBead.mk_eq_iff γ _ _).1 (k1 j)
  -- the plain chain, and the isomorphism as one of the plain chain with itself
  let P := S05M5.occMap (Prod.fst : Dec hWin n → HField) s
  let Q := S05M5.occMap (Prod.fst : Dec hWin n → HField) t
  have hPQ : ∀ (i : ℕ) (hs : (s i).isSome) (ht : (t i).isSome), (S05M5.ob s ⟨i, hs⟩).1 = (S05M5.ob t ⟨i, ht⟩).1 ∧ lab s i = lab t i := by
    intro i hs ht
    have h3 := congrFun hf i
    unfold forget RawChain.map at h3
    rw [S05M5.eq_some s ⟨i, hs⟩, S05M5.eq_some t ⟨i, ht⟩] at h3
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
    exact ⟨h3.2, h3.1⟩
  have hocc : ∀ i, (s i).isSome ↔ (t i).isSome := fun i => by
    have h3 := congrArg Option.isSome (congrFun hf i)
    simpa [forget, RawChain.map] using h3
  have fix : ∀ j, (E j : ℕ) = j := by
    intro j
    let u : RawChain ℝ≥0∞ := (forget s).map (ar γ)
    have hu : ∀ i, (u i).isSome ↔ (s i).isSome := fun i => by simp [u, forget, RawChain.map]
    have hlab : ∀ i, lab u i = lab s i := fun i => (S05M5.lab_map _ _ i).trans (S05M5.lab_map _ _ i)
    have hob : ∀ (i : ℕ) (hi : (s i).isSome) (hi' : (u i).isSome), ((u i).get hi').2 = ar γ (S05M5.ob s ⟨i, hi⟩).1 := fun i hi hi' => by
      have : u i = some (lab s i, ar γ (S05M5.ob s ⟨i, hi⟩).1) := by
        show ((s i).map _).map _ = _
        conv_lhs => rw [S05M5.eq_some s ⟨i, hi⟩]
        rfl
      simp [this]
    let F : {m // (u m).isSome} ≃ {m // (u m).isSome} :=
      (Equiv.subtypeEquivRight hu).trans (E.trans (Equiv.subtypeEquivRight fun i => ((hu i).trans (hocc i)).symm))
    have f1 : ∀ m : {m // (u m).isSome}, ((u m).get m.2).2 = ((u (F m)).get (F m).2).2 := by
      intro m
      have hm := (hu m).1 m.2
      rw [hob _ hm, hob _ ((hu _).1 (F m).2)]
      obtain ⟨a, ha, h4⟩ := k3 ⟨m, hm⟩
      have h5 := (hPQ (E ⟨m, hm⟩) ((hocc _).2 (E ⟨m, hm⟩).2) (E ⟨m, hm⟩).2).1
      have h6 : (S05M5.ob s ⟨(F m : ℕ), (hu _).1 (F m).2⟩).1 = dl γ a (S05M5.ob s ⟨m, hm⟩).1 := h5.trans (congrArg Prod.fst h4)
      rw [h6, ar_dl _ ha]
    have f2 : ∀ m m' : {m // (u m).isSome}, ((u m).get m.2).1 < ((u m').get m'.2).1 ↔ ((u (F m)).get (F m).2).1 < ((u (F m')).get (F m').2).1 := by
      intro m m'
      have e1 : ∀ x : {m // (u m).isSome}, ((u x).get x.2).1 = lab s x := fun x => (S05M5.lab_get u x).trans (hlab x)
      have e2 : ∀ x : {m // (u m).isSome}, lab s (F x) = lab t (E ⟨x, (hu x).1 x.2⟩) := fun x =>
        (hPQ _ ((hocc _).2 (E ⟨x, (hu x).1 x.2⟩).2) (E ⟨x, (hu x).1 x.2⟩).2).2
      rw [e1, e1, e1, e1, e2, e2]
      exact k2 ⟨m, (hu m).1 m.2⟩ ⟨m', (hu m').1 m'.2⟩
    have hj : ((forget s) j).isSome := by simpa [forget, RawChain.map] using j.2
    obtain ⟨k, hk⟩ := hg.exists_hit hj
    have hk' : S13R1.Hit id u k j := (hit_map (T := ar γ) (T' := id) (ar γ) (fun _ => rfl) (forget s) k j).2 hk
    have h7 := (hit_congr F f1 f2 ⟨j, (hu j).2 j.2⟩).1 hk'
    exact h7.eq hk'
  funext i
  by_cases hi : (s i).isSome
  · have ht := (hocc i).1 hi
    obtain ⟨a, ha, h4⟩ := k3 ⟨i, hi⟩
    have h5 : E ⟨i, hi⟩ = ⟨i, ht⟩ := Subtype.ext (fix ⟨i, hi⟩)
    rw [h5] at h4
    obtain ⟨h6, h7⟩ := hPQ i hi ht
    have h8 : 0 < sc γ (S05M5.ob s ⟨i, hi⟩).1 := by
      have h9 : (forget s) i = some (lab s i, (S05M5.ob s ⟨i, hi⟩).1) := by
        show (s i).map _ = _
        conv_lhs => rw [S05M5.eq_some s ⟨i, hi⟩]
        rfl
      exact sc_of_good (γ := γ) (f := fun h : HField => h) hg h9
    have h9 : a = 1 := scale_one h8 ha ((congrArg Prod.fst h4).symm.trans h6.symm)
    subst h9
    rw [Complex.ofReal_one, mulDec_one] at h4
    rw [S05M5.eq_some s ⟨i, hi⟩, S05M5.eq_some t ⟨i, ht⟩, h4, h7]
  · rw [Option.not_isSome_iff_eq_none.1 hi, Option.not_isSome_iff_eq_none.1 fun h => hi ((hocc i).2 h)]

/-! ## Goodness of the wedge -/

/-- Almost every wedge is good. -/
theorem ae_good_wedge (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ r ∂rawWedge γ W, IsGood γ r := by
  have h1 := MoT.GEN.ae_wedge_area_length hγ hW
  have h2 : ∀ᵐ r ∂rawWedge γ W, S13C0.Labelled r ∧ ∀ i, (r i).isSome →
      (∑' j, if (r j).isSome ∧ lab r j < lab r i then qArea γ (fieldAt r j) univ else 0) < ⊤ := by
    by_cases h : γ ^ 2 / 2 ≤ W
    · unfold rawWedge
      rw [ite_eq_left h]
      have h3 : ∀ᵐ r ∂(thickField γ W).map RawChain.single, ∀ i, i ≠ 0 → ¬ (r i).isSome := by
        refine ae_all_iff.2 fun i => ?_
        by_cases hi : i = 0
        · exact ae_of_all _ fun _ h => absurd hi h
        refine (ae_map_iff RawChain.measurable_single.aemeasurable ?_).2 (ae_of_all _ fun x _ => by simp [RawChain.single, hi])
        simp only [ne_eq, hi, not_false_eq_true, forall_true_left]
        exact (S05M5.measurableSet_occ i).compl
      filter_upwards [h3] with r hr
      have b0 : ∀ i, (r i).isSome → i = 0 := fun i hi => by_contra fun h => hr i h hi
      refine ⟨fun i j hi hj _ => (b0 i hi).trans (b0 j hj).symm, fun i hi => ?_⟩
      have : ∀ j, (if (r j).isSome ∧ lab r j < lab r i then qArea γ (fieldAt r j) univ else 0) = 0 := fun j =>
        ite_eq_right fun hj => by rw [b0 j hj.1, b0 i hi] at hj; exact lt_irrefl _ hj.2
      simp only [this, tsum_zero, ENNReal.zero_lt_top]
    · unfold rawWedge
      rw [ite_eq_right h]
      filter_upwards [S04J0.labels_sizes_sums_of @S03A2M.choice_borel @S04C1.tails hγ hW (not_le.1 h)] with r hr
      obtain ⟨-, a2, -, a4⟩ := hr
      refine ⟨fun i j hi hj => a2 i j hi hj, fun i _ => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) ((a4 .area).1 (lab r i))⟩
      by_cases hj : (r j).isSome ∧ lab r j < lab r i
      · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩]; exact le_rfl
      · rw [ite_eq_right hj]; exact zero_le
  filter_upwards [h1, h2] with r a1 ⟨a2, a3⟩
  have hs : ∀ i, (r i).isSome → sz (ar γ) r i = qArea γ (fieldAt r i) univ ∧ 0 < sz (ar γ) r i := fun i hi => by
    obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have h1 := a1 _ _ _ e
    have e1 : sz (ar γ) r i = ar γ h := by unfold sz; rw [e]; rfl
    have e2 : fieldAt r i = h := by simp [fieldAt, e]
    rw [e1, e2, ar_eq h1.1 h1.2.2.1]
    exact ⟨rfl, area_pos h1.1⟩
  refine ⟨a2, fun i hi => (hs i hi).2, fun i hi => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (a3 i hi)⟩
  by_cases hj : (r j).isSome
  · simp only [hj, true_and, (hs j hj).1, le_refl]
  · rw [sz_none hj]; simp

/-- A chain of surfaces with the law of a wedge has only good representatives. -/
theorem good_of_law (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Chain (Bead γ)}
    (h : HasLawOn P F (wedge γ W)) : ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = F ω → IsGood γ r := by
  have hS : MeasurableSet {c : Chain (Bead γ) | (ofChain γ c).2} := measurableSet_setOfPred.2 (measurable_snd.comp (measurable_ofChain γ))
  have h1 : ∀ᵐ c ∂wedge γ W, c ∈ {c : Chain (Bead γ) | (ofChain γ c).2} := by
    refine (ae_map_iff (measurable_plainBeads γ).aemeasurable hS).2 ((ae_good_wedge hγ hW).mono fun r hr => ?_)
    show (ofChain γ (plainBeads γ r)).2
    rw [ofChain_eq]; exact hr
  rw [← h.2] at h1
  filter_upwards [ae_of_ae_map h.1 h1] with ω hω r hr
  have : (ofChain γ (F ω)).2 := hω
  rwa [← hr, ofChain_eq] at this

/-! ## Records, and Borel maps -/

/-- Chains with curves have a Borel record. -/
theorem code_deco (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) (μ : Measure (Fin n → Curve)) :
    ∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧ ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c := by
  obtain ⟨Ψ, h1, h2⟩ := S05M5.record_borel hγ hW μ
  exact ⟨Ψ, h1, h2.mono fun c h => h.1⟩

/-- The empty chain is a Borel point. -/
theorem measurableSet_empty_chain : MeasurableSet {c : Chain (Bead γ) | default = c} := by
  have e : (Chain.mk : RawChain (Bead γ) → _) ⁻¹' {c : Chain (Bead γ) | default = c} = ⋂ i, {r | (r i).isSome}ᶜ := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h i hi
      obtain ⟨e, -⟩ := Quotient.exact h
      exact absurd (e.symm ⟨i, hi⟩).2 (by simp)
    · intro h
      exact congrArg Chain.mk (funext fun i => (Option.not_isSome_iff_eq_none.1 (h i)).symm)
  have h1 : MeasurableSet ((Chain.mk : RawChain (Bead γ) → _) ⁻¹' {c : Chain (Bead γ) | default = c}) := by
    rw [e]; exact MeasurableSet.iInter fun i => (S05M5.measurableSet_occ i).compl
  exact h1

/-- The same for the wedge, also of weight zero. -/
theorem code_wedge (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 ≤ W) :
    ∃ (Ψ : Chain (Bead γ) → RawChain (Dec hWin 0)) (g : RawChain (Dec hWin 0) → Chain (Bead γ)), Measurable Ψ ∧ ∀ᵐ c ∂wedge₀ γ W, g (Ψ c) = c := by
  unfold wedge₀
  split_ifs with h
  · refine ⟨fun _ _ => none, fun _ => default, measurable_const, ?_⟩
    exact (ae_dirac_iff measurableSet_empty_chain).2 rfl
  · obtain ⟨Ψ, h1, h2⟩ := code_deco (n := 0) hγ (lt_of_le_of_ne hW (Ne.symm h)) (Measure.dirac Fin.elim0)
    rw [S16C6.record_law] at h2
    exact ⟨Ψ, beads γ, h1, h2⟩

/-- **What an observation determines on an event of probability one it determines by a Borel map**, if the observation has a Borel record. -/
theorem recovers_of_inj {Ω X S Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P)
    (hG : Measurable G) {Ψ : X → S} {g : S → X} (hΨ : Measurable Ψ) (hg : ∀ᵐ ω ∂P, g (Ψ (F ω)) = F ω) {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E)
    (h : ∀ ω ∈ E, ∀ ω' ∈ E, F ω = F ω' → G ω = G ω') : Recovers P F G := by
  obtain ⟨σ, hσ, h1⟩ := S16C6.exists_choice (hΨ.comp_aemeasurable hF) (hE.and hg)
  refine ⟨hF, fun x => G (σ (Ψ x)), hG.comp (hσ.comp hΨ), ?_⟩
  filter_upwards [h1, hE, hg] with ω h2 h3 h4
  obtain ⟨⟨h5, h6⟩, h7⟩ := h2
  refine h _ h5 _ h3 ?_
  rw [← h6, ← h4]
  exact congrArg g h7

end MoT.S28C5
