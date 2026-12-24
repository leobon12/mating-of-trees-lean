import MoT.SfcCone
import MoT.SrfGroup
import MoT.Pf.S19_N19_2
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N26_3FinStop

/-!
# 19.N19.3: the law of a decorated chain depends on the plain chain only

The filling of the half plane keeps its law under dilations (36.2). So the law of the chain of beads obtained by
decorating each surface of a chain with an independent filling is a measurable function of the chain of surfaces.
Hence `halfLaw γ` is that function averaged over the wedge, and a pair of chains of surfaces with the law of two
independent wedges, decorated by independent fillings, is a pair of independent copies of `halfLaw γ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_3

/-! ### The filling has a dilation invariant law -/

/-- The filling of the half plane keeps its law under dilations. -/
theorem chordFill_scale {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) {a : ℝ}
    (ha : 0 < a) : (chordFill γ).map (fun b => b.map (dilation a)) = chordFill γ := by
  set K := dual (γ ^ 2) with hK
  set G := plainFill K with hG
  have hGm : Measurable G := h36.1.1
  have hc : Continuous (dilation a) := continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne')
  have hm := IGBlueprint.Lib.N26_3Fin.measurable_mapCurve hc
  obtain ⟨hs, hlaw⟩ := IGBlueprint.Lib.N36_2Fin.Scl.law_scale K ha
  show ((Word.bare.field K).map G).map (fun b => b.map (dilation a)) = (Word.bare.field K).map G
  calc ((Word.bare.field K).map G).map (fun b => b.map (dilation a))
      = (((Word.bare.field K).map (scaleField a)).map G).map (fun b => b.map (dilation a)) := by rw [hlaw]
    _ = (Word.bare.field K).map (fun h => (G (scaleField a h)).map (dilation a)) := by
        rw [Measure.map_map hGm hs, Measure.map_map hm (hGm.comp hs)]
        rfl
    _ = (Word.bare.field K).map G := Measure.map_congr (h36.2.2.1 a ha)

instance isProb_fillLaw (γ : ℝ) : IsProbabilityMeasure (fillLaw γ) := by
  unfold fillLaw
  infer_instance

theorem fillLaw_scale {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) {a : ℝ}
    (ha : 0 < a) : (fillLaw γ).map (fun w i => (w i).map (dilation a)) = fillLaw γ := by
  have hc : Continuous (dilation a) := continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne')
  have hm := IGBlueprint.Lib.N26_3Fin.measurable_mapCurve hc
  have hm1 : Measurable fun (w : Fin 1 → Curve) i => (w i).map (dilation a) :=
    measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have hd : Measurable fun (b : Curve) (_ : Fin 1) => b := measurable_pi_iff.2 fun _ => measurable_id
  unfold fillLaw
  rw [Measure.map_map hm1 hd]
  conv_rhs => rw [← chordFill_scale h36 ha]
  rw [Measure.map_map hd hm]
  rfl

/-! ### The kernel of one bead -/

theorem measurable_bead (γ : ℝ) (h : HField) : Measurable fun w : Fin 1 → Curve => DBead.mk γ (n := 1) (h, w) :=
  (DBead.measurable_mk γ 1).comp (measurable_const.prodMk measurable_id)

theorem bead_sound {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) {p q : Dec hWin 0}
    (hpq : SameDisk γ p q) : (fillLaw γ).map (fun w => DBead.mk γ (n := 1) (q.1, w)) =
      (fillLaw γ).map (fun w => DBead.mk γ (n := 1) (p.1, w)) := by
  obtain ⟨a, ha, rfl⟩ := hpq
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hc : Continuous (dilation a) := continuous_mulSph h0
  have hm := IGBlueprint.Lib.N26_3Fin.measurable_mapCurve hc
  have hm1 : Measurable fun (w : Fin 1 → Curve) i => (w i).map (dilation a) :=
    measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have key : ∀ w : Fin 1 → Curve, DBead.mk γ (n := 1) ((mulDec γ (a : ℂ) p).1, w) =
      DBead.mk γ (n := 1) (p.1, fun i => (w i).map (dilation a)) := by
    intro w
    refine (Quot.sound ⟨a, ha, ?_⟩).symm
    refine Prod.ext rfl (funext fun i => ?_)
    change w i = ((w i).map (atInfinity (mulChart (a : ℂ)))).map (atInfinity (mulChart (a : ℂ)⁻¹))
    rw [IGBlueprint.Lib.N73_1Fin.map_map_univ _ (continuous_mulSph h0) (continuous_mulSph (inv_ne_zero h0)),
      mulSph_comp, inv_mul_cancel₀ h0, mulSph_one]
    exact (IGBlueprint.Lib.N1_1.map_id _).symm
  calc (fillLaw γ).map (fun w => DBead.mk γ (n := 1) ((mulDec γ (a : ℂ) p).1, w))
      = ((fillLaw γ).map (fun w i => (w i).map (dilation a))).map (fun w => DBead.mk γ (n := 1) (p.1, w)) := by
        rw [Measure.map_map (measurable_bead γ p.1) hm1]
        exact congrArg (fun f => (fillLaw γ).map f) (funext key)
    _ = _ := by rw [fillLaw_scale h36 ha]

/-- The law of the decorated bead over a surface. -/
def beadKer (γ : ℝ) (β : Bead γ) : Measure (DBead γ 1) :=
  (fillLaw γ).map fun w => DBead.mk γ (n := 1) ((Quot.out β).1, w)

instance isProb_beadKer (γ : ℝ) (β : Bead γ) : IsProbabilityMeasure (beadKer γ β) := by
  unfold beadKer
  infer_instance

theorem beadKer_mk {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) (p : Dec hWin 0) :
    beadKer γ (DBead.mk γ p) = (fillLaw γ).map (fun w => DBead.mk γ (n := 1) (p.1, w)) := by
  have h1 : DBead.mk γ (Quot.out (DBead.mk γ p)) = DBead.mk γ p := Quot.out_eq _
  have h2 : SameDisk γ p (Quot.out (DBead.mk γ p)) := (DBead.mk_eq_iff γ _ _).1 h1.symm
  exact bead_sound h36 h2

theorem measurable_beadKer {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) :
    Measurable (beadKer γ) := by
  have h1 : Measurable fun p : Dec hWin 0 => beadKer γ (DBead.mk γ p) := by
    have e : (fun p : Dec hWin 0 => beadKer γ (DBead.mk γ p)) =
        fun p => ((fillLaw γ).map (Prod.mk p.1)).map (DBead.mk γ (n := 1)) := by
      funext p
      rw [beadKer_mk h36, Measure.map_map (DBead.measurable_mk γ 1) measurable_prodMk_left]
      rfl
    rw [e]
    exact (Measure.measurable_map _ (DBead.measurable_mk γ 1)).comp
      (Measurable.map_prodMk_left.comp measurable_fst)
  intro s hs
  exact h1 hs

/-! ### The kernel of one entry of a chain -/

/-- The law of an entry of a decorated chain over an entry of a chain of surfaces. -/
def entryKer (γ : ℝ) : Option (ℝ × Bead γ) → Measure (Option (ℝ × DBead γ 1))
  | none => Measure.dirac none
  | some q => (beadKer γ q.2).map fun d => some (q.1, d)

theorem measurable_entry (γ : ℝ) (l : ℝ) : Measurable fun d : DBead γ 1 => some (l, d) :=
  measurable_some.comp (measurable_const.prodMk measurable_id)

instance isProb_entryKer (γ : ℝ) (o : Option (ℝ × Bead γ)) : IsProbabilityMeasure (entryKer γ o) := by
  cases o with
  | none => exact Measure.dirac.isProbabilityMeasure
  | some q =>
    unfold entryKer
    infer_instance

theorem measurable_entryKer {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) :
    Measurable (entryKer γ) := by
  have h1 : Measurable fun q : ℝ × Bead γ => entryKer γ (some q) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    let κ : Kernel (ℝ × Bead γ) (DBead γ 1) :=
      ⟨fun q => beadKer γ q.2, (measurable_beadKer h36).comp measurable_snd⟩
    have : IsMarkovKernel κ := ⟨fun q => isProb_beadKer γ q.2⟩
    have ht : MeasurableSet {z : (ℝ × Bead γ) × DBead γ 1 | some (z.1.1, z.2) ∈ s} :=
      (measurable_some.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hs
    have e : (fun q : ℝ × Bead γ => entryKer γ (some q) s) =
        fun q => κ q (Prod.mk q ⁻¹' {z : (ℝ × Bead γ) × DBead γ 1 | some (z.1.1, z.2) ∈ s}) := by
      funext q
      exact Measure.map_apply (measurable_entry γ q.1) hs
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left ht
  intro s hs
  have e : entryKer γ ⁻¹' s = some '' ((fun q => entryKer γ (some q)) ⁻¹' s) ∪
      (if entryKer γ none ∈ s then {none} else ∅) := by
    ext o
    cases o with
    | none => by_cases h : entryKer γ none ∈ s <;> simp [h]
    | some q => by_cases h : entryKer γ none ∈ s <;> simp [h]
  rw [e]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, h1 hs, rfl⟩)) ?_
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

/-! ### The kernel of a chain -/

theorem measurable_infinitePi {α : Type*} [MeasurableSpace α] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : α → (i : ι) → Measure (X i)) [∀ a i, IsProbabilityMeasure (μ a i)]
    (hμ : ∀ i, Measurable fun a => μ a i) : Measurable fun a => Measure.infinitePi (μ a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := squareCylinders fun i => {s : Set (X i) | MeasurableSet s}) generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet) fun i => MeasurableSet.univ) ?_
  rintro _ ⟨I, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
  simp_rw [Measure.infinitePi_pi _ fun i _ => ht' i]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (hμ i)

/-- The law of the decorated chain over a labelled collection of surfaces. -/
def rawKer (γ : ℝ) (s : RawChain (Bead γ)) : Measure (Chain (DBead γ 1)) :=
  (Measure.infinitePi fun n => entryKer γ (s n)).map Chain.mk

theorem measurable_rawKer {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) :
    Measurable (rawKer γ) :=
  (Measure.measurable_map _ Chain.measurable_mk).comp
    (measurable_infinitePi (fun (s : RawChain (Bead γ)) (n : ℕ) => entryKer γ (s n))
      fun n => (measurable_entryKer h36).comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × Bead γ)) n))

/-- The chain with the occupied entries of `s` and the objects `δ`. -/
def fillIn {X Y : Type} (s : RawChain X) (δ : {n // (s n).isSome} → Y) : RawChain Y :=
  fun n => if h : (s n).isSome then some (((s n).get h).1, δ ⟨n, h⟩) else none

theorem measurable_fillIn {X Y : Type} [MeasurableSpace Y] (s : RawChain X) : Measurable (fillIn (Y := Y) s) := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : (s n).isSome
  · simp only [fillIn, dif_pos h]
    exact measurable_some.comp (measurable_const.prodMk (measurable_pi_apply _))
  · simp only [fillIn, dif_neg h]
    exact measurable_const

theorem rawKer_eq (γ : ℝ) (s : RawChain (Bead γ)) :
    rawKer γ s = (Measure.infinitePi fun n : {n // (s n).isSome} => beadKer γ ((s n.1).get n.2).2).map
      fun δ => Chain.mk (fillIn s δ) := by
  set μ : ℕ → Measure (DBead γ 1) := fun n => beadKer γ (((s n).map Prod.snd).getD default) with hμ
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProb_beadKer γ _
  set f : ℕ → DBead γ 1 → Option (ℝ × DBead γ 1) := fun n d => (s n).map fun q => (q.1, d) with hf
  have hfm : ∀ n, Measurable (f n) := by
    intro n
    show Measurable fun d : DBead γ 1 => (s n).map fun q => (q.1, d)
    cases s n with
    | none => exact measurable_const
    | some q => exact measurable_entry γ q.1
  have he : ∀ n, entryKer γ (s n) = (μ n).map (f n) := by
    intro n
    simp only [hμ, hf]
    cases s n with
    | none =>
      show Measure.dirac none = (beadKer γ default).map fun _ => (none : Option (ℝ × DBead γ 1))
      rw [Measure.map_const, measure_univ, one_smul]
    | some q => rfl
  have h1 : (Measure.infinitePi fun n => entryKer γ (s n)) =
      (Measure.infinitePi μ).map fun d n => f n (d n) := by
    rw [Measure.infinitePi_map_pi μ hfm]
    exact congrArg _ (funext he)
  have h2 : (fun d : ℕ → DBead γ 1 => fun n => f n (d n)) =
      fillIn s ∘ fun d (n : {n // (s n).isSome}) => d n.1 := by
    funext d n
    simp only [hf, Function.comp_apply, fillIn]
    split_ifs with h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
      simp [hq]
    · rw [Option.not_isSome_iff_eq_none.1 h]
      rfl
  have hr : Measurable fun d : ℕ → DBead γ 1 => fun n : {n // (s n).isSome} => d n.1 :=
    measurable_pi_iff.2 fun n => measurable_pi_apply _
  have h3 : (Measure.infinitePi μ).map (fun d (n : {n // (s n).isSome}) => d n.1) =
      Measure.infinitePi fun n : {n // (s n).isSome} => μ n.1 :=
    Measure.infinitePi_map_restrict' (μ := μ) (I := {n | (s n).isSome})
  have h4 : (fun n : {n // (s n).isSome} => μ n.1) = fun n => beadKer γ ((s n.1).get n.2).2 := by
    funext n
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 n.2
    simp [hμ, hq]
  unfold rawKer
  rw [h1, h2, ← Measure.map_map (measurable_fillIn s) hr, h3, h4,
    Measure.map_map Chain.measurable_mk (measurable_fillIn s)]
  rfl

theorem rawKer_congr {γ : ℝ} {s s' : RawChain (Bead γ)} (h : SameChain s s') : rawKer γ s = rawKer γ s' := by
  obtain ⟨e, h1, h2⟩ := h
  rw [rawKer_eq, rawKer_eq]
  set ν : {n // (s' n).isSome} → Measure (DBead γ 1) := fun n => beadKer γ ((s' n.1).get n.2).2 with hν
  have : ∀ n, IsProbabilityMeasure (ν n) := fun n => isProb_beadKer γ _
  have h3 : (fun n : {n // (s n).isSome} => beadKer γ ((s n.1).get n.2).2) = fun n => ν (e n) := by
    funext n
    simp only [hν]
    rw [h1 n]
  have h4 := Measure.infinitePi_map_piCongrLeft (X := fun _ : {n // (s' n).isSome} => DBead γ 1) ν e
  have hm' : Measurable fun δ : {n // (s' n).isSome} → DBead γ 1 => Chain.mk (fillIn s' δ) :=
    Chain.measurable_mk.comp (measurable_fillIn s')
  rw [h3, ← h4, Measure.map_map hm' (MeasurableEquiv.measurable _)]
  refine congrArg (fun f => Measure.map f _) (funext fun δ => Quotient.sound ?_)
  set δ' := MeasurableEquiv.piCongrLeft (fun _ : {n // (s' n).isSome} => DBead γ 1) e δ with hδ'
  have hR : ∀ n, (fillIn s δ n).isSome = (s n).isSome := by
    intro n
    unfold fillIn
    split_ifs with h
    · simp [h]
    · simpa using h
  have hR' : ∀ n, (fillIn s' δ' n).isSome = (s' n).isSome := by
    intro n
    unfold fillIn
    split_ifs with h
    · simp [h]
    · simpa using h
  set E : {n // (fillIn s δ n).isSome} ≃ {n // (fillIn s' δ' n).isSome} :=
    (Equiv.subtypeEquivRight fun n => by rw [hR]).trans
      (e.trans (Equiv.subtypeEquivRight fun n => by rw [hR'])) with hE
  have g1 : ∀ n : {n // (fillIn s δ n).isSome}, ∃ m : {n // (s n).isSome}, m.1 = n.1 ∧ (E n).1 = (e m).1 ∧
      (fillIn s δ n.1).get n.2 = (((s m.1).get m.2).1, δ m) ∧
      (fillIn s' δ' (E n).1).get (E n).2 = (((s' (e m).1).get (e m).2).1, δ m) := by
    intro n
    have hm : (s n.1).isSome := (hR n.1) ▸ n.2
    refine ⟨⟨n.1, hm⟩, rfl, rfl, ?_, ?_⟩
    · simp [fillIn, hm]
    · have hv : (E n).1 = (e ⟨n.1, hm⟩).1 := rfl
      have hs : (s' (e ⟨n.1, hm⟩).1).isSome := (e ⟨n.1, hm⟩).2
      have hd : δ' (e ⟨n.1, hm⟩) = δ ⟨n.1, hm⟩ := by
        rw [hδ']
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : {n // (s' n).isSome} => DBead γ 1) e δ _
      have : (fillIn s' δ' (e ⟨n.1, hm⟩).1) = some (((s' (e ⟨n.1, hm⟩).1).get hs).1, δ ⟨n.1, hm⟩) := by
        rw [← hd]
        exact dif_pos hs
      simp only [hv, this, Option.get_some]
  refine ⟨E, fun n => ?_, fun n m => ?_⟩
  · obtain ⟨k, -, -, a, b⟩ := g1 n
    rw [a, b]
  · obtain ⟨k, -, -, a, b⟩ := g1 n
    obtain ⟨l, -, -, c, d⟩ := g1 m
    rw [a, b, c, d]
    exact h2 k l

/-- The law of the decorated chain over a chain of surfaces. -/
def chainKer (γ : ℝ) : Chain (Bead γ) → Measure (Chain (DBead γ 1)) :=
  Quotient.lift (s := chainSetoid (Bead γ)) (rawKer γ) fun _ _ h => rawKer_congr h

theorem measurable_chainKer {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) :
    Measurable (chainKer γ) := by
  intro t ht
  exact measurable_rawKer h36 ht

instance isProb_chainKer (γ : ℝ) (d : Chain (Bead γ)) : IsProbabilityMeasure (chainKer γ d) := by
  induction d using Quotient.inductionOn with
  | h s =>
    show IsProbabilityMeasure ((Measure.infinitePi fun n => entryKer γ (s n)).map Chain.mk)
    infer_instance

/-- **Decorating a chain with independent fillings** has a law which depends on the chain of surfaces only. -/
theorem map_beads_attach {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2))))
    (c : RawChain HField) :
    (Measure.infinitePi fun _ : ℕ => fillLaw γ).map (fun b => beads γ (attach (c, b))) =
      chainKer γ (plainBeads γ c) := by
  show _ = rawKer γ (c.map (Bead.of γ))
  set f : ℕ → (Fin 1 → Curve) → Option (ℝ × DBead γ 1) :=
    fun n w => (c n).map fun q => (q.1, DBead.mk γ (n := 1) (q.2, w)) with hf
  have hfm : ∀ n, Measurable (f n) := by
    intro n
    show Measurable fun w : Fin 1 → Curve => (c n).map fun q => (q.1, DBead.mk γ (n := 1) (q.2, w))
    cases c n with
    | none => exact measurable_const
    | some q => exact (measurable_entry γ q.1).comp (measurable_bead γ q.2)
  have he : ∀ n, entryKer γ ((c.map (Bead.of γ)) n) = (fillLaw γ).map (f n) := by
    intro n
    simp only [hf, RawChain.map]
    cases c n with
    | none =>
      show Measure.dirac none = (fillLaw γ).map fun _ => (none : Option (ℝ × DBead γ 1))
      rw [Measure.map_const, measure_univ, one_smul]
    | some q =>
      show (beadKer γ (Bead.of γ q.2)).map (fun d => some (q.1, d)) =
        (fillLaw γ).map fun w => some (q.1, DBead.mk γ (n := 1) (q.2, w))
      unfold Bead.of
      rw [beadKer_mk h36, Measure.map_map (measurable_entry γ q.1) (measurable_bead γ q.2)]
      rfl
  have h1 : (Measure.infinitePi fun n => entryKer γ ((c.map (Bead.of γ)) n)) =
      (Measure.infinitePi fun _ : ℕ => fillLaw γ).map fun b n => f n (b n) := by
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => fillLaw γ) hfm]
    exact congrArg _ (funext he)
  have h2 : Measurable fun (b : ℕ → Fin 1 → Curve) n => f n (b n) :=
    measurable_pi_iff.2 fun n => (hfm n).comp (measurable_pi_apply n)
  unfold rawKer
  rw [h1, Measure.map_map Chain.measurable_mk h2]
  refine congrArg (fun g => Measure.map g _) (funext fun b => ?_)
  show Chain.mk ((attach (c, b)).map (DBead.mk γ)) = Chain.mk fun n => f n (b n)
  refine congrArg Chain.mk (funext fun n => ?_)
  show ((c n).map fun q => (q.1, q.2, b n)).map (fun p => (p.1, DBead.mk γ p.2)) = f n (b n)
  rw [Option.map_map]
  rfl

/-! ### The law of a decorated pair -/

theorem map_prod_eq_bind {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {F : α × β → δ} (hF : Measurable F) :
    (μ.prod ν).map F = μ.bind fun a => ν.map fun b => F (a, b) := by
  have hm : Measurable fun a => ν.map fun b => F (a, b) := by
    have e : (fun a => ν.map fun b => F (a, b)) = fun a => (ν.map (Prod.mk a)).map F := by
      funext a
      rw [Measure.map_map hF measurable_prodMk_left]
      rfl
    rw [e]
    exact (Measure.measurable_map F hF).comp Measurable.map_prodMk_left
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.bind_apply hs hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply (f := fun b => F (a, b)) (hF.comp measurable_prodMk_left) hs]
  rfl

theorem bind_map_comp {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {κ : β → Measure δ} (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind fun a => κ (f a) := by
  have hκf : Measurable fun a => κ (f a) := hκ.comp hf
  ext s hs
  have hκs : Measurable fun b => κ b s := (Measure.measurable_coe hs).comp hκ
  rw [Measure.bind_apply hs hκ.aemeasurable, Measure.bind_apply hs hκf.aemeasurable, lintegral_map hκs hf]

theorem isProb_bind_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] {κ : α → Measure β} (hκ : Measurable κ) [∀ a, IsProbabilityMeasure (κ a)] :
    IsProbabilityMeasure (μ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp

theorem measurable_prod_kernels {α β γ₁ γ₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] {κ : α → Measure γ₁} {η : β → Measure γ₂} (hκ : Measurable κ)
    (hη : Measurable η) [∀ a, IsProbabilityMeasure (κ a)] [∀ b, IsProbabilityMeasure (η b)] :
    Measurable fun d : α × β => (κ d.1).prod (η d.2) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp_rw [Measure.prod_prod]
  exact ((Measure.measurable_coe hs).comp (hκ.comp measurable_fst)).mul
    ((Measure.measurable_coe ht).comp (hη.comp measurable_snd))

theorem prod_bind_bind {α β γ₁ γ₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {κ : α → Measure γ₁} {η : β → Measure γ₂} (hκ : Measurable κ) (hη : Measurable η)
    [∀ a, IsProbabilityMeasure (κ a)] [∀ b, IsProbabilityMeasure (η b)] :
    (μ.bind κ).prod (ν.bind η) = (μ.prod ν).bind fun d => (κ d.1).prod (η d.2) := by
  have := isProb_bind_of μ hκ
  have := isProb_bind_of ν hη
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.bind_apply (hs.prod ht) (measurable_prod_kernels hκ hη).aemeasurable,
    Measure.bind_apply hs hκ.aemeasurable, Measure.bind_apply ht hη.aemeasurable]
  simp_rw [Measure.prod_prod]
  exact lintegral_prod_mul ((Measure.measurable_coe hs).comp hκ).aemeasurable
    ((Measure.measurable_coe ht).comp hη).aemeasurable

instance : Countable Side :=
  Function.Surjective.countable (f := fun b : Bool => if b then Side.left else Side.right)
    (fun e => by cases e; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])

/-- The fillings of the two sides are two independent sequences. -/
theorem infinitePi_sides {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : Side × ℕ => ν).map
        (fun b => (fun n => b (Side.left, n), fun n => b (Side.right, n))) =
      (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  set N := Measure.infinitePi fun _ : ℕ => ν with hN
  have h1 : (Measure.infinitePi fun _ : Side × ℕ => ν).map (fun b e n => b (e, n)) =
      Measure.infinitePi fun _ : Side => N :=
    Measure.infinitePi_map_curry (fun (_ : Side) (_ : ℕ) => ν)
  have hne : Side.left ≠ Side.right := by intro h; cases h
  have h2 : IndepFun (fun ω : Side → ℕ → Y => ω Side.left) (fun ω => ω Side.right)
      (Measure.infinitePi fun _ : Side => N) :=
    (iIndepFun_infinitePi (P := fun _ : Side => N) (X := fun _ x => x) fun _ => measurable_id).indepFun hne
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply Side.left).aemeasurable
    (measurable_pi_apply Side.right).aemeasurable).1 h2
  rw [Measure.infinitePi_map_eval (fun _ : Side => N), Measure.infinitePi_map_eval (fun _ : Side => N)] at h3
  have hc : Measurable fun (b : Side × ℕ → Y) e n => b (e, n) :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun n => measurable_pi_apply _
  have hp : Measurable fun ω : Side → ℕ → Y => (ω Side.left, ω Side.right) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [← h3, ← h1, Measure.map_map hp hc]
  rfl

theorem measurable_beads_attach (γ : ℝ) :
    Measurable fun p : RawChain HField × (ℕ → Fin 1 → Curve) => beads γ (attach p) :=
  (measurable_beads γ 1).comp
    (MoT.Pf.S19_N19_2.measurable_attach (w := Prod.fst) (u := Prod.snd) measurable_fst measurable_snd)

/-- The law of a half as an average over the wedge of surfaces. -/
theorem halfLaw_eq {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) :
    halfLaw γ = (wedge γ (2 - γ ^ 2 / 2)).bind (chainKer γ) := by
  have ha : Measurable (attach (U := hWin) (n := 1)) :=
    MoT.Pf.S19_N19_2.measurable_attach (w := Prod.fst) (u := Prod.snd) measurable_fst measurable_snd
  unfold halfLaw rawDecorated wedge
  rw [asProb_eq (fillLaw γ), Measure.map_map (measurable_beads γ 1) ha,
    map_prod_eq_bind (F := beads γ ∘ attach) _ _ (measurable_beads_attach γ),
    bind_map_comp _ (measurable_plainBeads γ) (measurable_chainKer h36)]
  exact congrArg _ (funext fun c => map_beads_attach h36 c)

/-- **Two chains of surfaces with the law of two independent wedges, decorated by independent fillings, are two
independent halves.** -/
theorem map_pair_eq {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2))))
    (lam : Measure (RawChain HField × RawChain HField)) [IsProbabilityMeasure lam]
    (hlam : lam.map (fun c => (plainBeads γ c.1, plainBeads γ c.2)) =
      (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2))) :
    (lam.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (beads γ (attach (q.1.1, fun n => q.2 (Side.left, n))),
          beads γ (attach (q.1.2, fun n => q.2 (Side.right, n))))) =
      (halfLaw γ).prod (halfLaw γ) := by
  set N := Measure.infinitePi fun _ : ℕ => fillLaw γ with hN
  have hb := measurable_beads_attach γ
  have hF : Measurable fun q : (RawChain HField × RawChain HField) × (Side × ℕ → Fin 1 → Curve) =>
      (beads γ (attach (q.1.1, fun n => q.2 (Side.left, n))),
        beads γ (attach (q.1.2, fun n => q.2 (Side.right, n)))) := by
    refine Measurable.prodMk (hb.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_))
      (hb.comp (Measurable.prodMk (measurable_snd.comp measurable_fst) ?_))
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
  have h1 : ∀ c : RawChain HField × RawChain HField,
      (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ).map
          (fun b => (beads γ (attach (c.1, fun n => b (Side.left, n))),
            beads γ (attach (c.2, fun n => b (Side.right, n))))) =
        (chainKer γ (plainBeads γ c.1)).prod (chainKer γ (plainBeads γ c.2)) := by
    intro c
    have m1 : Measurable fun b : ℕ → Fin 1 → Curve => beads γ (attach (c.1, b)) :=
      hb.comp measurable_prodMk_left
    have m2 : Measurable fun b : ℕ → Fin 1 → Curve => beads γ (attach (c.2, b)) :=
      hb.comp measurable_prodMk_left
    have m3 : Measurable fun b : Side × ℕ → Fin 1 → Curve =>
        (fun n => b (Side.left, n), fun n => b (Side.right, n)) :=
      (measurable_pi_iff.2 fun n => measurable_pi_apply _).prodMk
        (measurable_pi_iff.2 fun n => measurable_pi_apply _)
    rw [← map_beads_attach h36 c.1, ← map_beads_attach h36 c.2, Measure.map_prod_map _ _ m1 m2,
      ← infinitePi_sides (fillLaw γ), Measure.map_map (m1.prodMap m2) m3]
    rfl
  have hk : Measurable fun d : Chain (Bead γ) × Chain (Bead γ) => (chainKer γ d.1).prod (chainKer γ d.2) :=
    measurable_prod_kernels (measurable_chainKer h36) (measurable_chainKer h36)
  have hp : Measurable fun c : RawChain HField × RawChain HField => (plainBeads γ c.1, plainBeads γ c.2) :=
    ((measurable_plainBeads γ).comp measurable_fst).prodMk ((measurable_plainBeads γ).comp measurable_snd)
  rw [map_prod_eq_bind _ _ hF, halfLaw_eq h36,
    prod_bind_bind _ _ (measurable_chainKer h36) (measurable_chainKer h36), ← hlam, bind_map_comp _ hp hk]
  exact congrArg _ (funext h1)

end MoT.Pf.S19_N19_3
