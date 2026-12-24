import MoT.S28C4D
import MoT.S15O1C

/-!
# Piece 28.C4, part E: from one bead to all beads (measure theory)

* `pi_pair`: sequences of pairs and pairs of sequences.
* `beads_law`: a statement for one bead, for all beads and with independent fields.
* `one_law`, `asProb_law`, `code_law`: the curves of `rawDecorated` as sequences of single curves; a double sequence as a sequence.
* `chain_law`: the chain with the curves of the frame is independent of the critical chords, filled up.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1

section measure

variable {A B X E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace E]

/-- Two independent sequences are a sequence of independent pairs. -/
theorem pi_pair (μ : Measure A) [IsProbabilityMeasure μ] (θ : Measure E) [IsProbabilityMeasure θ] :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => θ)).map (fun p i => (p.1 i, p.2 i)) =
      Measure.infinitePi fun _ : ℕ => μ.prod θ := by
  have hm : Measurable fun (p : (ℕ → A) × (ℕ → E)) (i : ℕ) => (p.1 i, p.2 i) := by fun_prop
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun m _ => ht m)]
  have h1 := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => θ)
    (Finset.measurable_restrict (X := fun _ : ℕ => A) s) (Finset.measurable_restrict (X := fun _ : ℕ => E) s)
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict] at h1
  have h2 := (measurePreserving_arrowProdEquivProdArrow A E s (fun _ => μ) fun _ => θ).symm.map_eq
  have ht' : MeasurableSet (Set.pi univ fun i : s => t i) := .univ_pi fun i => ht i
  have h3 : Measure.pi (fun _ : s => μ.prod θ) (Set.pi univ fun i : s => t i) = ∏ i ∈ s, (μ.prod θ) (t i) := by
    rw [Measure.pi_pi, ← Finset.prod_coe_sort s fun i => (μ.prod θ) (t i)]
  rw [← h3, ← h2, Measure.map_apply (MeasurableEquiv.measurable _) ht', h1,
    Measure.map_apply (by fun_prop) (MeasurableEquiv.measurable _ ht')]
  congr 1
  ext p
  simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_univ, true_imp_iff]
  exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩

/-- **From one bead to all beads**, with independent fields. -/
theorem beads_law (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure A) [IsProbabilityMeasure μ] (θ : Measure E) [IsProbabilityMeasure θ]
    (β : Measure B) [IsProbabilityMeasure β] {f : A → B} (hf : Measurable f) {F : A → E → E} (hF : Measurable fun q : A × E => F q.1 q.2)
    (h : (μ.prod θ).map (fun q => (f q.1, F q.1 q.2)) = β.prod θ) :
    ((ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).prod (Measure.infinitePi fun _ : ℕ => θ)).map
        (fun ω => ((ω.1.1, fun i => f (ω.1.2 i)), fun i => F (ω.1.2 i) (ω.2 i))) =
      (ρ.prod (Measure.infinitePi fun _ : ℕ => β)).prod (Measure.infinitePi fun _ : ℕ => θ) := by
  have m0 : Measurable fun q : A × E => (f q.1, F q.1 q.2) := (hf.comp measurable_fst).prodMk hF
  have mz : ∀ {C : Type} [MeasurableSpace C], Measurable fun (p : (ℕ → C) × (ℕ → E)) (i : ℕ) => (p.1 i, p.2 i) := by intros; fun_prop
  have mu : ∀ {C : Type} [MeasurableSpace C], Measurable fun (y : ℕ → C × E) => ((fun i => (y i).1), fun i => (y i).2) := by intros; fun_prop
  have m1 : Measurable fun (y : ℕ → A × E) (i : ℕ) => (f (y i).1, F (y i).1 (y i).2) :=
    measurable_pi_iff.2 fun i => m0.comp (measurable_pi_apply i)
  have h1 : ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => θ)).map
      (fun p => ((fun i => f (p.1 i)), fun i => F (p.1 i) (p.2 i))) =
      (Measure.infinitePi fun _ : ℕ => β).prod (Measure.infinitePi fun _ : ℕ => θ) := by
    have e1 := Measure.infinitePi_map_pi (fun _ : ℕ => μ.prod θ) (fun _ => m0)
    simp only [h] at e1
    rw [← pi_pair μ θ, ← pi_pair β θ, Measure.map_map m1 mz] at e1
    have e2 := congrArg (Measure.map fun (y : ℕ → B × E) => ((fun i => (y i).1), fun i => (y i).2)) e1
    rw [Measure.map_map mu (m1.comp mz), Measure.map_map mu mz] at e2
    have e3 : ((fun (y : ℕ → B × E) => ((fun i => (y i).1), fun i => (y i).2)) ∘ fun (p : (ℕ → B) × (ℕ → E)) (i : ℕ) => (p.1 i, p.2 i)) = id := rfl
    rw [e3, Measure.map_id] at e2
    exact e2
  have m2 : Measurable fun (p : (ℕ → A) × (ℕ → E)) => ((fun i => f (p.1 i)), fun i => F (p.1 i) (p.2 i)) := mu.comp (m1.comp mz)
  have a1 : ∀ {C : Type} [MeasurableSpace C] (c : Measure (ℕ → C)) [IsProbabilityMeasure c],
      (ρ.prod (c.prod (Measure.infinitePi fun _ : ℕ => θ))).map MeasurableEquiv.prodAssoc.symm = (ρ.prod c).prod (Measure.infinitePi fun _ : ℕ => θ) :=
    fun {C} _ c _ => (measurePreserving_prodAssoc ρ c (Measure.infinitePi fun _ : ℕ => θ)).symm.map_eq
  have h2 := Measure.map_prod_map ρ ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => θ)) measurable_id m2
  rw [h1, Measure.map_id] at h2
  have m3 : Measurable fun ω : (X × (ℕ → A)) × (ℕ → E) => ((ω.1.1, fun i => f (ω.1.2 i)), fun i => F (ω.1.2 i) (ω.2 i)) :=
    (((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => hf.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_fst)))).prodMk (measurable_pi_iff.2 fun i => hF.comp (g := fun q : A × E => F q.1 q.2)
        (f := fun ω : (X × (ℕ → A)) × (ℕ → E) => (ω.1.2 i, ω.2 i)) (by fun_prop)))
  rw [← a1 (Measure.infinitePi fun _ : ℕ => β), h2, ← a1 (Measure.infinitePi fun _ : ℕ => μ), Measure.map_map m3 (MeasurableEquiv.measurable _),
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap m2)]
  rfl

end measure

/-- One curve as a family. -/
def one1 (c : Curve) (_ : Fin 1) : Curve := c

theorem measurable_one1 : Measurable one1 := measurable_pi_iff.2 fun _ => measurable_id

theorem asProb_law (μ : Measure Curve) [IsProbabilityMeasure μ] : asProb (oneCurve μ) = μ.map one1 := by
  have : IsProbabilityMeasure (oneCurve μ) := (Measure.isProbabilityMeasure_map_iff measurable_one1.aemeasurable).2 inferInstance
  unfold asProb; rw [ite_eq_left this]; rfl

/-- Sequences of single curves. -/
theorem one_law (μ : Measure Curve) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun c i => one1 (c i)) = Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ) := by
  have : IsProbabilityMeasure (μ.map one1) := (Measure.isProbabilityMeasure_map_iff measurable_one1.aemeasurable).2 inferInstance
  simp only [asProb_law]
  exact Measure.infinitePi_map_pi (fun _ : ℕ => μ) fun _ => measurable_one1

/-- A double sequence as a sequence. -/
theorem code_law (μ : Measure Curve) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ).map (fun ζ m => one1 (ζ m.unpair.1 m.unpair.2)) =
      Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ) := by
  have h1 := Measure.infinitePi_map_curry_symm (ι := ℕ) (κ := ℕ) fun _ _ => μ
  have h2 := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => Curve) (fun _ : ℕ => μ) Nat.pairEquiv
  have m1 : Measurable fun (c : ℕ → Curve) (i : ℕ) => one1 (c i) := measurable_pi_iff.2 fun i => measurable_one1.comp (measurable_pi_apply i)
  have mc : Measurable (MeasurableEquiv.curry ℕ ℕ Curve).symm := MeasurableEquiv.measurable _
  have ml : Measurable (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Curve) Nat.pairEquiv) := MeasurableEquiv.measurable _
  have h3 : (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => μ).map
      (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Curve) Nat.pairEquiv ∘ (MeasurableEquiv.curry ℕ ℕ Curve).symm) = Measure.infinitePi fun _ : ℕ => μ := by
    rw [← Measure.map_map ml mc, h1]; exact h2
  have h4 := congrArg (Measure.map fun (c : ℕ → Curve) (i : ℕ) => one1 (c i)) h3
  rw [Measure.map_map m1 (ml.comp mc), one_law] at h4
  rw [← h4]
  congr 1
  funext ζ m
  simp only [Function.comp_apply]
  congr 1
  obtain ⟨q, rfl⟩ := Nat.pairEquiv.surjective m
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have e : (Nat.pairEquiv q).unpair = q := Nat.pairEquiv.symm_apply_apply q
  rw [e]; rfl

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

/-- A chain with one curve in each bead. -/
def chainOne (p : RawChain HField × (ℕ → Curve)) : RawChain (Dec hWin 1) := attach (p.1, fun i => one1 (p.2 i))

theorem measurable_chainOne : Measurable chainOne :=
  S15O1.measurable_attach.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i => measurable_one1.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem decorated_one (γ W : ℝ) (μ : Measure Curve) [IsProbabilityMeasure μ] :
    rawDecorated γ W (oneCurve μ) = ((rawWedge γ W).prod (Measure.infinitePi fun _ : ℕ => μ)).map chainOne := by
  have m1 : Measurable fun (c : ℕ → Curve) (i : ℕ) => one1 (c i) := measurable_pi_iff.2 fun i => measurable_one1.comp (measurable_pi_apply i)
  have h := Measure.map_prod_map (rawWedge γ W) (Measure.infinitePi fun _ : ℕ => μ) measurable_id m1
  rw [Measure.map_id, one_law] at h
  unfold rawDecorated
  rw [h, Measure.map_map S15O1.measurable_attach (measurable_id.prodMap m1)]
  rfl

/-- The sample: fields, counterflow lines, and critical chords for the empty places. -/
def sample (γ ρ₁ ρ₂ : ℝ) : Measure ((RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve)) :=
  ((rawWedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)).prod (Measure.infinitePi fun _ : ℕ => adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)).prod
    (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2)))

theorem sample_counter (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    (sample γ ρ₁ ρ₂).map (fun ω => chainOne ω.1) = counterWedge γ ρ₁ ρ₂ := by
  have := prob_line hγ h₁ h₂
  have := prob_critical hγ
  unfold sample counterWedge
  rw [decorated_one, show (fun ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve) => chainOne ω.1) = chainOne ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_chainOne measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The chain with the curves of the frame. -/
def frameChain (f : Curve → Fin n → Curve) (ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve)) : RawChain (Dec hWin n) :=
  attach (ω.1.1, fun i => f (ω.1.2 i))

/-- The critical chords, by number: the entry `m` is the piece `m.unpair.2` of the bead `m.unpair.1`. -/
def chords (T : ℕ → Set (Fin n → Curve)) (g : ℕ → (Fin n → Curve) × Curve → Curve) (f : Curve → Fin n → Curve)
    (ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve)) (m : ℕ) : Fin 1 → Curve :=
  one1 (fillC T g f (ω.1.2 m.unpair.1) (ω.2 m.unpair.1) m.unpair.2)

variable {p : ℕ → (Fin n → Curve) → Piece} {T : ℕ → Set (Fin n → Curve)}

/-- **All beads**: the chain with the curves of the frame is independent of the critical chords, filled up; these are independent critical chords. -/
theorem chain_law (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) (H : GoodL (MoT.walls i) p T) :
    ∃ g : ℕ → (Fin n → Curve) × Curve → Curve, (∀ m, Measurable (g m)) ∧
      (∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ m, f c ∈ T m → S28K1.IsCrossing (p m (f c)) c (g m (f c, c))) ∧
      Measurable (fun ω => (frameChain f ω, chords T g f ω)) ∧
      (sample γ ρ₁ ρ₂).map (fun ω => (frameChain f ω, chords T g f ω)) =
        (rawDecorated γ (∑ i, v i) (fanLaw γ v)).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2))))) := by
  have hP := prob_line hγ h₁ h₂
  have hC := prob_critical hγ
  obtain ⟨g, hg, h1, h2⟩ := bead_law hγ h₁ h₂ Fr H
  set P := adjLaw (dual (γ ^ 2)) ρ₁ ρ₂
  set μ := critical (dual (γ ^ 2))
  have mF : Measurable fun q : Curve × (ℕ → Curve) => fillC T g f q.1 q.2 := measurable_pi_iff.2 fun m =>
    Measurable.ite ((Fr.meas.comp measurable_fst) (H.meas m)) ((hg m).comp ((Fr.meas.comp measurable_fst).prodMk measurable_fst))
      ((measurable_pi_apply m).comp measurable_snd)
  rw [Fr.law] at h2
  have pf : IsProbabilityMeasure (fanLaw γ v) := by
    rw [← Fr.law]; exact (Measure.isProbabilityMeasure_map_iff Fr.meas.aemeasurable).2 inferInstance
  have h3 := beads_law (rawWedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)) P (Measure.infinitePi fun _ : ℕ => μ) (fanLaw γ v) Fr.meas mF h2
  have ma : Measurable fun ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve) =>
      ((ω.1.1, fun i => f (ω.1.2 i)), fun i => fillC T g f (ω.1.2 i) (ω.2 i)) :=
    (((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => Fr.meas.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_fst)))).prodMk (measurable_pi_iff.2 fun i => mF.comp
        (g := fun q : Curve × (ℕ → Curve) => fillC T g f q.1 q.2)
        (f := fun ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve) => (ω.1.2 i, ω.2 i))
        (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd))))
  have mc : Measurable fun (ζ : ℕ → ℕ → Curve) (m : ℕ) => one1 (ζ m.unpair.1 m.unpair.2) := measurable_pi_iff.2 fun m =>
    measurable_one1.comp ((measurable_pi_apply m.unpair.2).comp (measurable_pi_apply m.unpair.1))
  have mb := (S15O1.measurable_attach (U := hWin) (n := n)).prodMap mc
  refine ⟨g, hg, h1, mb.comp ma, ?_⟩
  have h4 := congrArg (Measure.map (Prod.map (attach (U := hWin) (n := n)) fun (ζ : ℕ → ℕ → Curve) (m : ℕ) => one1 (ζ m.unpair.1 m.unpair.2))) h3
  rw [Measure.map_map mb ma, ← Measure.map_prod_map _ _ S15O1.measurable_attach mc, code_law] at h4
  have e : asProb (fanLaw γ v) = fanLaw γ v := by unfold asProb; exact ite_eq_left pf
  unfold rawDecorated
  rw [Fr.sum, e]
  exact h4

end MoT.S28C4
