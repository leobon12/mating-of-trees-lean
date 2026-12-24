import MoT.S32LMF
import MoT.S32LME

/-!
# 32.L6a, part G: the marks attached to the process of records without marks

The core of 32.L6a, for a path `X` and a clock `m` which are measurable for the information `𝓗` and good at every sample point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

/-! ## Small facts -/

theorem map_ind {Ω S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {φ : S → T} (hφ : Measurable φ) (E : ℕ → Set Ω) (g : ℕ → Ω → S) (ω : Ω) :
    (Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (g i ω)) ω).map φ =
      Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (φ (g i ω))) ω := by
  ext A hA
  rw [Measure.map_apply hφ hA, Measure.sum_apply _ (hφ hA), Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  by_cases hi : ω ∈ E i
  · rw [indicator_of_mem hi, indicator_of_mem hi, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hφ hA)]
    rfl
  · rw [indicator_of_notMem hi, indicator_of_notMem hi]
    rfl

theorem isPoisson_congr {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N N' : Ω → Measure S} {M : Measure S}
    (h : IsPoisson N M P) (he : ∀ᵐ ω ∂P, N ω = N' ω) : IsPoisson N' M P where
  law A hA hM := (h.law A hA hM).congr (by filter_upwards [he] with ω hω; rw [hω])
  indep n A hA hM hd := (h.indep n A hA hM hd).congr fun i => by filter_upwards [he] with ω hω; rw [hω]

section Spare
variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ} {m : ℝ≥0 → Ω → ℝ≥0} {F : Ω → Set ℝ≥0}

/-- The inner slots of the first gap in the enumeration. -/
theorem exists_spare (hX : ∀ t, Measurable (X t)) (hcX : ∀ ω, IsCadlag (path X ω)) (hm : ∀ t, Measurable (m t))
    (hc : ∀ ω, IsClock (F ω) (path m ω)) : ∃ U : ℕ → Ω → ℝ≥0, (∀ k, Measurable (U k)) ∧
      ∀ ω, (∃ i, ω ∈ Ev m i) → ∃ i, ω ∈ Ev m i ∧ ∀ k, U k ω = slot X m i (some k) ω := by
  have hex : ∀ ω, ∃ i, ω ∈ Ev m i ∨ ∀ j, ω ∉ Ev m j := fun ω => by
    by_cases h : ∃ i, ω ∈ Ev m i
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, .inr (not_exists.1 h)⟩
  have hE := measurableSet_Ev hm hc
  have hidx : Measurable fun ω => Nat.find (hex ω) := measurable_find hex fun k => by
    have : {ω | ω ∈ Ev m k ∨ ∀ j, ω ∉ Ev m j} = Ev m k ∪ ⋂ j, (Ev m j)ᶜ := by ext ω; simp
    rw [this]
    exact (hE k).union (.iInter fun j => (hE j).compl)
  refine ⟨fun k ω => slot X m (Nat.find (hex ω)) (some k) ω, fun k => ?_, fun ω h => ⟨Nat.find (hex ω), ?_, fun k => rfl⟩⟩
  · exact meas_nat (Z := fun i => slot X m i (some k)) (fun i => meas_slot hX hcX hm hc i _) hidx
  · obtain ⟨i, hi⟩ := h
    exact (Nat.find_spec (hex ω)).resolve_right fun h => h i hi

end Spare

variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
variable {Ω : Type*} {𝓗 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {m : ℝ≥0 → Ω → ℝ≥0}
  {F : Ω → Set ℝ≥0} {D : ℝ≥0 → Ω → 𝓓}

/-- What is used of a sample point. -/
structure Fine (x : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) : Prop where
  jumps : JumpPath x
  ladder : LadderPath x
  clock : IsClock (infSet x) l

omit [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] in
theorem Fine.exists_ev (hc : ∀ ω, IsClock (F ω) (path m ω)) {ω : Ω} (h : Fine (path X ω) (path m ω)) : ∃ i, ω ∈ Ev m i := by
  obtain ⟨t, -, ht⟩ := h.jumps.dense 0 1 one_pos
  obtain ⟨v, hv, -⟩ := jump_place h.jumps h.ladder h.clock ht
  obtain ⟨i, hi, -⟩ := (bij_lab hc ω).surjOn hv
  exact ⟨i, hi⟩

/-- Slots of different gaps, or different slots of one gap, are different times. -/
theorem slot_inj (hc : ∀ ω, IsClock (F ω) (path m ω)) {ω : Ω} (h : Fine (path X ω) (path m ω)) {i j : ℕ} (hi : ω ∈ Ev m i)
    (hj : ω ∈ Ev m j) {o r : Option ℕ} (e : slot X m i o ω = slot X m j r ω) : i = j ∧ o = r := by
  obtain ⟨a1, a2, -⟩ := slot_spec hi h.jumps h.ladder h.clock
  obtain ⟨b1, -⟩ := slot_spec hj h.jumps h.ladder h.clock
  have a := (a1 o).1
  have b := (b1 r).1
  rw [← e] at b
  have hij : i = j := (bij_lab hc ω).injOn hi hj (label_unique h.clock a.1.le a.2 b.1.le b.2)
  subst hij
  exact ⟨rfl, a2 e⟩

omit [StandardBorelSpace 𝓓] [IsProbabilityMeasure P] in
/-- **The conditional law of the marks** at the slots of finitely many gaps, on cylinders. -/
theorem slots_cyl (h𝓗 : 𝓗 ≤ mΩ) (hX : ∀ t, Measurable[𝓗] (X t)) (hcX : ∀ ω, IsCadlag (path X ω)) (hm : ∀ t, Measurable[𝓗] (m t))
    (hcm : ∀ ω, IsClock (F ω) (path m ω)) (hf : ∀ᵐ ω ∂P, Fine (path X ω) (path m ω))
    (hD : CondIndepMarks P 𝓗 (fun ω => {t | jump (path X ω) t < 0}) D fun t ω => K (-jump (path X ω) t))
    (I : Finset ℕ) {G : Set Ω} (hG : MeasurableSet[𝓗] G) (hGE : ∀ i ∈ I, G ⊆ Ev m i) (n : ℕ → ℕ) (t : ℕ → Option ℕ → Set 𝓓)
    (ht : ∀ i o, MeasurableSet (t i o)) :
    P (G ∩ {ω | ∀ i ∈ I, (D (slot X m i none ω) ω, fun k => D (slot X m i (some k) ω) ω) ∈ cyl (n i) (t i)}) =
      ∫⁻ ω in G, ∏ i ∈ I, mk K (rec0 X m i ω) (cyl (n i) (t i)) ∂P := by
  obtain ⟨U, hU, hU'⟩ := @exists_spare Ω 𝓗 X m F hX hcX hm hcm
  have hUs : ∀ᵐ ω ∂P, ∃ i, ω ∈ Ev m i ∧ ∀ k, U k ω = slot X m i (some k) ω := by
    filter_upwards [hf] with ω h using hU' ω (h.exists_ev hcm)
  have key := marks_on h𝓗 hD hU
    (by
      filter_upwards [hf, hUs] with ω h ⟨i, hi, e⟩ k
      rw [e k]
      exact ((slot_spec hi h.jumps h.ladder h.clock).1 _).2)
    (by
      filter_upwards [hf, hUs] with ω h ⟨i, hi, e⟩ k l hkl
      have e' : U k ω = U l ω := hkl
      rw [e k, e l] at e'
      exact Option.some.inj (slot_inj hcm h hi hi e').2)
    (σ := Σ i : I, Option (Fin (n i))) (V := fun s => slot X m s.1 (s.2.map Fin.val))
    (fun s => @meas_slot Ω 𝓗 X m F hX hcX hm hcm _ _) hG
    (by
      filter_upwards [hf] with ω h hω s
      exact ((slot_spec (hGE _ s.1.2 hω) h.jumps h.ladder h.clock).1 _).2)
    (by
      filter_upwards [hf] with ω h hω
      rintro ⟨⟨i, hi⟩, o⟩ ⟨⟨j, hj⟩, r⟩ e
      obtain ⟨e1, e2⟩ := slot_inj hcm h (hGE _ hi hω) (hGE _ hj hω) e
      subst e1
      have e3 : o = r := Option.map_injective Fin.val_injective e2
      subst e3
      rfl)
    (A := fun s => t s.1 (s.2.map Fin.val)) fun s => ht _ _
  have e1 : {ω | ∀ i ∈ I, (D (slot X m i none ω) ω, fun k => D (slot X m i (some k) ω) ω) ∈ cyl (n i) (t i)} =
      {ω | ∀ s : Σ i : I, Option (Fin (n i)), D (slot X m s.1 (s.2.map Fin.val) ω) ω ∈ t s.1 (s.2.map Fin.val)} := by
    ext ω
    constructor
    · rintro h ⟨⟨i, hi⟩, _ | k⟩
      · exact (h i hi).1
      · exact (h i hi).2 k k.2
    · exact fun h i hi => ⟨h ⟨⟨i, hi⟩, none⟩, fun k hk => h ⟨⟨i, hi⟩, some ⟨k, hk⟩⟩⟩
  rw [e1, key]
  refine setLIntegral_congr_fun_ae (h𝓗 _ hG) ?_
  filter_upwards [hf] with ω h hω
  rw [Fintype.prod_sigma]
  refine Eq.trans ?_ (Finset.prod_coe_sort I fun i => mk K (rec0 X m i ω) (cyl (n i) (t i)))
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨-, -, c1, c2⟩ := slot_spec (hGE _ i.2 hω) h.jumps h.ladder h.clock
  rw [mk_apply, mkLaw_cyl K _ _ (ht _)]
  refine Finset.prod_congr rfl fun o _ => ?_
  cases o with
  | none => exact congrArg (fun x => K x (t i none)) c1
  | some k => exact congrArg (fun x => K x (t i (some k))) (c2 k).2

/-- **Marks on the records.** -/
theorem marked (h𝓗 : 𝓗 ≤ mΩ) (hX : ∀ t, Measurable[𝓗] (X t)) (hcX : ∀ ω, IsCadlag (path X ω)) (hm : ∀ t, Measurable[𝓗] (m t))
    (hcm : ∀ ω, IsClock (F ω) (path m ω)) (hf : ∀ᵐ ω ∂P, Fine (path X ω) (path m ω))
    (hD : CondIndepMarks P 𝓗 (fun ω => {t | jump (path X ω) t < 0}) D fun t ω => K (-jump (path X ω) t))
    {M : Measure (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ))} [SigmaFinite M]
    (hM : IsPoisson (fun ω => markMeasure (gapLabels (path m ω)) (plainRec (path m ω) (path X ω))) M P) :
    IsPoisson (fun ω => markMeasure (gapLabels (path m ω)) (excRecord (path m ω) (path X ω) fun t => D t ω))
      ((M ⊗ₘ mk K).map (assoc 𝓓)) P := by
  have hE : ∀ i, MeasurableSet[𝓗] (Ev m i) := @measurableSet_Ev Ω 𝓗 m F hm hcm
  obtain ⟨U, hU, hU'⟩ := @exists_spare Ω 𝓗 X m F hX hcX hm hcm
  have hW : ∀ i o, AEMeasurable (fun ω => D (if ω ∈ Ev m i then slot X m i o ω else U 0 ω) ω) P := fun i o => by
    refine aem_mark hD (fun t ω => inferInstance)
      (@meas_cond _ _ 𝓗 _ _ (hE i) _ _ (@meas_slot Ω 𝓗 X m F hX hcX hm hcm i o) (hU 0)) ?_
    filter_upwards [hf] with ω h
    split_ifs with hi
    · exact ((slot_spec hi h.jumps h.ladder h.clock).1 _).2
    · obtain ⟨j, hj, e⟩ := hU' ω (h.exists_ev hcm)
      rw [e 0]
      exact ((slot_spec hj h.jumps h.ladder h.clock).1 _).2
  let y₀ : ℕ → Ω → 𝓓 × (ℕ → 𝓓) := fun i ω => (D (if ω ∈ Ev m i then slot X m i none ω else U 0 ω) ω,
    fun k => D (if ω ∈ Ev m i then slot X m i (some k) ω else U 0 ω) ω)
  have hy₀ : ∀ i, AEMeasurable (y₀ i) P := fun i => (hW i none).prodMk (aemeasurable_pi_iff.2 fun k => hW i (some k))
  have hye : ∀ᵐ ω ∂P, ∀ i, ω ∈ Ev m i →
      (hy₀ i).mk _ ω = (D (slot X m i none ω) ω, fun k => D (slot X m i (some k) ω) ω) := by
    filter_upwards [ae_all_iff.2 fun i => (hy₀ i).ae_eq_mk] with ω h i hi
    rw [← h i]
    show (D (if ω ∈ Ev m i then _ else _) ω, fun k => D (if ω ∈ Ev m i then _ else _) ω) = _
    simp only [hi, ↓reduceIte]
  have hx : ∀ i, Measurable[𝓗] (rec0 X m i) := @meas_rec0 Ω 𝓗 X m F hX hcX hm hcm
  have h1 : IsPoisson (fun ω => Measure.sum fun i => (Ev m i).indicator (fun ω => Measure.dirac (rec0 X m i ω)) ω) M P := by
    refine isPoisson_congr hM (.of_forall fun ω => ?_)
    exact (sum_enum (bij_lab hcm ω) (r := plainRec (path m ω) (path X ω)) fun i _ => rfl).symm
  have h2 := POIA.isPoisson_marked h𝓗 (K := mk K) hE hx (fun i => (hy₀ i).measurable_mk) h1 (by
    intro I A hA G hG hGE
    refine groups_ext generateFrom_cyl isPiSystem_cyl univ_cyl (h𝓗 _ hG) (fun i => (hy₀ i).measurable_mk)
      (L := fun i ω => mk K (rec0 X m i ω)) (fun i => (mk K).measurable.comp ((hx i).mono h𝓗 le_rfl)) I ?_ A hA
    intro A hA
    choose n t ht e using hA
    simp only [e]
    rw [← slots_cyl K h𝓗 hX hcX hm hcm hf hD I hG hGE n t ht]
    refine measure_congr ?_
    filter_upwards [hye] with ω h
    refine propext (and_congr_right fun hω => ?_)
    exact forall₂_congr fun i hi => by rw [h i (hGE i hi hω)])
  refine isPoisson_congr (POIA.isPoisson_map h2 (assoc 𝓓).measurable) ?_
  filter_upwards [hf, hye] with ω h h3
  rw [map_ind (assoc 𝓓).measurable]
  refine sum_enum (bij_lab hcm ω) fun i hi => ?_
  obtain ⟨-, -, -, c2⟩ := slot_spec hi h.jumps h.ladder h.clock
  rw [h3 i hi]
  simp only [fun k => (c2 k).1]
  rfl

end MoT.S32LM
