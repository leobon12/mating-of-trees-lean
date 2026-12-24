import MoT.Pf.S02_C8bd
import MoT.Pf.S02_B3c

/-!
2.C8b, fifth file: the law of the first gap longer than `u`, the scaling of the gap measure and the law of its supremum.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C8ba
  MoT.Pf.S02_C8bd
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8be

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-- The mark of the gap with label `v`. -/
abbrev mark (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) (v : ℝ≥0) : C(ℝ≥0, ℂ) × ℝ≥0 :=
  gapMark (path ℓ ω) (path (white σ ρ Z) ω) v

/-! ## The first long gap in terms of the labels -/

lemma first_iff_label {ω : Ω} (hcl : IsClock (ancFree (path Z ω)) (path ℓ ω))
    (h0 : ∀ b, ¬ IsGap (ancFree (path Z ω)) 0 b) (u : ℝ≥0) (A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) :
    First σ ρ (path Z ω) u A ↔ ∃ v ∈ gapLabels (path ℓ ω), u < (mark σ ρ Z ℓ ω v).2 ∧
      (∀ v' ∈ gapLabels (path ℓ ω), u < (mark σ ρ Z ℓ ω v').2 → v ≤ v') ∧ mark σ ρ Z ℓ ω v ∈ A := by
  have hgap := MoT.Pf.S02_B7.gap_iff hcl (MoT.Pf.S02_C4.zero_mem_ancFree (z := path Z ω))
  have hlab : ∀ v ∈ gapLabels (path ℓ ω), IsGap (ancFree (path Z ω)) (invL (path ℓ ω) v) (invR (path ℓ ω) v) ∧
      path ℓ ω (invR (path ℓ ω) v) = v := by
    intro v hv
    have e : path ℓ ω (invR (path ℓ ω) v) = v := MoT.Pf.S02_B7.clock_invR hcl v
    refine ⟨(hgap _ _).2 ?_, e⟩
    rw [e]
    exact ⟨hv, rfl, rfl⟩
  have hlt : ∀ a b a' b', IsGap (ancFree (path Z ω)) a b → IsGap (ancFree (path Z ω)) a' b' →
      path ℓ ω b < path ℓ ω b' → a < a' := by
    intro a b a' b' hg hg' h
    have hbb : b < b' := not_le.1 fun c => absurd (hcl.mono c) (not_le.2 h)
    refine not_le.1 fun c => ?_
    exact hg'.empty b ⟨lt_of_le_of_lt c hg.lt, hbb⟩ hg.right
  have hpos : ∀ a b, IsGap (ancFree (path Z ω)) a b → 0 < a := by
    intro a b hg
    refine pos_iff_ne_zero.2 fun e => h0 b ?_
    rwa [e] at hg
  constructor
  · rintro ⟨a, b, hg, -, hl, hmin, hA⟩
    obtain ⟨hv, ha, hb⟩ := (hgap a b).1 hg
    have em : mark σ ρ Z ℓ ω (path ℓ ω b) = gapPath σ ρ (path Z ω) a b := by
      show gapPath σ ρ (path Z ω) (invL (path ℓ ω) (path ℓ ω b)) (invR (path ℓ ω) (path ℓ ω b)) = _
      rw [← ha, ← hb]
    refine ⟨_, hv, by rw [em]; exact hl, fun v' hv' hl' => ?_, by rw [em]; exact hA⟩
    obtain ⟨hg', e'⟩ := hlab v' hv'
    have h1 := hmin _ _ hg' (hpos _ _ hg') hl'
    refine not_lt.1 fun c => ?_
    exact absurd (hlt _ _ _ _ hg' hg (e'.symm ▸ c)) (not_lt.2 h1)
  · rintro ⟨v, hv, hl, hmin, hA⟩
    obtain ⟨hg, e⟩ := hlab v hv
    refine ⟨_, _, hg, hpos _ _ hg, hl, fun a' b' hg' _ hl' => ?_, hA⟩
    obtain ⟨hv', ha', hb'⟩ := (hgap a' b').1 hg'
    have h2 : u < (mark σ ρ Z ℓ ω (path ℓ ω b')).2 := by
      show u < invR (path ℓ ω) (path ℓ ω b') - invL (path ℓ ω) (path ℓ ω b')
      rw [← ha', ← hb']
      exact hl'
    rcases (hmin _ hv' h2).eq_or_lt with c | c
    · rw [ha', ← c]
    · exact (hlt _ _ _ _ hg hg' (e.symm ▸ c)).le

/-! ## The first long gap as a limit of counts on a mesh -/

/-- No long gap up to the label `k d`, and one with its path in `A` in the next cell. -/
def cell (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (U A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) (d : ℝ≥0) (k : ℕ) :
    Set Ω :=
  {ω | gaps σ ρ Z ℓ ω (Ioc 0 (k * d) ×ˢ U) = 0} ∩ {ω | gaps σ ρ Z ℓ ω (Ioc (k * d) ((k + 1) * d) ×ˢ A) = 0}ᶜ

lemma gaps_ne_zero {ω : Ω} {I : Set ℝ≥0} {B : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hI : MeasurableSet I) (hB : MeasurableSet B) :
    gaps σ ρ Z ℓ ω (I ×ˢ B) ≠ 0 ↔ ∃ v ∈ gapLabels (path ℓ ω), v ∈ I ∧ mark σ ρ Z ℓ ω v ∈ B := by
  rw [gaps_apply (hI.prod hB), Ne, ENNReal.tsum_eq_zero, not_forall]
  constructor
  · rintro ⟨v, hv⟩
    have := mem_of_indicator_ne_zero hv
    exact ⟨v, v.2, this.1, this.2⟩
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    have : ((v, gapMark (path ℓ ω) (path (white σ ρ Z) ω) v) : ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) ∈ I ×ˢ B := ⟨h1, h2⟩
    rw [indicator_of_mem this]
    exact one_ne_zero

lemma finite_labels {ω : Ω} {U : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hU : MeasurableSet U) (N : ℕ)
    (hfin : gaps σ ρ Z ℓ ω (Iic (N : ℝ≥0) ×ˢ U) ≠ ⊤) :
    {v | v ∈ gapLabels (path ℓ ω) ∧ v ≤ N ∧ mark σ ρ Z ℓ ω v ∈ U}.Finite := by
  rw [gaps_apply (measurableSet_Iic.prod hU)] at hfin
  have h := ENNReal.finite_const_le_of_tsum_ne_top hfin one_ne_zero
  refine (h.image Subtype.val).subset fun v hv => ?_
  refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
  have : ((v, gapMark (path ℓ ω) (path (white σ ρ Z) ω) v) : ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) ∈ Iic (N : ℝ≥0) ×ˢ U :=
    ⟨hv.2.1, hv.2.2⟩
  show (1 : ℝ≥0∞) ≤ _
  rw [indicator_of_mem this]
  rfl

/-- The mesh of step `1/(m+1)`. -/
abbrev step (m : ℕ) : ℝ≥0 := 1 / (m + 1)

lemma exists_cell {v : ℝ≥0} (hv : 0 < v) {d : ℝ≥0} (hd : 0 < d) : ∃ k : ℕ, (k : ℝ≥0) * d < v ∧ v ≤ (k + 1) * d := by
  have h1 : 0 < ⌈v / d⌉₊ := Nat.ceil_pos.2 (div_pos hv hd)
  have e : ((⌈v / d⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = (⌈v / d⌉₊ : ℝ≥0) := by
    exact_mod_cast Nat.sub_add_cancel h1
  refine ⟨⌈v / d⌉₊ - 1, ?_, ?_⟩
  · exact (lt_div_iff₀ hd).1 (Nat.lt_ceil.1 (Nat.sub_lt h1 one_pos))
  · rw [e]
    exact (div_le_iff₀ hd).1 (Nat.le_ceil _)

lemma tendsto_step : Tendsto (fun m : ℕ => ((step m : ℝ≥0) : ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
  · have e : (fun m : ℕ => ((step m : ℝ≥0) : ℝ)) = fun m : ℕ => 1 / ((m : ℝ) + 1) := by
      funext m
      simp [step]
    rw [e]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · show (0 : ℝ) < ((step m : ℝ≥0) : ℝ)
    have : (0 : ℝ≥0) < step m := by positivity
    exact_mod_cast this

/-- The meshes converge to the event of the first long gap. -/
lemma eventually_cell {ω : Ω} {U A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hU : MeasurableSet U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hpos : ∀ v ∈ gapLabels (path ℓ ω), 0 < v) (hfin : ∀ N : ℕ, gaps σ ρ Z ℓ ω (Iic (N : ℝ≥0) ×ˢ U) ≠ ⊤) :
    ∀ᶠ m : ℕ in atTop, (ω ∈ ⋃ k, cell σ ρ Z ℓ U A (step m) k) ↔
      ∃ v ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v ∈ U ∧
        (∀ v' ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v' ∈ U → v ≤ v') ∧ mark σ ρ Z ℓ ω v ∈ A := by
  have hmem : ∀ (d : ℝ≥0) (k : ℕ), ω ∈ cell σ ρ Z ℓ U A d k ↔
      (∀ v ∈ gapLabels (path ℓ ω), v ∈ Ioc 0 (k * d) → mark σ ρ Z ℓ ω v ∉ U) ∧
        ∃ v ∈ gapLabels (path ℓ ω), v ∈ Ioc (k * d) ((k + 1) * d) ∧ mark σ ρ Z ℓ ω v ∈ A := by
    intro d k
    refine and_congr ?_ (gaps_ne_zero measurableSet_Ioc hA)
    show gaps σ ρ Z ℓ ω (Ioc 0 (k * d) ×ˢ U) = 0 ↔ _
    rw [← not_iff_not, ← Ne, gaps_ne_zero measurableSet_Ioc hU]
    simp only [not_forall, not_not, exists_prop]
  by_cases hex : ∃ v ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v ∈ U
  swap
  · refine Eventually.of_forall fun m => iff_of_false (fun h => ?_) fun ⟨v, hv, hvU, _⟩ => hex ⟨v, hv, hvU⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨-, v, hv, -, hvA⟩ := (hmem _ _).1 hk
    exact hex ⟨v, hv, hAU hvA⟩
  -- the first label of a long gap
  obtain ⟨w, hw, hwU⟩ := hex
  have hS := finite_labels hU ⌈w⌉₊ (hfin _)
  have hwS : w ∈ {v | v ∈ gapLabels (path ℓ ω) ∧ v ≤ (⌈w⌉₊ : ℝ≥0) ∧ mark σ ρ Z ℓ ω v ∈ U} :=
    ⟨hw, Nat.le_ceil _, hwU⟩
  obtain ⟨v0, hv0, hmin⟩ := hS.exists_minimalFor id _ ⟨w, hwS⟩
  have hv0min : ∀ v' ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v' ∈ U → v0 ≤ v' := by
    intro v' hv' hU'
    rcases le_total v' (⌈w⌉₊ : ℝ≥0) with h | h
    · rcases le_total v0 v' with h' | h'
      · exact h'
      · exact hmin ⟨hv', h, hU'⟩ h'
    · exact hv0.2.1.trans h
  have hv0pos := hpos v0 hv0.1
  -- no other long gap near it
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v ∈ U → v < v0 + δ → v = v0 := by
    have hT := finite_labels hU (⌈v0⌉₊ + 1) (hfin _)
    set T := {v | v ∈ gapLabels (path ℓ ω) ∧ v ≤ ((⌈v0⌉₊ + 1 : ℕ) : ℝ≥0) ∧ mark σ ρ Z ℓ ω v ∈ U} with hTdef
    have hopen : IsClosed (T \ {v0}) := (hT.subset sdiff_subset).isClosed
    have hv0n : v0 ∈ (T \ {v0})ᶜ := fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen.isOpen_compl v0 hv0n
    refine ⟨min ⟨ε, hε.le⟩ 1, lt_min (by exact_mod_cast hε) one_pos, fun v hv hvU hlt => ?_⟩
    by_contra hne
    have hge : v0 ≤ v := hv0min v hv hvU
    have hle : v ≤ ((⌈v0⌉₊ + 1 : ℕ) : ℝ≥0) := by
      refine hlt.le.trans ?_
      push_cast
      exact add_le_add (Nat.le_ceil _) (min_le_right _ _)
    refine hball (a := v) ?_ ⟨⟨hv, hle, hvU⟩, hne⟩
    have h1 : (v : ℝ) < v0 + ε := by
      have : v < v0 + ⟨ε, hε.le⟩ := hlt.trans_le (add_le_add le_rfl (min_le_left _ _))
      exact_mod_cast this
    have h2 : (v0 : ℝ) ≤ v := by exact_mod_cast hge
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hstep : ∀ᶠ m : ℕ in atTop, step m < δ := by
    have h := (tendsto_nhdsWithin_iff.1 tendsto_step).1
    have := h.eventually (eventually_lt_nhds (show (0 : ℝ) < δ by exact_mod_cast hδ))
    exact this.mono fun m hm => by exact_mod_cast hm
  filter_upwards [hstep] with m hm
  have hd : 0 < step m := by positivity
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hno, v, hv, hvI, hvA⟩ := (hmem _ _).1 hk
    have h1 : v0 ≤ v := hv0min v hv (hAU hvA)
    have h2 : (k : ℝ≥0) * step m < v0 := not_le.1 fun c => hno v0 hv0.1 ⟨hv0pos, c⟩ hv0.2.2
    have h3 : v < v0 + δ := by
      refine hvI.2.trans_lt ?_
      rw [add_mul, one_mul]
      exact add_lt_add h2 hm
    have he := hsep v hv (hAU hvA) h3
    exact ⟨v0, hv0.1, hv0.2.2, hv0min, he ▸ hvA⟩
  · rintro ⟨v, hv, hvU, hvmin, hvA⟩
    have he : v = v0 := le_antisymm (hvmin v0 hv0.1 hv0.2.2) (hv0min v hv hvU)
    subst he
    obtain ⟨k, h1, h2⟩ := exists_cell hv0pos hd
    refine ⟨k, (hmem _ _).2 ⟨fun v' hv' hI hU' => ?_, v, hv, ⟨h1, h2⟩, hvA⟩⟩
    exact absurd (hI.2.trans_lt h1) (not_lt.2 (hv0min v' hv' hU'))

/-! ## The law of the first long gap -/

lemma mass_cell (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (s t : ℝ≥0) (B : Set (C(ℝ≥0, ℂ) × ℝ≥0)) :
    (leb.prod n) (Ioc s t ×ˢ B) = ((t - s : ℝ≥0) : ℝ≥0∞) * n B := by
  have := h.sfinite
  rw [Measure.prod_prod, MoT.Pf.S02_B3.leb_Ioc]

lemma prob_empty (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {E : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0))} (hE : MeasurableSet E)
    (hfin : (leb.prod n) E ≠ ⊤) :
    NullMeasurableSet {ω | gaps σ ρ Z ℓ ω E = 0} P ∧
      P {ω | gaps σ ρ Z ℓ ω E = 0} = ENNReal.ofReal (Real.exp (-((leb.prod n) E).toReal)) := by
  have hlaw := h.poisson.law E hE hfin
  have hm : AEMeasurable (fun ω => gaps σ ρ Z ℓ ω E) P := hlaw.aemeasurable
  refine ⟨hm.nullMeasurable (measurableSet_singleton 0), ?_⟩
  have h1 : P {ω | gaps σ ρ Z ℓ ω E = 0} = P.map (fun ω => gaps σ ρ Z ℓ ω E) {0} :=
    (Measure.map_apply_of_aemeasurable hm (measurableSet_singleton 0)).symm
  have h2 : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {0} = {0} := by
    ext k
    simp
  rw [h1, show P.map (fun ω => gaps σ ρ Z ℓ ω E) = _ from hlaw.map_eq,
    Measure.map_apply measurable_from_top (measurableSet_singleton 0), h2, poissonMeasure_singleton]
  congr 1
  simp [ENNReal.toReal]

lemma ae_count_ne_top (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {E : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0))} (hE : MeasurableSet E)
    (hfin : (leb.prod n) E ≠ ⊤) : ∀ᵐ ω ∂P, gaps σ ρ Z ℓ ω E ≠ ⊤ := by
  have hlaw := h.poisson.law E hE hfin
  have hm : AEMeasurable (fun ω => gaps σ ρ Z ℓ ω E) P := hlaw.aemeasurable
  refine ae_iff.2 ?_
  have h1 : P {ω | ¬ gaps σ ρ Z ℓ ω E ≠ ⊤} = P.map (fun ω => gaps σ ρ Z ℓ ω E) {⊤} := by
    rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _)]
    congr 1
    ext ω
    simp
  have h2 : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {⊤} = ∅ := by
    ext k
    simp
  rw [h1, show P.map (fun ω => gaps σ ρ Z ℓ ω E) = _ from hlaw.map_eq,
    Measure.map_apply measurable_from_top (measurableSet_singleton _), h2, measure_empty]

lemma prob_cell (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {U A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hU : MeasurableSet U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) (hfin : n U ≠ ⊤) (d : ℝ≥0) (k : ℕ) :
    NullMeasurableSet (cell σ ρ Z ℓ U A d k) P ∧ P (cell σ ρ Z ℓ U A d k) =
      ENNReal.ofReal (Real.exp (-((d : ℝ) * (n U).toReal)) ^ k * (1 - Real.exp (-((d : ℝ) * (n A).toReal)))) := by
  set E1 : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) := Ioc 0 (k * d) ×ˢ U with hE1
  set E2 : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) := Ioc (k * d) ((k + 1) * d) ×ˢ A with hE2
  have m1 : MeasurableSet E1 := measurableSet_Ioc.prod hU
  have m2 : MeasurableSet E2 := measurableSet_Ioc.prod hA
  have hfinA : n A ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hAU)
  have M1 : (leb.prod n) E1 = ((k * d : ℝ≥0) : ℝ≥0∞) * n U := by
    rw [hE1, mass_cell h, tsub_zero]
  have M2 : (leb.prod n) E2 = (d : ℝ≥0∞) * n A := by
    rw [hE2, mass_cell h, add_mul, one_mul, add_tsub_cancel_left]
  have f1 : (leb.prod n) E1 ≠ ⊤ := M1 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  have f2 : (leb.prod n) E2 ≠ ⊤ := M2 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top hfinA
  obtain ⟨n1, p1⟩ := prob_empty h m1 f1
  obtain ⟨n2, p2⟩ := prob_empty h m2 f2
  refine ⟨n1.inter n2.compl, ?_⟩
  have hdisj : Disjoint E1 E2 :=
    Disjoint.set_prod_left (Ioc_disjoint_Ioc_of_le le_rfl) _ _
  have hind := h.poisson.indep 2 ![E1, E2] (Fin.forall_fin_two.2 ⟨m1, m2⟩) (Fin.forall_fin_two.2 ⟨f1, f2⟩) (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij)
  have hI := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).measure_inter_preimage_eq_mul {0} {0}ᶜ
    (measurableSet_singleton 0) (measurableSet_singleton 0).compl
  have hI' : P ({ω | gaps σ ρ Z ℓ ω E1 = 0} ∩ {ω | gaps σ ρ Z ℓ ω E2 = 0}ᶜ) =
      P {ω | gaps σ ρ Z ℓ ω E1 = 0} * P {ω | gaps σ ρ Z ℓ ω E2 = 0}ᶜ := hI
  show P ({ω | gaps σ ρ Z ℓ ω E1 = 0} ∩ {ω | gaps σ ρ Z ℓ ω E2 = 0}ᶜ) = _
  rw [hI', prob_compl_eq_one_sub₀ n2, p1, p2, M1, M2, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 2
  · rw [← Real.exp_nat_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast]
    congr 1
    ring
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

lemma prob_mesh (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {U A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hU : MeasurableSet U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) (hfin : n U ≠ ⊤) (h0 : n U ≠ 0) {d : ℝ≥0} (hd : 0 < d) :
    NullMeasurableSet (⋃ k, cell σ ρ Z ℓ U A d k) P ∧ P (⋃ k, cell σ ρ Z ℓ U A d k) =
      ENNReal.ofReal ((1 - Real.exp (-((d : ℝ) * (n A).toReal))) / (1 - Real.exp (-((d : ℝ) * (n U).toReal)))) := by
  have hc := fun k => prob_cell h hU hA hAU hfin d k
  refine ⟨.iUnion fun k => (hc k).1, ?_⟩
  have hsub : ∀ k k' : ℕ, k < k' → Disjoint (cell σ ρ Z ℓ U A d k) (cell σ ρ Z ℓ U A d k') := by
    intro k k' hkk
    refine Set.disjoint_left.2 fun ω h1 h2 => h1.2 ?_
    have h3 : gaps σ ρ Z ℓ ω (Ioc 0 (k' * d) ×ˢ U) = 0 := h2.1
    refine measure_mono_null (Set.prod_mono (Ioc_subset_Ioc zero_le ?_) hAU) h3
    exact mul_le_mul (by exact_mod_cast hkk) le_rfl zero_le zero_le
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) (cell σ ρ Z ℓ U A d)) := by
    intro k k' hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hsub k k' h').aedisjoint
    · exact (hsub k' k h').symm.aedisjoint
  have lpos : 0 < (n U).toReal := ENNReal.toReal_pos h0 hfin
  set q := Real.exp (-((d : ℝ) * (n U).toReal)) with hq
  set c := 1 - Real.exp (-((d : ℝ) * (n A).toReal)) with hc'
  have q0 : 0 ≤ q := Real.exp_nonneg _
  have q1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (by exact_mod_cast hd) lpos
  have c0 : 0 ≤ c := by
    rw [hc', sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [measure_iUnion₀ hdisj fun k => (hc k).1, tsum_congr fun k => (hc k).2,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pow_nonneg q0 k) c0)
      ((summable_geometric_of_lt_one q0 q1).mul_right c),
    tsum_mul_right, tsum_geometric_of_lt_one q0 q1, inv_mul_eq_div]

lemma tendsto_slope_exp (a : ℝ) :
    Tendsto (fun d : ℝ => d⁻¹ * (1 - Real.exp (-(d * a)))) (𝓝[>] 0) (𝓝 a) := by
  have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(x * a))) a 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -(x * a)) (-a) 0 := by
      have h2 : HasDerivAt (fun x : ℝ => x * -a) (-a) 0 := hasDerivAt_mul_const (-a)
      simpa only [mul_neg] using h2
    simpa using h1.exp.const_sub 1
  refine h.tendsto_slope_zero_right.congr fun d => ?_
  simp

lemma long_pos (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) : n {q | u < q.2} ≠ 0 := by
  have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2} = {q | (u : ℝ) < q.2} := by
    ext q; exact NNReal.coe_lt_coe.symm
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  rw [e, h.tail u hu', Ne, ENNReal.ofReal_eq_zero, not_le]
  have : 0 < 1 - β := by linarith [h.index.2]
  exact div_pos (Real.rpow_pos_of_pos hu' _) (Real.Gamma_pos_of_pos this)

/-- **The first gap longer than `u` has the law `n` conditioned to live longer than `u`.** -/
lemma prob_first (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) {A : Set (C(ℝ≥0, ℂ) × ℝ≥0)}
    (hA : MeasurableSet A) (hAU : A ⊆ {q | u < q.2}) :
    P {ω | First σ ρ (path Z ω) u A} = n A / n {q | u < q.2} := by
  set U : Set (C(ℝ≥0, ℂ) × ℝ≥0) := {q | u < q.2} with hUdef
  have hU : MeasurableSet U := measurable_snd measurableSet_Ioi
  have hfin : n U ≠ ⊤ := finite_long h hu
  have h0 : n U ≠ 0 := long_pos h hu
  have hfinA : n A ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hAU)
  set F : Set Ω := {ω | ∃ v ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v ∈ U ∧
    (∀ v' ∈ gapLabels (path ℓ ω), mark σ ρ Z ℓ ω v' ∈ U → v ≤ v') ∧ mark σ ρ Z ℓ ω v ∈ A} with hF
  have hgood : ∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω) ∧ (∀ b, ¬ IsGap (ancFree (path Z ω)) 0 b) ∧
      ∀ N : ℕ, gaps σ ρ Z ℓ ω (Iic (N : ℝ≥0) ×ˢ U) ≠ ⊤ := by
    have hc : ∀ᵐ ω ∂P, ∀ N : ℕ, gaps σ ρ Z ℓ ω (Iic (N : ℝ≥0) ×ˢ U) ≠ ⊤ := by
      refine ae_all_iff.2 fun N => ae_count_ne_top h (measurableSet_Iic.prod hU) ?_
      have := h.sfinite
      rw [Measure.prod_prod, MoT.Pf.S02_B3.leb_Iic]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
    filter_upwards [h.localTime.clock, MoT.Pf.S02_C4.ae_no_gap_zero h.sigma_pos h.bm, hc] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have e1 : P {ω | First σ ρ (path Z ω) u A} = P F := by
    refine measure_congr ?_
    filter_upwards [hgood] with ω hω
    refine propext ?_
    exact first_iff_label hω.1 hω.2.1 u A
  have hcell : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, (ω ∈ ⋃ k, cell σ ρ Z ℓ U A (step m) k) ↔ ω ∈ F := by
    filter_upwards [hgood] with ω hω
    refine eventually_cell hU hA hAU (fun v hv => pos_iff_ne_zero.2 fun e => ?_) hω.2.2
    have h1 := MoT.Pf.S02_B7.clock_invR hω.1 v
    have h2 : invL (path ℓ ω) v = 0 := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) ?_) zero_le
      show v ≤ path ℓ ω 0
      rw [e]
      exact zero_le
    refine hω.2.1 (invR (path ℓ ω) v) ((MoT.Pf.S02_B7.gap_iff hω.1
      (MoT.Pf.S02_C4.zero_mem_ancFree (z := path Z ω)) _ _).2 ?_)
    rw [h1]
    exact ⟨hv, h2.symm, rfl⟩
  have hm := fun m : ℕ => prob_mesh h hU hA hAU hfin h0 (d := step m) (by positivity)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (⋃ k, cell σ ρ Z ℓ U A (step m) k).indicator (1 : Ω → ℝ≥0∞) ω) atTop
      (𝓝 (F.indicator 1 ω)) := by
    filter_upwards [hcell] with ω hω
    refine tendsto_const_nhds.congr' (hω.mono fun m hm => ?_)
    dsimp only
    by_cases hF' : ω ∈ F
    · rw [indicator_of_mem hF', indicator_of_mem (hm.2 hF')]
    · rw [indicator_of_notMem hF', indicator_of_notMem (mt hm.1 hF')]
  have hmi : ∀ m : ℕ, AEMeasurable ((⋃ k, cell σ ρ Z ℓ U A (step m) k).indicator (1 : Ω → ℝ≥0∞)) P := fun m =>
    (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).2 (hm m).1
  have hFm : NullMeasurableSet F P :=
    (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).1 (aemeasurable_of_tendsto_metrizable_ae' hmi hae)
  have t1 : Tendsto (fun m : ℕ => P (⋃ k, cell σ ρ Z ℓ U A (step m) k)) atTop (𝓝 (P F)) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => 1) hmi
      (fun m => Eventually.of_forall fun ω => indicator_le_self' (fun _ _ => zero_le) ω) (by simp) hae
    rw [lintegral_indicator_one₀ hFm] at this
    exact this.congr fun m => lintegral_indicator_one₀ (hm m).1
  have t2 : Tendsto (fun m : ℕ => P (⋃ k, cell σ ρ Z ℓ U A (step m) k)) atTop
      (𝓝 (ENNReal.ofReal ((n A).toReal / (n U).toReal))) := by
    have lpos : 0 < (n U).toReal := ENNReal.toReal_pos h0 hfin
    have hr := ((tendsto_slope_exp (n A).toReal).div (tendsto_slope_exp (n U).toReal) lpos.ne').comp tendsto_step
    refine (ENNReal.tendsto_ofReal hr).congr fun m => ?_
    rw [(hm m).2]
    congr 1
    have hd : ((step m : ℝ≥0) : ℝ) ≠ 0 := by
      have : (0 : ℝ≥0) < step m := by positivity
      exact_mod_cast this.ne'
    exact mul_div_mul_left _ _ (inv_ne_zero hd)
  rw [e1, tendsto_nhds_unique t1 t2, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 hfin),
    ENNReal.ofReal_toReal hfinA, ENNReal.ofReal_toReal hfin]

/-! ## Scaling -/

lemma scaleGap_fst (c : ℝ≥0) (q : C(ℝ≥0, ℂ) × ℝ≥0) (t : ℝ≥0) : (scaleGap c q).1 t = (c : ℝ) • q.1 (t / c ^ 2) := by
  have hc : Continuous fun t : ℝ≥0 => (c : ℝ) • q.1 (t / c ^ 2) :=
    (q.1.continuous.comp (continuous_id.div_const (c ^ 2))).const_smul (c : ℝ)
  show toC (fun t => (c : ℝ) • q.1 (t / c ^ 2)) t = _
  rw [toC, dite_eq_left hc]
  rfl

lemma measurable_scaleGap (c : ℝ≥0) : Measurable (scaleGap c) := by
  have h : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => (scaleGap c q).1 := by
    refine MoT.Pf.S02_C8bc.measurable_path _ fun t => ?_
    simp only [scaleGap_fst]
    exact ((ContinuousMap.measurable_eval (t / c ^ 2)).comp measurable_fst).const_smul (c : ℝ)
  exact h.prodMk (measurable_const.mul measurable_snd)

lemma long_scale (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {c u : ℝ≥0} (hc : 0 < c) (hu : 0 < u) :
    n {q | u < q.2} = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * n {q | c ^ 2 * u < q.2} := by
  have e : ∀ v : ℝ≥0, {q : C(ℝ≥0, ℂ) × ℝ≥0 | v < q.2} = {q | (v : ℝ) < q.2} := by
    intro v
    ext q; exact NNReal.coe_lt_coe.symm
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcu : (0 : ℝ) < ((c ^ 2 * u : ℝ≥0) : ℝ) := by
    push_cast
    positivity
  rw [e, e, h.tail u hu', h.tail _ hcu, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [Real.mul_rpow (by positivity) hu'.le, ← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul hc'.le, ← mul_div_assoc,
    ← mul_assoc, ← Real.rpow_add hc']
  push_cast
  rw [show 2 * β + 2 * -β = 0 by ring, Real.rpow_zero, one_mul]

/-- The scaling on the paths that live longer than `u`. -/
lemma preimage_long (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {c u : ℝ≥0} (hc : 0 < c) (hu : 0 < u)
    {A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hA : MeasurableSet A) (hAU : A ⊆ {q | c ^ 2 * u < q.2}) :
    n (scaleGap c ⁻¹' A) = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * n A := by
  obtain ⟨X, hXm, hXc, -, hXe⟩ := MoT.Pf.S02_C0.exists_cont_version h.bm
  have hX := MoT.Pf.S02_C0.isPlanarBM_congr h.bm hXe
  have hk : (c ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero 2 hc.ne'
  set Y : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => (c : ℝ) • X (t / c ^ 2) ω with hYdef
  have hY : IsPlanarBM σ ρ Y P := by
    have := MoT.Pf.S02_C0.isPlanarBM_scale hX (c := (c ^ 2)⁻¹) (inv_ne_zero hk)
    have e : Y = fun t ω => (Real.sqrt ((c ^ 2)⁻¹ : ℝ≥0))⁻¹ • X ((c ^ 2)⁻¹ * t) ω := by
      funext t ω
      have h1 : Real.sqrt ((c ^ 2)⁻¹ : ℝ≥0) = (c : ℝ)⁻¹ := by
        push_cast
        rw [Real.sqrt_inv, Real.sqrt_sq c.coe_nonneg]
      rw [h1, inv_inv, inv_mul_eq_div]
    rw [e]
    exact this
  have hYm : ∀ t, Measurable (Y t) := fun t => (hXm _).const_smul (c : ℝ)
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
    ((hXc ω).comp (continuous_id.div_const (c ^ 2))).const_smul (c : ℝ)
  have hsm : MeasurableSet (scaleGap c ⁻¹' A) := measurable_scaleGap c hA
  have hsU : scaleGap c ⁻¹' A ⊆ {q | u < q.2} := fun q hq => by
    have h1 : c ^ 2 * u < c ^ 2 * q.2 := hAU hq
    exact (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 hk)).1 h1
  have hcu : 0 < c ^ 2 * u := mul_pos (pos_iff_ne_zero.2 hk) hu
  have hpath : ∀ (v : ℝ≥0) (B : Set (C(ℝ≥0, ℂ) × ℝ≥0)),
      P {ω | First σ ρ (path X ω) v B} = P {ω | First σ ρ (path Z ω) v B} := by
    intro v B
    refine measure_congr ?_
    filter_upwards [hXe] with ω hω
    have e : path X ω = path Z ω := funext hω
    exact propext (show First σ ρ (path X ω) v B ↔ First σ ρ (path Z ω) v B by rw [e])
  have main : n (scaleGap c ⁻¹' A) / n {q | u < q.2} = n A / n {q | c ^ 2 * u < q.2} := by
    rw [← prob_first h hu hsm hsU, ← prob_first h hcu hA hAU, ← hpath, ← hpath,
      prob_first_congr h.sigma_pos h.rho_mem hX hY hXm hYm hXc hYc hcu hA]
    congr 1
    ext ω
    refine (first_scale (z := path X ω) (z' := path Y ω) hc (fun t => ?_) (hXc ω) (hYc ω) u A).symm
    show (c : ℝ) • X (c ^ 2 * t / c ^ 2) ω = (c : ℝ) • X t ω
    rw [mul_div_cancel_left₀ t hk]
  have l0 := long_pos h hu
  have lt := finite_long h hu
  have m0 := long_pos h hcu
  have mt := finite_long h hcu
  have e := long_scale h hc hu
  calc n (scaleGap c ⁻¹' A) = n (scaleGap c ⁻¹' A) / n {q | u < q.2} * n {q | u < q.2} :=
        (ENNReal.div_mul_cancel l0 lt).symm
    _ = n A / n {q | c ^ 2 * u < q.2} *
          (ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * n {q | c ^ 2 * u < q.2}) := by rw [main, ← e]
    _ = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * (n A / n {q | c ^ 2 * u < q.2} * n {q | c ^ 2 * u < q.2}) :=
        mul_left_comm _ _ _
    _ = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * n A := by rw [ENNReal.div_mul_cancel m0 mt]

/-- **(b)** The image of `n` under `S_c` is `c^{2β} n`. -/
theorem scaling (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (c : ℝ≥0) (hc : 0 < c) :
    n.map (scaleGap c) = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) • n := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_scaleGap c) hA, Measure.smul_apply, smul_eq_mul]
  set V : ℕ → Set (C(ℝ≥0, ℂ) × ℝ≥0) := fun k => A ∩ {q | c ^ 2 * step k < q.2} with hV
  have hmono : Monotone V := by
    intro i j hij q hq
    have h2 : c ^ 2 * step i < q.2 := hq.2
    refine ⟨hq.1, show c ^ 2 * step j < q.2 from lt_of_le_of_lt (mul_le_mul le_rfl ?_ zero_le zero_le) h2⟩
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.2 hij) le_rfl)
  have hk : 0 < c ^ 2 := pow_pos hc 2
  have hU : ⋃ k, V k = A ∩ {q | 0 < q.2} := by
    rw [hV, ← inter_iUnion]
    congr 1
    ext q
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨k, hk'⟩ => lt_of_le_of_lt zero_le hk', fun hq => ?_⟩
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < q.2 / c ^ 2 from div_pos hq hk)
    refine ⟨k, ?_⟩
    have := (lt_div_iff₀ hk).1 hk'
    rwa [mul_comm] at this
  have hz : n {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.2 = 0} = 0 := h.life_ne
  have split : ∀ (B S : Set (C(ℝ≥0, ℂ) × ℝ≥0)), B ∩ {q | q.2 = 0} = S ∩ {q | q.2 = 0} → True := fun _ _ _ => trivial
  have drop : ∀ B : Set (C(ℝ≥0, ℂ) × ℝ≥0), n (B ∩ {q | 0 < q.2}) = n B := by
    intro B
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc n B ≤ n (B ∩ {q | 0 < q.2} ∪ {q | q.2 = 0}) := measure_mono fun q hq => by
          rcases eq_zero_or_pos q.2 with e | e
          · exact Or.inr e
          · exact Or.inl ⟨hq, e⟩
      _ ≤ n (B ∩ {q | 0 < q.2}) + n {q | q.2 = 0} := measure_union_le _ _
      _ = _ := by rw [hz, add_zero]
  have hpre : scaleGap c ⁻¹' A ∩ {q | 0 < q.2} = ⋃ k, scaleGap c ⁻¹' V k := by
    rw [← preimage_iUnion, hU, preimage_inter]
    congr 1
    ext q
    exact (mul_pos_iff_of_pos_left hk).symm
  have hVk : ∀ k, n (scaleGap c ⁻¹' V k) = ENNReal.ofReal ((c : ℝ) ^ (2 * β)) * n (V k) := fun k =>
    preimage_long h hc (by positivity) (hA.inter (measurable_snd measurableSet_Ioi)) inter_subset_right
  have hmono' : Monotone fun k => scaleGap c ⁻¹' V k := fun i j hij => preimage_mono (hmono hij)
  rw [← drop (scaleGap c ⁻¹' A), hpre, hmono'.measure_iUnion, ← drop A, ← hU, hmono.measure_iUnion,
    ENNReal.mul_iSup]
  exact iSup_congr hVk

/-- **(b)** `n(sup |e| > r) = C r^{-2β}`, `C < ∞`. -/
theorem sup_law (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} = ENNReal.ofReal (C * r ^ (-(2 * β))) := by
  refine ⟨(n {q | ∃ u, 1 < ‖q.1 u‖}).toReal, fun r hr => ?_⟩
  set c : ℝ≥0 := ⟨r, hr.le⟩ with hcdef
  have hc : 0 < c := by exact_mod_cast hr
  have hcr : (c : ℝ) = r := rfl
  have hm : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∃ u, r < ‖q.1 u‖} := by
    have ho : IsOpen {f : C(ℝ≥0, ℂ) | ∃ u, r < ‖f u‖} := by
      have e : {f : C(ℝ≥0, ℂ) | ∃ u, r < ‖f u‖} = ⋃ u, {f | r < ‖f u‖} := by
        ext f
        simp
      rw [e]
      exact isOpen_iUnion fun u => isOpen_lt continuous_const (continuous_eval_const u).norm
    exact measurable_fst ho.measurableSet
  have hpre : scaleGap c ⁻¹' {q | ∃ u, r < ‖q.1 u‖} = {q | ∃ u, 1 < ‖q.1 u‖} := by
    ext q
    have key : ∀ u, r < ‖(scaleGap c q).1 u‖ ↔ 1 < ‖q.1 (u / c ^ 2)‖ := by
      intro u
      rw [scaleGap_fst, norm_smul, Real.norm_of_nonneg c.coe_nonneg, hcr]
      exact lt_mul_iff_one_lt_right hr
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨_, (key u).1 hu⟩
    · rintro ⟨u, hu⟩
      refine ⟨c ^ 2 * u, (key _).2 ?_⟩
      rwa [mul_div_cancel_left₀ u (pow_ne_zero 2 hc.ne')]
  have hs : n {q | ∃ u, 1 < ‖q.1 u‖} = ENNReal.ofReal (r ^ (2 * β)) * n {q | ∃ u, r < ‖q.1 u‖} := by
    have := congrArg (fun μ : Measure (C(ℝ≥0, ℂ) × ℝ≥0) => μ {q | ∃ u, r < ‖q.1 u‖}) (scaling h c hc)
    rwa [Measure.map_apply (measurable_scaleGap c) hm, hpre, Measure.smul_apply, smul_eq_mul, hcr] at this
  have h1 : n {q | ∃ u, 1 < ‖q.1 u‖} ≠ ⊤ := (h.sup_lt 1 one_pos).ne
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1, hs, mul_comm (ENNReal.ofReal (r ^ (2 * β))),
    mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, mul_one]

end

end MoT.Pf.S02_C8be
