import MoT.FullVA
import MoT.Sk31Join

/-!
# Lemma 32.1 with the reversed path of a record as an element of the space of càdlàg paths

In `Lev.lemma_32_1` the reversed path of a record is a point of `ℝ≥0 → ℝ` with the product σ-algebra, which does not contain the event "right
continuous with left limits". Here it is a point of `CadPath ℝ`, as the marks in `lemma_2_2_cadlagPath`. The old clause is mapped by a measurable
map which is the identity on càdlàg paths (`cad`, from `reg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.Full

open MoT.Lev

/-! ## A measurable map onto the càdlàg paths -/

theorem cadlag_line {x : ℝ≥0 → ℝ} (hx : IsCadlag x) : IsCadlag fun t : ℝ => x t.toNNReal := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · show Tendsto _ (𝓝[>] t) (𝓝 _)
    rcases lt_or_ge t 0 with ht | ht
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      rw [Real.toNNReal_of_nonpos ht.le, Real.toNNReal_of_nonpos hs.2.le]
    · refine (hx.isRightContinuous t.toNNReal).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.toNNReal_lt_toNNReal_iff (ht.trans_lt hs)).2 hs
  · rcases le_or_gt t 0 with ht | ht
    · refine ⟨x 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Real.toNNReal_of_nonpos ((le_of_lt hs).trans ht)]
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t.toNNReal
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
      · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.toNNReal_lt_toNNReal_iff ht).2 hs

theorem cadlag_half {x : ℝ → ℝ} (hx : IsCadlag x) : IsCadlag fun t : ℝ≥0 => x t := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (hx.isRightContinuous (t : ℝ)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using NNReal.coe_lt_coe.2 hs
  · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (t : ℝ)
    refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
    · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using NNReal.coe_lt_coe.2 hs

/-- A measurable map from all functions to the càdlàg paths. -/
def cad (x : ℝ≥0 → ℝ) : CadPath ℝ := ⟨fun t => reg (fun s => x s.toNNReal) t, cadlag_half (reg_cadlag _)⟩

theorem cad_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) : cad x = toD x := by
  rw [toD, dite_eq_left hx]
  refine Subtype.ext (funext fun t => ?_)
  show reg (fun s => x s.toNNReal) t = x t
  rw [reg_eq (cadlag_line hx)]
  exact congrArg x Real.toNNReal_coe

theorem measurable_cad : Measurable cad := by
  have h1 : Measurable fun (x : ℝ≥0 → ℝ) (s : ℝ) => x s.toNNReal := measurable_pi_iff.2 fun s => measurable_pi_apply _
  have h2 := measurable_pi_iff.1 (measurable_reg.comp h1)
  have h3 : Measurable fun (x : ℝ≥0 → ℝ) (t : ℝ≥0) => reg (fun s => x s.toNNReal) t := measurable_pi_iff.2 fun t => h2 (t : ℝ)
  exact h3.subtype_mk

/-! ## The records -/

/-- Records `(a, d, V, D)` as `Lev.Rec`, with `V` in the space of càdlàg paths. -/
abbrev CadRec (𝓓 : Type*) : Type _ := ℝ × ℝ × CadPath ℝ × 𝓓 × (ℕ → 𝓓)

/-- A record with its path as a càdlàg path. -/
def toCadRec {𝓓 : Type*} (r : Rec 𝓓) : CadRec 𝓓 := (r.1, r.2.1, toD r.2.2.1, r.2.2.2)

variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The measurable form of `toCadRec`. -/
def cadRec (q : ℝ≥0 × Rec 𝓓) : ℝ≥0 × CadRec 𝓓 := (q.1, q.2.1, q.2.2.1, cad q.2.2.2.1, q.2.2.2.2)

theorem measurable_cadRec : Measurable (cadRec (𝓓 := 𝓓)) := by
  have h : Measurable fun q : ℝ≥0 × Rec 𝓓 => cad q.2.2.2.1 := measurable_cad.comp (by fun_prop)
  exact measurable_fst.prodMk ((by fun_prop : Measurable fun q : ℝ≥0 × Rec 𝓓 => q.2.1).prodMk
    ((by fun_prop : Measurable fun q : ℝ≥0 × Rec 𝓓 => q.2.2.1).prodMk (h.prodMk (by fun_prop))))

omit [MeasurableSpace 𝓓] in
theorem cadRec_eq {q : ℝ≥0 × Rec 𝓓} (h : IsCadlag q.2.2.2.1) : cadRec q = (q.1, toCadRec q.2) := by
  unfold cadRec toCadRec; rw [cad_eq h]

/-- The record with its path as a function. -/
def plain (q : ℝ≥0 × CadRec 𝓓) : ℝ≥0 × Rec 𝓓 := (q.1, q.2.1, q.2.2.1, q.2.2.2.1.1, q.2.2.2.2)

theorem measurable_plain : Measurable (plain (𝓓 := 𝓓)) := by unfold plain; fun_prop

omit [MeasurableSpace 𝓓] in
theorem plain_cadRec {q : ℝ≥0 × Rec 𝓓} (h : IsCadlag q.2.2.2.1) : plain (cadRec q) = q := by
  rw [cadRec_eq h]; unfold plain toCadRec; rw [toD, dite_eq_left h]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The intensity sees only records with a càdlàg path. -/
theorem ladderInt_congr (K : Kernel ℝ 𝓓) [IsMarkovKernel K] (hY : ∀ᵐ ω ∂P, IsCadlag (path Y ω)) {f g : ℝ≥0 × Rec 𝓓 → ℝ≥0∞}
    (h : ∀ q : ℝ≥0 × Rec 𝓓, IsCadlag q.2.2.2.1 → f q = g q) : ladderInt p K Y P f = ladderInt p K Y P g := by
  unfold ladderInt
  refine lintegral_congr fun v => lintegral_congr fun a => lintegral_congr fun d => ?_
  congr 1
  refine lintegral_congr_ae (hY.mono fun ω hω => ?_)
  have hV : IsCadlag (untilZero fun t => a - Y t ω) :=
    S32LM.untilZero_cadlag (x := fun t => a - Y t ω) (continuous_const.isCadlag.sub hω)
  exact lintegral_congr fun D => lintegral_congr fun Dk => h _ hV

/-- **Lemma 32.1 with records in the space of càdlàg paths.** All clauses of `Lev.lemma_32_1`; in the second one the reversed path of a record is
an element of `CadPath ℝ`, so the σ-algebra contains every event on càdlàg paths. -/
theorem lemma_32_1_cadlagPath [IsProbabilityMeasure P] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t)))
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    β = 1 - 1 / p ∧
    (∃ M : Measure (ℝ≥0 × CadRec 𝓓), SigmaFinite M ∧
      (∀ f, Measurable f → ∫⁻ q, f q ∂M = ladderInt p K Y P fun q => f (q.1, toCadRec q.2)) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) fun v => toCadRec (excRecord (path ℓ ω) (path Y ω) (fun t => D t ω) v)) M P) ∧
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), 0 < preHeight (path ℓ ω) (path Y ω) v ∧ 0 < undershoot (path ℓ ω) (path Y ω) v ∧
      (∀ t ∈ Ioo (invL (path ℓ ω) v) (invR (path ℓ ω) v), Y (invL (path ℓ ω) v) ω < Y t ω)) ∧
    (∃ A B : ℝ≥0 → Ω → ℝ, IsStableSub (p - 1) 1 A P ∧ IsStableSub (p - 1) 1 B P ∧
      ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ StrictMono (path B ω) ∧ Tendsto (path A ω) atTop atTop ∧ Tendsto (path B ω) atTop atTop ∧
        ∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => preHeight (path ℓ ω) (path Y ω) w) (A v ω) ∧
          HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => undershoot (path ℓ ω) (path Y ω) w) (B v ω)) ∧
    ∀ᵐ ω ∂P,
      (∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} =>
        ((invR (path ℓ ω) w - invL (path ℓ ω) w : ℝ≥0) : ℝ)) (invR (path ℓ ω) v)) ∧
      ∀ t, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ invR (path ℓ ω) w ≤ t} => undershoot (path ℓ ω) (path Y ω) w)
        (-infOn (path Y ω) 0 t) := by
  obtain ⟨h1, ⟨M, hM, hf, hN⟩, h3⟩ := Sk31.lemma_32_1 K hp hY h𝓕 D hD hβ hℓ
  have hc : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
    filter_upwards [hY.cadlag] with ω hω
    have h : path Y ω = fun t => 0 - path (fun t ω => -Y t ω) ω t := funext fun t => by show Y t ω = 0 - -Y t ω; ring
    rw [h]; exact continuous_const.isCadlag.sub hω
  have m := measurable_cadRec (𝓓 := 𝓓)
  have hback : (M.map cadRec).map plain = M := by
    ext B hB
    rw [Measure.map_map measurable_plain m, Measure.map_apply (measurable_plain.comp m) hB, ← lintegral_indicator_one hB,
      ← lintegral_indicator_one ((measurable_plain.comp m) hB), hf _ (measurable_one.indicator hB),
      hf _ (measurable_one.indicator ((measurable_plain.comp m) hB))]
    refine ladderInt_congr K hc fun q hq => ?_
    show (B.indicator 1 (plain (cadRec q)) : ℝ≥0∞) = _
    rw [plain_cadRec hq]
  have : SigmaFinite (M.map cadRec) := by
    have h : SigmaFinite ((M.map cadRec).map plain) := by rw [hback]; exact hM
    exact SigmaFinite.of_map _ measurable_plain.aemeasurable h
  refine ⟨h1, ⟨M.map cadRec, this, fun f mf => ?_, ?_⟩, h3⟩
  · rw [lintegral_map mf m]
    refine (hf _ (mf.comp m)).trans ?_
    exact ladderInt_congr K hc fun q hq => congrArg f (cadRec_eq hq)
  · refine Pf.S02_B7m.isPoisson_congr (POIA.isPoisson_map hN m) ?_
    filter_upwards [hc] with ω hω
    unfold markMeasure
    rw [Measure.map_sum m.aemeasurable]
    congr 1; funext v
    rw [Measure.map_dirac' m]
    congr 1
    exact cadRec_eq (q := ((v : ℝ≥0), excRecord (path ℓ ω) (path Y ω) (fun t => D t ω) v)) (S32L6C.back_cadlag hω _ _)

end MoT.Full
