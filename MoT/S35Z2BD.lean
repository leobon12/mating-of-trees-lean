import MoT.S35J1

/-!
# Piece 35.Z2b, part D: the transfer by invariance of the law

`transfer`: for a Borel function `φ` with values in a space with a measurable diagonal, `φ` takes the same value at the shifted code and at the code of
the figure read from it. For `u = 0` this is the definition of a reader; the law of the code is invariant (35.J1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## The figure read from the shifted code -/

/-- The law of the figures. -/
def figLaw (γ : ℝ) : Measure (Fig γ) :=
  ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).prod ((forestLaw γ Side.left.opp).prod (forestLaw γ Side.right.opp))

theorem prob_fig (hγ : Range γ) : IsProbabilityMeasure (figLaw γ) := by
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  unfold figLaw; infer_instance

/-- The figures themselves as a sample. -/
theorem canon (hγ : Range γ) : Full γ (figLaw γ) (fun q : Fig γ => q.1.1) (fun q => q.1.2) (fun e q => q.low e) :=
  ⟨prob_fig hγ, aemeasurable_id, Measure.map_id⟩

/-- The figure read from the shifted code is a figure of the same law. -/
theorem read_law (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) :
    HasLawOn P (fun ω => R ((figOf h c F ω).code.shift u)) (figLaw γ) := by
  have h1 := ((MoT.S35J1.code_law hγ H).2.2.2.2 u).comp hR.meas
  have h2 : P.map (fun ω => R (figOf h c F ω).code) = P.map (figOf h c F) := Measure.map_congr (hR.reads Ω _ P h c F H)
  exact ⟨h1.aemeasurable_fst, h1.map_eq.trans (h2.trans H.law.2)⟩

theorem read_full (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) :
    Full γ P (fun ω => (R ((figOf h c F ω).code.shift u)).1.1) (fun ω => (R ((figOf h c F ω).code.shift u)).1.2)
      (fun e ω => (R ((figOf h c F ω).code.shift u)).low e) :=
  ⟨H.prob, read_law hγ hR H u⟩

/-- **Transfer.** What Borel functions see of the shifted code and of the code of the figure read from it is the same. -/
theorem transfer (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) {X : Type} [MeasurableSpace X]
    [MeasurableEq X] {φ : Code γ → X} (hφ : Measurable φ) :
    ∀ᵐ ω ∂P, φ (R ((figOf h c F ω).code.shift u)).code = φ ((figOf h c F ω).code.shift u) := by
  have m1 : AEMeasurable (Fig.code (γ := γ)) (figLaw γ) := (MoT.S35J1.code_law hγ (canon hγ)).1
  have hA : MeasurableSet {s : Code γ | φ (m1.mk _ (R s)) = φ s} :=
    measurableSet_eq_fun (hφ.comp (m1.measurable_mk.comp hR.meas)) hφ
  have h1 : ∀ᵐ ω ∂P, (figOf h c F ω).code ∈ {s : Code γ | φ (m1.mk _ (R s)) = φ s} := by
    filter_upwards [hR.reads Ω _ P h c F H, HasLawOn.ae (f := figOf h c F) H.law m1.ae_eq_mk] with ω k1 k2
    show φ (m1.mk _ (R (figOf h c F ω).code)) = φ (figOf h c F ω).code
    rw [k1, ← k2]
  have h2 := ((MoT.S35J1.code_law hγ H).2.2.2.2 u).symm.ae_mem_snd hA h1
  filter_upwards [h2, HasLawOn.ae (read_law hγ hR H u) m1.ae_eq_mk] with ω k1 k2
  rw [k2]; exact k1

/-! ## The Borel functions of a code which are used -/

theorem meas_path (e : Side) (t : ℝ) : Measurable fun s : Code γ => (s e).path t :=
  (measurable_pi_apply t).comp ((measurable_fst.comp (comap_measurable fun s : SideCode γ => (s.path, s.list))).comp (measurable_pi_apply e))

theorem meas_list (e : Side) {B : Set (ℝ × ℝ × RDisk γ)} (hB : MeasurableSet B) : Measurable fun s : Code γ => (s e).list B :=
  (Measure.measurable_coe hB).comp
    ((measurable_snd.comp (comap_measurable fun s : SideCode γ => (s.path, s.list))).comp (measurable_pi_apply e))

/-! ## Shift of a path -/

theorem jump_shift (y : ℝ → ℝ) (hy : IsCadlag y) (u r : ℝ) :
    IsCadlag (fun t => y (u + t) - y u) ∧ Lev.jump (fun t => y (u + t) - y u) r = Lev.jump y (u + r) := by
  have hl : ∀ t l, Tendsto y (𝓝[<] (u + t)) (𝓝 l) → Tendsto (fun t => y (u + t) - y u) (𝓝[<] t) (𝓝 (l - y u)) := fun t l h => by
    refine (h.comp ?_).sub_const _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const_add u).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (mem_Iio.1 hs) u
  refine ⟨⟨fun t => ?_, fun t => ?_⟩, ?_⟩
  · have h1 : Tendsto y (𝓝[>] (u + t)) (𝓝 (y (u + t))) := hy.1 (u + t)
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).sub_const _
    · exact ((continuous_const_add u).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right (mem_Ioi.1 hs) u
  · obtain ⟨l, h⟩ := hy.2 (u + t); exact ⟨_, hl t l h⟩
  · obtain ⟨l, h⟩ := hy.2 (u + r)
    unfold Lev.jump
    rw [leftLim_eq_of_tendsto (hl r l h), leftLim_eq_of_tendsto h]; ring

/-- The tests of the paths. -/
theorem same_path (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) :
    ∀ᵐ ω ∂P, ∀ e, ∀ q : ℚ, ((R ((figOf h c F ω).code.shift u)).code e).path q = ((figOf h c F ω).code.shift u e).path q :=
  ae_all_iff.2 fun e => ae_all_iff.2 fun q => transfer hγ hR H u (meas_path e q)

/-- The tests of the marks. -/
theorem same_list (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) {ι : Type} [Countable ι]
    {B : ι → Set (ℝ × ℝ × RDisk γ)} (hB : ∀ i, MeasurableSet (B i)) :
    ∀ᵐ ω ∂P, ∀ e, ∀ i, ((R ((figOf h c F ω).code.shift u)).code e).list (B i) = ((figOf h c F ω).code.shift u e).list (B i) :=
  ae_all_iff.2 fun e => ae_all_iff.2 fun i => transfer hγ hR H u (meas_list e (hB i))

end MoT.S35Z2B
