import MoT.LevBasic

/-!
# 33.P3b, part C: the marks at countably many jumps chosen by the path

`marks_family`: if the marks are independent given the path, and the times `T k` are different jumps chosen by the path, then the sequence of the marks at
these jumps has, given the path, the product law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev

variable {Ω 𝓓 Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓓] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The boxes of sequences. -/
def boxes (𝓓 : Type*) [MeasurableSpace 𝓓] : Set (Set (ℕ → 𝓓)) :=
  {s | ∃ (n : ℕ) (A : ℕ → Set 𝓓), (∀ i, MeasurableSet (A i)) ∧ s = {x | ∀ i < n, x i ∈ A i}}

theorem generate_boxes : (MeasurableSpace.pi : MeasurableSpace (ℕ → 𝓓)) = MeasurableSpace.generateFrom (boxes 𝓓) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨i + 1, fun j => if j = i then B else univ, fun j => ?_, ?_⟩
    · show MeasurableSet (if j = i then B else univ)
      split_ifs
      · exact hB
      · exact .univ
    · ext x
      simp only [mem_preimage, mem_ofPred_eq]
      refine ⟨fun hx j _ => ?_, fun hx => by simpa using hx i (Nat.lt_succ_self i)⟩
      split_ifs with hj
      · exact hj ▸ hx
      · trivial
  · rintro _ ⟨n, A, hA, rfl⟩
    have : {x : ℕ → 𝓓 | ∀ i < n, x i ∈ A i} = ⋂ i, ⋂ (_ : i < n), {x | x i ∈ A i} := by ext x; simp
    rw [this]
    exact .iInter fun i => .iInter fun _ => measurable_pi_apply i (hA i)

theorem isPiSystem_boxes : IsPiSystem (boxes 𝓓) := by
  rintro _ ⟨n, A, hA, rfl⟩ _ ⟨m, B, hB, rfl⟩ -
  refine ⟨max n m, fun i => (if i < n then A i else univ) ∩ if i < m then B i else univ, fun i => ?_, ?_⟩
  · refine .inter ?_ ?_ <;> split_ifs <;> first | exact .univ | exact hA i | exact hB i
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i -
      constructor <;> split_ifs with h3 <;> first | trivial | exact h1 i h3 | exact h2 i h3
    · refine fun h1 => ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := (h1 i (hi.trans_le (le_max_left _ _))).1; rwa [ite_eq_left hi] at this
      · have := (h1 i (hi.trans_le (le_max_right _ _))).2; rwa [ite_eq_left hi] at this

/-- Two finite measures on sequences which agree on the boxes are equal. -/
theorem seq_ext {μ ν : Measure (ℕ → 𝓓)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (A : ℕ → Set 𝓓), (∀ i, MeasurableSet (A i)) → μ {x | ∀ i < n, x i ∈ A i} = ν {x | ∀ i < n, x i ∈ A i}) : μ = ν := by
  refine ext_of_generate_finite (boxes 𝓓) generate_boxes isPiSystem_boxes ?_ (by simpa using h 0 (fun _ => univ) fun _ => .univ)
  rintro _ ⟨n, A, hA, rfl⟩
  exact h n A hA

theorem infinitePi_box (μ : ℕ → Measure 𝓓) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) {A : ℕ → Set 𝓓} (hA : ∀ i, MeasurableSet (A i)) :
    Measure.infinitePi μ {x | ∀ i < n, x i ∈ A i} = ∏ i ∈ Finset.range n, μ i (A i) := by
  rw [← Measure.infinitePi_pi μ (s := Finset.range n) fun i _ => hA i]
  congr 1
  ext x
  simp [Set.mem_pi]

/-- The product of the laws `K (z k y)` as a kernel. -/
def seqKer (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {z : ℕ → Y → ℝ} (hz : ∀ k, Measurable (z k)) : Kernel Y (ℕ → 𝓓) where
  toFun y := Measure.infinitePi fun k => K (z k y)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generate_boxes isPiSystem_boxes ?_
    rintro _ ⟨n, A, hA, rfl⟩
    simp only [infinitePi_box _ n hA]
    exact Finset.measurable_prod _ fun i _ => (Kernel.measurable_coe K (hA i)).comp (hz i)

instance (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {z : ℕ → Y → ℝ} (hz : ∀ k, Measurable (z k)) : IsMarkovKernel (seqKer K hz) :=
  ⟨fun y => by unfold seqKer; exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun k => K (z k y)))⟩

/-- **The marks at different jumps chosen by the path are independent, given the path.** -/
theorem marks_family {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) {D : ℝ≥0 → Ω → 𝓓} (hD : Measurable fun q : ℝ≥0 × Ω => D q.1 q.2)
    {J : Ω → Set ℝ≥0} (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hc : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) J D fun r ω => K (jump (path X ω) r))
    {T : ℕ → (ℝ≥0 → ℝ) → ℝ≥0} (hT : ∀ k, Measurable (T k)) {z : ℕ → (ℝ≥0 → ℝ) → ℝ} (hz : ∀ k, Measurable (z k))
    (h1 : ∀ᵐ ω ∂P, ∀ k, T k (path X ω) ∈ J ω) (h2 : ∀ᵐ ω ∂P, Function.Injective fun k => T k (path X ω))
    (h3 : ∀ᵐ ω ∂P, ∀ k, jump (path X ω) (T k (path X ω)) = z k (path X ω)) {F : (ℝ≥0 → ℝ) × (ℕ → 𝓓) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (path X ω, fun k => D (T k (path X ω)) ω) ∂P =
      ∫⁻ ω, ∫⁻ Dk, F (path X ω, Dk) ∂Measure.infinitePi (fun k => K (z k (path X ω))) ∂P := by
  have hp : Measurable (path X) := measurable_pi_iff.2 hX
  have hs : Measurable fun ω => fun k => D (T k (path X ω)) ω :=
    measurable_pi_iff.2 fun k => hD.comp (((hT k).comp hp).prodMk measurable_id)
  have : IsProbabilityMeasure (P.map (path X)) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have key : P.map (fun ω => (path X ω, fun k => D (T k (path X ω)) ω)) = (P.map (path X)) ⊗ₘ seqKer K hz := by
    refine Measure.ext_prod fun {G B} hG hB => ?_
    rw [Measure.map_apply (hp.prodMk hs) (hG.prod hB), Measure.compProd_apply_prod hG hB]
    -- both sides are finite measures in `B`
    have e : (P.restrict (path X ⁻¹' G)).map (fun ω => fun k => D (T k (path X ω)) ω) = ((P.map (path X)).restrict G).bind (seqKer K hz) := by
      refine seq_ext fun n A hA => ?_
      have hbox : MeasurableSet {x : ℕ → 𝓓 | ∀ i < n, x i ∈ A i} := by
        rw [generate_boxes]; exact MeasurableSpace.measurableSet_generateFrom ⟨n, A, hA, rfl⟩
      rw [Measure.map_apply hs hbox, Measure.restrict_apply (hs hbox), Measure.bind_apply hbox (Kernel.aemeasurable _),
        setLIntegral_map hG (Kernel.measurable_coe _ hbox) hp]
      have h4 := hc n (fun i ω => T i (path X ω)) (fun i => (hT i).comp (comap_measurable _)) (h1.mono fun ω h i => h i)
        (h2.mono fun ω h i j hij => Fin.ext (h hij)) (path X ⁻¹' G) ⟨G, hG, rfl⟩ (fun i => A i) fun i => hA i
      have e1 : ((fun ω => fun k => D (T k (path X ω)) ω) ⁻¹' {x : ℕ → 𝓓 | ∀ i < n, x i ∈ A i}) ∩ path X ⁻¹' G =
          path X ⁻¹' G ∩ {ω | ∀ i : Fin n, D (T i (path X ω)) ω ∈ A i} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2, fun i => h.1 i i.2⟩, fun h => ⟨fun i hi => h.2 ⟨i, hi⟩, h.1⟩⟩
      rw [e1, h4]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [h3] with ω h
      show ∏ i : Fin n, K (jump (path X ω) (T i (path X ω))) (A i) = Measure.infinitePi (fun k => K (z k (path X ω))) _
      rw [infinitePi_box _ n hA, Finset.prod_range]
      exact Finset.prod_congr rfl fun i _ => by rw [h]
    have e2 := congrArg (fun m : Measure (ℕ → 𝓓) => m B) e
    simp only [Measure.map_apply hs hB, Measure.restrict_apply (hs hB), Measure.bind_apply hB (Kernel.aemeasurable _)] at e2
    rw [← e2]
    congr 1
    ext ω
    exact and_comm
  have h4 := lintegral_map (μ := P) hF (hp.prodMk hs)
  rw [← h4, key, Measure.lintegral_compProd hF, lintegral_map (Measurable.lintegral_kernel_prod_right' hF) hp]
  rfl

end MoT.S33P3B
