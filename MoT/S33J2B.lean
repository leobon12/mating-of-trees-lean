import MoT.S33J2A

/-!
# 33.J2, part B: conditional independence of the marks is a statement on the law of the list

`transfer`: two lists of marked jumps with one law, whose paths are one Borel function of the list; if the marks of the one are
conditionally independent given the path, so are those of the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J2

open MoT.Lev

variable {S : Type*} [MeasurableSpace S]

/-- `N` is the list of the marked jumps of the path `x`, and `x` is the function `Ψ` of `N`. -/
def Reads (Ψ : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) (x : ℝ≥0 → ℝ) (m : ℝ≥0 → S) (N : Measure (ℝ≥0 × ℝ × S)) : Prop :=
  IsCadlag x ∧ x = Ψ N ∧ N = markMeasure (jumps x) fun u => (jump x u, m u)

variable {Ψ : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ} {n : ℕ} {v : Fin n → (ℝ≥0 → ℝ) → ℝ≥0} {G : Set (ℝ≥0 → ℝ)} {A : Fin n → Set S}
  {g : Fin n → ℝ → ℝ≥0∞}

/-- The event of the list which says `x ∈ G` and `m(V_i) ∈ A_i`. -/
def evt (Ψ : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) (v : Fin n → (ℝ≥0 → ℝ) → ℝ≥0) (G : Set (ℝ≥0 → ℝ)) (A : Fin n → Set S) :
    Set (Measure (ℝ≥0 × ℝ × S)) := Ψ ⁻¹' G ∩ ⋂ i, {N | Hit (A i) N (v i (Ψ N))}

theorem measurableSet_evt (hΨ : Measurable Ψ) (hv : ∀ i, Measurable (v i)) (hG : MeasurableSet G) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (evt Ψ v G A) :=
  (hΨ hG).inter (.iInter fun i => meas_hit measurable_id ((hv i).comp hΨ) (hA i))

/-- The integrand as a function of the list. -/
def dens (Ψ : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) (v : Fin n → (ℝ≥0 → ℝ) → ℝ≥0) (g : Fin n → ℝ → ℝ≥0∞)
    (N : Measure (ℝ≥0 × ℝ × S)) : ℝ≥0∞ := ∏ i, g i (jm (Ψ N) (v i (Ψ N)))

theorem measurable_dens (hΨ : Measurable Ψ) (hv : ∀ i, Measurable (v i)) (hg : ∀ i, Measurable (g i)) : Measurable (dens Ψ v g) :=
  Finset.measurable_fun_prod _ fun i _ => (hg i).comp (meas_jm hΨ ((hv i).comp hΨ))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → ℝ≥0 → ℝ} {m : ℝ≥0 → Ω → S} {N : Ω → Measure (ℝ≥0 × ℝ × S)}

theorem evt_eq (hx : ∀ᵐ ω ∂P, Reads Ψ (x ω) (fun u => m u ω) (N ω)) (hJ : ∀ᵐ ω ∂P, ∀ i, v i (x ω) ∈ jumps (x ω))
    (hA : ∀ i, MeasurableSet (A i)) : P (x ⁻¹' G ∩ {ω | ∀ i, m (v i (x ω)) ω ∈ A i}) = P (N ⁻¹' evt Ψ v G A) := by
  refine measure_congr ?_
  filter_upwards [hx, hJ] with ω ⟨h1, h2, h3⟩ hj
  refine propext ?_
  show (x ω ∈ G ∧ ∀ i, m (v i (x ω)) ω ∈ A i) ↔ N ω ∈ evt Ψ v G A
  simp only [evt, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq, ← h2]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [h3]
  exact (hit_iff (m := fun u => m u ω) h1 (hj i) (hA i)).symm

theorem dens_eq (hN : AEMeasurable N P) (hΨ : Measurable Ψ) (hG : MeasurableSet G)
    (hx : ∀ᵐ ω ∂P, Reads Ψ (x ω) (fun u => m u ω) (N ω)) (hJ : ∀ᵐ ω ∂P, ∀ i, v i (x ω) ∈ jumps (x ω)) {κ : ℝ → Measure S}
    (hgκ : ∀ i l, 0 < l → g i l = κ l (A i)) :
    ∫⁻ ω in x ⁻¹' G, ∏ i, κ (jump (x ω) (v i (x ω))) (A i) ∂P = ∫⁻ ω, (Ψ ⁻¹' G).indicator (dens Ψ v g) (N ω) ∂P := by
  have h0 : x ⁻¹' G =ᵐ[P] N ⁻¹' (Ψ ⁻¹' G) := by
    filter_upwards [hx] with ω h
    refine propext ?_
    show x ω ∈ G ↔ Ψ (N ω) ∈ G
    rw [← h.2.1]
  rw [Measure.restrict_congr_set h0, ← lintegral_indicator₀ (hN.nullMeasurableSet_preimage (hΨ hG))]
  refine lintegral_congr_ae ?_
  filter_upwards [hx, hJ] with ω ⟨h1, h2, _⟩ hj
  by_cases hω : Ψ (N ω) ∈ G
  · rw [indicator_of_mem (show ω ∈ N ⁻¹' (Ψ ⁻¹' G) from hω), indicator_of_mem (show N ω ∈ Ψ ⁻¹' G from hω)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← h2, jm_eq h1, hgκ i _ (hj i)]
  · rw [indicator_of_notMem (show ω ∉ N ⁻¹' (Ψ ⁻¹' G) from hω), indicator_of_notMem (show N ω ∉ Ψ ⁻¹' G from hω)]

/-- **Conditional independence of the marks depends on the law of the list only.** -/
theorem transfer {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {x' : Ω' → ℝ≥0 → ℝ} {m' : ℝ≥0 → Ω' → S}
    {N' : Ω' → Measure (ℝ≥0 × ℝ × S)} (hN : IdentDistrib N N' P P') (hΨ : Measurable Ψ)
    (hx : ∀ᵐ ω ∂P, Reads Ψ (x ω) (fun u => m u ω) (N ω)) (hx' : ∀ᵐ ω ∂P', Reads Ψ (x' ω) (fun u => m' u ω) (N' ω))
    {κ : ℝ → Measure S} (hκ : ∀ A, MeasurableSet A → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ ∀ l, 0 < l → g l = κ l A)
    (h : CondIndepMarks P' (MeasurableSpace.comap x' MeasurableSpace.pi) (fun ω => jumps (x' ω)) m' fun u ω => κ (jump (x' ω) u)) :
    CondIndepMarks P (MeasurableSpace.comap x MeasurableSpace.pi) (fun ω => jumps (x ω)) m fun u ω => κ (jump (x ω) u) := by
  intro n V hV hVJ hVi G₀ hG₀ A hA
  choose v hv hVv using fun i => (hV i).exists_eq_measurable_comp
  obtain rfl : V = fun i => v i ∘ x := funext hVv
  obtain ⟨G, hG, rfl⟩ := hG₀
  choose g hg hgκ using fun i => hκ (A i) (hA i)
  have mJ : MeasurableSet {M | ∀ i, 0 < jm (Ψ M) (v i (Ψ M))} := by
    rw [ofPred_forall]
    exact .iInter fun i => measurableSet_lt measurable_const (meas_jm hΨ ((hv i).comp hΨ))
  have mI : MeasurableSet {M | Function.Injective fun i => v i (Ψ M)} := by
    have e : {M | Function.Injective fun i => v i (Ψ M)} = ⋂ i, ⋂ j, {M | v i (Ψ M) = v j (Ψ M) → i = j} := by
      ext M
      simp only [Function.Injective, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun ((hv i).comp hΨ) ((hv j).comp hΨ)).compl
  have hJ' : ∀ᵐ ω ∂P', ∀ i, v i (x' ω) ∈ jumps (x' ω) := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, 0 < jm (Ψ (N ω)) (v i (Ψ (N ω))) := by
      filter_upwards [hx, hVJ] with ω ⟨h1, h2, _⟩ hj i
      rw [← h2, jm_eq h1]
      exact hj i
    filter_upwards [hx', hN.ae_snd (p := fun M => ∀ i, 0 < jm (Ψ M) (v i (Ψ M))) mJ h1] with ω ⟨h1, h2, _⟩ hj i
    have := hj i
    rwa [← h2, jm_eq h1] at this
  have hI' : ∀ᵐ ω ∂P', Function.Injective fun i => v i (x' ω) := by
    have h1 : ∀ᵐ ω ∂P, Function.Injective fun i => v i (Ψ (N ω)) := by
      filter_upwards [hx, hVi] with ω ⟨_, h2, _⟩ hj
      rw [← h2]
      exact hj
    filter_upwards [hx', hN.ae_snd (p := fun M => Function.Injective fun i => v i (Ψ M)) mI h1] with ω ⟨_, h2, _⟩ hj
    rwa [← h2] at hj
  have h1 := h n (fun i => v i ∘ x') (fun i => (hv i).comp (comap_measurable x')) hJ' hI' (x' ⁻¹' G) ⟨G, hG, rfl⟩ A hA
  have e1 := evt_eq (G := G) hx hVJ hA
  have e2 := evt_eq (G := G) hx' hJ' hA
  have e3 := dens_eq hN.aemeasurable_fst hΨ hG hx hVJ hgκ
  have e4 := dens_eq hN.aemeasurable_snd hΨ hG hx' hJ' hgκ
  refine e1.trans ((hN.measure_mem_eq (measurableSet_evt hΨ hv hG hA)).trans (e2.symm.trans (h1.trans (e4.trans (Eq.trans ?_ e3.symm)))))
  exact ((hN.comp ((measurable_dens hΨ hv hg).indicator (hΨ hG))).lintegral_eq).symm

end MoT.S33J2
