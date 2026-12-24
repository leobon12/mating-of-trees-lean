import MoT.S32LMG
import MoT.LevTests
import MoT.S32L6CG
import MoT.Pf.S02_B6
import MoT.S32L5
import MoT.S32LMB

/-!
# 32.L6a and 32.L6b: marks on the records, and the path from its records

Text `46-ladder.tex`, lines 195 to 215.

*Proof of L6a.* The local time is that of the own filtration of `Y` (`Pf.S02_B6b.localTime_unique`, 32.L1a, 2.1), so the clock and the path are known to
the information `𝓗 = σ(Y)` completed by the null sets. So the gaps, the records without marks and the times of all their jumps are chosen
by `𝓗` (part D), and given `𝓗` the marks at these times are independent with the laws `K` of the sizes (parts F, G). The records without
marks are Poisson (32.L5); the marking theorem `POIA.isPoisson_marked` attaches the marks. The intensity is (32.1) (part E). That the marks
of a record are at different times uses that all jumps of `Y` have different sizes and that there are infinitely many in each gap (part B):
otherwise `rankJump` gives the time `0`, hence the final mark, for a missing rank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
variable {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The σ-algebra of the path of `Y`. -/
abbrev own {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) : MeasurableSpace Ω := MeasurableSpace.comap (path Y) MeasurableSpace.pi

/-- **The path and the clock as functions of `Y`**, good at every sample point. -/
theorem exists_good (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (hm : ∀ t, Measurable (Y t))
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (m : ℝ≥0 → Ω → ℝ≥0) (F : Ω → Set ℝ≥0),
      (∀ t, Measurable[aug P (own Y)] (X t)) ∧ (∀ ω, IsCadlag (path X ω)) ∧
      (∀ t, Measurable[aug P (own Y)] (m t)) ∧ (∀ ω, IsClock (F ω) (path m ω)) ∧
      ∀ᵐ ω ∂P, path X ω = path Y ω ∧ path m ω = path ℓ ω := by
  have h0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by filter_upwards [hY.zero] with ω h using neg_eq_zero.1 h
  have hinc : HasIndepIncrements Y P := by
    have := hY.indep.neg
    simpa [Pi.neg_def] using this
  have h𝓖 := isIncrFilt_augFilt hm (indep_past hm h0 hinc)
  obtain ⟨β', hβ0, hβ1, ℓ', hℓ'⟩ := MoT.Pf.S02_B6.lemma_2_1 (S32L1A.n32_L1a hp hY h𝓖)
  have hu := (Pf.S02_B6b.localTime_unique hβ ⟨hβ0, hβ1⟩ hℓ hℓ').2
  have hle : ∀ t, (⨆ s : Iic t, MeasurableSpace.comap (Y s.1) Real.measurableSpace) ≤ (own Y) := fun t => iSup_le fun s => by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨(fun f : ℝ≥0 → ℝ => f s) ⁻¹' A, measurable_pi_apply s.1 hA, rfl⟩
  have hY𝓗 : ∀ t, Measurable[aug P (own Y)] (Y t) := fun t A hA =>
    mem_aug.2 ⟨hm t hA, _, ⟨(fun f : ℝ≥0 → ℝ => f t) ⁻¹' A, measurable_pi_apply _ hA, rfl⟩, ae_eq_refl _⟩
  have hℓ𝓗 : ∀ t, Measurable[aug P (own Y)] (ℓ' t) := fun t A hA => by
    obtain ⟨h1, B, hB, e⟩ := hℓ'.adapted t hA
    exact mem_aug.2 ⟨h1, B, hle t _ hB, e⟩
  have good : ∀ᵐ ω ∂P, IsCadlag (path Y ω) ∧ IsClock (infSet (path Y ω)) (path ℓ' ω) := by
    filter_upwards [ae_jumpPath hp hY, hℓ'.clock] with ω a b using ⟨a.cadlag, b⟩
  set N := toMeasurable P {ω | ¬(IsCadlag (path Y ω) ∧ IsClock (infSet (path Y ω)) (path ℓ' ω))} with hN
  have N0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 good
  have hNc : MeasurableSet[aug P (own Y)] N :=
    mem_aug.2 ⟨measurableSet_toMeasurable _ _, ∅, @MeasurableSet.empty _ (own Y), ae_eq_empty.2 N0⟩
  have hgood : ∀ ω ∉ N, IsCadlag (path Y ω) ∧ IsClock (infSet (path Y ω)) (path ℓ' ω) := fun ω hω =>
    by_contra fun h => hω (subset_toMeasurable _ _ h)
  refine ⟨fun t ω => if ω ∈ N then 0 else Y t ω, fun t ω => if ω ∈ N then t else ℓ' t ω, fun ω => if ω ∈ N then univ else infSet (path Y ω),
    fun t => @meas_cond _ _ (aug P (own Y)) _ _ hNc _ _ (@measurable_const _ _ _ (aug P (own Y)) _) (hY𝓗 t), fun ω => ?_,
    fun t => @meas_cond _ _ (aug P (own Y)) _ _ hNc _ _ (@measurable_const _ _ _ (aug P (own Y)) _) (hℓ𝓗 t), fun ω => ?_, ?_⟩
  · by_cases h : ω ∈ N
    · have e : path (fun t ω => if ω ∈ N then 0 else Y t ω) ω = fun _ => (0 : ℝ) := funext fun t => ite_eq_left h
      rw [e]; exact IsCadlag.const
    · have e : path (fun t ω => if ω ∈ N then 0 else Y t ω) ω = path Y ω := funext fun t => ite_eq_right h
      rw [e]; exact (hgood ω h).1
  · by_cases h : ω ∈ N
    · have e : path (fun (t : ℝ≥0) ω => if ω ∈ N then t else ℓ' t ω) ω = fun t => t := funext fun t => ite_eq_left h
      rw [e]; dsimp only; rw [ite_eq_left h]; exact isClock_id
    · have e : path (fun (t : ℝ≥0) ω => if ω ∈ N then t else ℓ' t ω) ω = path ℓ' ω := funext fun t => ite_eq_right h
      rw [e]; dsimp only; rw [ite_eq_right h]; exact (hgood ω h).2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 N0, hu] with ω h h2
    exact ⟨funext fun t => ite_eq_right h, by rw [h2]; exact funext fun t => ite_eq_right h⟩

/-- **32.L6a. Marks on all jumps**: the complete records are Poisson with intensity (32.1). -/
theorem n32_L6a {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t))) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    ∃ M : Measure (ℝ≥0 × Rec 𝓓), SigmaFinite M ∧ (∀ f, Measurable f → ∫⁻ q, f q ∂M = ladderInt p K Y P f) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (excRecord (path ℓ ω) (path Y ω) fun t => D t ω)) M P := by
  have hm : ∀ t, Measurable (Y t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hj := ae_jumpPath hp hY
  obtain ⟨M, hM1, hM2, hM3⟩ := (MoT.S32L5.n32_L5 hp hY h𝓕 hβ hℓ).1
  obtain ⟨X, m, F, hX, hcX, hmm, hcm, he⟩ := exists_good hp hY hm hβ hℓ
  have hf : ∀ᵐ ω ∂P, Fine (path X ω) (path m ω) := by
    filter_upwards [he, hj, (MoT.S32L1B.n32_L1b hp hY h𝓕).2, hℓ.clock] with ω ⟨e1, e2⟩ a b c
    rw [e1, e2]
    exact ⟨a, b, c⟩
  have hD' : CondIndepMarks P (aug P (MeasurableSpace.comap (path Y) MeasurableSpace.pi)) (fun ω => {t | jump (path X ω) t < 0}) D
      fun t ω => K (-jump (path X ω) t) := by
    intro n V hV hVJ hVi G hG A hA
    rw [marks_aug hD n V hV (by filter_upwards [hVJ, he] with ω a b; rw [← b.1]; exact a) hVi G hG A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with ω b
    rw [b.1]
  have h1 : IsPoisson (fun ω => markMeasure (gapLabels (path m ω)) (plainRec (path m ω) (path X ω))) M P :=
    isPoisson_congr hM3 (by filter_upwards [he] with ω b; rw [b.1, b.2])
  refine ⟨(M ⊗ₘ mk K).map (assoc 𝓓), (assoc 𝓓).sigmaFinite_map,
    fun f hf' => lintegral_assoc K (hj.mono fun ω h => h.cadlag) hM2 hf',
    isPoisson_congr (marked K aug_le hX hcX hmm hcm hf hD' h1) ?_⟩
  filter_upwards [he] with ω b
  rw [b.1, b.2]

end MoT.S32LM
