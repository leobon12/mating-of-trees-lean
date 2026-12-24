import MoT.S32L6CE
import MoT.SGAP

/-!
# 32.L6c, part J: the excursions of one path, and the marks for a version of the process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31

theorem clock_inv {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invR ℓ v) = v := by
  have hne : {t | v < ℓ t}.Nonempty := (h.top.eventually_gt_atTop v).exists
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have h1 : v < ℓ (invR ℓ v) := not_le.1 hlt
    have hpos : 0 < invR ℓ v := by
      refine pos_iff_ne_zero.2 fun e => ?_
      rw [e, h.zero] at h1
      exact not_lt_zero h1
    have h2 : ∀ᶠ t in 𝓝[<] invR ℓ v, v < ℓ t :=
      (h.cont.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    have : (𝓝[<] invR ℓ v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact absurd (csInf_le (OrderBot.bddBelow {t | v < ℓ t}) ht) (not_le.2 ht')
  · have h1 : invR ℓ v ∈ closure {t | v < ℓ t} := csInf_mem_closure hne (OrderBot.bddBelow _)
    have h2 : closure {t | v < ℓ t} ⊆ {t | v ≤ ℓ t} :=
      closure_minimal (fun t (ht : v < ℓ t) => ht.le) (isClosed_le continuous_const h.cont)
    exact h2 h1

theorem jump_neg {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (t : ℝ≥0) : jump (fun s => -y s) t = -jump y t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [jump, jump, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; ring
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    rw [jump, jump, leftLim_eq_of_tendsto (hy.tendsto_nhdsLT_leftLim t).neg]; ring

/-- The reversed excursions are cadlag with good codes. -/
theorem exc_facts {y : ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ≥0} (hy : IsCadlag y) (hj : ∀ t, jump y t ≤ 0) (hL : LadderPath y)
    (hc : IsClock (infSet y) ℓ) (h0 : (0 : ℝ≥0) ∈ infSet y) {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) :
    IsCadlag (backExc ℓ y v) ∧ Good (code (backExc ℓ y v)) := by
  have hi := clock_inv hc v
  have hg : IsGap (infSet y) (invL ℓ v) (invR ℓ v) := (MoT.SGAP.isGap_iff hc h0 _ _).2 ⟨by rwa [hi], by rw [hi], by rw [hi]⟩
  obtain ⟨h1, h2, -, -⟩ := hL.gap _ _ hg
  have e : backExc ℓ y v = back y (invL ℓ v) (invR ℓ v) := rfl
  rw [e]
  exact ⟨back_cadlag hy _ _, back_good hy h1 h2 hj⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The hypothesis on the marks passes to a version with the same paths. -/
theorem marks_congr {𝓓 : Type*} [MeasurableSpace 𝓓] {Y Y' : ℝ≥0 → Ω → ℝ} (he : ∀ᵐ ω ∂P, path Y' ω = path Y ω) {D : ℝ≥0 → Ω → 𝓓}
    {J : (ℝ≥0 → ℝ) → Set ℝ≥0} {κ : ℝ≥0 → (ℝ≥0 → ℝ) → Measure 𝓓}
    (h : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => J (path Y ω)) D fun t ω => κ t (path Y ω)) :
    CondIndepMarks P (MeasurableSpace.comap (path Y') MeasurableSpace.pi) (fun ω => J (path Y' ω)) D fun t ω => κ t (path Y' ω) := by
  intro n V hV hVJ hVi G hG A hA
  choose g hg hgV using fun i => (hV i).exists_eq_measurable_comp
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  have e1 : ∀ᵐ ω ∂P, ∀ i, V i ω = g i (path Y ω) := by
    filter_upwards [he] with ω hω i
    rw [hgV i, Function.comp_apply, hω]
  have h1 := h n (fun i ω => g i (path Y ω)) (fun i => (hg i).comp (comap_measurable _))
    (by filter_upwards [hVJ, e1, he] with ω a b c i; rw [← b i, ← c]; exact a i)
    (by filter_upwards [hVi, e1] with ω a b i j hij; exact a (by simpa only [b] using hij))
    (path Y ⁻¹' G₀) ⟨G₀, hG₀, rfl⟩ A hA
  have e2 : (path Y' ⁻¹' G₀ : Set Ω) =ᵐ[P] path Y ⁻¹' G₀ := by
    filter_upwards [he] with ω hω
    exact propext (by show path Y' ω ∈ G₀ ↔ path Y ω ∈ G₀; rw [hω])
  have e3 : ({ω | ∀ i, D (V i ω) ω ∈ A i} : Set Ω) =ᵐ[P] {ω | ∀ i, D (g i (path Y ω)) ω ∈ A i} := by
    filter_upwards [e1] with ω hω
    exact propext (by show (∀ i, D (V i ω) ω ∈ A i) ↔ ∀ i, D (g i (path Y ω)) ω ∈ A i; simp only [hω])
  rw [measure_congr (e2.inter e3), h1, setLIntegral_congr e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [e1, he] with ω a b
  simp only [a, b]

end MoT.S32L6C
