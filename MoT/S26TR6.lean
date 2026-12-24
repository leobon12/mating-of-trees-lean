import MoT.S26TR6A
import MoT.S26TR6B
import MoT.S04C0A
import MoT.S31B1B

/-!
# 26.Tr6: the selected jump

Only Campbell's formula for the Poisson process of the gap marks is needed, not the full Mecke
formula: `E ∑_v l_v 1{v ≤ m, l_v > δ} Φ(l_v, mark_v) = m n(1{l > δ} l Φ)`, and the polar form of the gap measure `n` (2.C10a, 2.C10b) gives
`m C limInt Φ`. For `Φ = 1` this is the total weight `m C`, so the normalized law of (size, mark) is the limit law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR6

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S02_C0
open MoT.S02C9 (Mk endp pts)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- Good versions of the path and of the clock, with the Poisson process of the marks and the polar form of its intensity. -/
theorem exists_good (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (hg : ∀ᵐ ω ∂P, GapClock (expo ρ / 2) (ancFree (path Z ω)) (path ℓ ω)) :
    ∃ (F : Ω → Set ℝ≥0) (Z₁ : ℝ≥0 → Ω → ℝ × ℝ) (ℓ₁ : ℝ≥0 → Ω → ℝ≥0), Good F Z₁ ℓ₁ ∧
      (∀ᵐ ω ∂P, path Z₁ ω = path Z ω ∧ path ℓ₁ ω = path ℓ ω) ∧ ∃ (n : Measure Mk) (c : ℝ), SigmaFinite n ∧ 0 < c * cStable (expo ρ) ∧
      (∀ f : ℝ≥0 × Mk → ℝ≥0∞, Measurable f → ∫⁻ ω, ∫⁻ x, f x ∂pts (path Z₁ ω) (path ℓ₁ ω) ∂P = ∫⁻ x, f x ∂leb.prod n) ∧
      ∀ f : Mk → ℝ≥0∞, Measurable f → ∫⁻ q, f q ∂n = ∑ b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) *
        ∫⁻ q, f q ∂coneExc σ ρ (Sk02x.axPt b l) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ', hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, hβ, hS⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨c, hc, hs⟩ := S02C9.sampled_stable hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  have hs1 : IsPosStablePair (expo ρ) c (fun v ω => Z' (invR (path ℓ' ω) v) ω) P := by
    have := hs 1 one_pos
    simp only [NNReal.coe_one, div_one, one_mul] at this
    exact this
  obtain ⟨μ, hμ⟩ := S02C10A.n2_C10a hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hs1
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS.good)
  have hgood : ∀ ω, ω ∉ A → Continuous (path Z' ω) ∧ IsClock (ancFree (path Z' ω)) (path ℓ' ω) := fun ω hω => by
    by_contra h
    exact hω (hA fun h' => h ⟨h'.1, h'.2.1⟩)
  set Z₁ : ℝ≥0 → Ω → ℝ × ℝ := fun t => A.piecewise (fun _ => 0) (Z' t) with hZ₁
  set ℓ₁ : ℝ≥0 → Ω → ℝ≥0 := fun t => A.piecewise (fun _ => t) (ℓ' t) with hℓ₁
  have b1 : ∀ {E : Type} (f g : Ω → E) {ω}, ω ∈ A → A.piecewise f g ω = f ω := fun f g _ h => piecewise_eq_of_mem A f g h
  have b2 : ∀ {E : Type} (f g : Ω → E) {ω}, ω ∉ A → A.piecewise f g ω = g ω := fun f g _ h => piecewise_eq_of_notMem A f g h
  have a1 : ∀ ω, ω ∈ A → path Z₁ ω = (fun _ => 0) ∧ path ℓ₁ ω = fun t => t := fun ω hω =>
    ⟨funext fun t => b1 (fun _ => 0) (Z' t) hω, funext fun t => b1 (fun _ => t) (ℓ' t) hω⟩
  have a2 : ∀ ω, ω ∉ A → path Z₁ ω = path Z' ω ∧ path ℓ₁ ω = path ℓ' ω := fun ω hω =>
    ⟨funext fun t => b2 (fun _ => 0) (Z' t) hω, funext fun t => b2 (fun _ => t) (ℓ' t) hω⟩
  have hid : IsClock (univ : Set ℝ≥0) fun t => t := ⟨continuous_id, monotone_id, rfl, tendsto_id, fun t =>
    ⟨fun _ ε hε => tsub_le_self.trans_lt (lt_add_of_pos_right t hε), fun _ => mem_univ t⟩⟩
  have hoff : ∀ᵐ ω ∂P, ω ∉ A := measure_eq_zero_iff_ae_notMem.1 hA0
  refine ⟨fun ω => if ω ∈ A then univ else ancFree (path Z' ω), Z₁, ℓ₁, ⟨fun t => ?_, fun ω => ?_, fun t => ?_, fun ω => ?_⟩, ?_, n, c, hn0,
    mul_pos hc (Pf.S27_F1.cStable_pos hS.hp), fun f hf => ?_, fun f hf => ?_⟩
  · exact Measurable.piecewise hAm measurable_const ((h𝓖.adapted t).mono (𝓖.le t) le_rfl)
  · by_cases hω : ω ∈ A
    · rw [(a1 ω hω).1]; exact continuous_const
    · rw [(a2 ω hω).1]; exact (hgood ω hω).1
  · exact Measurable.piecewise hAm measurable_const ((hℓ.adapted t).mono (𝓖.le t) le_rfl)
  · by_cases hω : ω ∈ A
    · rw [(a1 ω hω).2]; simp only [ite_eq_left hω]; exact hid
    · rw [(a2 ω hω).2]; simp only [ite_eq_right hω]; exact (hgood ω hω).2
  · filter_upwards [hoff, hae, hg, hℓ.gaps hS.h1] with ω h1 h2 h3 h4
    have e : path Z' ω = path Z ω := funext h2
    rw [hβ, e] at h4
    exact ⟨(a2 ω h1).1.trans e, (a2 ω h1).2.trans (S31B1.gapClock_unique h4 h3)⟩
  · rw [← POIA.lintegral_lintegral hS.hn hf]
    refine lintegral_congr_ae (hoff.mono fun ω h1 => ?_)
    dsimp only
    rw [(a2 ω h1).1, (a2 ω h1).2]
  · rw [hμ.decomp f hf]
    refine Finset.sum_congr rfl fun b _ => setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    rw [S24J.coneExc_eq hσ hρ (Sk02x.axPt_mem b hl) (S02C10B.n2_C10b hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hμ b hl)]

/-- The sum over the selected labels of a function of (size, mark) is an integral over the points (label, mark). -/
theorem wsum_mark {F : Ω → Set ℝ≥0} (h : Good F Z ℓ) (j : Side) (δ : ℝ) (m : ℝ≥0) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) (ω : Ω) :
    wsum ℓ Z j δ m (fun q => Φ (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2)) ω =
      ∫⁻ x, (Iic m).indicator 1 x.1 * val (ax j) δ Φ x.2 ∂pts (path Z ω) (path ℓ ω) := by
  have hf : Measurable fun x : ℝ≥0 × Mk => (Iic m).indicator (1 : ℝ≥0 → ℝ≥0∞) x.1 * val (ax j) δ Φ x.2 :=
    ((measurable_one.indicator measurableSet_Iic).comp measurable_fst).mul ((measurable_val _ _ hΦ).comp measurable_snd)
  have e : ∀ v, Pf.S02_C0.cr (ax j) (endp (gapMark (path ℓ ω) (path Z ω) v)) = jumpSize (path ℓ ω) (path Z ω) j v := fun v => by
    rw [S02C9.mark_endp (h.cont ω) (h.clock ω), ← coord_eq]; rfl
  rw [pts, S32L5.lintegral_markMeasure _ _ hf, wsum,
    tsum_subtype (selLabels (path ℓ ω) (path Z ω) j δ m) fun v => ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) *
      Φ (jumpSize (path ℓ ω) (path Z ω) j v, gapMark (path ℓ ω) (path Z ω) v),
    tsum_subtype (gapLabels (path ℓ ω)) fun v => (Iic m).indicator (1 : ℝ≥0 → ℝ≥0∞) v * val (ax j) δ Φ (gapMark (path ℓ ω) (path Z ω) v)]
  refine tsum_congr fun v => ?_
  by_cases h1 : v ∈ gapLabels (path ℓ ω)
  · rw [indicator_of_mem h1]
    by_cases h2 : v ≤ m
    · rw [indicator_of_mem (show v ∈ Iic m from h2), Pi.one_apply, one_mul]
      by_cases h3 : δ < jumpSize (path ℓ ω) (path Z ω) j v
      · have hx : gapMark (path ℓ ω) (path Z ω) v ∈ {q : Mk | δ < Pf.S02_C0.cr (ax j) (endp q)} := by rw [mem_ofPred_eq, e]; exact h3
        rw [indicator_of_mem (show v ∈ selLabels (path ℓ ω) (path Z ω) j δ m from ⟨h1, h2, h3⟩), val, indicator_of_mem hx, e]
      · have hx : gapMark (path ℓ ω) (path Z ω) v ∉ {q : Mk | δ < Pf.S02_C0.cr (ax j) (endp q)} := by rw [mem_ofPred_eq, e]; exact h3
        rw [indicator_of_notMem fun h4 : v ∈ selLabels (path ℓ ω) (path Z ω) j δ m => h3 h4.2.2, val, indicator_of_notMem hx]
    · rw [indicator_of_notMem fun h4 : v ∈ selLabels (path ℓ ω) (path Z ω) j δ m => h2 h4.2.1, indicator_of_notMem (show v ∉ Iic m from h2), zero_mul]
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h4 : v ∈ selLabels (path ℓ ω) (path Z ω) j δ m => h1 h4.1]

/-- **26.Tr6, the selected jump** . -/
theorem n26_Tr6 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ)
    (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P)
    (hc : ∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) (hg : ∀ᵐ ω ∂P, GapClock (expo ρ / 2) (ancFree (path Z ω)) (path ℓ ω))
    (j : Side) {δ : ℝ} (hδ : 0 < δ) {m : ℝ≥0} (hm0 : 0 < m),
    (∀ Φ : Ω × ℝ≥0 → ℝ≥0∞, Measurable Φ → AEMeasurable (fun ω => ∑' v : selLabels (path ℓ ω) (path Z ω) j δ m,
      ENNReal.ofReal (jumpSize (path ℓ ω) (path Z ω) j v) * Φ (ω, v)) P) ∧
    0 < selInt P ℓ Z j δ m 1 ∧ selInt P ℓ Z j δ m 1 < ⊤ ∧ (∃ N, IsSelected P ℓ Z j δ m N) ∧
    ∀ N, IsSelected P ℓ Z j δ m N →
      AEMeasurable (fun q : Ω × ℝ≥0 => (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2)) N ∧
      ∀ Φ : ℝ × MoT.S02C9.Mk → ℝ≥0∞, Measurable Φ →
        ∫⁻ q, Φ (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2) ∂N = limInt σ ρ j δ Φ := by
  intro Ω _ P _ σ ρ Z hσ hρ hZ ℓ _ _ hg j δ hδ m hm0
  obtain ⟨F, Z₁, ℓ₁, H, he, n, c, _, hc, hcam, hpol⟩ := exists_good hσ hρ hZ hg
  have hp : 1 < expo ρ := S02C9.expo_gt ⟨by linarith [hρ.1], hρ.2⟩
  set C : ℝ≥0∞ := m * ENNReal.ofReal (c * cStable (expo ρ) / ((expo ρ - 1) * δ ^ (expo ρ - 1))) with hC
  have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.2 hm0.ne')
    (ENNReal.ofReal_pos.2 (div_pos hc (mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)))).ne'
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have key : ∀ Φ : ℝ × Mk → ℝ≥0∞, Measurable Φ → selInt P ℓ₁ Z₁ j δ m
      (fun q => Φ (jumpSize (path ℓ₁ q.1) (path Z₁ q.1) j q.2, gapMark (path ℓ₁ q.1) (path Z₁ q.1) q.2)) = C * limInt σ ρ j δ Φ := fun Φ hΦ => by
    have h1 : Measurable ((Iic m).indicator (1 : ℝ≥0 → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iic
    have h2 := measurable_val (ax j) δ hΦ
    rw [selInt_eq, lintegral_congr (wsum_mark H j δ m hΦ), hcam (fun x => (Iic m).indicator 1 x.1 * val (ax j) δ Φ x.2)
        ((h1.comp measurable_fst).mul (h2.comp measurable_snd)),
      lintegral_prod_mul h1.aemeasurable h2.aemeasurable, lintegral_indicator_one measurableSet_Iic, S04C0.leb_Iic,
      int_val hσ hρ hp hc hpol j hδ hΦ, hC, mul_assoc]
  have hone : selInt P ℓ₁ Z₁ j δ m 1 = C := by
    have := key 1 measurable_one
    rwa [limInt_one hσ hρ hp j hδ, mul_one] at this
  have hone' : selInt P ℓ Z j δ m 1 = C := (selInt_congr he 1).symm.trans hone
  refine ⟨fun Φ hΦ => ⟨_, H.meas_sum hΦ, (wsum_congr he Φ).symm⟩, ?_, ?_, ?_, fun N hN => ?_⟩
  · rw [hone']; exact pos_iff_ne_zero.2 hC0
  · rw [hone']; exact lt_top_iff_ne_top.2 hCt
  · obtain ⟨N, hN⟩ := H.exists_selected (j := j) (δ := δ) (m := m) P (by rwa [hone]) (by rwa [hone])
    exact ⟨N, selected_congr he (by rwa [hone']) hN⟩
  · have heN := ae_sample hN (by rwa [hone']) he
    have hmm := (H.meas_size j).prodMk H.meas_mark
    have hee : (fun q : Ω × ℝ≥0 => (jumpSize (path ℓ q.1) (path Z q.1) j q.2, gapMark (path ℓ q.1) (path Z q.1) q.2)) =ᵐ[N]
        fun q => (jumpSize (path ℓ₁ q.1) (path Z₁ q.1) j q.2, gapMark (path ℓ₁ q.1) (path Z₁ q.1) q.2) :=
      heN.mono fun q hq => by dsimp only; rw [hq.1, hq.2]
    refine ⟨⟨_, hmm, hee⟩, fun Φ hΦ => ?_⟩
    have h1 := hN.int _ (hΦ.comp hmm)
    rw [hone', ← selInt_congr he, show selInt P ℓ₁ Z₁ j δ m (Φ ∘ fun q : Ω × ℝ≥0 => (jumpSize (path ℓ₁ q.1) (path Z₁ q.1) j q.2,
      gapMark (path ℓ₁ q.1) (path Z₁ q.1) q.2)) = _ from key Φ hΦ, mul_comm] at h1
    exact (lintegral_congr_ae (hee.mono fun q hq => congrArg Φ hq)).trans ((ENNReal.mul_right_inj hC0 hCt).1 h1)

end MoT.S26TR6
