import MoT.Num.N14Def

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

/-- A gap has no point of `E`, so the next gap starts after it. -/
theorem RealGap.right_le {E : Set ℝ} {l r l' r' : ℝ} (h : RealGap E l r) (h' : RealGap E l' r') (hl : l < l') : r ≤ l' := by
  by_contra hc
  have hE : l' ∈ E := h'.2.2.1.resolve_left (fun h0 => by linarith [h.1])
  exact disjoint_left.1 h.2.2.2.2 ⟨hl, not_le.1 hc⟩ hE

/-- The left end determines the gap. -/
theorem RealGap.right_unique {E : Set ℝ} {l r r' : ℝ} (h : RealGap E l r) (h' : RealGap E l r') : r = r' := by
  rcases lt_trichotomy r r' with hr | hr | hr
  · exact absurd h.2.2.2.1 (disjoint_left.1 h'.2.2.2.2 ⟨h.2.1, hr⟩)
  · exact hr
  · exact absurd h'.2.2.2.1 (disjoint_left.1 h.2.2.2.2 ⟨h'.2.1, hr⟩)

/-- Finitely many gaps of length at least `δ` start below `M`. -/
theorem finite_large_gaps (E : Set ℝ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ δ ≤ g.2 - g.1 ∧ g.1 ≤ M}.Finite := by
  set S := {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ δ ≤ g.2 - g.1 ∧ g.1 ≤ M}
  have key : ∀ g ∈ S, ∀ g' ∈ S, g.1 < g'.1 → ⌊g.1 / δ⌋ < ⌊g'.1 / δ⌋ := by
    intro g hg g' hg' hl
    have h1 := hg.1.right_le hg'.1 hl
    have h2 : g.1 / δ + 1 ≤ g'.1 / δ := by
      rw [div_add_one hδ.ne', div_le_div_iff_of_pos_right hδ]
      linarith [hg.2.1]
    have h3 := Int.floor_mono h2
    rw [Int.floor_add_one] at h3
    omega
  have hinj : InjOn (fun g : ℝ × ℝ => ⌊g.1 / δ⌋) S := by
    intro g hg g' hg' he
    rcases lt_trichotomy g.1 g'.1 with h | h | h
    · exact absurd he (key g hg g' hg' h).ne
    · exact Prod.ext h ((h ▸ hg.1).right_unique hg'.1)
    · exact absurd he (key g' hg' g hg h).ne'
  refine Finite.of_finite_image ((finite_Icc (0 : ℤ) ⌊M / δ⌋).subset ?_) hinj
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨Int.floor_nonneg.2 (div_nonneg hg.1.1 hδ.le), Int.floor_mono (div_le_div_of_nonneg_right hg.2.2 hδ.le)⟩

/-- Two measures on an open set `J ≠ ℝ`, finite on its compact sets, with the same integrals of test functions, are equal. -/
theorem measure_eq_of_tests {J : Set ℝ} (hJ : IsOpen J) (hne : Jᶜ.Nonempty) {m m' : Measure ℝ} (h : m Jᶜ = 0) (h' : m' Jᶜ = 0)
    (hf : ∀ K, IsCompact K → K ⊆ J → m K < ⊤) (hf' : ∀ K, IsCompact K → K ⊆ J → m' K < ⊤)
    (ht : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ J → ∫ x, φ x ∂m = ∫ x, φ x ∂m') : m = m' := by
  let χ : ℕ → ℝ → ℝ := fun n x =>
    max 0 (min 1 (n * Metric.infDist x Jᶜ - 1)) * max 0 (min 1 (n - |x|))
  let K : ℕ → Set ℝ := fun n => {x | 1 ≤ n * Metric.infDist x Jᶜ} ∩ Icc (-(n : ℝ)) n
  have hχc : ∀ n, Continuous (χ n) := fun n =>
    (continuous_const.max (continuous_const.min ((continuous_const.mul (Metric.continuous_infDist_pt _)).sub
      continuous_const))).mul (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
  have hKc : ∀ n, IsCompact (K n) := fun n => isCompact_Icc.inter_left
    (isClosed_le continuous_const (continuous_const.mul (Metric.continuous_infDist_pt _)))
  have hKJ : ∀ n, K n ⊆ J := by
    intro n x hx
    by_contra hc
    have h1 : (1 : ℝ) ≤ n * Metric.infDist x Jᶜ := hx.1
    rw [Metric.infDist_zero_of_mem (show x ∈ Jᶜ from hc), mul_zero] at h1
    exact not_lt.2 h1 one_pos
  have hχK : ∀ n x, x ∉ K n → χ n x = 0 := by
    intro n x hx
    simp only [K, mem_inter_iff, mem_setOf_eq, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h1 | h1
    · have : min (1 : ℝ) (n * Metric.infDist x Jᶜ - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [χ, max_eq_left this]
    · have h2 : (n : ℝ) < |x| := by
        rcases h1 with h1 | h1
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le h1 (le_abs_self x)
      have : min (1 : ℝ) (n - |x|) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [χ, max_eq_left this]
  have hχ0 : ∀ n x, 0 ≤ χ n x := fun n x => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hχ1 : ∀ n x, χ n x ≤ 1 := fun n x => mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _)
    (max_le zero_le_one (min_le_left _ _))
  -- the truncated measures are finite and agree
  have hfin : ∀ (μ : Measure ℝ), (∀ K, IsCompact K → K ⊆ J → μ K < ⊤) → ∀ n,
      IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (χ n x)) := by
    intro μ hμ n
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    refine lt_of_le_of_lt (lintegral_mono (g := (K n).indicator 1) fun x => ?_) ?_
    · by_cases hx : x ∈ K n
      · simpa [hx] using hχ1 n x
      · simp [hx, hχK n x hx]
    · rw [lintegral_indicator_one (hKc n).measurableSet]; exact hμ _ (hKc n) (hKJ n)
  have heq : ∀ n, m.withDensity (fun x => ENNReal.ofReal (χ n x)) = m'.withDensity (fun x => ENNReal.ofReal (χ n x)) := by
    intro n
    have := hfin m hf n
    have := hfin m' hf' n
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_
    have hm : ∀ μ : Measure ℝ, ∫ x, ψ x ∂μ.withDensity (fun x => ENNReal.ofReal (χ n x)) = ∫ x, χ n x * ψ x ∂μ := by
      intro μ
      rw [integral_withDensity_eq_integral_toReal_smul (hχc n).measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp [ENNReal.toReal_ofReal (hχ0 n _)]
    have hsub : tsupport (fun x => χ n x * ψ x) ⊆ K n :=
      closure_minimal (fun x hx => by
        by_contra hc
        exact hx (by simp [hχK n x hc])) (hKc n).isClosed
    rw [hm, hm]
    exact ht _ ((hχc n).mul ψ.continuous) ((hKc n).of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans (hKJ n))
  -- monotone convergence
  have hmono : ∀ x, Monotone fun n => ENNReal.ofReal (χ n x) := by
    intro x n k hnk
    have hc : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (le_max_left _ _) (le_max_left _ _))
    · exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_right hc Metric.infDist_nonneg) _))
    · exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hc _))
  have hsup : ∀ x ∈ J, ⨆ n, ENNReal.ofReal (χ n x) = 1 := by
    intro x hx
    have hd : 0 < Metric.infDist x Jᶜ := (hJ.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
    obtain ⟨n, hn⟩ := exists_nat_ge (max (2 / Metric.infDist x Jᶜ) (|x| + 1))
    have h1 : 2 ≤ (n : ℝ) * Metric.infDist x Jᶜ := (div_le_iff₀ hd).1 ((le_max_left _ _).trans hn)
    have h2 : |x| + 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn
    refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_one.2 (hχ1 k x)) (le_iSup_of_le n ?_)
    have e1 : min (1 : ℝ) (n * Metric.infDist x Jᶜ - 1) = 1 := min_eq_left (by linarith)
    have e2 : min (1 : ℝ) (n - |x|) = 1 := min_eq_left (by linarith)
    simp [χ, e1, e2]
  have key : ∀ μ : Measure ℝ, μ Jᶜ = 0 → ∀ s, MeasurableSet s →
      μ s = ⨆ n, (μ.withDensity fun x => ENNReal.ofReal (χ n x)) s := by
    intro μ hμ s hs
    simp only [withDensity_apply _ hs]
    rw [← lintegral_iSup (fun n => (hχc n).measurable.ennreal_ofReal) (fun n k hnk x => hmono x hnk)]
    have hae : ∀ᵐ x ∂μ.restrict s, ⨆ n, ENNReal.ofReal (χ n x) = 1 :=
      ae_restrict_of_ae (measure_mono_null (fun x hx hJx => hx (hsup x hJx)) hμ)
    rw [lintegral_congr_ae hae, setLIntegral_one]
  exact Measure.ext fun s hs => by rw [key m h s hs, key m' h' s hs]; simp only [heq]

/-- The limit of the counts is unique, so `mLim` is it. -/
theorem IsCountLimit.mLim_eq {γ w : ℝ} {J E : Set ℝ} {h : HField} {m : Measure ℝ} (H : IsCountLimit γ w J E h m) (hJ : IsOpen J)
    (hne : Jᶜ.Nonempty) : mLim γ w J E h = m := by
  have ex : ∃ m, IsCountLimit γ w J E h m := ⟨m, H⟩
  rw [mLim, dif_pos ex]
  have H' := ex.choose_spec
  exact measure_eq_of_tests hJ hne H'.supp H.supp (fun K hK hKJ => (H'.fin K hK hKJ).1) (fun K hK hKJ => (H.fin K hK hKJ).1)
    fun φ hφ hc hs => tendsto_nhds_unique (H'.lim φ hφ hc hs) (H.lim φ hφ hc hs)

end MoT.N14
