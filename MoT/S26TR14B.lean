import MoT.Pf.S26_Tr5a

/-!
# 26.Tr14, part B: for a planar motion the levels of the one-sided minima are null

`later b n y`: at some time the coordinate `b` has a running minimum with the value `y`, and the other coordinate stays at or above its value for the
time `1/(n+1)` afterwards. A fixed `y < 0` is almost surely not such a level, by the strong Markov property at the first time at which the coordinate
is at most `y`: right after it both coordinates go below. Fubini gives a null set of levels. With `S26_Tr5a.levels_null` this is `ae_levels`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S26TR14

open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C5 MoT.Pf.S24_N1 MoT.Pf.S26_Tr5a

/-- The time `1/(n+1)`. -/
def stepAt (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

theorem stepAt_pos (n : ℕ) : 0 < stepAt n := inv_pos.2 (by positivity)

/-- A running minimum of the coordinate `b` at the level `y`, after which the other coordinate stays above for the time `1/(n+1)`. -/
def later (b : Bool) (n : ℕ) (y : ℝ) : Set C(ℝ≥0, ℝ × ℝ) :=
  {f | ∃ t, cr b (f t) = y ∧ (∀ u, cr b (f t) ≤ cr b (f (min u t))) ∧ ∀ u, cr (!b) (f t) ≤ cr (!b) (f (t + min u (stepAt n)))}

private theorem isClosed_congr {Y : Type*} [TopologicalSpace Y] {A B : Set Y} (h : IsClosed A) (e : A = B) : IsClosed B := e ▸ h

theorem isClosed_later {Y : Type*} [TopologicalSpace Y] {g : Y → C(ℝ≥0, ℝ × ℝ)} {l : Y → ℝ} (hg : Continuous g) (hl : Continuous l) (b : Bool) (n : ℕ) :
    IsClosed {q : Y × ℝ≥0 | cr b (g q.1 q.2) = l q.1 ∧ (∀ u, cr b (g q.1 q.2) ≤ cr b (g q.1 (min u q.2))) ∧
      ∀ u, cr (!b) (g q.1 q.2) ≤ cr (!b) (g q.1 (q.2 + min u (stepAt n)))} := by
  have h : ∀ (c : Bool) {k : Y × ℝ≥0 → ℝ≥0}, Continuous k → Continuous fun q => cr c (g q.1 (k q)) := fun c k hk =>
    (continuous_coord_eval c).comp ((hg.comp continuous_fst).prodMk hk)
  refine (isClosed_eq (h b continuous_snd) (hl.comp continuous_fst)).inter (IsClosed.inter ?_ ?_)
  · refine isClosed_congr (isClosed_iInter fun u : ℝ≥0 => isClosed_le (h b continuous_snd) (h b ((continuous_const (y := u)).min continuous_snd))) ?_
    ext q; exact mem_iInter
  · refine isClosed_congr (isClosed_iInter fun u : ℝ≥0 => isClosed_le (h (!b) continuous_snd)
      (h (!b) (continuous_snd.add (continuous_const (y := min u (stepAt n)))))) ?_
    ext q; exact mem_iInter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The first time at which the coordinate `b` is at most `y` is a stopping time. -/
theorem stopping_hit {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (b : Bool) (y : ℝ) :
    IsStoppingTime 𝓕 fun ω => ((sInf {t | cr b (W t ω) ≤ y} : ℝ≥0) : WithTop ℝ≥0) := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hcl : IsClosed {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | cr b (q.1 q.2) ≤ y} := isClosed_le (continuous_coord_eval b) continuous_const
  intro t
  set N : Set Ω := {ω | ∀ s, y < cr b (W s ω)} with hN
  have hNm : MeasurableSet N := by
    have e : N = (pathC W hWc ⁻¹' {f | ∃ s, (f, s) ∈ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | cr b (q.1 q.2) ≤ y}})ᶜ := by
      ext ω; simp [hN, pathC]
    rw [e]
    exact ((measurable_pathC hWc hWm) (measurableSet_ex hcl)).compl
  have hN0 : P N = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_unbounded_below hσ hW] with ω h hω
    obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := h y
    cases b
    · exact absurd (hω s') (not_lt.2 hs'.le)
    · exact absurd (hω s) (not_lt.2 hs.le)
  have e : {ω | ((sInf {t | cr b (W t ω) ≤ y} : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      stopC W hWc t ⁻¹' {f | ∃ s ∈ Icc 0 t, (f, s) ∈ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | cr b (q.1 q.2) ≤ y}} ∪ N := by
    ext ω
    have hst : ∀ s ∈ Icc (0 : ℝ≥0) t, stopC W hWc t ω s = W s ω := fun s hs => by
      change W (min s t) ω = W s ω
      rw [min_eq_left hs.2]
    have hc : IsClosed {t | cr b (W t ω) ≤ y} := isClosed_le ((cr b).continuous.comp (hWc ω)) continuous_const
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_preimage]
    constructor
    · intro h
      rcases eq_empty_or_nonempty {t | cr b (W t ω) ≤ y} with h0 | h0
      · exact Or.inr fun s => not_le.1 fun hs => (eq_empty_iff_forall_notMem.1 h0 s) hs
      · refine Or.inl ⟨_, ⟨zero_le, h⟩, ?_⟩
        rw [hst _ ⟨zero_le, h⟩]
        exact hc.csInf_mem h0 (OrderBot.bddBelow _)
    · rintro (⟨s, hs, h⟩ | h)
      · rw [hst s hs] at h
        exact (csInf_le (s := {t | cr b (W t ω) ≤ y}) (OrderBot.bddBelow _) h).trans hs.2
      · have h0 : {t | cr b (W t ω) ≤ y} = ∅ := eq_empty_iff_forall_notMem.2 fun s hs => absurd (h s) (not_lt.2 hs)
        rw [h0, NNReal.sInf_empty]; exact zero_le
  rw [e]
  refine MeasurableSet.union ?_ (𝓕.mono zero_le _ (hW𝓕.null N hNm hN0))
  exact measurable_stopC hW𝓕 hWc t (isClosed_ex 0 t hcl).measurableSet

/-- A fixed level is almost surely not of this kind. -/
theorem later_null {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (b : Bool) (n : ℕ) (y : ℝ) :
    P (pathC W hWc ⁻¹' later b n y) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hS := stopping_hit hσ hW hW𝓕 hWc b y
  obtain ⟨hY, -, -⟩ := isPlanarBM_restart hσ hρ hW hW𝓕 hWc _ hS
  filter_upwards [ae_oscillates hσ hY] with ω h
  rintro ⟨t, h1, h2, h3⟩
  change cr b (W t ω) = y at h1
  have h2 : ∀ u, cr b (W t ω) ≤ cr b (W (min u t) ω) := h2
  have h3 : ∀ u, cr (!b) (W t ω) ≤ cr (!b) (W (t + min u (stepAt n)) ω) := h3
  set S : ℝ≥0 := sInf {t | cr b (W t ω) ≤ y} with hSd
  have hc : IsClosed {t | cr b (W t ω) ≤ y} := isClosed_le ((cr b).continuous.comp (hWc ω)) continuous_const
  have hSm : cr b (W S ω) ≤ y := hc.csInf_mem ⟨t, h1.le⟩ (OrderBot.bddBelow _)
  have hSt : S ≤ t := csInf_le (OrderBot.bddBelow _) h1.le
  have osc : ∀ (c : Bool) (ε : ℝ≥0), 0 < ε → ∃ u ∈ Ioo 0 ε, cr c (W (S + u) ω) < cr c (W S ω) := by
    intro c ε hε
    obtain ⟨-, ⟨u, hu, hu'⟩, -, ⟨v, hv, hv'⟩⟩ := h ε hε
    cases c
    · exact ⟨v, hv, sub_neg.1 hv'⟩
    · exact ⟨u, hu, sub_neg.1 hu'⟩
  obtain hlt | heq := hSt.lt_or_eq
  · obtain ⟨u, hu, hu'⟩ := osc b (t - S) (tsub_pos_of_lt hlt)
    have h4 := h2 (S + u)
    rw [min_eq_left (by rw [← add_tsub_cancel_of_le hSt]; exact add_le_add_right hu.2.le S)] at h4
    linarith
  · obtain ⟨u, hu, hu'⟩ := osc (!b) (stepAt n) (stepAt_pos n)
    have h4 := h3 u
    rw [min_eq_left hu.2.le, ← heq] at h4
    linarith

/-- The levels of the coordinate `b` at simultaneous running minima, and at running minima after which the other coordinate stays above. -/
def oneSided (b : Bool) (f : ℝ≥0 → ℝ × ℝ) : Set ℝ :=
  {y | ∃ t, cr b (f t) = y ∧ (∀ u ≤ t, cr b (f t) ≤ cr b (f u)) ∧
    ((∀ u ≤ t, cr (!b) (f t) ≤ cr (!b) (f u)) ∨ ∃ n, ∀ u ≤ stepAt n, cr (!b) (f t) ≤ cr (!b) (f (t + u)))}

/-- **Almost surely these levels are a null set.** -/
theorem ae_levels {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (b : Bool) :
    ∀ᵐ ω ∂P, volume (oneSided b (path Z ω)) = 0 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, 𝓖, hW, hW𝓖, hWc, -, hWm, hae⟩ := good hZ
  have hCm := measurable_pathC hWc hWm
  have key : ∀ n, ∀ᵐ ω ∂P, volume {y | pathC W hWc ω ∈ later b n y} = 0 := by
    intro n
    have hMm : MeasurableSet {p : Ω × ℝ | pathC W hWc p.1 ∈ later b n p.2} := by
      have h1 : MeasurableSet {p : C(ℝ≥0, ℝ × ℝ) × ℝ | p.1 ∈ later b n p.2} :=
        measurableSet_ex (isClosed_later (Y := C(ℝ≥0, ℝ × ℝ) × ℝ) continuous_fst continuous_snd b n)
      exact (hCm.prodMap measurable_id) h1
    refine Measure.measure_ae_null_of_prod_null (s := {p : Ω × ℝ | pathC W hWc p.1 ∈ later b n p.2}) ?_
    rw [Measure.prod_apply_symm hMm]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => later_null hσ hρ' hW hW𝓖 hWc b n y)
  filter_upwards [hae, ae_all_iff.2 key, levels_null hσ hρ hZ] with ω e h1 h2
  have h3 : volume ((fun t => cr b (Z t ω)) '' simMin (path Z ω)) = 0 := by
    cases b
    · exact h2.2
    · exact h2.1
  refine measure_mono_null ?_ (measure_union_null h3 (measure_iUnion_null h1))
  rintro y ⟨t, h4, h5, h6 | ⟨n, h6⟩⟩
  · refine Or.inl ⟨t, fun s hs => ?_, h4⟩
    cases b
    · exact ⟨h6 s hs, h5 s hs⟩
    · exact ⟨h5 s hs, h6 s hs⟩
  · refine Or.inr (mem_iUnion.2 ⟨n, t, ?_⟩)
    have e' : ∀ s, pathC W hWc ω s = path Z ω s := fun s => (congrFun e s).symm
    simp only [e']
    exact ⟨h4, fun u => h5 _ (min_le_right _ _), fun u => h6 _ (min_le_right _ _)⟩

end MoT.S26TR14
