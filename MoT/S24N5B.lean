import MoT.S24N5A

/-!
# 24.N5b: finitely many windows, each seen only if `T'` exceeds its right end

Text 34-potential 192-199, 266-276.

The parts are indexed by the pattern `c i = (b_i < T')`, `c : Fin n → Bool` (the plan orders the right ends instead; the parts are the same). On the part
`c` the data are a function of the data of one window `[u,v]`: `u` the smallest `a_i` and `v` the largest `b_i` over the `i` with `c i`, and `[1,2]` if there
is no such `i`. Then the errors of 24.N5a are added.

* `OneWindow`: the conclusion of 24.N5a for all windows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N5B

open MoT.Lev MoT.Sk24
open QuantumZipper.TV (tvDist)

/-! ## The enclosing window of a pattern -/

section Pattern

variable {n : ℕ} (a b : Fin n → ℝ≥0)

/-- Which right ends are below `T`. -/
def pat (T : ℝ≥0) (i : Fin n) : Bool := decide (b i < T)

/-- One window `[u,v]` which contains all windows of the pattern, and whose right end is one of theirs if there is one. -/
theorem exists_window (hab : ∀ i, 0 < a i ∧ a i < b i) (c : Fin n → Bool) :
    ∃ w : ℝ≥0 × ℝ≥0, 0 < w.1 ∧ w.1 < w.2 ∧ ∀ i, c i = true → w.1 ≤ a i ∧ b i ≤ w.2 ∧ ∃ k, c k = true ∧ w.2 = b k := by
  let s : Finset (Fin n) := Finset.univ.filter fun i => c i = true
  rcases s.eq_empty_or_nonempty with h | h
  · refine ⟨(1, 2), one_pos, one_lt_two, fun i hi => ?_⟩
    have : i ∈ s := by simp [s, hi]
    simp [h] at this
  · obtain ⟨j, hj, h1⟩ := s.exists_min_image a h
    obtain ⟨k, hk, h2⟩ := s.exists_max_image b h
    refine ⟨(a j, b k), (hab j).1, (hab j).2.trans_le (h2 j hj), fun i hi => ?_⟩
    have : i ∈ s := by simp [s, hi]
    exact ⟨h1 i this, h2 i this, k, by simpa [s] using hk, rfl⟩

/-- The data of the windows of the pattern `c`, from the data of the window which begins at `u`. -/
def readOff (c : Fin n → Bool) (u : ℝ≥0) (d : ℝ × (ℝ × ℝ≥0 × (Fin 1 → C(ℝ≥0, ℂ)))) : ℝ × (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ))) :=
  (d.1, (d.2.1, d.2.2.1, fun i => if c i = true then window (d.2.2.2 0) (a i - u) (b i - a i) else 0))

theorem measurable_readOff (c : Fin n → Bool) (u : ℝ≥0) : Measurable (readOff a b c u) := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_pi_iff.2 fun i => ?_)))
  by_cases h : c i = true
  · simp only [h, ite_true]
    exact (measurable_window _ _).comp ((measurable_pi_apply 0).comp measurable_snd.snd.snd)
  · simp only [h]; exact measurable_const

/-- The condition on `T` which says that the pattern is `c`. -/
def patSet (c : Fin n → Bool) : Set (ℝ × (ℝ × ℝ≥0 × (Fin 1 → C(ℝ≥0, ℂ)))) := {d | pat b d.2.2.1 = c}

theorem measurableSet_patSet (c : Fin n → Bool) : MeasurableSet (patSet b c) := by
  have e : patSet b c = ⋂ i, {d | b i < d.2.2.1 ↔ c i = true} := by
    ext d
    refine Iff.trans (funext_iff (f := pat b d.2.2.1) (g := c)) (Iff.trans (forall_congr' fun i => ?_) mem_iInter.symm)
    exact Bool.eq_iff_iff.trans (iff_congr decide_eq_true_iff Iff.rfl)
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  have h : MeasurableSet {d : ℝ × (ℝ × ℝ≥0 × (Fin 1 → C(ℝ≥0, ℂ))) | b i < d.2.2.1} := measurableSet_lt measurable_const measurable_snd.snd.fst
  exact h.iff (MeasurableSet.const _)

/-- On the part of the pattern `c` the data of all windows are read off from the data of the enclosing window. -/
theorem seen_eq (hab : ∀ i, 0 < a i ∧ a i < b i) {c : Fin n → Bool} {u v : ℝ≥0}
    (hw : ∀ i, c i = true → u ≤ a i ∧ b i ≤ v ∧ ∃ k, c k = true ∧ v = b k) (x l : ℝ) {T : ℝ≥0} (hT : pat b T = c) {e : ℝ≥0 → ℂ}
    (he : Continuous e) : (x, seen a b l T e) = readOff a b c u (x, seen ![u] ![v] l T e) := by
  have hc : ∀ i, c i = true ↔ b i < T := fun i => by rw [← hT]; simp [pat]
  simp only [seen, readOff, Prod.mk.injEq, true_and]
  funext i
  by_cases h : c i = true
  · obtain ⟨h1, h2, k, h3, h4⟩ := hw i h
    have h5 : v < T := h4 ▸ (hc k).1 h3
    simp only [h, (hc i).1 h, ite_true, Matrix.cons_val_fin_one, h5]
    exact sub_window he h1 (hab i).2.le h2
  · simp [h, mt (hc i).2 h]

end Pattern

/-! ## The piece -/

section Setting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The conclusion of 24.N5a, for all windows. -/
def OneWindow (P : Measure Ω) (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) : Prop :=
  ∀ u v : ℝ≥0, 0 < u → u < v →
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z ![u] ![v] R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ ![u] ![v]) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z ![u] ![v] R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ ![u] ![v]))) atTop (𝓝 0)

omit mΩ in
theorem continuous_scaledPath {q : Ω × ℝ≥0} (h : Continuous (path Z q.1)) (R : ℝ≥0) : Continuous (scaledPath σ ρ Z R q) := by
  unfold scaledPath backPath
  exact ((Pf.S02_C0.continuous_whiten σ ρ).comp ((h.comp (by fun_prop)).sub continuous_const)).div_const _

/-- **24.N5b from 24.N5a**: finitely many windows from one window. -/
theorem of_oneWindow (h1 : OneWindow P σ ρ Z ℓ) (hc : ∀ᵐ q ∂recPot P ℓ, Continuous (path Z q.1)) {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, 0 < a i ∧ a i < b i) :
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z a b R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ a b) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b))) atTop (𝓝 0) := by
  choose w hw0 hw1 hw using exists_window a b hab
  have ht : ∀ᵐ q ∂tagLaw P ℓ Z, Continuous (path Z q.1) :=
    ((Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)).ae_le hc
  have hS := measurableSet_patSet b
  have hF := fun c => measurable_readOff a b c (w c).1
  have p1 : ∀ R : ℝ≥0, Pieces (tagLaw P ℓ Z) (scaledData σ ρ Z a b R) (fun c => scaledData σ ρ Z ![(w c).1] ![(w c).2] R)
      (fun q => pat b (q.2 / R ^ 2)) (patSet b) (fun c => readOff a b c (w c).1) := fun R => by
    filter_upwards [ht] with q hq c
    exact ⟨Iff.rfl, fun h => seen_eq a b hab (hw c) _ _ h (continuous_scaledPath hq R)⟩
  have p2 : Pieces (gammaTwo.prod (gapLaw σ ρ)) (gapData σ ρ a b) (fun c => gapData σ ρ ![(w c).1] ![(w c).2])
      (fun q => pat b q.2.2.2) (patSet b) (fun c => readOff a b c (w c).1) :=
    Eventually.of_forall fun q c => ⟨Iff.rfl, fun h => seen_eq a b hab (hw c) _ _ h ((Pf.S02_C0.continuous_whiten σ ρ).comp q.2.2.1.continuous)⟩
  have m1 := fun c => h1 (w c).1 (w c).2 (hw0 c) (hw1 c)
  refine ⟨fun R hR => aem_pieces (p1 R) (fun c => (m1 c).1 R hR) hS hF, aem_pieces p2 (fun c => (m1 c).2.1) hS hF, ?_⟩
  have hs : Tendsto (fun R : ℝ≥0 => ∑ c, tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z ![(w c).1] ![(w c).2] R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ ![(w c).1] ![(w c).2]))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun c _ => (m1 c).2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hac : cond (tagLaw P ℓ Z) (longSide Z R) ≪ tagLaw P ℓ Z := cond_absolutelyContinuous
  exact tv_pieces (hac.ae_le (p1 R)) p2 (fun c => ((m1 c).1 R hR).mono_ac hac) (fun c => (m1 c).2.1) hS hF

end Setting

theorem n24_N5b : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {n : ℕ} (a b : Fin n → ℝ≥0) (hab : ∀ i, 0 < a i ∧ a i < b i),
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z a b R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ a b) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => QuantumZipper.TV.tvDist ((ProbabilityTheory.cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b))) atTop (𝓝 0) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n a b hab
  exact of_oneWindow (fun u v hu huv => MoT.S24N5A.n24_N5a hσ hρ hZ h𝓕 hβ hℓ hu huv) (recPot_ae hℓ hZ.cont) a b hab

end MoT.S24N5B
