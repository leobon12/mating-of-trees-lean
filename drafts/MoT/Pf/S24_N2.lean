import MoT.Pf.S24_N2d
import MoT.Pf.S24_N1
import MoT.Pf.S02_B7
import MoT.Pf.S02_C0b

/-!
# Number 24.N2: the occupation time of the set near the simultaneous running minima

`C^δ[0,t] = δ^{-p} leb{s ≤ t | both heights of Z above its running minima are < δ}` tends in probability to `C₀ ℓ_t` as `δ ↓ 0`, uniformly
on compact time intervals, with `C₀ > 0`, and `E (C^δ[0,M])²` is bounded in `δ`.

The inputs are 24.N1 (the running minima are regenerative of index `1 - p/2`) and 2.B7 (the gaps form a Poisson process). 2.B7 gives the
marks as càdlàg paths; they are read here as continuous paths.
-/

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S24_N2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev MoT.Sec24N2 MoT.POIA MoT.Pf.S02_B7 MoT.Pf.S02_C0 MoT.Pf.S02_C5

/-! ## Càdlàg marks as continuous marks -/

open Classical in
/-- A continuous path is read as it is, any other path as zero. -/
def toCp (q : CadPath (ℝ × ℝ)) : C(ℝ≥0, ℝ × ℝ) := if h : Continuous q.1 then ⟨q.1, h⟩ else 0

/-- A càdlàg path which is uniformly continuous on a dense set of each `[0,N]` is continuous. -/
lemma continuous_iff_dense (q : CadPath (ℝ × ℝ)) :
    Continuous q.1 ↔ ∀ N m : ℕ, ∃ k : ℕ, ∀ i j : ℕ, dq i ≤ N → dq j ≤ N → dist (dq i) (dq j) < 1 / (k + 1 : ℝ) →
      dist (q.1 (dq i)) (q.1 (dq j)) ≤ 1 / (m + 1 : ℝ) := by
  constructor
  · intro h N m
    have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).uniformContinuousOn_of_continuous h.continuousOn
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / (m + 1 : ℝ)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, fun i j hi hj hd => (H _ ⟨zero_le, hi⟩ _ ⟨zero_le, hj⟩ (hd.trans hk)).le⟩
  · intro h
    have hne : ∀ x : ℝ≥0, (𝓝[Ioi x ∩ range dq] x).NeBot := by
      intro x
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : Ioi x ⊆ closure (Ioi x ∩ range dq) :=
        (TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioi
      have h2 := closure_mono h1
      rw [closure_closure, closure_Ioi] at h2
      exact h2 self_mem_Ici
    have hlim : ∀ x : ℝ≥0, Tendsto q.1 (𝓝[Ioi x ∩ range dq] x) (𝓝 (q.1 x)) := fun x =>
      (q.2.isRightContinuous x).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)
    refine continuous_iff_continuousAt.2 fun x₀ => Metric.continuousAt_iff.2 fun ε hε => ?_
    set N : ℕ := ⌈x₀⌉₊ + 2 with hN
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨k, hk⟩ := h N m
    have hk0 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    refine ⟨min (1 / (k + 1 : ℝ)) 1, lt_min hk0 one_pos, fun {x} hx => ?_⟩
    have hxN : ∀ y : ℝ≥0, dist y x₀ < 1 → y < N := by
      intro y hy
      have h1 : (y : ℝ) - x₀ < 1 := (le_abs_self _).trans_lt hy
      have h2 : (x₀ : ℝ) ≤ (⌈x₀⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil x₀
      rw [← NNReal.coe_lt_coe, hN]; push_cast; linarith
    have hx1 := hxN x (hx.trans_le (min_le_right _ _))
    have hx0 := hxN x₀ (by simp)
    have := hne x
    have := hne x₀
    have hd : dist x x₀ < 1 / (k + 1 : ℝ) := hx.trans_le (min_le_left _ _)
    have h1 : Tendsto (fun p : ℝ≥0 × ℝ≥0 => dist (q.1 p.1) (q.1 p.2))
        ((𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀)) (𝓝 (dist (q.1 x) (q.1 x₀))) :=
      ((hlim x).comp tendsto_fst).dist ((hlim x₀).comp tendsto_snd)
    have h2 : dist (q.1 x) (q.1 x₀) ≤ 1 / (m + 1 : ℝ) := by
      refine le_of_tendsto h1 ?_
      have h3 : ∀ᶠ p in (𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀), dist p.1 p.2 < 1 / (k + 1 : ℝ) := by
        have h4 : Tendsto (fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2)
            ((𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀)) (𝓝 (dist x x₀)) :=
          (tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right nhdsWithin_le_nhds)
        exact h4.eventually_lt_const hd
      have h5 : ∀ y : ℝ≥0, y < N → ∀ᶠ d in 𝓝[Ioi y ∩ range dq] y, d ∈ range dq ∧ d ≤ N := fun y hy => by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with d h1 h2
        exact ⟨h1.2, le_of_lt h2⟩
      filter_upwards [h3, (h5 x hx1).prod_mk (h5 x₀ hx0)] with p hp hp'
      obtain ⟨⟨⟨i, hi⟩, hiN⟩, ⟨j, hj⟩, hjN⟩ := hp'
      rw [← hi, ← hj] at hp ⊢
      exact hk i j (hi ▸ hiN) (hj ▸ hjN) hp
    exact h2.trans_lt (hm.trans (half_lt_self hε))

lemma measurableSet_continuous_cad : MeasurableSet {q : CadPath (ℝ × ℝ) | Continuous q.1} := by
  have he : ∀ t, Measurable fun q : CadPath (ℝ × ℝ) => q.1 t := fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe
  have e : {q : CadPath (ℝ × ℝ) | Continuous q.1} = ⋂ N : ℕ, ⋂ m : ℕ, ⋃ k : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
      {q | dq i ≤ N → dq j ≤ N → dist (dq i) (dq j) < 1 / (k + 1 : ℝ) →
        dist (q.1 (dq i)) (q.1 (dq j)) ≤ 1 / (m + 1 : ℝ)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact continuous_iff_dense q
  rw [e]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  refine MeasurableSet.imp (MeasurableSet.const _) (MeasurableSet.imp (MeasurableSet.const _)
    (MeasurableSet.imp (MeasurableSet.const _) (measurableSet_le ((he _).dist (he _)) measurable_const)))

lemma measurable_toCp : Measurable toCp := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun q : CadPath (ℝ × ℝ) => toCp q t) = {q | Continuous q.1}.indicator fun q => q.1 t := by
    funext q
    by_cases h : Continuous q.1
    · rw [indicator_of_mem (show q ∈ {q : CadPath (ℝ × ℝ) | Continuous q.1} from h), toCp, dif_pos h]; rfl
    · rw [indicator_of_notMem (show q ∉ {q : CadPath (ℝ × ℝ) | Continuous q.1} from h), toCp, dif_neg h]; rfl
  rw [e]
  exact ((measurable_pi_apply t).comp measurable_subtype_coe).indicator measurableSet_continuous_cad

lemma toCp_toD {f : ℝ≥0 → ℝ × ℝ} (hf : Continuous f) : toCp (toD f) = toC f := by
  have h1 : (toD f).1 = f := by rw [toD, dif_pos hf.isCadlag]
  rw [toCp, toC, dif_pos hf, dif_pos (h1.symm ▸ hf : Continuous (toD f).1)]
  ext1 t
  exact congrFun h1 t

/-- The map of the marks. -/
def markMap (x : ℝ≥0 × (CadPath (ℝ × ℝ) × ℝ≥0)) : ℝ≥0 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) := Prod.map id (Prod.map toCp id) x

lemma measurable_markMap : Measurable markMap := measurable_id.prodMap (measurable_toCp.prodMap measurable_id)

lemma map_markMeasure (l : ℝ≥0 → ℝ≥0) {x : ℝ≥0 → ℝ × ℝ} (hx : Continuous x) :
    (markMeasure (gapLabels l) (gapMarkC l x)).map markMap = markMeasure (gapLabels l) (gapMark l x) := by
  unfold markMeasure
  rw [Measure.map_sum measurable_markMap.aemeasurable]
  congr 1
  funext v
  rw [Measure.map_dirac' measurable_markMap]
  have hc : ∀ a b : ℝ≥0, Continuous (piece x a b) := fun a b =>
    (hx.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  change Measure.dirac ((v : ℝ≥0), toCp (toD (piece x (invL l v) (invR l v))), invR l v - invL l v) = _
  rw [toCp_toD (hc _ _)]
  rfl

lemma isPoisson_congr {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N N' : Ω → Measure S}
    {M : Measure S} (h : IsPoisson N M P) (e : ∀ᵐ ω ∂P, N ω = N' ω) : IsPoisson N' M P where
  law A hA hM := (h.law A hA hM).congr (e.mono fun ω hω => by simp only [hω])
  indep n A hA hM hd := (h.indep n A hA hM hd).congr fun i => e.mono fun ω hω => by simp only [hω]

/-! ## The inputs, for a continuous version of the Brownian motion -/

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

lemma exists_core (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ (W : ℝ≥0 → Ω → ℝ × ℝ) (hWc : ∀ ω, Continuous fun t => W t ω) (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)),
      SigmaFinite n ∧ Core σ ρ β W hWc 𝓕 ℓ n P ∧ ∀ᵐ ω ∂P, path Z ω = path W ω := by
  obtain ⟨W, hWm, hWc, hW0, hae⟩ := exists_cont_version hZ
  have hpath : ∀ᵐ ω ∂P, path Z ω = path W ω := hae.mono fun ω hω => funext fun t => (hω t).symm
  obtain ⟨hreg, hindex⟩ := MoT.Pf.S24_N1.simMin_regen hσ hρ hZ h𝓕
  have hidx := hindex β ℓ hβ hℓ
  have hβ1 : β < 1 := by rw [hidx]; linarith [(expo_bounds hρ).1]
  obtain ⟨m, hm, hm0, htail, -, -, hpois⟩ := MoT.Pf.S02_B7.lemma_2_2_cadlagPath hreg hβ.1 hβ1 hℓ
  -- the filtration and the version
  have hnull : ∀ {t : ℝ≥0} {f g : Ω → ℝ × ℝ}, f =ᵐ[P] g → Measurable g → Measurable[𝓕 t] f → Measurable[𝓕 t] g := by
    intro t f g hfg hg hf s hs
    have hdiff : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → A =ᵐ[P] B → MeasurableSet[𝓕 t] A →
        MeasurableSet[𝓕 t] B := by
      intro A B hA hB hAB hAt
      obtain ⟨h1, h2⟩ := ae_eq_set.1 hAB
      have h0 : (0 : ℝ≥0) ≤ t := zero_le
      have m1 := 𝓕.mono h0 _ (h𝓕.null _ (hA.diff hB) h1)
      have m2 := 𝓕.mono h0 _ (h𝓕.null _ (hB.diff hA) h2)
      have e : B = (A \ (A \ B)) ∪ (B \ A) := by
        ext ω
        by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
      rw [e]
      exact (hAt.diff m1).union m2
    refine hdiff (f ⁻¹' s) (g ⁻¹' s) ((hf.mono (𝓕.le t) le_rfl) hs) (hg hs) ?_ (hf hs)
    filter_upwards [hfg] with ω hω
    change (f ω ∈ s) = (g ω ∈ s)
    rw [hω]
  have hfilt : IsIncrFilt 𝓕 W P := by
    refine ⟨fun t => ?_, fun t => ?_, h𝓕.null⟩
    · exact hnull (hae.mono fun ω hω => (hω t).symm) (hWm t) (h𝓕.adapted t)
    · have h := h𝓕.indep t
      rw [Indep_iff] at h ⊢
      rintro A B hA ⟨C, hC, rfl⟩
      have e : (fun ω (u : ℝ≥0) => W (t + u) ω - W t ω) ⁻¹' C =ᵐ[P] (fun ω (u : ℝ≥0) => Z (t + u) ω - Z t ω) ⁻¹' C := by
        filter_upwards [hae] with ω hω
        change ((fun u => W (t + u) ω - W t ω) ∈ C) = ((fun u => Z (t + u) ω - Z t ω) ∈ C)
        simp only [hω]
      rw [measure_congr (ae_eq_set_inter (ae_eq_refl A) e), measure_congr e]
      exact h A _ hA ⟨C, hC, rfl⟩
  -- the marks
  set n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) := m.map (Prod.map toCp id) with hn
  have hφ : Measurable (Prod.map toCp (id : ℝ≥0 → ℝ≥0)) := measurable_toCp.prodMap measurable_id
  have hsf : SigmaFinite n := by
    set S : ℕ → Set (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) := fun k => {q | q.2 = 0} ∪ {q | 1 / ((k : ℝ≥0) + 1) < q.2} with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      (measurableSet_eq_fun measurable_snd measurable_const).union (measurableSet_lt measurable_const measurable_snd)
    refine ⟨⟨⟨S, fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
    · rw [hn, Measure.map_apply hφ (hSm k)]
      have hsub : (Prod.map toCp id) ⁻¹' S k ⊆
          {q : CadPath (ℝ × ℝ) × ℝ≥0 | q.2 = 0} ∪ {q | (1 / ((k : ℝ) + 1)) < (q.2 : ℝ)} := by
        rintro q (h | h)
        · exact Or.inl h
        · refine Or.inr ?_
          have h' := NNReal.coe_lt_coe.2 (show 1 / ((k : ℝ≥0) + 1) < q.2 from h)
          push_cast at h'
          exact h'
      refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
      rw [hm0, zero_add, htail _ (by positivity)]
      exact ENNReal.ofReal_lt_top
    · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
      rcases eq_or_ne q.2 0 with h | h
      · exact ⟨0, Or.inl h⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos_iff_ne_zero.2 h)
      exact ⟨k, Or.inr hk⟩
  have hpoisW : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (pathC W hWc ω)))
      (leb.prod n) P := by
    have h1 := isPoisson_map hpois measurable_markMap
    have e : (leb.prod m).map markMap = leb.prod n := by
      have : SFinite leb := by unfold leb; infer_instance
      have h := Measure.map_prod_map leb m measurable_id hφ
      rw [Measure.map_id] at h
      exact h.symm
    rw [e] at h1
    refine isPoisson_congr h1 (hpath.mono fun ω hω => ?_)
    change (markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path Z ω))).map markMap = _
    rw [hω, map_markMeasure _ (show Continuous (path W ω) from hWc ω)]
    rfl
  refine ⟨W, hWc, n, hsf, ⟨hσ, hρ, isPlanarBM_congr hZ hae, hfilt, hW0, hidx,
    fun t => (hℓ.adapted t).mono (𝓕.le t) le_rfl, ?_, ?_, hpoisW⟩, hpath⟩
  · filter_upwards [hℓ.clock, hpath] with ω h1 h2
    change IsClock (simMin (path W ω)) (path ℓ ω)
    rwa [← h2]
  · filter_upwards [hℓ.gaps hβ1, hpath] with ω h1 h2
    change GapClock β (simMin (path W ω)) (path ℓ ω)
    rwa [← h2]

/-! ## The theorems -/

theorem occTendsto (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ t : ℝ≥0, TendstoInMeasure P (fun δ ω => occ (expo ρ) (path Z ω) δ t) (𝓝[>] (0 : ℝ))
        (fun ω => C₀ * (ℓ t ω : ℝ))) ∧
      ∀ M : ℝ≥0, ∃ K < (⊤ : ℝ≥0∞), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∫⁻ ω, ENNReal.ofReal (occ (expo ρ) (path Z ω) δ M ^ 2) ∂P ≤ K := by
  obtain ⟨W, hWc, n, hn, C, hpath⟩ := exists_core hσ hρ hZ h𝓕 hβ hℓ
  refine ⟨Cnst n, Cnst_pos C, fun t => ?_, fun M => ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (core_uniform C t hε) (fun _ => zero_le)
      fun δ => measure_mono_ae (hpath.mono fun ω hω h => ?_)
    change ε ≤ dist (occ (expo ρ) (path Z ω) δ t) (Cnst n * (ℓ t ω : ℝ)) at h
    rw [hω, Real.dist_eq] at h
    exact ⟨t, le_rfl, h⟩
  · obtain ⟨K, hK, h⟩ := core_moment C M
    refine ⟨K, hK, fun δ hδ _ => ?_⟩
    refine (lintegral_congr_ae (hpath.mono fun ω hω => ?_)).trans_le (h δ hδ)
    simp only [hω]
    rfl

theorem occUniform (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (M : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun δ : ℝ => P {ω | ∃ t ≤ M, ε ≤ |occ (expo ρ) (path Z ω) δ t - C₀ * (ℓ t ω : ℝ)|})
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨W, hWc, n, hn, C, hpath⟩ := exists_core hσ hρ hZ h𝓕 hβ hℓ
  refine ⟨Cnst n, Cnst_pos C, fun M ε hε => ?_⟩
  refine (core_uniform C M hε).congr fun δ => measure_congr (hpath.mono fun ω hω => ?_)
  change (∃ t ≤ M, ε ≤ |occ (expo ρ) (path W ω) δ t - Cnst n * (ℓ t ω : ℝ)|) =
    (∃ t ≤ M, ε ≤ |occ (expo ρ) (path Z ω) δ t - Cnst n * (ℓ t ω : ℝ)|)
  rw [hω]

end MoT.Pf.S24_N2
