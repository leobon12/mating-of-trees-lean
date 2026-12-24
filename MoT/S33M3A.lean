import MoT.S32L6CF
import MoT.Pf.S27_F1a

/-!
# 33.M3, part A: images of random point measures, and limits of laws of point measures

* `kmap g n`: the image of `n` by `g`, measurable also when `g` depends on `n`;
* `lim_law`: if the points of a random point measure converge almost surely and the laws do not change, the limit has this law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.POIA MoT.S32L6C MoT.Pf.S27_F1

section Bands
variable {S T X : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace X] {sz : S → ℝ}

/-- The points sorted by size: size at most `0`, and the bands of positive sizes. -/
def Bd (sz : S → ℝ) : ℕ → Set S
  | 0 => {s | sz s ≤ 0}
  | i + 1 => {s | sz s ∈ band i}

theorem measurableSet_Bd (h : Measurable sz) : ∀ i, MeasurableSet (Bd sz i)
  | 0 => h measurableSet_Iic
  | i + 1 => h (measurableSet_band i)

omit [MeasurableSpace S] in
theorem band_pos {i : ℕ} {z : ℝ} (h : z ∈ band i) : 0 < z := (lev_pos i).trans h.1

omit [MeasurableSpace S] in
theorem disjoint_Bd : Pairwise (Function.onFun Disjoint (Bd sz)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun s hi hj => hij ?_
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact absurd (band_pos (show sz s ∈ band j from hj)) (not_lt.2 hi)
  · exact absurd (band_pos (show sz s ∈ band i from hi)) (not_lt.2 hj)
  · rw [band_unique (show sz s ∈ band i from hi) hj]

omit [MeasurableSpace S] in
theorem iUnion_Bd : ⋃ i, Bd sz i = univ := by
  refine eq_univ_of_forall fun s => mem_iUnion.2 ?_
  rcases le_or_gt (sz s) 0 with h | h
  · exact ⟨0, h⟩
  · obtain ⟨i, hi⟩ := exists_band h
    exact ⟨i + 1, hi⟩

/-- The image of `n` by `g`, put together from the bands. -/
def kmap (h : Measurable sz) (g : S → T) (n : Measure S) : Measure T :=
  Measure.sum fun i => n (Bd sz i) • (nrm (Bd sz i) (measurableSet_Bd h i) n).map g

theorem kmap_apply (h : Measurable sz) {g : S → T} (hg : Measurable g) (n : Measure S) {A : Set T} (hA : MeasurableSet A) :
    kmap h g n A = integ (measurableSet_Bd h) n fun s => A.indicator 1 (g s) := by
  simp only [kmap, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul, integ]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply hg hA, ← lintegral_indicator_one (hg hA)]
  rfl

theorem measurable_kmap (h : Measurable sz) {N : X → Measure S} (hN : Measurable N) {G : X × S → T} (hG : Measurable G) :
    Measurable fun x => kmap h (fun s => G (x, s)) (N x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun x => kmap h (fun s => G (x, s)) (N x) A) =
      fun x => integ (measurableSet_Bd h) (N x) fun s => A.indicator 1 (G (x, s)) :=
    funext fun x => kmap_apply h (hG.comp measurable_prodMk_left) _ hA
  rw [e]
  exact measurable_integ _ hN (F := fun p : X × S => A.indicator 1 (G p)) ((measurable_one.indicator hA).comp hG)

theorem kmap_eq (h : Measurable sz) {g : S → T} (hg : Measurable g) {n : Measure S} (hn : ∀ i, n (Bd sz i) ≠ ⊤) :
    kmap h g n = n.map g := by
  refine Measure.ext fun A hA => ?_
  rw [kmap_apply h hg n hA, integ_eq _ disjoint_Bd iUnion_Bd hn, Measure.map_apply hg hA, ← lintegral_indicator_one (hg hA)]
  rfl

/-- "Almost every point of `N x` has the property `G x`" is measurable in `x`, up to points of infinite bands. -/
theorem measurableSet_ae_pts (h : Measurable sz) {N : X → Measure S} (hN : Measurable N) {G : Set (X × S)} (hG : MeasurableSet G) :
    MeasurableSet {x | (∀ i, N x (Bd sz i) ≠ ⊤) ∧ N x {s | (x, s) ∉ G} = 0} := by
  have h1 : MeasurableSet {x | ∀ i, N x (Bd sz i) ≠ ⊤} := by
    rw [ofPred_forall]
    exact .iInter fun i => ((Measure.measurable_coe (measurableSet_Bd h i)).comp hN) (measurableSet_singleton ⊤).compl
  have h2 := measurable_integ (measurableSet_Bd h) hN (F := Gᶜ.indicator 1) (measurable_one.indicator hG.compl)
  have h3 : {x | (∀ i, N x (Bd sz i) ≠ ⊤) ∧ N x {s | (x, s) ∉ G} = 0} = {x | ∀ i, N x (Bd sz i) ≠ ⊤} ∩
      {x | integ (measurableSet_Bd h) (N x) (fun s => Gᶜ.indicator 1 (x, s)) = 0} := by
    ext x
    refine and_congr_right fun hx => ?_
    have h4 : MeasurableSet {s | (x, s) ∉ G} := measurable_prodMk_left hG.compl
    rw [mem_ofPred_eq, integ_eq _ disjoint_Bd iUnion_Bd hx, ← lintegral_indicator_one h4]
    rfl
  rw [h3]
  exact h1.inter (h2 (measurableSet_singleton 0))

end Bands

/-! ## Limits of laws -/

section Limit
variable {Ω V C : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [PseudoEMetricSpace V] [MeasurableSpace V]
  [BorelSpace V] [MeasurableSpace C] {sz : C → ℝ}

/-- Continuous functions which increase to the indicator of an open set. -/
def tent (U : Set V) (m : ℕ) (v : V) : ℝ≥0∞ := min (m * Metric.infEDist v Uᶜ) 1

theorem measurable_tent (U : Set V) (m : ℕ) : Measurable (tent U m) :=
  (measurable_infEDist.const_mul _).min measurable_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_tent (U : Set V) (m : ℕ) : Continuous (tent U m) :=
  ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top m)).comp Metric.continuous_infEDist).min continuous_const

omit [MeasurableSpace V] [BorelSpace V] in
theorem monotone_tent (U : Set V) (v : V) : Monotone fun m => tent U m v := fun m n h =>
  min_le_min_right _ (mul_le_mul' (by exact_mod_cast h) le_rfl)

omit [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_tent {U : Set V} (hU : IsOpen U) (v : V) :
    Tendsto (fun m => tent U m v) atTop (𝓝 (U.indicator (1 : V → ℝ≥0∞) v)) := by
  by_cases hv : v ∈ U
  · have h0 : Metric.infEDist v Uᶜ ≠ 0 := fun h => (Metric.mem_iff_infEDist_zero_of_closed hU.isClosed_compl).2 h hv
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt h0 ENNReal.one_ne_top
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [indicator_of_mem hv, tent, min_eq_right]
    · rfl
    · exact hm.le.trans (mul_le_mul' (by exact_mod_cast hn) le_rfl)
  · have : Metric.infEDist v Uᶜ = 0 := Metric.infEDist_zero_of_mem hv
    simp [tent, this, hv]

/-- The measures which are finite on every band and have no point of size at most `0`. -/
def Nice (sz : C → ℝ) : Set (Measure (V × C)) := {M | ∀ j, M (univ ×ˢ Bd sz j) ≠ ⊤}

omit [PseudoEMetricSpace V] [BorelSpace V] in
theorem measurableSet_nice (h : Measurable sz) : MeasurableSet (Nice sz : Set (Measure (V × C))) := by
  rw [Nice, ofPred_forall]
  exact .iInter fun j => (Measure.measurable_coe (MeasurableSet.univ.prod (measurableSet_Bd h j))) (measurableSet_singleton ⊤).compl

/-- The boxes: an open set, a measurable set, a band. -/
abbrev Box (V C : Type*) [PseudoEMetricSpace V] [MeasurableSpace C] : Type _ := {U : Set V // IsOpen U} × {K : Set C // MeasurableSet K} × ℕ

/-- The set of a box. -/
def Box.set (sz : C → ℝ) (i : Box V C) : Set (V × C) := i.1.1 ×ˢ (i.2.1.1 ∩ Bd sz i.2.2)

theorem Box.meas (h : Measurable sz) (i : Box V C) : MeasurableSet (i.set sz) :=
  i.1.2.measurableSet.prod (i.2.1.2.inter (measurableSet_Bd h _))

/-- A family of nice measures is measurable if the values on boxes are. -/
theorem measurable_of_box {E : Type*} [MeasurableSpace E] (h : Measurable sz) {W : E → Measure (V × C)}
    (hW : ∀ e j, W e (univ ×ˢ Bd sz j) ≠ ⊤) (hbox : ∀ i : Box V C, Measurable fun e => W e (i.set sz)) : Measurable W := by
  have hB : ∀ j, MeasurableSet (univ ×ˢ Bd sz j : Set (V × C)) := fun j => MeasurableSet.univ.prod (measurableSet_Bd h j)
  have hband : ∀ j, ∀ A : Set (V × C), MeasurableSet A → Measurable fun e => W e (A ∩ univ ×ˢ Bd sz j) := by
    intro j A hA
    have huniv : Measurable fun e => W e (univ ×ˢ Bd sz j) := by
      have := hbox (⟨univ, isOpen_univ⟩, ⟨univ, MeasurableSet.univ⟩, j)
      simpa only [Box.set, univ_inter] using this
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ => Measurable fun e => W e (A ∩ univ ×ˢ Bd sz j))
      (s := image2 (· ×ˢ ·) {U : Set V | IsOpen U} {K : Set C | MeasurableSet K})
      (generateFrom_eq_prod (BorelSpace.measurable_eq (α := V)).symm MeasurableSpace.generateFrom_measurableSet
        ⟨fun _ => univ, fun _ => isOpen_univ, iUnion_const univ⟩ isCountablySpanning_measurableSet).symm
      (isPiSystem_isOpen.prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_ ?_ ?_ A hA
    · simp only [empty_inter, measure_empty]
      exact measurable_const
    · rintro _ ⟨U, hU, K, hK, rfl⟩
      have := hbox (⟨U, hU⟩, ⟨K, hK⟩, j)
      simpa only [Box.set, prod_inter_prod, inter_univ] using this
    · intro t ht ih
      have e : (fun e => W e (tᶜ ∩ univ ×ˢ Bd sz j)) = fun e => W e (univ ×ˢ Bd sz j) - W e (t ∩ univ ×ˢ Bd sz j) := by
        funext e
        rw [← measure_sdiff inter_subset_right (ht.inter (hB j)).nullMeasurableSet (measure_ne_top_of_subset inter_subset_right (hW e j))]
        congr 1
        ext p
        simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [e]
      exact huniv.sub ih
    · intro f hf hfm ih
      have e : (fun e => W e ((⋃ i, f i) ∩ univ ×ˢ Bd sz j)) = fun e => ∑' i, W e (f i ∩ univ ×ˢ Bd sz j) := by
        funext e
        rw [iUnion_inter, measure_iUnion (fun a b hab => (hf hab).mono inter_subset_left inter_subset_left) fun i => (hfm i).inter (hB j)]
      rw [e]
      exact Measurable.tsum ih
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun e => W e A) = fun e => ∑' j, W e (A ∩ univ ×ˢ Bd sz j) := by
    funext e
    rw [← measure_iUnion]
    · rw [← inter_iUnion, ← prod_iUnion, iUnion_Bd, univ_prod_univ, inter_univ]
    · exact fun a b hab => (Disjoint.set_prod_right (disjoint_Bd hab) _ _).mono inter_subset_right inter_subset_right
    · exact fun j => hA.inter (hB j)
  rw [e]
  exact Measurable.tsum fun j => hband j A hA

/-- The σ-algebra of nice measures is generated by the values on boxes. -/
theorem nice_gen (h : Measurable sz) : (inferInstance : MeasurableSpace (Nice sz : Set (Measure (V × C)))) ≤
    MeasurableSpace.comap (fun (M : (Nice sz : Set (Measure (V × C)))) (i : Box V C) => M.1 (i.set sz)) MeasurableSpace.pi := by
  have := @measurable_of_box V C _ _ _ _ sz _ (MeasurableSpace.comap
    (fun (M : (Nice sz : Set (Measure (V × C)))) (i : Box V C) => M.1 (i.set sz)) MeasurableSpace.pi) h (fun M => M.1) (fun M => M.2)
    fun i => measurable_comap_coord (fun (i : Box V C) (M : (Nice sz : Set (Measure (V × C)))) => M.1 (i.set sz)) i
  exact measurable_iff_comap_le.1 this

/-- Two laws on nice measures agree if the Laplace transforms on boxes do. -/
theorem ext_box (h : Measurable sz) {μ ν : Measure (Measure (V × C))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ M ∂μ, M ∈ (Nice sz : Set (Measure (V × C)))) (hν : ∀ᵐ M ∂ν, M ∈ (Nice sz : Set (Measure (V × C))))
    (hl : ∀ (F : Finset (Box V C)) (k : Box V C → ℕ),
      ∫⁻ M, nexp (∑ i ∈ F, k i * M (i.set sz)) ∂μ = ∫⁻ M, nexp (∑ i ∈ F, k i * M (i.set sz)) ∂ν) : μ = ν := by
  set G : Set (Measure (V × C)) := Nice sz with hGdef
  have hG : MeasurableSet G := measurableSet_nice (V := V) h
  have hrec : ∀ ρ : Measure (Measure (V × C)), (∀ᵐ M ∂ρ, M ∈ G) →
      (ρ.comap (Subtype.val : G → Measure (V × C))).map Subtype.val = ρ := fun ρ hρ => by
    rw [map_comap_subtype_coe hG, Measure.restrict_eq_self_of_ae_mem hρ]
  have hf : ∀ ρ : Measure (Measure (V × C)), IsFiniteMeasure ρ → IsFiniteMeasure
      (ρ.comap (Subtype.val : G → Measure (V × C))) := fun ρ hρ =>
    ⟨by rw [comap_subtype_coe_apply hG]; exact measure_lt_top _ _⟩
  have := hf μ inferInstance
  have := hf ν inferInstance
  have key : μ.comap (Subtype.val : G → Measure (V × C)) = ν.comap Subtype.val := by
    refine ext_of_nexp (I := Box V C) (φ := fun i M => M.1 (i.set sz))
      (fun i => (Measure.measurable_coe (i.meas h)).comp measurable_subtype_coe) (nice_gen h) fun F k => ?_
    have h1 := lintegral_subtype_comap (μ := μ) hG fun M => nexp (∑ i ∈ F, k i * M (i.set sz))
    have h2 := lintegral_subtype_comap (μ := ν) hG fun M => nexp (∑ i ∈ F, k i * M (i.set sz))
    rw [h1, h2, Measure.restrict_eq_self_of_ae_mem hμ, Measure.restrict_eq_self_of_ae_mem hν]
    exact hl F k
  rw [← hrec μ hμ, ← hrec ν hν, key]

/-- The test function of a family of boxes with open sets replaced by tents. -/
def tst (sz : C → ℝ) (F : Finset (Box V C)) (k : Box V C → ℕ) (m : ℕ) (p : V × C) : ℝ≥0∞ :=
  ∑ i ∈ F, k i * (tent i.1.1 m p.1 * (i.2.1.1 ∩ Bd sz i.2.2).indicator 1 p.2)

theorem measurable_tst (h : Measurable sz) (F : Finset (Box V C)) (k : Box V C → ℕ) (m : ℕ) : Measurable (tst sz F k m) :=
  Finset.measurable_fun_sum _ fun i _ => (((measurable_tent _ m).comp measurable_fst).mul
    ((measurable_one.indicator (i.2.1.2.inter (measurableSet_Bd h _))).comp measurable_snd)).const_mul _

theorem tendsto_tst (h : Measurable sz) (F : Finset (Box V C)) (k : Box V C → ℕ) (M : Measure (V × C)) :
    Tendsto (fun m => ∫⁻ p, tst sz F k m p ∂M) atTop (𝓝 (∑ i ∈ F, k i * M (i.set sz))) := by
  have e : ∑ i ∈ F, k i * M (i.set sz) = ∫⁻ p, ∑ i ∈ F, k i * (i.set sz).indicator 1 p ∂M := by
    rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (i.meas h)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (i.meas h)), lintegral_indicator_one (i.meas h)]
  rw [e]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun m => (measurable_tst h F k m).aemeasurable) (.of_forall fun p m n hmn => ?_)
    (.of_forall fun p => ?_)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (mul_le_mul' (monotone_tent _ _ hmn) le_rfl)
  · refine tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.natCast_ne_top _))
    have e2 : (i.set sz).indicator (1 : V × C → ℝ≥0∞) p =
        (i.1.1.indicator (1 : V → ℝ≥0∞) p.1) * (i.2.1.1 ∩ Bd sz i.2.2).indicator 1 p.2 := by
      by_cases h1 : p.1 ∈ i.1.1 <;> by_cases h2 : p.2 ∈ i.2.1.1 ∩ Bd sz i.2.2 <;> simp [Box.set, indicator, h1, h2, mem_prod]
    rw [e2]
    refine ENNReal.Tendsto.mul_const (tendsto_tent i.1.2 p.1) (Or.inr ?_)
    by_cases h2 : p.2 ∈ i.2.1.1 ∩ Bd sz i.2.2 <;> simp [indicator, h2]

omit [PseudoEMetricSpace V] [BorelSpace V] in
/-- A point measure with finitely many points above each positive size. -/
theorem sum_nice {I : Type*} {z : I → V} {c : I → C} (h : Measurable sz) (h0 : ∀ i, 0 < sz (c i))
    (hf : ∀ δ : ℝ, 0 < δ → {i | δ < sz (c i)}.Finite) : (Measure.sum fun i => Measure.dirac (z i, c i)) ∈ (Nice sz : Set (Measure (V × C))) := by
  intro j
  have hB : MeasurableSet (univ ×ˢ Bd sz j : Set (V × C)) := MeasurableSet.univ.prod (measurableSet_Bd h j)
  rw [Measure.sum_apply _ hB]
  have hsub : ∃ s : Finset I, ∀ i ∉ s, c i ∉ Bd sz j := by
    rcases j with _ | j
    · exact ⟨∅, fun i _ hi => absurd (h0 i) (not_lt.2 hi)⟩
    · exact ⟨(hf _ (lev_pos j)).toFinset, fun i hi hi' => hi ((hf _ (lev_pos j)).mem_toFinset.2 hi'.1)⟩
  obtain ⟨s, hs⟩ := hsub
  rw [tsum_eq_sum (s := s) fun i hi => by
    rw [Measure.dirac_apply' _ hB, indicator_of_notMem]
    exact fun hm => hs i hi hm.2]
  exact (ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _).ne

/-- **Limits of laws of point measures.** The points `(z n i, c i)` of `Mn n` converge to those of `M`; all `Mn n` have the law of `M'`.
Then `M` has the law of `M'`. -/
theorem lim_law (h : Measurable sz) {M' M : Ω → Measure (V × C)} {Mn : ℕ → Ω → Measure (V × C)}
    (hl : ∀ n, IdentDistrib (Mn n) M' P P) (hM : AEMeasurable M P)
    (hr : ∀ᵐ ω ∂P, ∃ (I : Type) (z : ℕ → I → V) (z0 : I → V) (c : I → C), (∀ i, 0 < sz (c i)) ∧
      (∀ δ : ℝ, 0 < δ → {i | δ < sz (c i)}.Finite) ∧ (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (z0 i))) ∧
      (∀ n, Mn n ω = Measure.sum fun i => Measure.dirac (z n i, c i)) ∧ M ω = Measure.sum fun i => Measure.dirac (z0 i, c i)) :
    IdentDistrib M M' P P := by
  have hM' := (hl 0).aemeasurable_snd
  refine ⟨hM, hM', ?_⟩
  have : IsFiniteMeasure (P.map M) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map M') := Measure.isFiniteMeasure_map _ _
  have hG := measurableSet_nice (V := V) h
  have n1 : ∀ᵐ ω ∂P, M ω ∈ (Nice sz : Set (Measure (V × C))) := by
    filter_upwards [hr] with ω hω
    obtain ⟨I, z, z0, c, h0, hf, -, -, h4⟩ := hω
    exact h4 ▸ sum_nice h h0 hf
  have n2 : ∀ᵐ ω ∂P, M' ω ∈ (Nice sz : Set (Measure (V × C))) := by
    refine (hl 0).ae_snd (p := fun M => M ∈ (Nice sz : Set (Measure (V × C)))) hG ?_
    filter_upwards [hr] with ω hω
    obtain ⟨I, z, z0, c, h0, hf, -, h3, -⟩ := hω
    exact h3 0 ▸ sum_nice h h0 hf
  refine ext_box h ((ae_map_iff hM hG).2 n1) ((ae_map_iff hM' hG).2 n2) fun F k => ?_
  have hF : Measurable fun M : Measure (V × C) => nexp (∑ i ∈ F, k i * M (i.set sz)) :=
    measurable_nexp.comp (Finset.measurable_fun_sum _ fun i _ => (Measure.measurable_coe (i.meas h)).const_mul _)
  rw [lintegral_map' hF.aemeasurable hM, lintegral_map' hF.aemeasurable hM']
  have hI : ∀ m, Measurable fun M : Measure (V × C) => ∫⁻ p, tst sz F k m p ∂M := fun m =>
    Measure.measurable_lintegral (measurable_tst h F k m)
  have step : ∀ m, ∫⁻ ω, nexp (∫⁻ p, tst sz F k m p ∂M ω) ∂P = ∫⁻ ω, nexp (∫⁻ p, tst sz F k m p ∂M' ω) ∂P := by
    intro m
    have h1 : ∀ n, ∫⁻ ω, nexp (∫⁻ p, tst sz F k m p ∂Mn n ω) ∂P = ∫⁻ ω, nexp (∫⁻ p, tst sz F k m p ∂M' ω) ∂P := fun n =>
      ((hl n).comp (measurable_nexp.comp (hI m))).lintegral_eq
    have h2 := tendsto_lintegral_nexp (P := P) (X := fun n ω => ∫⁻ p, tst sz F k m p ∂Mn n ω)
      (Y := fun ω => ∫⁻ p, tst sz F k m p ∂M ω) (fun n => (hI m).comp_aemeasurable (hl n).aemeasurable_fst) (by
        filter_upwards [hr] with ω hω
        obtain ⟨I, z, z0, c, h0, hf, hz, h3, h4⟩ := hω
        have hs : ∃ s : Finset I, ∀ i ∉ s, ∀ v, tst sz F k m (v, c i) = 0 := by
          have hb : ∀ j, {i | c i ∈ Bd sz j}.Finite := by
            rintro (_ | j)
            · exact Set.finite_empty.subset fun i hi => absurd (h0 i) (not_lt.2 hi)
            · exact (hf _ (lev_pos j)).subset fun i hi => hi.1
          have hfin : (⋃ b ∈ F, {i | c i ∈ Bd sz b.2.2}).Finite := F.finite_toSet.biUnion fun b _ => hb _
          refine ⟨hfin.toFinset, fun i hi v => Finset.sum_eq_zero fun b hbF => ?_⟩
          have : c i ∉ b.2.1.1 ∩ Bd sz b.2.2 := fun hc => hi (hfin.mem_toFinset.2 (mem_biUnion hbF hc.2))
          simp [indicator, this]
        obtain ⟨s, hs⟩ := hs
        have e : ∀ y : I → V, ∫⁻ p, tst sz F k m p ∂(Measure.sum fun i => Measure.dirac (y i, c i)) =
            ∑ i ∈ s, tst sz F k m (y i, c i) := fun y => by
          rw [lintegral_sum_measure]
          simp only [lintegral_dirac' _ (measurable_tst h F k m)]
          exact tsum_eq_sum fun i hi => hs i hi _
        simp only [h3, h4, e]
        refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun b _ => ?_
        refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (((continuous_tent _ m).tendsto _).comp (hz i)) (Or.inr ?_))
          (Or.inr (ENNReal.natCast_ne_top _))
        by_cases h2 : c i ∈ b.2.1.1 ∩ Bd sz b.2.2 <;> simp [indicator, h2])
    simp only [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have t1 := tendsto_lintegral_nexp (P := P) (fun m => (hI m).comp_aemeasurable hM) (.of_forall fun ω => tendsto_tst h F k (M ω))
  have t2 := tendsto_lintegral_nexp (P := P) (fun m => (hI m).comp_aemeasurable hM') (.of_forall fun ω => tendsto_tst h F k (M' ω))
  exact tendsto_nhds_unique (t1.congr step) t2

end Limit

end MoT.S33M3
