import MoT.Pf.S27_F3b

/-!
# 27.F3 (b): the strong Markov property of the path and of the marked path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → Ω → 𝓓} {K : Kernel ℝ 𝓓} [IsMarkovKernel K]
variable {Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}

theorem f1_no_negative_jumps (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ jump (path X ω) t := by
  obtain ⟨N, -, -, hae⟩ := stable_jumps hX hp one_pos
  exact hae.mono fun ω h => h.2.1

/-! ## Stopping times -/

lemma measurable_of_stopping {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) : Measurable S := by
  refine measurable_of_Iic fun t => 𝓕.le t _ ?_
  have := hS t
  simp only [WithTop.coe_le_coe] at this
  exact this

lemma inter_lt_of_inter_le {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0} {E : Set Ω}
    (h : ∀ s, MeasurableSet[𝓕 s] (E ∩ {ω | S ω ≤ s})) (t : ℝ≥0) : MeasurableSet[𝓕 t] (E ∩ {ω | S ω < t}) := by
  have e : E ∩ {ω | S ω < t} = ⋃ q : {q : ℚ // Real.toNNReal q < t}, E ∩ {ω | S ω ≤ Real.toNNReal (q.1 : ℝ)} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, -, h3, h4⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 h2
      exact ⟨⟨q, h4⟩, h1, h3.le⟩
    · rintro ⟨q, h1, h2⟩
      exact ⟨h1, h2.trans_lt q.2⟩
  rw [e]
  exact MeasurableSet.iUnion fun q => 𝓕.mono q.2.le _ (h _)

lemma measurable_nat_index {β : Type*} [MeasurableSpace β] {g : ℕ → Ω → β} (hg : ∀ k, Measurable (g k)) {k : Ω → ℕ}
    (hk : Measurable k) : Measurable fun ω => g (k ω) ω := by
  intro B hB
  have e : (fun ω => g (k ω) ω) ⁻¹' B = ⋃ j, k ⁻¹' {j} ∩ g j ⁻¹' B := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun j => (hk (measurableSet_singleton j)).inter (hg j hB)

lemma measurable_at_up {β : Type*} [MeasurableSpace β] {Z : ℝ≥0 → Ω → β} (hZ : ∀ s, Measurable (Z s)) {S : Ω → ℝ≥0}
    (hS : Measurable S) (n : ℕ) : Measurable fun ω => Z (up n (S ω)) ω :=
  measurable_nat_index (g := fun k ω => Z (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω)
    (k := fun ω => ⌊S ω * 2 ^ n⌋₊) (fun _ => hZ _) ((hS.mul_const _).nat_floor)

/-- The strong Markov property of a family of random vectors at a stopping time. -/
lemma of_strong {ι : Type*} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ι → ℝ} (hZm : ∀ s, Measurable (Z s))
    (hind : ∀ d, Indep (𝓕 d) (MeasurableSpace.comap (Z d) MeasurableSpace.pi) P)
    (hlaw : ∀ d, IdentDistrib (Z d) (Z 0) P P) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0))
    (hcont : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => Z (up n (S ω)) ω i) atTop (𝓝 (Z (S ω) ω i))) :
    IdentDistrib (fun ω => Z (S ω) ω) (Z 0) P P ∧
      Indep hS.measurableSpace (MeasurableSpace.comap (fun ω => Z (S ω) ω) MeasurableSpace.pi) P := by
  have hSm := measurable_of_stopping hS
  have hm : AEMeasurable (fun ω => Z (S ω) ω) P := by
    refine ⟨fun ω i => liminf (fun n => Z (up n (S ω)) ω i) atTop, ?_,
      hcont.mono fun ω h => funext fun i => ((h i).liminf_eq).symm⟩
    exact Measurable.of_eval fun i => Measurable.liminf fun n =>
      (measurable_pi_apply i).comp (measurable_at_up hZm hSm n)
  have hSle : ∀ s, MeasurableSet[𝓕 s] (univ ∩ {ω | S ω ≤ s}) := by
    intro s
    have := hS s
    simp only [WithTop.coe_le_coe] at this
    rwa [univ_inter]
  have hSlt : ∀ t, MeasurableSet[𝓕 t] {ω | S ω < t} := fun t => by
    simpa only [univ_inter] using inter_lt_of_inter_le hSle t
  have hlaw' : P.map (fun ω => Z (S ω) ω) = P.map (Z 0) := by
    have h := strong 𝓕 Z (fun s => (hZm s).aemeasurable) hind hlaw S hSm hm hcont univ .univ
      (fun t => by simpa only [univ_inter] using hSlt t) hSlt
    simpa using h
  refine ⟨⟨hm, (hZm 0).aemeasurable, hlaw'⟩, ?_⟩
  rw [Indep_iff]
  rintro E B hE ⟨U, hU, rfl⟩
  have hE' := (IsStoppingTime.measurableSet hS E).1 hE
  have hEm : MeasurableSet E := (iSup_le fun t => 𝓕.le t : ⨆ t, 𝓕 t ≤ mΩ) _ hE'.1
  have hEle : ∀ s, MeasurableSet[𝓕 s] (E ∩ {ω | S ω ≤ s}) := by
    intro s
    have := hE'.2 s
    simp only [WithTop.coe_le_coe] at this
    exact this
  have h := strong_prod 𝓕 Z (fun s => (hZm s).aemeasurable) hind hlaw S hSm hm hcont E hEm
    (inter_lt_of_inter_le hEle) hSlt hU
  have h' : P ((fun ω => Z (S ω) ω) ⁻¹' U) = P (Z 0 ⁻¹' U) := by
    rw [← Measure.map_apply_of_aemeasurable hm hU, ← Measure.map_apply (hZm 0) hU, hlaw']
  rw [h']
  exact h

/-! ## The path -/

lemma isLevy_after (hX : IsPosStable p 1 X P) (d : ℝ≥0) : IsLevy (fun u ω => X (d + u) ω - X d ω) P where
  meas t := (hX.meas _).sub (hX.meas _)
  zero := Eventually.of_forall fun ω => by simp
  indep n t ht := by
    have := hX.indep n (fun i => d + t i) fun a b h => add_le_add le_rfl (ht h)
    simpa only [sub_sub_sub_cancel_right] using this
  stat s t hst := by
    have h1 := hX.stat (d + s) (d + t) (add_le_add le_rfl hst)
    have h2 := hX.stat d (d + (t - s)) le_self_add
    rw [add_tsub_add_eq_tsub_left] at h1
    rw [add_tsub_cancel_left] at h2
    simpa only [sub_sub_sub_cancel_right] using h1.trans h2.symm
  cadlag := by
    filter_upwards [hX.cadlag] with ω h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 : Tendsto (fun u => d + u) (𝓝[>] a) (𝓝[>] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ((h.isRightContinuous (d + a)).tendsto.comp h1).sub_const _
    · rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, by rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ by rw [← bot_eq_zero', Iio_bot, nhdsWithin_empty]]; exact tendsto_bot⟩
      obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (d + a)
      have h1 : Tendsto (fun u => d + u) (𝓝[<] a) (𝓝[<] (d + a)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩
      exact ⟨l - X d ω, (hl.comp h1).sub_const _⟩

lemma ident_after (hX : IsPosStable p 1 X P) (d : ℝ≥0) :
    IdentDistrib (fun ω u => X (d + u) ω - X d ω) (path X) P P := by
  refine identDistrib_of_isLevy (isLevy_after hX d) hX.toIsLevy fun t => ?_
  have h := hX.stat d (d + t) le_self_add
  rwa [add_tsub_cancel_left] at h

/-- **F3, the strong Markov property of the path.** -/
theorem f3_strong_markov_path (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω u => X (S ω + u) ω - X (S ω) ω) (path X) P P ∧
      Indep hS.measurableSpace
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => X (S ω + u) ω - X (S ω) ω) MeasurableSpace.pi) P := by
  have hXm : ∀ t, Measurable (X t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have h0 : (fun ω (u : ℝ≥0) => X (0 + u) ω - X 0 ω) =ᵐ[P] path X := by
    filter_upwards [hX.zero] with ω h
    funext u
    simp [path, h]
  have hcont : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun n => X (up n (S ω) + u) ω - X (up n (S ω)) ω) atTop
      (𝓝 (X (S ω + u) ω - X (S ω) ω)) := by
    filter_upwards [hX.cadlag] with ω h u
    have h1 : Tendsto (fun n => up n (S ω) + u) atTop (𝓝[>] (S ω + u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_up _).add_const _,
        Eventually.of_forall fun n => (add_lt_add_iff_right u).2 (lt_up n _)⟩
    exact ((h.isRightContinuous (S ω + u)).tendsto.comp h1).sub
      ((h.isRightContinuous (S ω)).tendsto.comp (tendsto_up_within (S ω)))
  have h := of_strong (Z := fun s ω u => X (s + u) ω - X s ω)
    (fun s => Measurable.of_eval fun u => (hXm _).sub (hXm _)) h𝓕.indep
    (fun d => ((ident_after hX d).trans (ident_after hX 0).symm)) hS hcont
  exact ⟨h.1.trans (ident_after hX 0), h.2⟩

/-! ## The counts of marked jumps in boxes -/

/-- Times in `(0, k]`, sizes above `2^{-m}`. -/
def bx (k : ℝ≥0) (m : ℕ) : Set (ℝ≥0 × ℝ × 𝓓) := Ioc 0 k ×ˢ (Ioi (un m) ×ˢ univ)

/-- Finitely many of the sets generating the space of sizes and marks. -/
def cyl [CountablyGenerated (ℝ × 𝓓)] (F : Finset ℕ) : Set (ℝ × 𝓓) := ⋂ i ∈ F, natGeneratingSequence (ℝ × 𝓓) i

/-- The counting boxes. -/
def cbox [CountablyGenerated (ℝ × 𝓓)] (c : ℝ≥0 × ℕ × Finset ℕ) : Set (ℝ≥0 × ℝ × 𝓓) :=
  Ioc 0 c.1 ×ˢ ((Ioi (un c.2.1) ×ˢ univ) ∩ cyl c.2.2)

def counts [CountablyGenerated (ℝ × 𝓓)] (μ : Measure (ℝ≥0 × ℝ × 𝓓)) : ℝ≥0 × ℕ × Finset ℕ → ℝ :=
  fun c => (μ (cbox c)).toReal

/-- Point measures with finitely many points in every box, and none outside positive times and sizes. -/
def goodm : Set (Measure (ℝ≥0 × ℝ × 𝓓)) := {μ | (∀ k m, μ (bx k m) ≠ ⊤) ∧ μ (Ioi 0 ×ˢ (Ioi 0 ×ˢ univ))ᶜ = 0}

lemma measurableSet_bx (k : ℝ≥0) (m : ℕ) : MeasurableSet (bx (𝓓 := 𝓓) k m) :=
  measurableSet_Ioc.prod (measurableSet_Ioi.prod .univ)

lemma measurableSet_cyl [CountablyGenerated (ℝ × 𝓓)] (F : Finset ℕ) : MeasurableSet (cyl (𝓓 := 𝓓) F) :=
  MeasurableSet.biInter F.countable_toSet fun i _ => measurableSet_natGeneratingSequence i

lemma measurableSet_cbox [CountablyGenerated (ℝ × 𝓓)] (c : ℝ≥0 × ℕ × Finset ℕ) : MeasurableSet (cbox (𝓓 := 𝓓) c) :=
  measurableSet_Ioc.prod ((measurableSet_Ioi.prod .univ).inter (measurableSet_cyl _))

lemma iUnion_bx : ⋃ n : ℕ, bx (𝓓 := 𝓓) n n = Ioi 0 ×ˢ (Ioi 0 ×ˢ univ) := by
  ext q
  simp only [bx, mem_iUnion, mem_prod, mem_Ioc, mem_Ioi, mem_univ, and_true]
  constructor
  · rintro ⟨n, ⟨h1, -⟩, h2⟩
    exact ⟨h1, (un_pos n).trans h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h2 (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨k, hk⟩ := exists_nat_ge q.1
    exact ⟨max n k, ⟨h1, hk.trans (Nat.cast_le.2 (le_max_right _ _))⟩, (un_anti (le_max_left _ _)).trans_lt hn⟩

lemma monotone_bx : Monotone fun n : ℕ => bx (𝓓 := 𝓓) n n := fun _ _ h =>
  prod_mono (Ioc_subset_Ioc le_rfl (Nat.cast_le.2 h)) (prod_mono (Ioi_subset_Ioi (un_anti h)) Subset.rfl)

lemma gen_rect [CountablyGenerated (ℝ × 𝓓)] :
    (inferInstance : MeasurableSpace (ℝ≥0 × ℝ × 𝓓)) =
      generateFrom (image2 (· ×ˢ ·) (range (Iic : ℝ≥0 → Set ℝ≥0)) (range (cyl (𝓓 := 𝓓)))) := by
  refine (generateFrom_eq_prod ?_ ?_ ?_ ?_).symm
  · rw [← borel_eq_generateFrom_Iic]
    exact (BorelSpace.measurable_eq (α := ℝ≥0)).symm
  · refine le_antisymm (generateFrom_le ?_) ?_
    · rintro _ ⟨F, rfl⟩
      exact measurableSet_cyl F
    · refine (generateFrom_natGeneratingSequence (ℝ × 𝓓)).symm.le.trans (generateFrom_mono ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨{i}, by simp [cyl]⟩
  · refine ⟨fun n => Iic (n : ℝ≥0), fun n => mem_range_self _, eq_univ_of_forall fun t => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact mem_iUnion.2 ⟨k, hk⟩
  · refine ⟨fun _ => cyl ∅, fun _ => mem_range_self _, ?_⟩
    simp [cyl, iUnion_const]

lemma pi_rect [CountablyGenerated (ℝ × 𝓓)] :
    IsPiSystem (image2 (· ×ˢ ·) (range (Iic : ℝ≥0 → Set ℝ≥0)) (range (cyl (𝓓 := 𝓓)))) := by
  refine IsPiSystem.prod ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact ⟨min a b, Iic_inter_Iic.symm⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact ⟨a ∪ b, Finset.set_biInter_inter _ _ _⟩

/-- The counts determine a good point measure, measurably. -/
lemma measurable_val_goodm [CountablyGenerated (ℝ × 𝓓)] :
    Measurable[MeasurableSpace.comap (fun μ : goodm (𝓓 := 𝓓) => counts μ.1) MeasurableSpace.pi]
      (Subtype.val : goodm (𝓓 := 𝓓) → Measure (ℝ≥0 × ℝ × 𝓓)) := by
  letI m : MeasurableSpace (goodm (𝓓 := 𝓓)) :=
    MeasurableSpace.comap (fun μ : goodm (𝓓 := 𝓓) => counts μ.1) MeasurableSpace.pi
  have hc : ∀ c, Measurable fun μ : goodm (𝓓 := 𝓓) => ENNReal.ofReal (counts μ.1 c) := fun c =>
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply c).comp
      (comap_measurable fun μ : goodm (𝓓 := 𝓓) => counts μ.1))
  have hbox : ∀ (c : ℝ≥0 × ℕ × Finset ℕ), Measurable fun μ : goodm (𝓓 := 𝓓) => μ.1 (cbox c) := by
    intro c
    have e : (fun μ : goodm (𝓓 := 𝓓) => μ.1 (cbox c)) = fun μ => ENNReal.ofReal (counts μ.1 c) := by
      funext μ
      refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (μ.2.1 c.1 c.2.1) (measure_mono ?_))).symm
      exact prod_mono Subset.rfl inter_subset_left
    rw [e]
    exact hc c
  have hB : ∀ n : ℕ, Measurable fun μ : goodm (𝓓 := 𝓓) => μ.1 (bx n n) := by
    intro n
    have e : bx (𝓓 := 𝓓) n n = cbox ((n : ℝ≥0), n, ∅) := by simp [bx, cbox, cyl]
    rw [e]
    exact hbox _
  have key : ∀ (n : ℕ) (A : Set (ℝ≥0 × ℝ × 𝓓)), MeasurableSet A →
      Measurable fun μ : goodm (𝓓 := 𝓓) => μ.1 (A ∩ bx n n) := by
    intro n A hA
    induction A, hA using induction_on_inter (gen_rect (𝓓 := 𝓓)) pi_rect with
    | empty => simp
    | basic t ht =>
      obtain ⟨_, ⟨b, rfl⟩, _, ⟨F, rfl⟩, rfl⟩ := ht
      have e : Iic b ×ˢ cyl F ∩ bx n n = cbox (𝓓 := 𝓓) (min b n, n, F) := by
        ext q
        simp only [bx, cbox, mem_inter_iff, mem_prod, mem_Iic, mem_Ioc, mem_Ioi, mem_univ, and_true, le_min_iff]
        tauto
      simp only [e]
      exact hbox _
    | compl t ht ih =>
      have e : (fun μ : goodm (𝓓 := 𝓓) => μ.1 (tᶜ ∩ bx n n)) =
          fun μ => μ.1 (bx n n) - μ.1 (t ∩ bx n n) := by
        funext μ
        have hfin : μ.1 (t ∩ bx n n) ≠ ⊤ :=
          ne_top_of_le_ne_top (μ.2.1 n n) (measure_mono inter_subset_right)
        rw [show tᶜ ∩ bx (𝓓 := 𝓓) n n = bx n n \ (t ∩ bx n n) by
            ext q
            simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
            tauto,
          measure_sdiff inter_subset_right (ht.inter (measurableSet_bx _ _)).nullMeasurableSet hfin]
      rw [e]
      exact (hB n).sub ih
    | iUnion f hd hf ih =>
      have e : (fun μ : goodm (𝓓 := 𝓓) => μ.1 ((⋃ i, f i) ∩ bx n n)) = fun μ => ∑' i, μ.1 (f i ∩ bx n n) := by
        funext μ
        rw [iUnion_inter]
        exact measure_iUnion (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left)
          fun i => (hf i).inter (measurableSet_bx _ _)
      rw [e]
      exact Measurable.ennreal_tsum ih
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun μ : goodm (𝓓 := 𝓓) => μ.1 A) = fun μ => ⨆ n : ℕ, μ.1 (A ∩ bx n n) := by
    funext μ
    rw [← (show Monotone fun n : ℕ => A ∩ bx (𝓓 := 𝓓) n n from
      fun a b h => inter_subset_inter_right _ (monotone_bx h)).measure_iUnion, ← inter_iUnion, iUnion_bx]
    exact (measure_inter_conull μ.2.2).symm
  rw [e]
  exact Measurable.iSup fun n => key n A hA

/-- A measurable set of point measures is, among the good ones, a measurable set of counts. -/
lemma exists_counts_set [CountablyGenerated (ℝ × 𝓓)] {V : Set (Measure (ℝ≥0 × ℝ × 𝓓))} (hV : MeasurableSet V) :
    ∃ U : Set (ℝ≥0 × ℕ × Finset ℕ → ℝ), MeasurableSet U ∧ ∀ μ ∈ goodm, (μ ∈ V ↔ counts μ ∈ U) := by
  obtain ⟨U, hU, h⟩ := measurable_val_goodm hV
  refine ⟨U, hU, fun μ hμ => ?_⟩
  have := Set.ext_iff.1 h ⟨μ, hμ⟩
  exact this.symm

lemma aemeasurable_of_counts [CountablyGenerated (ℝ × 𝓓)] {F : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}
    (hG : ∀ᵐ ω ∂P, F ω ∈ goodm) (hT : AEMeasurable (fun ω => counts (F ω)) P) : AEMeasurable F P := by
  set g := hT.mk _ with hg
  have hae : ∀ᵐ ω ∂P, F ω ∈ goodm ∧ counts (F ω) = g ω := hG.and hT.ae_eq_mk
  set s := (toMeasurable P {ω | ¬ (F ω ∈ goodm ∧ counts (F ω) = g ω)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hmem : ∀ ω ∈ s, F ω ∈ goodm ∧ counts (F ω) = g ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hsae : ∀ᵐ ω ∂P, ω ∈ s := by
    rw [ae_iff]
    simp only [hs, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hae
  set F' : Ω → Measure (ℝ≥0 × ℝ × 𝓓) := fun ω => if ω ∈ s then F ω else 0 with hF'
  have hF'm : Measurable F' := by
    refine measurable_of_restrict_of_restrict_compl hsm ?_ ?_
    · have h1 : Measurable[_, MeasurableSpace.comap (fun μ : goodm (𝓓 := 𝓓) => counts μ.1) MeasurableSpace.pi]
          fun ω : s => (⟨F ω.1, (hmem _ ω.2).1⟩ : goodm (𝓓 := 𝓓)) := by
        refine measurable_comap_iff.2 ?_
        have e : (fun μ : goodm (𝓓 := 𝓓) => counts μ.1) ∘ (fun ω : s => (⟨F ω.1, (hmem _ ω.2).1⟩ : goodm (𝓓 := 𝓓)))
            = fun ω : s => g ω.1 := funext fun ω => (hmem _ ω.2).2
        rw [e]
        exact hT.measurable_mk.comp measurable_subtype_coe
      have e : (fun ω : s => F' ω.1) = fun ω : s => F ω.1 := funext fun ω => if_pos ω.2
      change Measurable fun ω : s => F' ω.1
      rw [e]
      exact measurable_val_goodm.comp h1
    · have e : (fun ω : (sᶜ : Set Ω) => F' ω.1) = fun _ => 0 := funext fun ω => if_neg ω.2
      change Measurable fun ω : (sᶜ : Set Ω) => F' ω.1
      rw [e]
      exact measurable_const
  exact ⟨F', hF'm, hsae.mono fun ω h => (if_pos h).symm⟩

/-! ## The marked path -/

lemma shiftQ_apply (s : ℝ≥0) (μ : Measure (ℝ≥0 × ℝ × 𝓓)) {A : Set (ℝ≥0 × ℝ × 𝓓)} (hA : MeasurableSet A) :
    shiftQ s μ A = μ ((fun q => (q.1 - s, q.2)) ⁻¹' A ∩ Ioi s ×ˢ univ) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - s, q.2) := (measurable_fst.sub_const _).prodMk measurable_snd
  rw [shiftQ, Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]

lemma shiftQ_box (s b : ℝ≥0) (μ : Measure (ℝ≥0 × ℝ × 𝓓)) {R : Set (ℝ × 𝓓)} (hR : MeasurableSet R) :
    shiftQ s μ (Ioc 0 b ×ˢ R) = μ (Ioc s (s + b) ×ˢ R) := by
  rw [shiftQ_apply s μ (measurableSet_Ioc.prod hR)]
  congr 1
  ext q
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_Ioi, mem_univ, and_true, tsub_pos_iff_lt,
    tsub_le_iff_left]
  tauto

/-- The points of a regular path lie in no box infinitely often, and have positive times and sizes. -/
lemma marks_mem_goodm {x : ℝ≥0 → ℝ} {d : ℝ≥0 → 𝓓} (hg : Good p x (proj (marks x d))) (s : ℝ≥0) :
    shiftQ s (marks x d) ∈ goodm := by
  have hfin : ∀ (k : ℝ≥0) m, marks x d (bx k m) ≠ ⊤ := by
    intro k m
    have h1 : proj (marks x d) (Iic k ×ˢ Ioi (un m)) ≠ ⊤ := by
      intro htop
      have h2 : ENNReal.ofReal (un m) * proj (marks x d) (Iic k ×ˢ Ioi (un m)) ≤
          ∫⁻ y in Iic k ×ˢ Ioi (un m), ENNReal.ofReal y.2 ∂proj (marks x d) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono (ENNReal.measurable_ofReal.comp measurable_snd)
          fun y hy => ENNReal.ofReal_le_ofReal (le_of_lt hy.2)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (un_pos m)).ne', top_le_iff] at h2
      exact hg.fin m k h2
    refine ne_top_of_le_ne_top h1 ?_
    have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [proj, Measure.map_apply hm (measurableSet_Iic.prod measurableSet_Ioi)]
    refine measure_mono fun q hq => ?_
    exact ⟨hq.1.2, hq.2.1⟩
  refine ⟨fun k m => ?_, ?_⟩
  · rw [bx, shiftQ_box s k _ (measurableSet_Ioi.prod .univ)]
    exact ne_top_of_le_ne_top (hfin (s + k) m)
      (measure_mono (prod_mono (Ioc_subset_Ioc zero_le le_rfl) Subset.rfl))
  · have h0 : marks x d (univ ×ˢ (Iic 0 ×ˢ univ)) = 0 := by
      rw [marks, markMeasure_apply _ _ (MeasurableSet.univ.prod (measurableSet_Iic.prod .univ)),
        ENNReal.tsum_eq_zero]
      intro v
      refine indicator_apply_eq_zero.2 fun hv => indicator_of_notMem (fun h => ?_) _
      exact absurd (show jump x v ≤ 0 from h.2.1) (not_le.2 hv)
    rw [shiftQ_apply s _ (measurableSet_Ioi.prod (measurableSet_Ioi.prod .univ)).compl]
    refine measure_mono_null (fun q hq => ?_) h0
    obtain ⟨h1, h2⟩ := hq
    refine ⟨mem_univ _, ?_, mem_univ _⟩
    by_contra h3
    exact h1 ⟨(show (0 : ℝ≥0) < q.1 - s from tsub_pos_iff_lt.2 h2.1), (show (0 : ℝ) < q.2.1 from not_le.1 h3), mem_univ _⟩

lemma shiftQ_zero_marks {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (d : ℝ≥0 → 𝓓) : shiftQ 0 (marks x d) = marks x d := by
  rw [shiftQ_marks hx]
  have e : (fun u => x (0 + u) - x 0) = fun u => x u - x 0 := by simp only [zero_add]
  refine Measure.ext fun A hA => ?_
  rw [marks, markMeasure_apply _ _ hA, markMeasure_apply _ _ hA]
  have hj : ∀ r, jump (fun u => x (0 + u) - x 0) r = jump x r := fun r => by
    rw [jump_shift hx, zero_add]
    split_ifs with h
    · rw [h, jump_zero]
    · rfl
  have hJ : jumps (fun u => x (0 + u) - x 0) = jumps x := by
    ext r
    simp only [jumps, mem_ofPred_eq, hj]
  rw [hJ]
  simp only [hj, zero_add]

end MoT.Pf.S27_F3
