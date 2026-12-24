import MoT.Pf.S27_F3h

/-!
# 27.F3 (h): independence and identical laws of the pieces; the line time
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

/-! ## The pieces -/

/-- **F3, the pieces between the passages below `-a` and `-(a+d)` have a law depending only on `d`.** -/
theorem f3_pieces_ident_aux [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : HasMarks K X D P) (a a' d : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hd : 0 ≤ d) :
    IdentDistrib
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a) (lineTime (path X ω) (a + d)))
      (fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) a') (lineTime (path X ω) (a' + d)))
      P P := by
  obtain ⟨Y, Q, hY, hYm, hXY, hR⟩ := exists_setting hp hX hD
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_psi (𝓓 := 𝓓) (-(-d))
  simp only [neg_neg] at hΨ
  have h1 := ident_piece hp hY hR hYm ha hd hΨm hΨ
  have h2 := ident_piece hp hY hR hYm ha' hd hΨm hΨ
  have e : ∀ b : ℝ, (fun ω => markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) b)
        (lineTime (path Y ω) (b + d))) =ᵐ[P]
      fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) b) (lineTime (path X ω) (b + d)) :=
    fun b => hXY.mono fun ω h => by simp only [h]
  have h3 := h1.trans h2.symm
  exact (IdentDistrib.of_ae_eq (h3.aemeasurable_fst.congr (e a)) (e a).symm).trans
    (h3.trans (IdentDistrib.of_ae_eq h3.aemeasurable_snd (e a')))

/-! ## Independence of the pieces -/

lemma measurable_window {α : Type*} [MeasurableSpace α] (κ : Kernel (Measure (ℝ≥0 × ℝ × 𝓓)) (ℝ≥0 × ℝ × 𝓓))
    [IsSFiniteKernel κ] {g : α → Measure (ℝ≥0 × ℝ × 𝓓)} (hg : Measurable g) {v v' : α → ℝ≥0} (hv : Measurable v)
    (hv' : Measurable v') :
    Measurable fun a => ((κ (g a)).restrict {q | v a < q.1 ∧ q.1 ≤ v' a}).map fun q => (q.1 - v a, q.2) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  set κ' : Kernel α (ℝ≥0 × ℝ × 𝓓) := κ.comap g hg with hκ'
  have h1 : Measurable fun z : α × (ℝ≥0 × ℝ × 𝓓) => z.2.1 := measurable_fst.comp measurable_snd
  have hT : MeasurableSet {z : α × (ℝ≥0 × ℝ × 𝓓) | (z.2.1 - v z.1, z.2.2) ∈ A ∧ (v z.1 < z.2.1 ∧ z.2.1 ≤ v' z.1)} := by
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact hA.preimage ((h1.sub (hv.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
    · exact measurableSet_lt (f := fun z : α × (ℝ≥0 × ℝ × 𝓓) => v z.1) (g := fun z => z.2.1) (hv.comp measurable_fst) h1
    · exact measurableSet_le (f := fun z : α × (ℝ≥0 × ℝ × 𝓓) => z.2.1) (g := fun z => v' z.1) h1 (hv'.comp measurable_fst)
  have e : (fun a => ((κ (g a)).restrict {q | v a < q.1 ∧ q.1 ≤ v' a}).map (fun q => (q.1 - v a, q.2)) A) =
      fun a => κ' a (Prod.mk a ⁻¹' {z : α × (ℝ≥0 × ℝ × 𝓓) |
        (z.2.1 - v z.1, z.2.2) ∈ A ∧ (v z.1 < z.2.1 ∧ z.2.1 ≤ v' z.1)}) := by
    funext a
    have hf : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - v a, q.2) := (measurable_fst.sub_const _).prodMk measurable_snd
    rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA)]
    rfl
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ') hT

lemma goodm_restrict {μ : Measure (ℝ≥0 × ℝ × 𝓓)} (h : μ ∈ goodm) (A : Set (ℝ≥0 × ℝ × 𝓓)) : μ.restrict A ∈ goodm :=
  ⟨fun k m => ne_top_of_le_ne_top (h.1 k m) (Measure.restrict_apply_le _ _),
    le_antisymm ((Measure.restrict_apply_le _ _).trans h.2.le) zero_le⟩

lemma measurable_min_stopping {𝓕 : Filtration ℝ≥0 mΩ} {S τ : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Measurable[hS.measurableSpace] fun ω => min (τ ω) (S ω) := by
  have hm : IsStoppingTime 𝓕 fun ω => ((min (τ ω) (S ω) : ℝ≥0) : WithTop ℝ≥0) := by
    simpa only [WithTop.coe_min] using hτ.min hS
  have hle : hm.measurableSpace ≤ hS.measurableSpace :=
    hm.measurableSpace_mono hS fun ω => WithTop.coe_le_coe.2 (min_le_right _ _)
  intro B hB
  have h1 : Measurable[hm.measurableSpace] fun ω => ((min (τ ω) (S ω) : ℝ≥0) : WithTop ℝ≥0) := hm.measurable
  have h2 := h1 (show MeasurableSet (WithTop.untopD 0 ⁻¹' B) from WithTop.measurable_untopD 0 hB)
  exact hle _ h2

/-- The piece written with the values before `S` is measurable. -/
lemma measurable_assembled {α : Type*} [MeasurableSpace α] (κ : Kernel (Measure (ℝ≥0 × ℝ × 𝓓)) (ℝ≥0 × ℝ × 𝓓))
    [IsSFiniteKernel κ] {g : α → Measure (ℝ≥0 × ℝ × 𝓓)} (hg : Measurable g) {v v' : α → ℝ≥0} (hv : Measurable v)
    (hv' : Measurable v') (V : (α → ℝ≥0) → α → ℝ) (hV : ∀ w : α → ℝ≥0, Measurable w → Measurable (V w)) (y y' : ℝ) :
    Measurable fun a => ((fun u => if v a + u < v' a then V (fun a => v a + u) a + y else y - y' : ℝ≥0 → ℝ),
      ((κ (g a)).restrict {q | v a < q.1 ∧ q.1 ≤ v' a}).map (fun q => (q.1 - v a, q.2)), v' a - v a) := by
  refine Measurable.prodMk (Measurable.of_eval fun u => ?_) ((measurable_window κ hg hv hv').prodMk (hv'.sub hv))
  exact Measurable.ite (measurableSet_lt (hv.add_const u) hv') ((hV _ (hv.add_const u)).add_const y) measurable_const

/-- A passage time is not the time of a jump. -/
lemma Nice.no_point {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : Nice D Y Q ω) {y : ℝ} (hy : 0 ≤ y) :
    Q ω ({lineTime (path Y ω) y} ×ˢ univ) = 0 := by
  have h0 : lineTime (path Y ω) y ∉ jumps (path Y ω) := by
    intro hj
    have h1 : 0 < path Y ω (lineTime (path Y ω) y) - Function.leftLim (path Y ω) (lineTime (path Y ω) y) := hj
    rw [(h.pass y hy).2.1, (h.pass y hy).2.2, sub_self] at h1
    exact lt_irrefl _ h1
  rw [h.rep, marks, markMeasure_apply _ _ ((measurableSet_singleton _).prod .univ), ENNReal.tsum_eq_zero]
  intro v
  by_cases hv : v ∈ jumps (path Y ω)
  · rw [indicator_of_mem hv]
    refine indicator_of_notMem (fun h => h0 ?_) _
    have : v = lineTime (path Y ω) y := h.1
    exact this ▸ hv
  · rw [indicator_of_notMem hv]

/-- A piece ending before the stopping time `S` is, almost surely, known at `S`. -/
lemma piece_known {Y : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P) (hR : Rep K p Y D Q P)
    (hYm : ∀ t, Measurable (Y t)) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime (filt P Q hR.meas) fun ω => (S ω : WithTop ℝ≥0)) {z y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y')
    (hyz : y' ≤ z) (hSz : S =ᵐ[P] fun ω => lineTime (path Y ω) z) :
    ∃ G : Ω → (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0, Measurable[hS.measurableSpace] G ∧
      G =ᵐ[P] fun ω => markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) y) (lineTime (path Y ω) y') := by
  have h𝓕 := isMarkedFilt_filt hR hYm
  obtain ⟨σ, hσ, he⟩ := exists_passage hp hY h𝓕.incr y
  obtain ⟨σ', hσ', he'⟩ := exists_passage hp hY h𝓕.incr y'
  obtain ⟨κ, hκ, hid⟩ := exists_ker (𝓓 := 𝓓)
  -- the passage times cut off at `S`
  set v : Ω → ℝ≥0 := fun ω => min (σ ω) (S ω) with hv
  set v' : Ω → ℝ≥0 := fun ω => min (σ' ω) (S ω) with hv'
  have hvm : Measurable[hS.measurableSpace] v := measurable_min_stopping hS hσ
  have hvm' : Measurable[hS.measurableSpace] v' := measurable_min_stopping hS hσ'
  set V : (Ω → ℝ≥0) → Ω → ℝ := fun w ω =>
    limUnder atTop fun n => if up n (w ω) < S ω then Y (up n (w ω)) ω else 0 with hV
  have hVm : ∀ w : Ω → ℝ≥0, Measurable[hS.measurableSpace] w → Measurable[hS.measurableSpace] (V w) :=
    fun w hw => measurable_value hS h𝓕.incr.adapted hw
  set g : Ω → Measure (ℝ≥0 × ℝ × 𝓓) := fun ω => (Q ω).restrict (Iio (S ω) ×ˢ univ) with hg
  have hgm : Measurable[hS.measurableSpace] g := measurable_pointsBefore hR.meas hS
  refine ⟨fun ω => ((fun u => if v ω + u < v' ω then V (fun ω => v ω + u) ω + y else y - y' : ℝ≥0 → ℝ),
      ((κ (g ω)).restrict {q | v ω < q.1 ∧ q.1 ≤ v' ω}).map (fun q => (q.1 - v ω, q.2)), v' ω - v ω),
    @measurable_assembled 𝓓 _ Ω hS.measurableSpace κ hκ g hgm v v' hvm hvm' V hVm y y', ?_⟩
  filter_upwards [ae_nice hp hY hR, he, he', hSz] with ω h e e' eS
  set x := path Y ω with hx
  set a := lineTime x y with ha
  set b := lineTime x y' with hb
  have hz : 0 ≤ z := hy.trans (hyy.trans hyz)
  have hab : a ≤ b := lineTime_mono (h.pass y' (hy.trans hyy)).1 hyy
  have hbS : b ≤ S ω := by
    rw [eS]
    exact lineTime_mono (h.pass z hz).1 hyz
  have hva : v ω = a := by
    show min (σ ω) (S ω) = a
    rw [e]
    exact min_eq_left (hab.trans hbS)
  have hvb : v' ω = b := by
    show min (σ' ω) (S ω) = b
    rw [e']
    exact min_eq_left hbS
  have hcab : v' ω - v ω = b - a := by rw [hva, hvb]
  have hxa : x a = -y := (h.pass y hy).2.1
  have hxb : x b = -y' := (h.pass y' (hy.trans hyy)).2.1
  rw [markedPiece_eq h.cad]
  refine Prod.ext (funext fun u => ?_) (Prod.ext ?_ hcab)
  · show (if v ω + u < v' ω then V (fun ω => v ω + u) ω + y else y - y') = x (a + min u (b - a)) - x a
    rw [hva, hvb]
    split_ifs with hu
    · have huc : u ≤ b - a := le_tsub_of_add_le_left hu.le
      have hlim : V (fun ω => v ω + u) ω = x (a + u) := by
        refine Tendsto.limUnder_eq ?_
        show Tendsto (fun n => if up n (v ω + u) < S ω then Y (up n (v ω + u)) ω else 0) atTop (𝓝 (x (a + u)))
        rw [hva]
        refine Tendsto.congr' ?_ ((h.cad.isRightContinuous _).tendsto.comp (tendsto_up_within (a + u)))
        filter_upwards [(tendsto_up (a + u)).eventually_lt_const (hu.trans_le hbS)] with n hn
        rw [if_pos hn]
        rfl
      rw [hlim, min_eq_left huc, hxa]
      ring
    · have huc : b - a ≤ u := tsub_le_iff_left.2 (not_lt.1 hu)
      rw [min_eq_right huc, add_tsub_cancel_of_le hab, hxa, hxb]
      ring
  · show ((κ (g ω)).restrict {q | v ω < q.1 ∧ q.1 ≤ v' ω}).map (fun q => (q.1 - v ω, q.2)) =
      (markedAfter x (fun r => D r ω) a).2.restrict (Iic (b - a) ×ˢ univ)
    rw [hva, hvb, hid (g ω) (goodm_restrict h.mem _), h.after a]
    have hf : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - a, q.2) := (measurable_fst.sub_const a).prodMk measurable_snd
    rw [shiftQ, Measure.restrict_map hf (measurableSet_Iic.prod .univ),
      Measure.restrict_restrict (hf (measurableSet_Iic.prod .univ))]
    refine congrArg (fun μ => Measure.map (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - a, q.2)) μ) ?_
    have hset : (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - a, q.2)) ⁻¹' (Iic (b - a) ×ˢ univ) ∩ Ioi a ×ˢ univ =
        {q | a < q.1 ∧ q.1 ≤ b} := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true, mem_Ioi, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (tsub_le_tsub_iff_right hab).1 h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨tsub_le_tsub_right h2 a, h1⟩
    rw [hset, hg]
    beta_reduce
    have hm : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | a < q.1 ∧ q.1 ≤ b} :=
      (measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_fst)
    rw [Measure.restrict_restrict hm]
    refine Measure.restrict_congr_set ?_
    have hnp : ∀ᵐ q ∂Q ω, q ∉ ({b} : Set ℝ≥0) ×ˢ (univ : Set (ℝ × 𝓓)) :=
      measure_eq_zero_iff_ae_notMem.1 (h.no_point (hy.trans hyy))
    refine ae_eq_set.2 ⟨measure_mono_null (fun q hq => (hq.2 hq.1.1).elim) measure_empty,
      measure_mono_null (fun q hq => ?_) (measure_eq_zero_iff_ae_notMem.2 hnp)⟩
    have hqb : ¬q.1 < S ω := fun hlt => hq.2 ⟨hq.1, hlt, mem_univ _⟩
    exact ⟨le_antisymm hq.1.2 (hbS.trans (not_lt.1 hqb)), mem_univ _⟩

/-- The pieces at increasing depths are independent. -/
lemma indep_pieces [StandardBorelSpace 𝓓] {Y : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P)
    (hR : Rep K p Y D Q P) (hYm : ∀ t, Measurable (Y t)) (y : ℕ → ℝ) (hy0 : 0 ≤ y 0) (hy : Monotone y) :
    iIndepFun (fun n ω => markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) (y n))
      (lineTime (path Y ω) (y (n + 1)))) P := by
  set f : ℕ → Ω → (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 := fun n ω =>
    markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) (y n)) (lineTime (path Y ω) (y (n + 1))) with hf
  have hy' : ∀ n, 0 ≤ y n := fun n => hy0.trans (hy (Nat.zero_le n))
  have h𝓕 := isMarkedFilt_filt hR hYm
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets _; simp
  | insert n s hlt ih =>
    intro sets hsets
    have hn : n ∉ s := fun h => lt_irrefl n (hlt n h)
    rw [Finset.set_biInter_insert, Finset.prod_insert hn]
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    rw [← ih hs]
    obtain ⟨S, hS, hSz⟩ := exists_passage hp hY h𝓕.incr (y n)
    have hG : ∀ i ∈ s, ∃ G : Ω → _, Measurable[hS.measurableSpace] G ∧ G =ᵐ[P] f i := fun i hi =>
      piece_known hp hY hR hYm hS (hy' i) (hy (Nat.le_succ i)) (hy (Nat.succ_le_of_lt (hlt i hi))) hSz
    choose! G hGm hGe using hG
    set E : Set Ω := ⋂ i ∈ s, G i ⁻¹' sets i with hE
    have hEm : MeasurableSet[hS.measurableSpace] E :=
      @Finset.measurableSet_biInter Ω ℕ hS.measurableSpace _ s fun i hi => hGm i hi (hs i hi)
    have hEe : (⋂ i ∈ s, f i ⁻¹' sets i : Set Ω) =ᵐ[P] E := by
      have : ∀ᵐ ω ∂P, ∀ i ∈ s, G i ω = f i ω := (ae_ball_iff s.countable_toSet).2 fun i hi => hGe i hi
      refine this.mono fun ω h => propext ?_
      show ω ∈ (⋂ i ∈ s, f i ⁻¹' sets i) ↔ ω ∈ ⋂ i ∈ s, G i ⁻¹' sets i
      simp only [mem_iInter, mem_preimage]
      exact forall₂_congr fun i hi => by rw [h i hi]
    obtain ⟨Ψ, hΨm, hΨ⟩ := exists_psi (𝓓 := 𝓓) (-(-(y (n + 1) - y n)))
    simp only [neg_neg] at hΨ
    set F : Ω → _ := fun ω => Ψ (markedAfter (path Y ω) (fun r => D r ω) (S ω)) with hF
    have hFe : f n =ᵐ[P] F := by
      filter_upwards [hSz, ae_nice hp hY hR] with ω e h
      have h1 := h.piece_eq (hy' n) (sub_nonneg.2 (hy (Nat.le_succ n))) hΨ
      rw [add_sub_cancel] at h1
      show f n ω = Ψ (markedAfter (path Y ω) (fun r => D r ω) (S ω))
      rw [e]
      exact h1
    have hfe : f n ⁻¹' sets n =ᵐ[P] F ⁻¹' sets n := hFe.mono fun ω h => by
      show (f n ω ∈ sets n) = (F ω ∈ sets n)
      rw [h]
    have hind := (strong_of_rep hR h𝓕 S hS).2
    rw [Indep_iff] at hind
    have hm : sets n ∈ {t | MeasurableSet t} := hsets n (Finset.mem_insert_self _ _)
    have h1 := hind E ((fun ω => markedAfter (path Y ω) (fun r => D r ω) (S ω)) ⁻¹' (Ψ ⁻¹' sets n)) hEm
      ⟨_, hΨm hm, rfl⟩
    rw [measure_congr (ae_eq_set_inter hfe hEe), measure_congr hEe, measure_congr hfe, inter_comm, mul_comm]
    exact h1

/-- **F3, the pieces between successive passage times are independent.** -/
theorem f3_pieces_indep_aux [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : HasMarks K X D P) (y : ℕ → ℝ) (hy0 : y 0 = 0) (hy : StrictMono y) :
    iIndepFun (fun n ω => markedPiece (path X ω) (fun r => D r ω)
      (lineTime (path X ω) (y n)) (lineTime (path X ω) (y (n + 1)))) P := by
  obtain ⟨Y, Q, hY, hYm, hXY, hR⟩ := exists_setting hp hX hD
  refine (indep_pieces hp hY hR hYm y hy0.ge hy.monotone).congr fun n => hXY.mono fun ω h => ?_
  simp only [h]

end MoT.Pf.S27_F3
