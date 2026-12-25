import MoT.Num.N14_EE
import MoT.Num.N14_Aux

/-! # The limit of the normalized counts exists almost surely, for the field `G_R - (w/γ) log` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

variable {γ w : ℝ}

theorem restrict_eq_of_vague {c : ℝ → Measure ℝ} {b b' : ℝ} (hb : b ≤ b') {m m' : Measure ℝ} [IsFiniteMeasure m]
    [IsFiniteMeasure m'] (s : m (Ioo 0 b)ᶜ = 0)
    (L : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 b →
      Tendsto (fun ε => ∫ x, φ x ∂c ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m)))
    (L' : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 b' →
      Tendsto (fun ε => ∫ x, φ x ∂c ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m'))) : m'.restrict (Ioo 0 b) = m := by
  refine measure_eq_of_tests isOpen_Ioo ⟨0, fun h => lt_irrefl _ h.1⟩
    (by rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]) s
    (fun K _ _ => measure_lt_top _ _) (fun K _ _ => measure_lt_top _ _) fun φ h1 h2 h3 => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h3 h))]
  exact tendsto_nhds_unique (L' φ h1 h2 (h3.trans (Ioo_subset_Ioo_right hb))) (L φ h1 h2 h3)

/-- The limits of the countable condition over all `B`, as one measure. -/
theorem CCond.glue {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {ν : ℝ → Measure ℝ} (hν : ∀ ε ε', 0 < ε → ε ≤ ε' → ν ε' ≤ ν ε)
    (C : ∀ B : ℚ, 0 < B → CCond α K ν B) :
    ∃ m : Measure ℝ, m (Ioi 0)ᶜ = 0 ∧ NoAtoms m ∧ (∀ B : ℚ, 0 < B → m (Ioo 0 (B : ℝ)) < ⊤) ∧
      (∀ y B : ℚ, 0 < y → y ≤ B → m (Ico (y : ℝ) B) = lsup α K ν y B) ∧
      (∀ y B : ℚ, 0 < y → y < B → ∀ ε, 0 < ε → cm α K ν ε (Ico (y : ℝ) B) < ⊤) ∧
      ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
        Tendsto (fun ε => ∫ x, φ x ∂cm α K ν ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m)) := by
  have V := fun (B : ℚ) (hB : 0 < B) => CCond.vague hα hK hν hB (C B hB)
  have hpos : ∀ n : ℕ, (0 : ℚ) < n + 1 := fun n => by positivity
  choose mm fin na supp val cfin lim using fun n : ℕ => V (n + 1) (hpos n)
  have : ∀ n, IsFiniteMeasure (mm n) := fin
  set m : Measure ℝ := Measure.sum fun n : ℕ => (mm n).restrict (Ico (n : ℝ) (n + 1)) with hm
  have hmono : ∀ n N : ℕ, n ≤ N → (mm N).restrict (Ioo 0 (((n : ℚ) + 1 : ℚ) : ℝ)) = mm n := fun n N h =>
    restrict_eq_of_vague (c := cm α K ν) (by exact_mod_cast Nat.add_le_add_right h 1) (supp n) (lim n) (lim N)
  have hres : ∀ N : ℕ, m.restrict (Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ)) = mm N := by
    intro N
    ext s hs
    set Y := s ∩ Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ) with hYd
    have hY : MeasurableSet Y := hs.inter measurableSet_Ioo
    have e1 : ∀ n : ℕ, (mm n).restrict (Ico (n : ℝ) (n + 1)) Y = mm N (Y ∩ Ico (n : ℝ) (n + 1)) := by
      intro n
      rw [Measure.restrict_apply hY]
      rcases le_or_gt n N with h | h
      · have hX : Y ∩ Ico (n : ℝ) (n + 1) ∩ Ioo 0 (((n : ℚ) + 1 : ℚ) : ℝ) = Y ∩ Ico (n : ℝ) (n + 1) :=
          inter_eq_left.2 fun x hx => ⟨hx.1.2.1, by push_cast; exact hx.2.2⟩
        rw [← hmono n N h, Measure.restrict_apply (hY.inter measurableSet_Ico), hX]
      · have : Y ∩ Ico (n : ℝ) (n + 1) = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
          have h1 : x < (N : ℝ) + 1 := by have := hx.1.2.2; push_cast at this; exact this
          have h2 : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
          exact absurd (hx.2.1.trans_lt h1) (not_lt.2 h2)
        rw [this]; simp
    have hU : Y = ⋃ n : ℕ, Y ∩ Ico (n : ℝ) (n + 1) := by
      rw [← inter_iUnion]
      have h : Y ⊆ ⋃ n : ℕ, Ico (n : ℝ) (n + 1) := fun x hx => by
        refine mem_iUnion.2 ⟨⌊x⌋₊, ?_, Nat.lt_floor_add_one x⟩
        exact Nat.floor_le hx.2.1.le
      exact (inter_eq_left.2 h).symm
    have hd : Pairwise (Function.onFun Disjoint fun n : ℕ => Y ∩ Ico (n : ℝ) (n + 1)) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hi hj => hij ?_
      rw [← Nat.floor_eq_on_Ico i x hi.2, ← Nat.floor_eq_on_Ico j x hj.2]
    rw [Measure.restrict_apply hs, ← hYd, hm, Measure.sum_apply _ hY, tsum_congr e1,
      ← measure_iUnion hd (fun n => hY.inter measurableSet_Ico), ← hU]
    exact measure_inter_conull (supp N)
  have hN : ∀ x : ℝ, ∃ N : ℕ, x < (((N : ℚ) + 1 : ℚ) : ℝ) := fun x =>
    ⟨⌈x⌉₊, by push_cast; exact (Nat.le_ceil x).trans_lt (lt_add_one _)⟩
  have hlim : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      Tendsto (fun ε => ∫ x, φ x ∂cm α K ν ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m)) := by
    intro φ h1 h2 h3
    obtain ⟨M, hM⟩ := h2.bddAbove
    obtain ⟨N, hMN⟩ := hN M
    have h4 : tsupport φ ⊆ Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ) := fun x hx => ⟨h3 hx, (hM hx).trans_lt hMN⟩
    have e : ∫ x, φ x ∂m = ∫ x, φ x ∂mm N := by
      rw [← hres N, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h4 h))]
    rw [e]
    exact lim N φ h1 h2 h4
  have hB : ∀ (B : ℚ) (hB : 0 < B), m.restrict (Ioo 0 (B : ℝ)) = (V B hB).choose := by
    intro B hB
    obtain ⟨f1, -, s1, -, -, l1⟩ := (V B hB).choose_spec
    obtain ⟨N, hBN⟩ := hN B
    have e : m.restrict (Ioo 0 (B : ℝ)) = (mm N).restrict (Ioo 0 (B : ℝ)) := by
      rw [← hres N, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo_right hBN.le)]
    rw [e]
    exact restrict_eq_of_vague (c := cm α K ν) hBN.le s1 l1 (lim N)
  refine ⟨m, ?_, ⟨fun x => ?_⟩, fun B hB0 => ?_, fun y B y0 yB => ?_, fun y B y0 yB ε hε => ?_, hlim⟩
  · rw [hm, Measure.sum_apply _ measurableSet_Ioi.compl]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [Measure.restrict_apply measurableSet_Ioi.compl]
    exact measure_mono_null (inter_subset_left.trans (compl_subset_compl.2 Ioo_subset_Ioi_self)) (supp n)
  · rw [hm, Measure.sum_apply _ (measurableSet_singleton x)]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    have : NullSingletonClass (mm n) := na n
    exact le_antisymm ((Measure.restrict_le_self _).trans (measure_singleton x).le) zero_le
  · have := (V B hB0).choose_spec.1
    rw [← Measure.restrict_apply_self m, hB B hB0]
    exact measure_lt_top _ _
  · have hB0 : 0 < B := y0.trans_le yB
    have hsub : Ico (y : ℝ) B ⊆ Ioo 0 (B : ℝ) := fun x hx => ⟨(Rat.cast_pos.2 y0).trans_le hx.1, hx.2⟩
    have e : m (Ico (y : ℝ) B) = m.restrict (Ioo 0 (B : ℝ)) (Ico (y : ℝ) B) := by
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hsub]
    rw [e, hB B hB0]
    exact (V B hB0).choose_spec.2.2.2.1 y y0 yB
  · exact (V B (y0.trans yB)).choose_spec.2.2.2.2.1 y y0 yB ε hε

/-- The limit of the counts from the countable condition. -/
theorem exists_isCountLimit (hα : 0 < aExp γ w) (hK : 0 < bankK γ w) {E : Set ℝ} {h : HField} (hE : IsOpen (Ioi 0 \ E))
    (C : ∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (gapMeas γ E h) B) :
    ∃ m : Measure ℝ, IsCountLimit γ w (Ioi 0) E h m ∧ (∀ s, m {s} = 0) ∧ m Eᶜ = 0 ∧ (∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧
      (∀ B : ℚ, 0 < B → m (Ioo 0 (B : ℝ)) < ⊤) ∧
      ∀ y B : ℚ, 0 < y → y ≤ B → m (Ico (y : ℝ) B) = lsup (aExp γ w) (bankK γ w) (gapMeas γ E h) y B := by
  obtain ⟨m, supp, na, hfin, hval, hcfin, hlim⟩ := CCond.glue hα hK (gapMeas_anti γ E h) C
  have hbdd : ∀ x : ℝ, ∃ B : ℚ, 0 < B ∧ x < B := fun x => by
    obtain ⟨B, hB⟩ := exists_rat_gt (max x 0)
    exact ⟨B, Rat.cast_pos.1 ((le_max_right _ _).trans_lt hB), (le_max_left _ _).trans_lt hB⟩
  have hK' : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ y B : ℚ, 0 < y ∧ y < B ∧ K ⊆ Ico (y : ℝ) B := by
    intro K hKc hK0
    obtain ⟨y, y0, hy⟩ : ∃ y : ℚ, 0 < y ∧ ∀ x ∈ K, (y : ℝ) ≤ x := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨z, hz, hz'⟩ := hKc.exists_isLeast hne
        obtain ⟨y, y1, y2⟩ := exists_rat_btwn (show (0 : ℝ) < z from hK0 hz)
        exact ⟨y, Rat.cast_pos.1 y1, fun x hx => y2.le.trans (hz' hx)⟩
    obtain ⟨M, hM⟩ := hKc.bddAbove
    obtain ⟨B, -, hB⟩ := hbdd (max M y)
    exact ⟨y, B, y0, Rat.cast_lt.1 ((le_max_right _ _).trans_lt hB),
      fun x hx => ⟨hy x hx, ((hM hx).trans (le_max_left _ _)).trans_lt hB⟩⟩
  have hJ : ∀ B : ℚ, 0 < B → m ((Ioi 0 \ E) ∩ Ioo 0 (B : ℝ)) = 0 := by
    intro B hB
    set J := (Ioi 0 \ E) ∩ Ioo 0 (B : ℝ) with hJd
    have hJo : IsOpen J := hE.inter isOpen_Ioo
    have e : m.restrict J = 0 := by
      refine measure_eq_of_tests hJo ⟨0, fun h => lt_irrefl (0 : ℝ) h.1.1⟩
        (by rw [Measure.restrict_apply hJo.measurableSet.compl, compl_inter_self, measure_empty]) rfl
        (fun K hKc _ => ?_) (fun K _ _ => by simp) fun φ h1 h2 h3 => ?_
      · rw [Measure.restrict_apply hKc.measurableSet]
        exact (measure_mono (inter_subset_right.trans inter_subset_right)).trans_lt (hfin B hB)
      rw [integral_zero_measure, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h3 h))]
      refine tendsto_nhds_unique (hlim φ h1 h2 (h3.trans (inter_subset_left.trans diff_subset))) ?_
      refine tendsto_const_nhds.congr fun ε => (integral_eq_zero_of_ae ?_).symm
      refine ae_iff.2 (measure_mono_null (t := J) (fun x hx => h3 (subset_tsupport _ hx)) ?_)
      rw [cm, Measure.smul_apply, gapMeas, Measure.sum_apply _ hJo.measurableSet]
      refine smul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun g => ?_)
      rw [Measure.dirac_apply' _ hJo.measurableSet]
      refine indicator_of_notMem (fun hg => ?_) _
      rcases g.2.1.2.2.1 with h0 | h0
      · exact lt_irrefl (0 : ℝ) (h0 ▸ hg.1.1)
      · exact hg.1.2 h0
    exact Measure.restrict_eq_zero.1 e
  have hEc : m Eᶜ = 0 := by
    have h1 : m (Ioi 0 \ E) = 0 := by
      refine measure_mono_null (t := ⋃ (B : ℚ) (_ : 0 < B), (Ioi 0 \ E) ∩ Ioo 0 (B : ℝ)) (fun x hx => ?_)
        (measure_iUnion_null fun B => measure_iUnion_null fun hB => hJ B hB)
      obtain ⟨B, hB, hx'⟩ := hbdd x
      exact mem_iUnion₂.2 ⟨B, hB, hx, hx.1, hx'⟩
    refine measure_mono_null (fun x hx => ?_) (measure_union_null supp h1)
    by_cases h0 : x ∈ Ioi (0 : ℝ)
    · exact Or.inr ⟨h0, hx⟩
    · exact Or.inl h0
  refine ⟨m, ⟨supp, fun K hKc hK0 => ?_, fun φ h1 h2 h3 => hlim φ h1 h2 h3⟩, fun s => ?_, hEc, fun T => ?_, hfin, hval⟩
  · obtain ⟨y, B, y0, yB, hsub⟩ := hK' K hKc hK0
    have h' : Ico (y : ℝ) (B : ℝ) ⊆ Ioo (0 : ℝ) (B : ℝ) := fun x hx => by
      refine ⟨?_, hx.2⟩
      exact (Rat.cast_pos.2 y0).trans_le hx.1
    refine ⟨(measure_mono (hsub.trans h')).trans_lt
      (hfin B (y0.trans yB)), fun ε hε => (measure_mono hsub).trans_lt (hcfin y B y0 yB ε hε)⟩
  · have : NullSingletonClass m := na
    exact measure_singleton s
  · obtain ⟨B, hB, hT⟩ := hbdd T
    have h' : Ioc (0 : ℝ) T ⊆ Ioo (0 : ℝ) (B : ℝ) := fun x hx => by
      refine ⟨hx.1, ?_⟩
      exact hx.2.trans_lt hT
    exact (measure_mono h').trans_lt (hfin B hB)

/-- A family of measures on `(0,∞)` with measurable values on the rational intervals is measurable. -/
theorem aemeasurable_of_Ico {X : Type} [MeasurableSpace X] {μ : Measure X} {m : X → Measure ℝ}
    {f : X → ℚ → ℚ → ℝ≥0∞} (hf : ∀ y b, Measurable fun x => f x y b)
    (h : ∀ᵐ x ∂μ, m x (Ioi 0)ᶜ = 0 ∧ (∀ B : ℚ, 0 < B → m x (Ioo 0 (B : ℝ)) < ⊤) ∧
      ∀ y b : ℚ, 0 < y → y ≤ b → m x (Ico (y : ℝ) b) = f x y b) : AEMeasurable m μ := by
  set P : X → Prop := fun x => m x (Ioi 0)ᶜ = 0 ∧ (∀ B : ℚ, 0 < B → m x (Ioo 0 (B : ℝ)) < ⊤) ∧
      ∀ y b : ℚ, 0 < y → y ≤ b → m x (Ico (y : ℝ) b) = f x y b with hP
  set G : Set X := (toMeasurable μ {x | ¬ P x})ᶜ with hGd
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGP : ∀ x ∈ G, P x := fun x hx => by
    by_contra hc
    exact hx (subset_toMeasurable _ _ hc)
  have hGae : ∀ᵐ x ∂μ, x ∈ G := by
    refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  set M : X → Measure ℝ := fun x => if x ∈ G then m x else 0 with hM
  refine ⟨M, ?_, ?_⟩
  swap
  · filter_upwards [hGae] with x hx
    simp only [hM, if_pos hx]
  have hsupp : ∀ x, M x (Ioi 0)ᶜ = 0 := fun x => by
    by_cases hx : x ∈ G
    · simp only [hM, if_pos hx]; exact (hGP x hx).1
    · simp [hM, if_neg hx]
  have hfin : ∀ x (B : ℚ), 0 < B → M x (Ioo 0 (B : ℝ)) < ⊤ := fun x B hB => by
    by_cases hx : x ∈ G
    · simp only [hM, if_pos hx]; exact (hGP x hx).2.1 B hB
    · simp [hM, if_neg hx]
  have hIco : ∀ y b : ℚ, 0 < y → Measurable fun x => M x (Ico (y : ℝ) b) := by
    intro y b y0
    by_cases hyb : y ≤ b
    · have e : (fun x => M x (Ico (y : ℝ) b)) = fun x => if x ∈ G then f x y b else 0 := by
        funext x
        by_cases hx : x ∈ G
        · simp only [hM, if_pos hx]; exact (hGP x hx).2.2 y b y0 hyb
        · simp [hM, if_neg hx]
      rw [e]
      exact Measurable.ite hG (hf y b) measurable_const
    · have e : Ico (y : ℝ) b = ∅ := Ico_eq_empty fun h => hyb (Rat.cast_lt.1 h).le
      simp only [e, measure_empty]; exact measurable_const
  have hIoo : ∀ c d : ℚ, 0 ≤ c → Measurable fun x => M x (Ioo (c : ℝ) d) := by
    intro c d c0
    set u : ℕ → ℚ := fun k => c + 1 / ((k : ℚ) + 1) with hu
    have hcu : ∀ k, c < u k := fun k => lt_add_of_pos_right _ (by positivity)
    have eU : Ioo (c : ℝ) d = ⋃ k, Ico (u k : ℝ) d := by
      ext x
      simp only [mem_Ioo, mem_iUnion, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        refine ⟨k, ?_, h2⟩
        simp only [hu]; push_cast; linarith
      · rintro ⟨k, h1, h2⟩
        exact ⟨lt_of_lt_of_le (Rat.cast_lt.2 (hcu k)) h1, h2⟩
    have hmono : Monotone fun k => Ico (u k : ℝ) d := by
      intro i j hij
      refine Ico_subset_Ico_left (Rat.cast_le.2 ?_)
      simp only [hu]
      gcongr
    have e : (fun x => M x (Ioo (c : ℝ) d)) = fun x => ⨆ k, M x (Ico (u k : ℝ) d) := by
      funext x
      rw [eU, hmono.measure_iUnion]
    rw [e]
    exact .iSup fun k => hIco _ _ (c0.trans_lt (hcu k))
  refine Measure.measurable_of_measurable_coe M fun s hs => ?_
  have hpos : ∀ N : ℕ, (0 : ℚ) < N + 1 := fun N => by positivity
  have e : (fun x => M x s) = fun x => ⨆ N : ℕ, (M x).restrict (Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ)) s := by
    funext x
    have hmono : Monotone fun N : ℕ => s ∩ Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ) := by
      intro i j hij
      refine inter_subset_inter_right _ (Ioo_subset_Ioo_right (Rat.cast_le.2 ?_))
      gcongr
    have eU : ⋃ N : ℕ, s ∩ Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ) = s ∩ Ioi 0 := by
      rw [← inter_iUnion]
      congr 1
      ext y
      simp only [mem_iUnion, mem_Ioo, mem_Ioi]
      refine ⟨fun ⟨_, h, _⟩ => h, fun hy => ⟨⌈y⌉₊, hy, ?_⟩⟩
      push_cast; exact (Nat.le_ceil y).trans_lt (lt_add_one _)
    simp only [Measure.restrict_apply hs]
    rw [← hmono.measure_iUnion, eU]
    exact (measure_inter_conull (hsupp x)).symm
  rw [e]
  refine .iSup fun N => ?_
  have : ∀ x, IsFiniteMeasure ((M x).restrict (Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ))) := fun x =>
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin x _ (hpos N)⟩
  have hmm : Measurable fun x => (M x).restrict (Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ)) := by
    refine Measurable.measure_of_isPiSystem (S := ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) b})
      (by rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]) Real.isPiSystem_Ioo_rat
      (fun t ht => ?_) ?_
    · obtain ⟨a, b, -, rfl⟩ : ∃ a b : ℚ, a < b ∧ t = Ioo (a : ℝ) b := by simpa using ht
      have e2 : Ioo (a : ℝ) b ∩ Ioo 0 (((N : ℚ) + 1 : ℚ) : ℝ) =
          Ioo ((max a 0 : ℚ) : ℝ) ((min b ((N : ℚ) + 1) : ℚ) : ℝ) := by
        rw [Ioo_inter_Ioo, Rat.cast_max, Rat.cast_min, Rat.cast_zero]
      simp only [Measure.restrict_apply measurableSet_Ioo, e2]
      exact hIoo _ _ (le_max_right _ _)
    · simp only [Measure.restrict_apply_univ]
      have := hIoo 0 ((N : ℚ) + 1) le_rfl
      simpa only [Rat.cast_zero] using this
  exact (Measure.measurable_coe hs).comp hmm

/-- The contacts are closed in `(0,∞)`. -/
theorem isOpen_diff_contacts {a : Stage} (h : Chord a) : IsOpen (Ioi 0 \ contacts a) := by
  have hp : IsProperMap a.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩
    rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    exact IGBlueprint.Lib.N8_3.Root.norm_atTop h.shore.gen h.shore.top
  have e : Ioi 0 \ contacts a = Ioi 0 ∩ (Complex.ofReal ⁻¹' range a.η)ᶜ := by
    ext x
    simp only [contacts, mem_diff, mem_Ioi, mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_range,
      not_and]
    exact and_congr_right fun hx => ⟨fun h => h hx, fun h _ => h⟩
  rw [e]
  exact isOpen_Ioi.inter (hp.isClosedMap.isClosed_range.preimage Complex.continuous_ofReal).isOpen_compl

/-- The limit for one chord and one field which satisfy the countable condition. -/
theorem limit_of_ccond (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) {a : Stage} {h : HField} (hC : Chord a)
    (C : ∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (gapMeas γ (contacts a) h) B)
    (hnz : ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
      lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts a) h) y b ≠ 0)
    (hw : 0 < w) :
    let m := mLim γ w (Ioi 0) (contacts a) h
    (IsCountLimit γ w (Ioi 0) (contacts a) h m ∧ (∀ s, m {s} = 0) ∧ m (contacts a)ᶜ = 0 ∧ m ≠ 0 ∧
        ∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧ (∀ B : ℚ, 0 < B → m (Ioo 0 (B : ℝ)) < ⊤) ∧
      (∀ y b : ℚ, 0 < y → y ≤ b → m (Ico (y : ℝ) b) = lsup (aExp γ w) (bankK γ w) (listMeas γ (a, h)) y b) ∧
      ∀ T : ℝ, 0 < T → m (Ioo 0 T) ≠ 0 := by
  have hK := (tail_left hγ hw hw').1
  have hα := aExp_pos hγ hw'
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := exists_isCountLimit hα hK (isOpen_diff_contacts hC) C
  intro m'
  have em : m' = m := h1.mLim_eq isOpen_Ioi ⟨0, lt_irrefl (0 : ℝ)⟩
  rw [em]
  have hpos : ∀ T : ℝ, 0 < T → m (Ioo 0 T) ≠ 0 := by
    intro T hT h0
    obtain ⟨x, x0, xT⟩ := exists_rat_btwn hT
    obtain ⟨y, b, y0, yb, bx, hne⟩ := hnz x (Rat.cast_pos.1 x0)
    refine hne ?_
    rw [← h6 y b y0 yb]
    refine measure_mono_null (fun z hz => ?_) h0
    exact ⟨(Rat.cast_pos.2 y0).trans_le hz.1, hz.2.trans ((Rat.cast_lt.2 bx).trans xT)⟩
  refine ⟨⟨h1, h2, h3, fun h => hpos 1 one_pos (by rw [h]; rfl), h4⟩, h5, fun y b y0 yb => ?_, hpos⟩
  rw [h6 y b y0 yb]
  simp only [lsup, cm_list_eq_gap (p := (a, h)) hC γ w]

/-- **Clause (1) of 14.1**: the field `G_R - (w/γ) log`; with the positivity near zero. -/
theorem n14_modelH (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (modelH (w / γ))) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0 ∧
          ∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧
    ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)), ∀ T : ℝ, 0 < T →
      mLim γ w (Ioi 0) (contacts p.1) p.2 (Ioo 0 T) ≠ 0 := by
  have H : ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)),
      let m := mLim γ w (Ioi 0) (contacts p.1) p.2
      (IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0 ∧
        ∀ T : ℝ, m (Ioc 0 T) < ⊤) ∧ (∀ B : ℚ, 0 < B → m (Ioo 0 (B : ℝ)) < ⊤) ∧
        (∀ y b : ℚ, 0 < y → y ≤ b → m (Ico (y : ℝ) b) = lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b) ∧
        ∀ T : ℝ, 0 < T → m (Ioo 0 T) ≠ 0 := by
    filter_upwards [ae_ccond hγ hw hw'] with p ⟨hC, C, hnz⟩
    exact limit_of_ccond hγ hw' hC C hnz hw
  refine ⟨⟨aemeasurable_of_Ico (f := fun p y b => lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b) (fun y b => ?_) ?_,
    H.mono fun p hp => hp.1⟩, H.mono fun p hp => hp.2.2.2⟩
  · exact Measurable.limsup fun k => (Measure.measurable_coe measurableSet_Ico).comp (measurable_countList γ w (ek k))
  · filter_upwards [H] with p hp
    exact ⟨hp.1.1.supp, hp.2.1, hp.2.2.1⟩

end MoT.N14
