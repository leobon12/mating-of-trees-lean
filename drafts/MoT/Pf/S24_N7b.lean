import MoT.Pf.S24_N7

/-!
# 24.N7: splitting a shift invariant measure on paths at the first maximum

A measure on continuous paths on the line which is invariant under all shifts and lives on paths tending to `-∞` at both ends is the
integral over `t` of the shifts of one measure `argLaw`: the paths seen from their first maximum, when that maximum lies in `[0, 1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N7

/-- The paths which tend to `-∞` at both ends, written over the rationals. -/
def goodR : Set C(ℝ, ℝ) := {X | ∀ M : ℕ, ∃ K : ℕ, ∀ q : ℚ, (K : ℝ) ≤ |(q : ℝ)| → X q ≤ -(M : ℝ)}

theorem meas_goodR : MeasurableSet goodR := by
  have h : goodR = ⋂ M : ℕ, ⋃ K : ℕ, ⋂ q : ℚ, {X : C(ℝ, ℝ) | (K : ℝ) ≤ |(q : ℝ)| → X q ≤ -(M : ℝ)} := by
    ext X
    simp only [goodR, mem_setOf_eq, mem_iInter, mem_iUnion]
  rw [h]
  refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun K => MeasurableSet.iInter fun q => ?_
  by_cases hq : (K : ℝ) ≤ |(q : ℝ)|
  · have e : {X : C(ℝ, ℝ) | (K : ℝ) ≤ |(q : ℝ)| → X q ≤ -(M : ℝ)} = {X : C(ℝ, ℝ) | X q ≤ -(M : ℝ)} := by
      ext X; simp [hq]
    rw [e]
    exact measurableSet_le (continuous_eval_const _).measurable measurable_const
  · have e : {X : C(ℝ, ℝ) | (K : ℝ) ≤ |(q : ℝ)| → X q ≤ -(M : ℝ)} = univ := by
      ext X; simp [hq]
    rw [e]
    exact MeasurableSet.univ

theorem mem_goodR_iff (X : C(ℝ, ℝ)) : X ∈ goodR ↔ Tendsto X atTop atBot ∧ Tendsto X atBot atBot := by
  constructor
  · intro h
    have key : ∀ M : ℕ, ∃ K : ℕ, ∀ t : ℝ, (K : ℝ) < |t| → X t ≤ -(M : ℝ) := by
      intro M
      obtain ⟨K, hK⟩ := h M
      refine ⟨K, fun t ht => ?_⟩
      have ho : IsOpen {s : ℝ | (K : ℝ) < |s|} := isOpen_lt continuous_const continuous_abs
      have hs : closure ({s : ℝ | (K : ℝ) < |s|} ∩ range ((↑) : ℚ → ℝ)) ⊆ {s | X s ≤ -(M : ℝ)} := by
        refine closure_minimal ?_ (isClosed_le X.continuous continuous_const)
        rintro s ⟨hs, q, rfl⟩
        exact hK q (le_of_lt hs)
      exact hs (Rat.denseRange_cast.open_subset_closure_inter ho ht)
    have big : ∀ b : ℝ, ∃ K : ℕ, ∀ t : ℝ, (K : ℝ) < |t| → X t ≤ b := by
      intro b
      obtain ⟨M, hM⟩ := exists_nat_ge (-b)
      obtain ⟨K, hK⟩ := key M
      exact ⟨K, fun t ht => (hK t ht).trans (by linarith)⟩
    constructor
    · rw [tendsto_atBot]
      intro b
      obtain ⟨K, hK⟩ := big b
      filter_upwards [eventually_gt_atTop (K : ℝ)] with t ht
      exact hK t (lt_of_lt_of_le ht (le_abs_self t))
    · rw [tendsto_atBot]
      intro b
      obtain ⟨K, hK⟩ := big b
      filter_upwards [eventually_lt_atBot (-(K : ℝ))] with t ht
      exact hK t (lt_of_lt_of_le (by linarith) (neg_le_abs t))
  · rintro ⟨h1, h2⟩ M
    obtain ⟨A, hA⟩ := eventually_atTop.1 (h1.eventually (eventually_le_atBot (-(M : ℝ))))
    obtain ⟨B, hB⟩ := eventually_atBot.1 (h2.eventually (eventually_le_atBot (-(M : ℝ))))
    obtain ⟨K, hK⟩ := exists_nat_ge (max A (-B))
    refine ⟨K, fun q hq => ?_⟩
    rcases le_abs.1 hq with h | h
    · exact hA _ ((le_max_left _ _).trans (hK.trans h))
    · refine hB _ ?_
      have := (le_max_right A (-B)).trans (hK.trans h)
      linarith

/-- Good paths have a first maximum. -/
theorem exists_first_max {X : C(ℝ, ℝ)} (hX : X ∈ goodR) :
    ∃ t0, (∀ t, X t ≤ X t0) ∧ ∀ t, t < t0 → X t < X t0 := by
  obtain ⟨h1, h2⟩ := (mem_goodR_iff X).1 hX
  have hco : Tendsto X (cocompact ℝ) atBot := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨h2, h1⟩
  obtain ⟨t1, ht1⟩ := X.continuous.exists_forall_ge hco
  let S : Set ℝ := {t | X t1 ≤ X t}
  have hSne : S.Nonempty := ⟨t1, show X t1 ≤ X t1 from le_rfl⟩
  have hScl : IsClosed S := isClosed_le continuous_const X.continuous
  have hSbd : BddBelow S := by
    obtain ⟨B, hB⟩ := eventually_atBot.1 (h2.eventually (eventually_lt_atBot (X t1)))
    refine ⟨B, fun t ht => ?_⟩
    by_contra hc
    exact absurd (hB t (le_of_lt (not_le.1 hc))) (not_lt.2 ht)
  have hmem : sInf S ∈ S := hScl.csInf_mem hSne hSbd
  refine ⟨sInf S, fun t => (ht1 t).trans hmem, fun t ht => ?_⟩
  by_contra hc
  have : t ∈ S := hmem.trans (not_lt.1 hc)
  exact absurd (csInf_le hSbd this) (not_le.2 ht)

def supE (X : C(ℝ, ℝ)) : EReal := ⨆ q : ℚ, (X q : EReal)

def supLe (c : ℚ) (X : C(ℝ, ℝ)) : EReal := ⨆ q : {q : ℚ // q ≤ c}, (X (q.1 : ℝ) : EReal)

/-- The first time of the maximum; junk elsewhere. -/
def argm (X : C(ℝ, ℝ)) : ℝ := (⨅ c : ℚ, if supLe c X = supE X then ((c : ℝ) : EReal) else ⊤).toReal

theorem meas_evalE (t : ℝ) : Measurable fun X : C(ℝ, ℝ) => (X t : EReal) :=
  measurable_coe_real_ereal.comp (continuous_eval_const t).measurable

theorem meas_argm : Measurable argm := by
  have h1 : Measurable supE := Measurable.iSup fun q => meas_evalE _
  have h2 (c : ℚ) : Measurable (supLe c) := Measurable.iSup fun q => meas_evalE _
  refine measurable_ereal_toReal.comp (Measurable.iInf fun c => ?_)
  exact Measurable.ite (measurableSet_eq_fun (h2 c) h1) measurable_const measurable_const

theorem le_supLe (X : C(ℝ, ℝ)) {c : ℚ} {t : ℝ} (ht : t ≤ c) : (X t : EReal) ≤ supLe c X := by
  have hs : closure (Iio (c : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {s | (X s : EReal) ≤ supLe c X} := by
    refine closure_minimal ?_ (isClosed_le (continuous_coe_real_ereal.comp X.continuous) continuous_const)
    rintro s ⟨hs, q, rfl⟩
    have hq : q ≤ c := by exact_mod_cast (le_of_lt (show (q : ℝ) < c from hs))
    exact le_iSup (fun q : {q : ℚ // q ≤ c} => (X (q.1 : ℝ) : EReal)) ⟨q, hq⟩
  have h1 : t ∈ closure (Iio (c : ℝ)) := by
    rw [closure_Iio]
    exact ht
  exact hs (closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio) isClosed_closure h1)

theorem argm_eq {X : C(ℝ, ℝ)} (hX : X ∈ goodR) {t0 : ℝ} (h1 : ∀ t, X t ≤ X t0) (h2 : ∀ t, t < t0 → X t < X t0) :
    argm X = t0 := by
  have hsup : supE X = (X t0 : EReal) := by
    refine le_antisymm (iSup_le fun q => EReal.coe_le_coe_iff.2 (h1 _)) ?_
    obtain ⟨c, hc⟩ := exists_rat_gt t0
    refine (le_supLe X hc.le).trans (iSup_le fun q => ?_)
    exact le_iSup (fun q : ℚ => (X q : EReal)) q.1
  have hiff (c : ℚ) : supLe c X = supE X ↔ t0 ≤ (c : ℝ) := by
    constructor
    · intro h
      by_contra hc
      have hc' : (c : ℝ) < t0 := not_le.1 hc
      have hbot := ((mem_goodR_iff X).1 hX).2
      obtain ⟨B, hB⟩ := eventually_atBot.1 (hbot.eventually (eventually_le_atBot (X c - 1)))
      have hne : (Icc (min B c) (c : ℝ)).Nonempty := nonempty_Icc.2 (min_le_right _ _)
      obtain ⟨t1, ht1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne X.continuous.continuousOn
      have hle : supLe c X ≤ (X t1 : EReal) := by
        refine iSup_le fun q => EReal.coe_le_coe_iff.2 ?_
        have hq : ((q.1 : ℚ) : ℝ) ≤ c := by exact_mod_cast q.2
        by_cases hqB : min B (c : ℝ) ≤ (q.1 : ℝ)
        · exact hmax ⟨hqB, hq⟩
        · have hqB' : (q.1 : ℝ) ≤ B := (le_of_lt (not_le.1 hqB)).trans (min_le_left _ _)
          have hcm : X c ≤ X t1 := hmax ⟨min_le_right _ _, le_rfl⟩
          have := hB _ hqB'
          linarith
      rw [h, hsup] at hle
      exact absurd (EReal.coe_le_coe_iff.1 hle) (not_le.2 (h2 t1 (lt_of_le_of_lt ht1.2 hc')))
    · intro h
      refine le_antisymm (iSup_le fun q => le_iSup (fun q : ℚ => (X q : EReal)) q.1) ?_
      rw [hsup]
      exact le_supLe X h
  have hinf : (⨅ c : ℚ, if supLe c X = supE X then ((c : ℝ) : EReal) else ⊤) = (t0 : EReal) := by
    refine le_antisymm ?_ (le_iInf fun c => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
      obtain ⟨c, hc1, hc2⟩ := EReal.exists_rat_btwn_of_lt hx
      have hc : t0 ≤ (c : ℝ) := le_of_lt (EReal.coe_lt_coe_iff.1 hc1)
      refine (iInf_le _ c).trans ?_
      rw [if_pos ((hiff c).2 hc)]
      exact hc2.le
    · split
      · next h => exact EReal.coe_le_coe_iff.2 ((hiff c).1 h)
      · exact le_top
  unfold argm
  rw [hinf, EReal.toReal_coe]

theorem argm_le {X : C(ℝ, ℝ)} (hX : X ∈ goodR) {t1 : ℝ} (h : ∀ t, X t ≤ X t1) : argm X ≤ t1 := by
  obtain ⟨t0, h1, h2⟩ := exists_first_max hX
  rw [argm_eq hX h1 h2]
  by_contra hc
  exact absurd (h2 t1 (not_le.1 hc)) (not_lt.2 (h t0))

theorem shiftC_goodR {X : C(ℝ, ℝ)} (hX : X ∈ goodR) (s : ℝ) : shiftC s X ∈ goodR := by
  obtain ⟨h1, h2⟩ := (mem_goodR_iff X).1 hX
  exact (mem_goodR_iff _).2
    ⟨h1.comp (tendsto_atTop_add_const_right _ s tendsto_id), h2.comp (tendsto_atBot_add_const_right _ s tendsto_id)⟩

theorem argm_shift {X : C(ℝ, ℝ)} (hX : X ∈ goodR) (s : ℝ) : argm (shiftC s X) = argm X - s := by
  obtain ⟨t0, h1, h2⟩ := exists_first_max hX
  rw [argm_eq hX h1 h2]
  have e : shiftC s X (t0 - s) = X t0 := by
    change X (t0 - s + s) = X t0
    rw [sub_add_cancel]
  refine argm_eq (shiftC_goodR hX s) (fun t => ?_) (fun t ht => ?_)
  · rw [e]; exact h1 (t + s)
  · rw [e]; exact h2 (t + s) (by linarith)

theorem shiftC_shiftC (s t : ℝ) (X : C(ℝ, ℝ)) : shiftC s (shiftC t X) = shiftC (s + t) X := by
  ext x
  change X (x + s + t) = X (x + (s + t))
  rw [add_assoc]

theorem meas_shift2 : Measurable fun p : ℝ × C(ℝ, ℝ) => shiftC p.1 p.2 := by
  refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  have h : Continuous fun q : (ℝ × C(ℝ, ℝ)) × ℝ => q.1.2 (q.2 + q.1.1) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.add (continuous_fst.comp continuous_fst)))
  exact h

/-! ## The splitting -/

/-- The paths seen from their first maximum, when it lies in `[0, 1)`. -/
def argLaw (Λ : Measure C(ℝ, ℝ)) : Measure C(ℝ, ℝ) := (Λ.restrict (argm ⁻¹' Ico 0 1)).map fun X => shiftC (argm X) X

theorem meas_atMax : Measurable fun X : C(ℝ, ℝ) => shiftC (argm X) X :=
  meas_shift2.comp (meas_argm.prodMk measurable_id)

variable {Λ : Measure C(ℝ, ℝ)}

theorem lintegral_argLaw (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F h ∂argLaw Λ = ∫⁻ X, (argm ⁻¹' Ico 0 1).indicator (fun X => F (shiftC (argm X) X)) X ∂Λ := by
  unfold argLaw
  rw [lintegral_map hF meas_atMax, lintegral_indicator (meas_argm measurableSet_Ico)]

theorem lintegral_shiftInv (hinv : ∀ s, Λ.map (shiftC s) = Λ) (s : ℝ) (G : C(ℝ, ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ X, G (shiftC s X) ∂Λ = ∫⁻ X, G X ∂Λ := by
  conv_rhs => rw [← hinv s]
  rw [lintegral_map hG (meas_shiftC s)]

/-- The window of the first maximum may be moved. -/
theorem lintegral_argLaw_at (hinv : ∀ s, Λ.map (shiftC s) = Λ) (hg : ∀ᵐ X ∂Λ, X ∈ goodR)
    (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) (s : ℝ) :
    ∫⁻ h, F h ∂argLaw Λ = ∫⁻ X, (argm ⁻¹' Ico s (s + 1)).indicator (fun X => F (shiftC (argm X) X)) X ∂Λ := by
  rw [lintegral_argLaw F hF]
  have hm : Measurable fun X : C(ℝ, ℝ) => (argm ⁻¹' Ico s (s + 1)).indicator (fun X => F (shiftC (argm X) X)) X :=
    (hF.comp meas_atMax).indicator (meas_argm measurableSet_Ico)
  rw [← lintegral_shiftInv hinv (-s) _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with X hX
  have e1 : argm (shiftC (-s) X) = argm X + s := by rw [argm_shift hX]; ring
  have e2 : shiftC (argm X + s) (shiftC (-s) X) = shiftC (argm X) X := by rw [shiftC_shiftC, add_neg_cancel_right]
  have mem : shiftC (-s) X ∈ argm ⁻¹' Ico s (s + 1) ↔ X ∈ argm ⁻¹' Ico 0 1 := by
    simp only [mem_preimage, mem_Ico, e1]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : X ∈ argm ⁻¹' Ico 0 1
  · rw [indicator_of_mem h, indicator_of_mem (mem.2 h), e1, e2]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt mem.1 h)]

theorem argLaw_window [SFinite Λ] (hinv : ∀ s, Λ.map (shiftC s) = Λ) (hg : ∀ᵐ X ∂Λ, X ∈ goodR)
    (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) (s : ℝ) (N : ℕ) :
    (N : ℝ≥0∞) * ∫⁻ h, F h ∂argLaw Λ = ∫⁻ X, (argm ⁻¹' Ico s (s + N)).indicator (fun X => F (shiftC (argm X) X)) X ∂Λ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hu : Ico s (s + ((N + 1 : ℕ) : ℝ)) = Ico s (s + N) ∪ Ico (s + N) (s + N + 1) := by
      rw [Ico_union_Ico_eq_Ico (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by linarith)]
      push_cast
      ring_nf
    have hd : Disjoint (argm ⁻¹' Ico s (s + N)) (argm ⁻¹' Ico (s + N) (s + N + 1)) :=
      (Ico_disjoint_Ico_same).preimage argm
    have hm (I : Set ℝ) (hI : MeasurableSet I) :
        Measurable fun X : C(ℝ, ℝ) => (argm ⁻¹' I).indicator (fun X => F (shiftC (argm X) X)) X :=
      (hF.comp meas_atMax).indicator (meas_argm hI)
    rw [hu, preimage_union, indicator_union_of_disjoint hd, lintegral_add_left (hm _ measurableSet_Ico), ← ih,
      ← lintegral_argLaw_at hinv hg F hF (s + N), Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem split_argmax [SFinite Λ] (hinv : ∀ s, Λ.map (shiftC s) = Λ) (hg : ∀ᵐ X ∂Λ, X ∈ goodR) :
    ((argLaw Λ).prod volume).map (fun p => shiftC p.2 p.1) = Λ := by
  have msw : Measurable fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1 := meas_shift2.comp measurable_swap
  have : SFinite (argLaw Λ) := by unfold argLaw; infer_instance
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF msw, lintegral_prod (fun p : C(ℝ, ℝ) × ℝ => F (shiftC p.2 p.1)) (hF.comp msw).aemeasurable]
  have mI : Measurable fun h : C(ℝ, ℝ) => ∫⁻ s, F (shiftC s h) :=
    Measurable.lintegral_prod_right' (f := fun p : C(ℝ, ℝ) × ℝ => F (shiftC p.2 p.1)) (hF.comp msw)
  rw [lintegral_argLaw _ mI]
  have e1 (X : C(ℝ, ℝ)) : (argm ⁻¹' Ico 0 1).indicator (fun X => ∫⁻ s, F (shiftC s (shiftC (argm X) X))) X =
      ∫⁻ s, (argm ⁻¹' Ico 0 1).indicator (fun _ => F (shiftC s X)) X := by
    by_cases h : X ∈ argm ⁻¹' Ico 0 1
    · simp only [indicator_of_mem h, shiftC_shiftC]
      exact lintegral_add_right_eq_self (fun s => F (shiftC s X)) (argm X)
    · simp only [indicator_of_notMem h, lintegral_zero]
  simp only [e1]
  have m2 : Measurable fun p : C(ℝ, ℝ) × ℝ => (argm ⁻¹' Ico 0 1).indicator (fun _ => F (shiftC p.2 p.1)) p.1 := by
    have : (fun p : C(ℝ, ℝ) × ℝ => (argm ⁻¹' Ico 0 1).indicator (fun _ => F (shiftC p.2 p.1)) p.1) =
        (Prod.fst ⁻¹' (argm ⁻¹' Ico 0 1)).indicator fun p => F (shiftC p.2 p.1) := rfl
    rw [this]
    exact (hF.comp msw).indicator (measurable_fst (meas_argm measurableSet_Ico))
  rw [lintegral_lintegral_swap m2.aemeasurable]
  have e2 (s : ℝ) : ∫⁻ X, (argm ⁻¹' Ico 0 1).indicator (fun _ => F (shiftC s X)) X ∂Λ =
      ∫⁻ Y, (Ico (-argm Y) (-argm Y + 1)).indicator (fun _ => F Y) s ∂Λ := by
    have m3 : Measurable fun X : C(ℝ, ℝ) => (argm ⁻¹' Ico 0 1).indicator (fun _ => F (shiftC s X)) X :=
      (hF.comp (meas_shiftC s)).indicator (meas_argm measurableSet_Ico)
    rw [← lintegral_shiftInv hinv (-s) _ m3]
    refine lintegral_congr_ae ?_
    filter_upwards [hg] with Y hY
    have a1 : argm (shiftC (-s) Y) = argm Y + s := by rw [argm_shift hY]; ring
    have a2 : shiftC s (shiftC (-s) Y) = Y := by
      rw [shiftC_shiftC, add_neg_cancel]
      ext x
      change Y (x + 0) = Y x
      rw [add_zero]
    have mem : shiftC (-s) Y ∈ argm ⁻¹' Ico 0 1 ↔ s ∈ Ico (-argm Y) (-argm Y + 1) := by
      simp only [mem_preimage, mem_Ico, a1]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : s ∈ Ico (-argm Y) (-argm Y + 1)
    · rw [indicator_of_mem h, indicator_of_mem (mem.2 h), a2]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt mem.1 h)]
  simp only [e2]
  have m4 : Measurable fun p : ℝ × C(ℝ, ℝ) => (Ico (-argm p.2) (-argm p.2 + 1)).indicator (fun _ => F p.2) p.1 := by
    have : (fun p : ℝ × C(ℝ, ℝ) => (Ico (-argm p.2) (-argm p.2 + 1)).indicator (fun _ => F p.2) p.1) =
        {p : ℝ × C(ℝ, ℝ) | -argm p.2 ≤ p.1 ∧ p.1 < -argm p.2 + 1}.indicator fun p => F p.2 := rfl
    rw [this]
    have ma : Measurable fun p : ℝ × C(ℝ, ℝ) => -argm p.2 := (meas_argm.comp measurable_snd).neg
    exact (hF.comp measurable_snd).indicator ((measurableSet_le ma measurable_fst).inter
      (measurableSet_lt measurable_fst (ma.add_const 1)))
  rw [lintegral_lintegral_swap m4.aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

end MoT.Pf.S24_N7
