import MoT.Pf.S27_F3e

/-!
# 27.F3 (e): the path falls immediately after every jump
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## A measurable version of the process, with a filtration -/

/-- Constant marks are conditionally independent marks. -/
lemma hasMarks_unit : HasMarks (Kernel.const ℝ (Measure.dirac ())) X (fun _ _ => ()) P := by
  refine ⟨measurable_const, fun n V _ _ _ G _ A _ => ?_⟩
  by_cases h : ∀ i, () ∈ A i
  · have e : {ω : Ω | ∀ i : Fin n, () ∈ A i} = univ := eq_univ_of_forall fun _ => h
    rw [e, inter_univ]
    have e2 : ∀ ω : Ω, ∏ i, Kernel.const ℝ (Measure.dirac ()) (jump (path X ω) (V i ω)) (A i) = 1 := fun ω =>
      Finset.prod_eq_one fun i _ => by
        rw [Kernel.const_apply, Measure.dirac_apply_of_mem (h i)]
    simp only [e2, lintegral_const, one_mul, Measure.restrict_apply_univ]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have e : {ω : Ω | ∀ i : Fin n, () ∈ A i} = ∅ := eq_empty_of_forall_notMem fun _ h' => hj (h' j)
    rw [e, inter_empty, measure_empty]
    have e2 : ∀ ω : Ω, ∏ i, Kernel.const ℝ (Measure.dirac ()) (jump (path X ω) (V i ω)) (A i) = 0 := fun ω =>
      Finset.prod_eq_zero (Finset.mem_univ j) (by
        have : A j = ∅ := eq_empty_of_forall_notMem fun u hu => hj (by rwa [Subsingleton.elim () u])
        rw [this, measure_empty])
    simp only [e2, lintegral_zero]

lemma stable_congr {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} (hX : IsPosStable p c X P) (hY : ∀ t, Measurable (Y t))
    (he : ∀ᵐ ω ∂P, path X ω = path Y ω) : IsPosStable p c Y P := by
  have ht : ∀ t, X t =ᵐ[P] Y t := fun t => he.mono fun ω h => congrFun h t
  refine { meas := fun t => (hY t).aemeasurable, zero := ?_, indep := ?_, stat := ?_, cadlag := ?_, laplace := ?_ }
  · filter_upwards [hX.zero, ht 0] with ω h h'
    rw [← h']
    exact h
  · intro n t htm
    refine (iIndepFun_congr fun i => ?_).1 (hX.indep n t htm)
    filter_upwards [ht (t i.succ), ht (t i.castSucc)] with ω h h'
    rw [h, h']
  · intro s t hst
    have h1 : (fun ω => X t ω - X s ω) =ᵐ[P] fun ω => Y t ω - Y s ω := by
      filter_upwards [ht t, ht s] with ω h h'
      rw [h, h']
    exact ((IdentDistrib.of_ae_eq ((hY t).sub (hY s)).aemeasurable h1.symm).trans (hX.stat s t hst)).trans
      (IdentDistrib.of_ae_eq (hX.meas (t - s)) (ht (t - s)))
  · filter_upwards [hX.cadlag, he] with ω h h'
    change IsCadlag (path Y ω)
    rw [← h']
    exact h
  · intro t l hl
    rw [← hX.laplace t l hl]
    refine integral_congr_ae ?_
    filter_upwards [ht t] with ω h
    rw [h]

lemma exists_version (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsPosStable p 1 Y P ∧ (∀ᵐ ω ∂P, path X ω = path Y ω) ∧
      ∃ 𝓕 : Filtration ℝ≥0 mΩ, IsIncrFilt 𝓕 Y P := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  have hY := stable_congr hX hYm hXY
  obtain ⟨𝓕, h𝓕⟩ := f3_marked_filtration_aux hp hY hYm (hasMarks_unit (X := Y) (P := P))
  exact ⟨Y, hY, hXY, 𝓕, h𝓕.incr⟩

/-! ## Falling at once, as an event of paths -/

/-- The path goes below `0` at times arbitrarily close to `0`, said with countably many times. -/
def fallsSet : Set (ℝ≥0 → ℝ) := ⋂ k : ℕ, ⋃ q : ℚ≥0, ⋃ _ : (q : ℝ≥0) ≤ (1 / 2) ^ k, {x | x q < 0}

lemma measurableSet_fallsSet : MeasurableSet fallsSet :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_pi_apply (q : ℝ≥0)) measurable_const

lemma exists_of_fallsSet {x : ℝ≥0 → ℝ} (h : x ∈ fallsSet) (ε : ℝ≥0) (hε : 0 < ε) : ∃ t ≤ ε, x t < 0 := by
  have htlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨k, hk⟩ := (htlim.eventually_le_const hε).exists
  simp only [fallsSet, mem_iInter, mem_iUnion] at h
  obtain ⟨q, hq, h'⟩ := h k
  exact ⟨q, hq.trans hk, h'⟩

lemma mem_fallsSet {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (h : ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, x t < 0) : x ∈ fallsSet := by
  simp only [fallsSet, mem_iInter, mem_iUnion]
  intro k
  have hpos : (0 : ℝ≥0) < (1 / 2) ^ (k + 1) := by positivity
  obtain ⟨t, ht, ht'⟩ := h _ hpos
  have hlt : t < (1 / 2) ^ k :=
    ht.trans_lt (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) k.lt_succ_self)
  have h' := (hx.isRightContinuous t).tendsto.eventually_lt_const ht'
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 h'
  have htu : t < min u ((1 / 2) ^ k) := lt_min hu hlt
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 htu)
  have hr0 : (0 : ℝ) ≤ r := t.coe_nonneg.trans hr1.le
  set q : ℚ≥0 := r.toNNRat with hq
  have hqr : ((q : ℝ≥0) : ℝ) = (r : ℝ) := by
    have h0 : 0 ≤ r := by exact_mod_cast hr0
    rw [show ((q : ℝ≥0) : ℝ) = (q : ℝ) from map_nnratCast NNReal.toRealHom q, hq]
    exact_mod_cast Rat.coe_toNNRat r h0
  have h1 : t < (q : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, hqr]
    exact hr1
  have h2 : (q : ℝ≥0) < min u ((1 / 2) ^ k) := by
    rw [← NNReal.coe_lt_coe, hqr]
    exact hr2
  exact ⟨q, (h2.trans_le (min_le_right _ _)).le, hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩⟩

/-- After a stopping time the path goes below its value at that time at once. -/
lemma falls_at_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, X (S ω + t) ω < X (S ω) ω := by
  have h1 : ∀ᵐ ω ∂P, path X ω ∈ fallsSet := by
    filter_upwards [hX.cadlag, f3_both_signs hp hX] with ω h h'
    exact mem_fallsSet h fun ε hε => (h' ε hε).1
  have h2 := (f3_strong_markov_path hp hX h𝓕 S hS).1.symm.ae_mem_snd measurableSet_fallsSet h1
  filter_upwards [h2] with ω h ε hε
  obtain ⟨t, ht, h'⟩ := exists_of_fallsSet h ε hε
  exact ⟨t, ht, sub_neg.1 h'⟩

/-! ## The jumps one by one -/

lemma eq_bigJump {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (htot : total ε x = ⊤) {r : ℝ≥0}
    (hr : ε < jump x r) : ∃ n, bigJump x ε n = r := by
  have hr0 : 0 < r := pos_of_jump (hε.trans hr).ne'
  have hrbig : r ∈ big ε r x := ⟨⟨hr0, le_rfl⟩, hr⟩
  have hfin := finite_big hx hε r
  have hne : hfin.toFinset.card ≠ 0 := Finset.card_ne_zero.2 ⟨r, hfin.mem_toFinset.2 hrbig⟩
  set n := hfin.toFinset.card - 1 with hn
  have henc : (big ε r x).encard = (n + 1 : ℕ) := by
    rw [hfin.encard_eq_coe_toFinset_card, hn, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
  obtain ⟨s, hs, -, hs0, hsj, hsenc⟩ := bigJump_eq hx hε htot n
  refine ⟨n, hs.trans ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · have := (finite_big hx hε s).encard_lt_encard (big_ssubset h hr0 hr)
    rw [hsenc, henc] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := (finite_big hx hε r).encard_lt_encard (big_ssubset h hs0 hsj)
    rw [hsenc, henc] at this
    exact absurd this (lt_irrefl _)

lemma bddBelow_cadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a b : ℝ≥0) : BddBelow (x '' Icc a b) := by
  refine isCompact_Icc.induction_on (p := fun s => BddBelow (x '' s)) (by simp)
    (fun s t hst h => h.mono (image_mono hst)) (fun s t hs ht => ?_) fun t _ => ?_
  · rw [image_union]
    exact hs.union ht
  obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
  have h1 : ∀ᶠ z in 𝓝[<] t, l - 1 < x z := hl.eventually_const_lt (sub_one_lt l)
  have h2 : ∀ᶠ z in 𝓝[≥] t, x t - 1 < x z :=
    ((continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous t)).tendsto).eventually_const_lt (sub_one_lt _)
  have h3 : ∀ᶠ z in 𝓝 t, min (l - 1) (x t - 1) < x z := by
    rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
    exact ⟨h1.mono fun z h => (min_le_left _ _).trans_lt h, h2.mono fun z h => (min_le_right _ _).trans_lt h⟩
  refine ⟨_, mem_nhdsWithin_of_mem_nhds h3, min (l - 1) (x t - 1), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact le_of_lt hz

/-- **F3, the path falls immediately after every jump.** -/
theorem f3_fall (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ ε : ℝ≥0, 0 < ε → infOn (path X ω) r (r + ε) < X r ω := by
  obtain ⟨Y, hY, hXY, 𝓕, h𝓕⟩ := exists_version hp hX
  have key : ∀ j n : ℕ, ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      ∃ t ≤ ε, Y (bigJump (path Y ω) (lev j) n + t) ω < Y (bigJump (path Y ω) (lev j) n) ω := by
    intro j n
    obtain ⟨-, τ, hτ, he⟩  := MoT.Pf.S27_F1.f1_bigJump_stopping hp hY h𝓕 (lev j) (lev_pos j) n
    filter_upwards [he, falls_at_stopping hp hY h𝓕 τ hτ] with ω h h'
    rw [← h]
    exact h'
  have htot : ∀ᵐ ω ∂P, ∀ j : ℕ, IsCadlag (path Y ω) ∧ total (lev j) (path Y ω) = ⊤ :=
    ae_all_iff.2 fun j => ae_iff.2 (ae_total hp hY (lev_pos j))
  filter_upwards [hXY, htot, ae_all_iff.2 fun j => ae_all_iff.2 (key j)] with ω he h hk r hr ε hε
  have hr' : 0 < jump (path Y ω) r := by rw [← he]; exact hr
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr'
  obtain ⟨n, hn⟩ := eq_bigJump (h j).1 (lev_pos j) (h j).2 (r := r) hj
  obtain ⟨t, ht, h'⟩ := hk j n ε hε
  rw [hn] at h'
  have e : ∀ s, X s ω = Y s ω := fun s => congrFun he s
  rw [he, e]
  refine lt_of_le_of_lt (csInf_le (bddBelow_cadlag (h 0).1 _ _) ?_) h'
  exact ⟨r + t, ⟨le_self_add, by gcongr⟩, rfl⟩

end MoT.Pf.S27_F3
