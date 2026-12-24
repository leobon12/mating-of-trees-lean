import MoT.Pf.S27_F1
import MoT.Pf.S27_F7a
import MoT.Pf.S02_C0a
import MoT.Pf.S02_B3bL

/-!
# 27.F7: the points of the looptree which are visited once

Inputs taken by their typed statements: the strong Markov property `MoT.Sec27.f3_strong_markov_path`, the passage times
`MoT.Sec27.f3_passage_stopping`, both signs at time zero `MoT.Sec27.f3_both_signs`, and `MoT.Lev.ae_isGoodPath`. The large
jumps as stopping times are `MoT.Pf.S27_F1.f1_bigJump_stopping`. The deterministic half is in `S27_F7a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F7

open MoT.Lev MoT.Pf.S27_F5 MoT.Pf.S27_F7a

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## A measurable version and its augmented filtration -/

lemma posStable_congr {c : ℝ} {Y : ℝ≥0 → Ω → ℝ} (hX : IsPosStable p c X P) (hY : ∀ t, Measurable (Y t))
    (h : ∀ᵐ ω ∂P, path X ω = path Y ω) : IsPosStable p c Y P := by
  have he : ∀ t, X t =ᵐ[P] Y t := fun t => h.mono fun ω hω => congrFun hω t
  refine { meas := fun t => (hY t).aemeasurable, zero := ?_, indep := ?_, stat := ?_, cadlag := ?_, laplace := ?_ }
  · filter_upwards [hX.zero, he 0] with ω h0 h1
    rw [← h1, h0]
  · intro n t ht
    exact (hX.indep n t ht).congr fun i => (he _).sub (he _)
  · intro s t hst
    have h1 : IdentDistrib (fun ω => Y t ω - Y s ω) (fun ω => X t ω - X s ω) P P :=
      (IdentDistrib.of_ae_eq ((hY t).sub (hY s)).aemeasurable (((he t).sub (he s)).symm))
    exact h1.trans ((hX.stat s t hst).trans (IdentDistrib.of_ae_eq (hX.meas _) (he _)))
  · filter_upwards [hX.cadlag, h] with ω h1 h2
    rwa [← h2]
  · intro t l hl
    rw [← hX.laplace t l hl]
    exact integral_congr_ae ((he t).mono fun ω hω => by simp only [hω])

lemma exists_measurable_version {c : ℝ} (hX : IsPosStable p c X P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ IsPosStable p c Y P ∧ ∀ᵐ ω ∂P, path X ω = path Y ω := by
  obtain ⟨Y, hY, h⟩ := MoT.Pf.S27_F1.exists_modification hX.meas hX.cadlag
  exact ⟨Y, hY, posStable_congr hX hY h, h⟩

lemma exists_filt {c : ℝ} (hX : IsPosStable p c X P) (hm : ∀ t, Measurable (X t)) :
    ∃ 𝓕 : Filtration ℝ≥0 mΩ, IsIncrFilt 𝓕 X P := by
  set nat : ℝ≥0 → MeasurableSpace Ω := fun t => ⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance
    with hnat
  have hle : ∀ t, nat t ≤ mΩ := fun t => iSup₂_le fun s _ => (hm s).comap_le
  refine ⟨⟨fun t => MoT.Pf.S02_C0.augm P (nat t), fun s t hst => MoT.Pf.S02_C0.augm_mono ?_,
      fun t => MoT.Pf.S02_C0.augm_le⟩,
    ⟨fun t => ?_, fun t => ?_, fun A hA h0 => MoT.Pf.S02_C0.augm_null hA h0⟩⟩
  · exact iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans hst) le_rfl
  · refine Measurable.of_comap_le (le_trans ?_ (MoT.Pf.S02_C0.le_augm (hle t)))
    exact le_iSup₂_of_le t le_rfl le_rfl
  · refine MoT.Pf.S02_C0.indep_augm ?_
    have h1 := MoT.Pf.S02_B3bL.indep_past hX.meas hX.indep hX.zero t
    rw [IndepFun_iff_Indep] at h1
    refine indep_of_indep_of_le_left h1 (iSup₂_le fun s hs => ?_)
    have e : X s = (fun w : Iic t → ℝ => w ⟨s, hs⟩) ∘ fun ω (r : Iic t) => X r ω := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-! ## After a stopping time -/

/-- Immediately after a stopping time the path goes below its value. -/
lemma fall_after (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 X P)
    (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ u, S ω < u → infOn (path X ω) (S ω) u < path X ω (S ω) := by
  set Q : Set (ℝ≥0 → ℝ) := {z | ∀ n : ℕ, ∃ q : ℕ × ℕ, (q.1 : ℝ≥0) / 2 ^ q.2 < 1 / (n + 1) ∧ z ((q.1 : ℝ≥0) / 2 ^ q.2) < 0}
    with hQ
  have hQm : MeasurableSet Q := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun q => measurable_const.and ?_)
    exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_pi_apply _) measurable_const)
  have hXQ : ∀ᵐ ω ∂P, path X ω ∈ Q := by
    filter_upwards [MoT.Sec27.f3_both_signs hp hX, hX.cadlag] with ω h hc n
    have hpos : (0 : ℝ≥0) < 1 / (n + 1) := by positivity
    obtain ⟨t, ht, htn⟩ := (h (1 / (n + 1) / 2) (half_pos hpos)).1
    obtain ⟨q, -, h2, h3⟩ := exists_dyadic_near hc (ht.trans_lt (NNReal.half_lt_self hpos.ne')) (c := 0) htn
    exact ⟨q, h2, h3⟩
  have hid := (MoT.Sec27.f3_strong_markov_path hp hX h𝓕 S hS).1
  have hZQ : ∀ᵐ ω ∂P, (fun u => X (S ω + u) ω - X (S ω) ω) ∈ Q := hid.symm.ae_snd (p := fun z => z ∈ Q) hQm hXQ
  filter_upwards [hZQ, ae_isGoodPath hp one_pos hX] with ω h hg u hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u - S ω from sub_pos.2 (NNReal.coe_lt_coe.2 hu))
  obtain ⟨q, hq1, hq2⟩ := h n
  have hqu : S ω + (q.1 : ℝ≥0) / 2 ^ q.2 ≤ u := by
    have h1 := NNReal.coe_lt_coe.2 hq1
    rw [← NNReal.coe_le_coe]
    push_cast at h1 ⊢
    linarith
  refine (infOn_le hg le_self_add hqu).trans_lt ?_
  exact sub_neg.1 hq2

/-- The value just before a stopping time is known at that time. -/
lemma exists_leftValue {𝓕 : Filtration ℝ≥0 mΩ} (hXa : ∀ t, Measurable[𝓕 t] (X t)) (R : Ω → ℝ≥0)
    (hR : IsStoppingTime 𝓕 fun ω => (R ω : WithTop ℝ≥0)) :
    ∃ g : Ω → ℝ, Measurable[hR.measurableSpace] g ∧
      ∀ ω, IsCadlag (path X ω) → g ω = Function.leftLim (path X ω) (R ω) := by
  set lo : ℕ → ℝ≥0 → ℝ≥0 := fun m s => ((⌈s * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m with hlo
  set g : Ω → ℝ := fun ω => limsup (fun m => X (lo m (R ω)) ω) atTop with hg
  have h2 : ∀ m : ℕ, (0 : ℝ≥0) < 2 ^ m := fun m => by positivity
  have hlo_lt : ∀ m s, 0 < s → lo m s < s := by
    intro m s hs
    have h0 : 0 < s * 2 ^ m := mul_pos hs (h2 m)
    have h1 : 1 ≤ ⌈s * 2 ^ m⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h0).ne'
    rw [hlo]
    dsimp only
    rw [div_lt_iff₀ (h2 m), Nat.cast_tsub, Nat.cast_one]
    exact (tsub_lt_iff_right (by exact_mod_cast h1)).2 (Nat.ceil_lt_add_one zero_le)
  have hlo_le : ∀ m s, lo m s ≤ s := by
    intro m s
    rcases eq_zero_or_pos s with h | h
    · simp [hlo, h]
    · exact (hlo_lt m s h).le
  have hlo_ge : ∀ m s, s ≤ lo m s + (1 / 2) ^ m := by
    intro m s
    have h3 : s * 2 ^ m ≤ ((⌈s * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) + 1 := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈s * 2 ^ m⌉₊ ≤ ⌈s * 2 ^ m⌉₊ - 1 + 1 by omega)
    have e : lo m s + (1 / 2) ^ m = (((⌈s * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) + 1) / 2 ^ m := by
      rw [hlo, div_pow, one_pow, add_div]
    rw [e, le_div_iff₀ (h2 m)]
    exact h3
  -- on `{R ≤ t}` the approximations are known at time `t`
  have key : ∀ t : ℝ≥0, ∀ B : Set ℝ, MeasurableSet B → MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | R ω ≤ t}) := by
    intro t B hB
    have hRt : MeasurableSet[𝓕 t] {ω | R ω ≤ t} := by
      simpa only [WithTop.coe_le_coe] using hR t
    have hmin : Measurable[𝓕 t] fun ω => min (R ω) t := by
      refine measurable_of_Iic fun s => ?_
      rcases lt_or_ge s t with h | h
      · have e : (fun ω => min (R ω) t) ⁻¹' Iic s = {ω | R ω ≤ s} := by
          ext ω
          simp [not_le.2 h]
        rw [e]
        exact 𝓕.mono h.le _ (by simpa only [WithTop.coe_le_coe] using hR s)
      · have e : (fun ω => min (R ω) t) ⁻¹' Iic s = univ := by
          ext ω
          simp [h]
        rw [e]
        exact MeasurableSet.univ
    have hm : ∀ m, Measurable[𝓕 t] fun ω => X (lo m (min (R ω) t)) ω := by
      intro m
      letI : MeasurableSpace Ω := 𝓕 t
      have h1 : Measurable fun w : Ω × ℕ => X (min ((w.2 : ℝ≥0) / 2 ^ m) t) w.1 :=
        measurable_from_prod_countable_left fun k => by
          exact (hXa (min ((k : ℝ≥0) / 2 ^ m) t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
      have h3 : Measurable fun ω => ⌈min (R ω) t * 2 ^ m⌉₊ - 1 :=
        (measurable_of_countable fun n : ℕ => n - 1).comp (Nat.measurable_ceil.comp (hmin.mul_const _))
      have e : (fun ω => X (lo m (min (R ω) t)) ω)
          = (fun w : Ω × ℕ => X (min ((w.2 : ℝ≥0) / 2 ^ m) t) w.1) ∘ fun ω => (ω, ⌈min (R ω) t * 2 ^ m⌉₊ - 1) := by
        funext ω
        exact congrArg (fun s => X s ω) (min_eq_left ((hlo_le m _).trans (min_le_right _ _))).symm
      rw [e]
      exact h1.comp (measurable_id.prodMk h3)
    have hlim : Measurable[𝓕 t] fun ω => limsup (fun m => X (lo m (min (R ω) t)) ω) atTop := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact Measurable.limsup hm
    have e : g ⁻¹' B ∩ {ω | R ω ≤ t}
        = (fun ω => limsup (fun m => X (lo m (min (R ω) t)) ω) atTop) ⁻¹' B ∩ {ω | R ω ≤ t} := by
      ext ω
      refine and_congr_left fun h => ?_
      simp only [mem_preimage, hg, min_eq_left (show R ω ≤ t from h)]
    rw [e]
    exact (hlim hB).inter hRt
  refine ⟨g, fun B hB => ⟨?_, fun t => ?_⟩, fun ω hc => ?_⟩
  · have e : g ⁻¹' B = ⋃ n : ℕ, g ⁻¹' B ∩ {ω | R ω ≤ (n : ℝ≥0)} := by
      rw [← inter_iUnion, eq_comm, inter_eq_left]
      intro ω _
      obtain ⟨n, hn⟩ := exists_nat_ge (R ω)
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => le_iSup (fun t => 𝓕 t) (n : ℝ≥0) _ (key n B hB)
  · simpa only [WithTop.coe_le_coe] using key t B hB
  · refine Tendsto.limsup_eq ?_
    rcases eq_zero_or_pos (R ω) with h | h
    · have e : ∀ m, lo m (R ω) = 0 := fun m => by simp [hlo, h]
      simp only [e]
      rw [h, leftLim_zero]
      exact tendsto_const_nhds
    · have h1 : Tendsto (fun m => lo m (R ω)) atTop (𝓝[<] (R ω)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => hlo_lt m _ h⟩
        have h3 : Tendsto (fun m : ℕ => R ω - (1 / 2 : ℝ≥0) ^ m) atTop (𝓝 (R ω)) := by
          have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
            (show (1 / 2 : ℝ≥0) < 1 from NNReal.half_lt_self one_ne_zero))
          simpa using (tendsto_const_nhds (x := R ω)).sub this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun m => ?_) fun m => hlo_le m _
        exact tsub_le_iff_right.2 (hlo_ge m _)
      exact (hc.tendsto_nhdsLT_leftLim _).comp h1

/-- A level chosen at a stopping time, below the value there, is first reached strictly from above. -/
lemma ae_passage (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 X P)
    (R : Ω → ℝ≥0) (hR : IsStoppingTime 𝓕 fun ω => (R ω : WithTop ℝ≥0)) (a : Ω → ℝ)
    (ha : Measurable[hR.measurableSpace] a) (hlt : ∀ᵐ ω ∂P, a ω < path X ω (R ω)) :
    ∀ᵐ ω ∂P, ∃ σ, Passage (path X ω) (R ω) σ (a ω) := by
  have h := fun n : ℕ => (MoT.Sec27.f3_passage_stopping hp hX h𝓕 R hR (fun ω => a ω + 1 / (n + 1))
    (ha.add_const _)).2
  choose τ hτ hτe using h
  set T : Ω → ℝ≥0 := fun ω => ⨆ n, τ n ω with hT
  have hTe : ∀ᵐ ω ∂P, T ω = ⨆ n : ℕ, sInf {t | R ω ≤ t ∧ path X ω t < a ω + 1 / (n + 1)} := by
    filter_upwards [ae_all_iff.2 hτe] with ω h
    exact iSup_congr h
  have hτm : ∀ n, Measurable (τ n) := by
    intro n
    refine measurable_of_Iic fun t => 𝓕.le t _ ?_
    have e : τ n ⁻¹' Iic t = {ω | (τ n ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, WithTop.coe_le_coe]
    rw [e]
    exact hτ n t
  have hU : P {ω | ¬ BddAbove (range fun n => τ n ω)} = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [ae_all_iff.2 hτe, hlt, ae_isGoodPath hp one_pos hX] with ω h hl hg
    have hne : {t | R ω ≤ t ∧ path X ω t < a ω}.Nonempty := (passage hg (R ω) (a ω) hl.le).1
    obtain ⟨t, ht⟩ := hne
    refine ⟨t, forall_mem_range.2 fun n => ?_⟩
    rw [h n]
    refine csInf_le (OrderBot.bddBelow _) ⟨ht.1, ht.2.trans_le ?_⟩
    have : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    linarith
  have hUm : MeasurableSet {ω | ¬ BddAbove (range fun n => τ n ω)} := (measurableSet_bddAbove_range hτm).compl
  have hTstop : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0) := by
    intro t
    have e : {ω | (T ω : WithTop ℝ≥0) ≤ t}
        = (⋂ n, {ω | (τ n ω : WithTop ℝ≥0) ≤ t}) ∪ {ω | ¬ BddAbove (range fun n => τ n ω)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_iInter, WithTop.coe_le_coe, hT]
      by_cases hb : BddAbove (range fun n => τ n ω)
      · simp only [hb, not_true, or_false]
        exact ciSup_le_iff hb
      · simp only [hb, not_false_eq_true, or_true, iff_true]
        rw [NNReal.iSup_of_not_bddAbove hb]
        exact zero_le
    rw [e]
    exact (MeasurableSet.iInter fun n => hτ n t).union (𝓕.mono zero_le _ (h𝓕.null _ hUm hU))
  filter_upwards [hTe, hlt, fall_after hp hX h𝓕 T hTstop, ae_isGoodPath hp one_pos hX] with ω h hl hf hg
  refine ⟨_, passage_of_fall hg hl fun u hu => ?_⟩
  rw [← h] at hu ⊢
  exact hf u hu

/-! ## A fixed time -/

lemma ae_leftLim_eq (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (hg : ∀ᵐ ω ∂P, IsCadlag (path X ω))
    (t : ℝ≥0) (ht : 0 < t) : ∀ᵐ ω ∂P, Function.leftLim (path X ω) t = X t ω := by
  set d : ℕ → ℝ≥0 := fun n => t / (n + 2) with hd
  have hdpos : ∀ n, 0 < d n := fun n => div_pos ht (by positivity)
  have hdlt : ∀ n, d n < t := by
    intro n
    exact div_lt_self ht (by norm_cast; omega)
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul t
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, hd]
    rw [mul_one_div]
    congr 1
    push_cast
    ring
  -- the small increment at time zero tends to zero
  have h0 : TendstoInMeasure P (fun n ω => X (d n) ω) atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hm _).aestronglyMeasurable) ?_
    filter_upwards [hg, hX.zero] with ω hc h0
    have h1 : ContinuousWithinAt (path X ω) (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.1 (hc.isRightContinuous 0)
    have h2 := h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hd0, Eventually.of_forall fun n => (zero_le : 0 ≤ d n)⟩)
    have e : path X ω 0 = 0 := h0
    rwa [e] at h2
  have h1 : TendstoInMeasure P (fun n ω => X t ω - X (t - d n) ω) atTop fun _ => 0 := by
    intro ε hε
    refine (h0 ε hε).congr fun n => ?_
    have hid := hX.stat (t - d n) t tsub_le_self
    rw [tsub_tsub_cancel_of_le (hdlt n).le] at hid
    have hs : MeasurableSet {y : ℝ | ε ≤ edist y 0} :=
      measurableSet_le measurable_const (measurable_id.edist measurable_const)
    exact (hid.measure_mem_eq hs).symm
  have h2 : TendstoInMeasure P (fun n ω => X t ω - X (t - d n) ω) atTop fun ω =>
      X t ω - Function.leftLim (path X ω) t := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ((hm _).sub (hm _)).aestronglyMeasurable) ?_
    filter_upwards [hg] with ω hc
    have h3 : Tendsto (fun n => t - d n) atTop (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => tsub_lt_self ht (hdpos n)⟩
      simpa using (tendsto_const_nhds (x := t)).sub hd0
    exact tendsto_const_nhds.sub ((hc.tendsto_nhdsLT_leftLim t).comp h3)
  filter_upwards [tendstoInMeasure_ae_unique h1 h2] with ω h
  linarith

/-- The increments over a grid of mesh `h`. -/
lemma identDistrib_grid (hX : IsPosStable p 1 X P) (s h : ℝ≥0) (N : ℕ) :
    iIndepFun (fun (j : Fin N) ω => X (s + (j.1 + 1 : ℕ) * h) ω - X (s + (j.1 : ℕ) * h) ω) P ∧
      ∀ j : Fin N, IdentDistrib (fun ω => X (s + (j.1 + 1 : ℕ) * h) ω - X (s + (j.1 : ℕ) * h) ω) (X h) P P := by
  have hmono : Monotone fun i : Fin (N + 1) => s + (i.1 : ℝ≥0) * h := by
    intro a b hab
    have : (a.1 : ℝ≥0) ≤ b.1 := by exact_mod_cast hab
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this zero_le)
  refine ⟨?_, fun j => ?_⟩
  · have := hX.indep N _ hmono
    simpa only [Fin.val_succ, Fin.val_castSucc] using this
  · have e : s + ((j.1 + 1 : ℕ) : ℝ≥0) * h = s + (j.1 : ℝ≥0) * h + h := by
      push_cast
      ring
    have := hX.stat (s + (j.1 : ℝ≥0) * h) (s + ((j.1 + 1 : ℕ) : ℝ≥0) * h) (by rw [e]; exact le_self_add)
    rwa [e, add_tsub_cancel_left, ← e] at this

/-- Reversing the increments: a value at `t` below the values before it on a grid is as likely as a path below zero. -/
lemma measure_low_eq (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (s h : ℝ≥0) (N : ℕ) :
    P {ω | ∀ k ≤ N, X (s + (N : ℕ) * h) ω ≤ X (s + ((N - k : ℕ) : ℝ≥0) * h) ω}
      = P {ω | ∀ k ≤ N, X ((k : ℝ≥0) * h) ω ≤ 0} := by
  set V : Fin N → Ω → ℝ := fun j ω => X (0 + (j.1 + 1 : ℕ) * h) ω - X (0 + (j.1 : ℕ) * h) ω with hV
  set W : Fin N → Ω → ℝ := fun j ω => X (s + (j.1 + 1 : ℕ) * h) ω - X (s + (j.1 : ℕ) * h) ω with hW
  set U : Fin N → Ω → ℝ := fun j => W j.rev with hU
  have hVi := identDistrib_grid hX 0 h N
  have hWi := identDistrib_grid hX s h N
  have hUi : iIndepFun U P := hWi.1.precomp Fin.rev_injective
  have hVm : ∀ j, Measurable (V j) := fun j => (hm _).sub (hm _)
  have hUm : ∀ j, Measurable (U j) := fun j => (hm _).sub (hm _)
  have hid : IdentDistrib (fun ω j => U j ω) (fun ω j => V j ω) P P := by
    refine ⟨(Measurable.of_eval hUm).aemeasurable, (Measurable.of_eval hVm).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hUm j).aemeasurable).1 hUi,
      (iIndepFun_iff_map_fun_eq_pi_map fun j => (hVm j).aemeasurable).1 hVi.1]
    exact congrArg _ (funext fun j => ((hWi.2 j.rev).trans (hVi.2 j).symm).map_eq)
  set C : Set (Fin N → ℝ) := {v | ∀ k ≤ N, ∑ j ∈ Finset.range k, (if hj : j < N then v ⟨j, hj⟩ else 0) ≤ 0}
    with hC
  have hCm : MeasurableSet C := by
    refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.forall fun _ => ?_)
    refine measurableSet_setOfPred.1 (measurableSet_le (Finset.measurable_sum _ fun j _ => ?_) measurable_const)
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hsumV : ∀ ω, ∀ k ≤ N, ∑ j ∈ Finset.range k, (if hj : j < N then V ⟨j, hj⟩ ω else 0)
      = X ((k : ℝ≥0) * h) ω - X 0 ω := by
    intro ω k hk
    have e : ∀ j ∈ Finset.range k, (if hj : j < N then V ⟨j, hj⟩ ω else 0)
        = X (((j + 1 : ℕ) : ℝ≥0) * h) ω - X ((j : ℝ≥0) * h) ω := by
      intro j hj
      rw [dite_eq_left ((Finset.mem_range.1 hj).trans_le hk)]
      simp only [hV, zero_add]
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun j : ℕ => X ((j : ℝ≥0) * h) ω)]
    simp
  have hsumU : ∀ ω, ∀ k ≤ N, ∑ j ∈ Finset.range k, (if hj : j < N then U ⟨j, hj⟩ ω else 0)
      = X (s + (N : ℕ) * h) ω - X (s + ((N - k : ℕ) : ℝ≥0) * h) ω := by
    intro ω k hk
    have e : ∀ j ∈ Finset.range k, (if hj : j < N then U ⟨j, hj⟩ ω else 0)
        = X (s + ((N - j : ℕ) : ℝ≥0) * h) ω - X (s + ((N - (j + 1) : ℕ) : ℝ≥0) * h) ω := by
      intro j hj
      have hjN : j < N := (Finset.mem_range.1 hj).trans_le hk
      rw [dite_eq_left hjN]
      simp only [hU, hW, Fin.val_rev]
      rw [show N - (j + 1) + 1 = N - j by omega]
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub' (fun j : ℕ => X (s + ((N - j : ℕ) : ℝ≥0) * h) ω)]
    simp
  have h1 : {ω | ∀ k ≤ N, X (s + (N : ℕ) * h) ω ≤ X (s + ((N - k : ℕ) : ℝ≥0) * h) ω}
      = (fun ω j => U j ω) ⁻¹' C := by
    ext ω
    refine forall₂_congr fun k hk => ?_
    rw [hsumU ω k hk, sub_nonpos]
  have h2 : (fun ω j => V j ω) ⁻¹' C =ᵐ[P] {ω | ∀ k ≤ N, X ((k : ℝ≥0) * h) ω ≤ 0} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hX.zero] with ω h0
    refine forall₂_congr fun k hk => ?_
    rw [hsumV ω k hk, h0, sub_zero]
  rw [h1, hid.measure_mem_eq hCm, measure_congr h2]

/-- At a fixed time the path is below its values just before with probability zero. -/
lemma ae_left_fall (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, ∀ s < t, infOn (path X ω) s t < X t ω := by
  -- for each window length the event has probability zero
  have key : ∀ d : ℝ≥0, 0 < d → d ≤ t → P {ω | ∀ u ∈ Icc (t - d) t, X t ω ≤ X u ω} = 0 := by
    intro d hd hdt
    set B : ℕ → Set Ω := fun n => {ω | ∀ k : ℕ, k ≤ 2 ^ n → X ((k : ℝ≥0) * (d / 2 ^ n)) ω ≤ 0} with hB
    have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
    have hBm : ∀ n, MeasurableSet (B n) := by
      intro n
      refine measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.forall fun _ => ?_)
      exact measurableSet_setOfPred.1 (measurableSet_le (hm _) measurable_const)
    have hBanti : Antitone B := by
      refine antitone_nat_of_succ_le fun n ω h k hk => ?_
      have h3 := h (2 * k) (by rw [pow_succ']; omega)
      have e : ((2 * k : ℕ) : ℝ≥0) * (d / 2 ^ (n + 1)) = (k : ℝ≥0) * (d / 2 ^ n) := by
        rw [pow_succ']
        push_cast
        field_simp
      rwa [e] at h3
    have hle : ∀ n, P {ω | ∀ u ∈ Icc (t - d) t, X t ω ≤ X u ω} ≤ P (B n) := by
      intro n
      have e : ((2 ^ n : ℕ) : ℝ≥0) * (d / 2 ^ n) = d := by
        push_cast
        rw [mul_div_cancel₀ _ (h2 n).ne']
      have e2 : t - d + ((2 ^ n : ℕ) : ℝ≥0) * (d / 2 ^ n) = t := by rw [e, tsub_add_cancel_of_le hdt]
      have h4 := measure_low_eq hX hm (t - d) (d / 2 ^ n) (2 ^ n)
      rw [e2] at h4
      rw [hB]
      dsimp only
      rw [← h4]
      refine measure_mono fun ω h k hk => h _ ⟨le_self_add, ?_⟩
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le)).trans_eq e2
      exact_mod_cast Nat.sub_le _ _
    have h0 : P (⋂ n, B n) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [MoT.Sec27.f3_both_signs hp hX, hX.cadlag] with ω h hc hmem
      obtain ⟨u, hu, hpos⟩ := (h (d / 2) (half_pos hd)).2
      have hud : u < d := hu.trans_lt (NNReal.half_lt_self hd.ne')
      obtain ⟨v, hv, hvpos⟩ : ∃ v ∈ Ioo u d, 0 < X v ω := by
        have h1 : Tendsto (path X ω) (𝓝[>] u) (𝓝 (path X ω u)) := hc.isRightContinuous u
        have h3 := h1.eventually (eventually_gt_nhds (show 0 < path X ω u from hpos))
        obtain ⟨v, h5, h6⟩ := (h3.and (Ioo_mem_nhdsGT hud)).exists
        exact ⟨v, h6, h5⟩
      -- the grid point just after `v`
      have hlim : Tendsto (fun n : ℕ => (⌈v / d * 2 ^ n⌉₊ : ℝ≥0) * (d / 2 ^ n)) atTop (𝓝[≥] v) := by
        have e : ∀ n : ℕ, (⌈v / d * 2 ^ n⌉₊ : ℝ≥0) * (d / 2 ^ n) = dyUp n (v / d) * d := by
          intro n
          rw [dyUp]
          ring
        have ev' : v / d * d = v := div_mul_cancel₀ v hd.ne'
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have := (tendsto_dyUp (v / d)).mul_const d
          rw [ev'] at this
          exact this.congr fun n => (e n).symm
        · rw [e n, mem_Ici]
          exact ev'.symm.le.trans (mul_le_mul_of_nonneg_right (le_dyUp _ _) zero_le)
      have h1 : ContinuousWithinAt (path X ω) (Ici v) v := continuousWithinAt_Ioi_iff_Ici.1 (hc.isRightContinuous v)
      have h3 := (h1.tendsto.comp hlim).eventually (eventually_gt_nhds (show 0 < path X ω v from hvpos))
      obtain ⟨n, hn⟩ := h3.exists
      have hk : ⌈v / d * 2 ^ n⌉₊ ≤ 2 ^ n := by
        refine Nat.ceil_le.2 ?_
        have h4 : v / d ≤ 1 := div_le_one_of_le₀ hv.2.le zero_le
        push_cast
        exact mul_le_of_le_one_left zero_le h4
      exact absurd (mem_iInter.1 hmem n _ hk) (not_le.2 hn)
    have h5 : Tendsto (fun n => P (B n)) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := P) (s := B) (fun n => (hBm n).nullMeasurableSet) hBanti
        ⟨0, measure_ne_top _ _⟩
      rwa [h0] at this
    exact le_antisymm (ge_of_tendsto' h5 hle) zero_le
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ ∀ u ∈ Icc (t - t / (m + 1)) t, X t ω ≤ X u ω := by
    refine ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (key _ (div_pos ht (by positivity)) ?_)
    exact div_le_self zero_le (by simp)
  filter_upwards [hall, hX.cadlag] with ω h hc s hs
  have h1 : Tendsto (fun m : ℕ => t / ((m : ℝ≥0) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul t
    rw [mul_zero] at this
    exact this.congr fun m => mul_one_div _ _
  obtain ⟨m, hm'⟩ := (h1.eventually (eventually_lt_nhds (tsub_pos_of_lt hs))).exists
  have h2 := h m
  push Not at h2
  obtain ⟨u, hu, hlt⟩ := h2
  have hsu : s ≤ u := by
    refine le_trans ?_ hu.1
    refine le_tsub_of_add_le_left ?_
    exact (lt_tsub_iff_right.1 hm').le
  have hbdd : BddBelow (path X ω '' Icc s t) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
      (isBounded_image_of_isCadlag_of_isCompact hc (isCompact_Icc (a := s) (b := t)))
    exact ⟨-B, fun y hy => (abs_le.1 (hB y hy)).1⟩
  exact (csInf_le hbdd ⟨u, ⟨hsu, hu.2⟩, rfl⟩).trans_lt hlt

lemma ae_fix (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Fix (path X ω) t := by
  obtain ⟨𝓕, h𝓕⟩ := exists_filt hX hm
  filter_upwards [ae_leftLim_eq hX hm hX.cadlag t ht, ae_left_fall hp hX hm t ht,
    fall_after hp hX h𝓕 (fun _ => t) (isStoppingTime_const 𝓕 t)] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The large jumps reach every jump -/

lemma exists_bigJump_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (htot : MoT.Pf.S27_F1.total ε x = ⊤)
    {r : ℝ≥0} (hr : 0 < r) (hj : ε < jump x r) : ∃ n, MoT.Sec27.bigJump x ε n = r := by
  have hfin := MoT.Pf.S27_F1.finite_big hx hε r
  have hmem : r ∈ MoT.Pf.S27_F1.big ε r x := ⟨⟨hr, le_rfl⟩, hj⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (MoT.Pf.S27_F1.big ε r x).encard = (n + 1 : ℕ) := by
    refine ⟨(MoT.Pf.S27_F1.big ε r x).ncard - 1, ?_⟩
    have h1 : 0 < (MoT.Pf.S27_F1.big ε r x).ncard := (ncard_pos hfin).2 ⟨r, hmem⟩
    rw [Nat.sub_add_cancel h1, hfin.cast_ncard_eq]
  obtain ⟨r', h1, -, h2, h3, h4⟩ := MoT.Pf.S27_F1.bigJump_eq hx hε htot n
  refine ⟨n, h1.trans ?_⟩
  have key : ∀ a b : ℝ≥0, a < b → 0 < b → ε < jump x b →
      (MoT.Pf.S27_F1.big ε a x).encard < (MoT.Pf.S27_F1.big ε b x).encard := fun a b hab hb hbj =>
    (MoT.Pf.S27_F1.finite_big hx hε a).encard_lt_encard (MoT.Pf.S27_F1.big_ssubset hab hb hbj)
  rcases lt_trichotomy r' r with h | h | h
  · have := key r' r h hr hj
    rw [h4, hn] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := key r r' h h2 h3
    rw [h4, hn] at this
    exact absurd this (lt_irrefl _)

/-! ## The theorems -/

theorem f7_fixed_time (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ ω ∂P, (∀ s, contour (path X ω) s = contour (path X ω) t → s = t) ∧
      ∀ y : ℝ, 0 ≤ y → contour (path X ω) t ≠ linePt (path X ω) y := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  filter_upwards [he, ae_fix hp hY hm t ht, ae_isGoodPath hp one_pos hY] with ω h h1 hg
  rw [h]
  exact only_time hg ht h1

theorem f7_roots (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), r ≠ circleTime (path X ω) r 0 ∧
      {s | contour (path X ω) s = contour (path X ω) r} = {r, circleTime (path X ω) r 0} := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  obtain ⟨𝓕, h𝓕⟩ := exists_filt hY hm
  have hε : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  have H : ∀ m n : ℕ, ∀ᵐ ω ∂P, ∃ σ, Passage (path Y ω) (MoT.Sec27.bigJump (path Y ω) (1 / (m + 1)) n) σ
      (Function.leftLim (path Y ω) (MoT.Sec27.bigJump (path Y ω) (1 / (m + 1)) n)) := by
    intro m n
    obtain ⟨hj, τ, hτ, hτe⟩ := MoT.Pf.S27_F1.f1_bigJump_stopping hp hY h𝓕 _ (hε m) n
    obtain ⟨g, hgm, hge⟩ := exists_leftValue h𝓕.adapted τ hτ
    have hlt : ∀ᵐ ω ∂P, g ω < path Y ω (τ ω) := by
      filter_upwards [hj, hτe, hY.cadlag] with ω h1 h2 h3
      rw [hge ω h3, h2]
      have h4 : 0 < jump (path Y ω) (MoT.Sec27.bigJump (path Y ω) (1 / (m + 1)) n) := (hε m).trans h1.2
      exact sub_pos.1 h4
    filter_upwards [ae_passage hp hY h𝓕 τ hτ g hgm hlt, hτe, hY.cadlag] with ω h1 h2 h3
    rwa [hge ω h3, h2] at h1
  have htot : ∀ m : ℕ, ∀ᵐ ω ∂P, IsCadlag (path Y ω) ∧ MoT.Pf.S27_F1.total (1 / (m + 1)) (path Y ω) = ⊤ :=
    fun m => MoT.Pf.S27_F1.ae_total hp hY (hε m)
  filter_upwards [he, ae_all_iff.2 fun m => ae_all_iff.2 (H m), ae_all_iff.2 htot, ae_isGoodPath hp one_pos hY]
    with ω h H htot hg r hr
  rw [h] at hr ⊢
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (show 0 < jump (path Y ω) r from hr)
  obtain ⟨n, hn⟩ := exists_bigJump_eq hg.cadlag (hε m) (htot m).2 (jump_pos_time hr) hm'
  obtain ⟨σ, hσ⟩ := H m n
  rw [hn] at hσ
  exact root_of_passage hg hr hσ

theorem f7_circle_points (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump (path X ω) r)),
      (∀ s, contour (path X ω) s = circlePt (path X ω) r h → s = circleTime (path X ω) r h) ∧
        ∀ y : ℝ, 0 ≤ y → circlePt (path X ω) r h ≠ linePt (path X ω) y := by
  filter_upwards [ae_isGoodPath hp one_pos hX] with ω hg r hr
  exact circle_points hg hr

theorem f7_line_point (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (y : ℝ) (hy : 0 < y) :
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = linePt (path X ω) y → s = lineTime (path X ω) y := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  obtain ⟨𝓕, h𝓕⟩ := exists_filt hY hm
  have hlt : ∀ᵐ ω ∂P, -y < path Y ω 0 := by
    filter_upwards [hY.zero] with ω h0
    show -y < Y 0 ω
    rw [h0]
    linarith
  filter_upwards [he, ae_passage hp hY h𝓕 (fun _ => 0) (isStoppingTime_const 𝓕 0) (fun _ => -y) measurable_const hlt,
    ae_isGoodPath hp one_pos hY] with ω h h1 hg
  obtain ⟨σ, hσ⟩ := h1
  rw [h]
  exact line_of_passage hg hy hσ

/-- The law of the path, as a measure on all functions. -/
lemma ae_law_reg (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    ∀ᵐ f ∂(P.map (path X)), 0 < t → Reg f t := by
  have hpm : Measurable (path X) := Measurable.of_eval hm
  have hs : MeasurableSet {f : ℝ≥0 → ℝ | 0 < t → Reg f t} := by
    by_cases ht : 0 < t
    · simp only [ht, forall_const]
      exact measurableSet_reg.preimage (measurable_id.prodMk measurable_const)
    · simp only [ht, false_imp_iff]
      exact MeasurableSet.univ
  rw [ae_map_iff hpm.aemeasurable hs]
  by_cases ht : 0 < t
  · filter_upwards [ae_fix hp hX hm t ht, ae_isGoodPath hp one_pos hX] with ω h1 hg _
    exact (reg_iff_fix hg ht).2 h1
  · exact Eventually.of_forall fun _ h => absurd h ht

lemma measurableSet_reg' : MeasurableSet {q : (ℝ≥0 → ℝ) × ℝ≥0 | 0 < q.2 → Reg q.1 q.2} := by
  have e : {q : (ℝ≥0 → ℝ) × ℝ≥0 | 0 < q.2 → Reg q.1 q.2} = {q | 0 < q.2}ᶜ ∪ {q | Reg q.1 q.2} := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  rw [e]
  exact (measurableSet_lt measurable_const measurable_snd).compl.union measurableSet_reg

lemma ae_fix_independent (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hm : ∀ t, Measurable (X t))
    (C : Ω → ℝ≥0) (hC : Measurable C) (hind : IndepFun (path X) C P) :
    ∀ᵐ ω ∂P, 0 < C ω → Fix (path X ω) (C ω) := by
  have hpm : Measurable (path X) := Measurable.of_eval hm
  have h1 : ∀ᵐ q ∂((P.map (path X)).prod (P.map C)), 0 < q.2 → Reg q.1 q.2 := by
    refine (Measure.ae_prod_iff_ae_ae measurableSet_reg').2 ?_
    refine (Measure.ae_ae_comm measurableSet_reg').2 ?_
    exact Eventually.of_forall fun t => ae_law_reg hp hX hm t
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hpm.aemeasurable hC.aemeasurable).1 hind] at h1
  have h2 := ae_of_ae_map (hpm.prodMk hC).aemeasurable h1
  filter_upwards [h2, ae_isGoodPath hp one_pos hX] with ω h hg hpos
  exact (reg_iff_fix hg hpos).1 (h hpos)

theorem f7_independent_times (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (C : ℕ → Ω → ℝ≥0)
    (hC : ∀ n, Measurable (C n)) (hind : IndepFun (path X) (fun ω n => C n ω) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < C n ω → ∀ s, contour (path X ω) s = contour (path X ω) (C n ω) → s = C n ω := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  have hind' : ∀ n, IndepFun (path Y) (C n) P := fun n =>
    (hind.comp measurable_id (measurable_pi_apply n)).congr he (EventuallyEq.refl _ _)
  filter_upwards [he, ae_all_iff.2 fun n => ae_fix_independent hp hY hm (C n) (hC n) (hind' n),
    ae_isGoodPath hp one_pos hY] with ω h h1 hg n hn
  rw [h]
  exact (only_time hg hn (h1 n hn)).1

theorem f7_line_times_null (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, leb {t | ∃ y : ℝ, 0 ≤ y ∧ contour (path X ω) t = linePt (path X ω) y} = 0 := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  have hpm : Measurable (path Y) := Measurable.of_eval hm
  have : SFinite leb := by unfold leb; infer_instance
  have hleb0 : leb {(0 : ℝ≥0)} = 0 := by
    rw [leb, Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
    refine measure_mono_null (t := {(0 : ℝ)}) (fun r hr => ?_) Real.volume_singleton
    have h1 : r.toNNReal = 0 := hr.1
    exact le_antisymm (Real.toNNReal_eq_zero.1 h1) hr.2
  have h1 : ∀ᵐ q ∂((P.map (path Y)).prod leb), 0 < q.2 → Reg q.1 q.2 := by
    refine (Measure.ae_prod_iff_ae_ae measurableSet_reg').2 ?_
    refine (Measure.ae_ae_comm measurableSet_reg').2 ?_
    exact Eventually.of_forall fun t => ae_law_reg hp hY hm t
  have h2 := ae_of_ae_map hpm.aemeasurable (Measure.ae_ae_of_ae_prod h1)
  filter_upwards [he, h2, ae_isGoodPath hp one_pos hY] with ω h h2 hg
  rw [h]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2, measure_eq_zero_iff_ae_notMem.1 hleb0] with t ht ht0
  rintro ⟨y, hy, hc⟩
  have hpos : 0 < t := pos_iff_ne_zero.2 ht0
  exact (only_time hg hpos ((reg_iff_fix hg hpos).1 (ht hpos))).2 y hy hc

theorem f7_independent_times_off_line (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (C : ℕ → Ω → ℝ≥0)
    (hC : ∀ n, Measurable (C n)) (hind : IndepFun (path X) (fun ω n => C n ω) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < C n ω → ∀ y : ℝ, 0 ≤ y → contour (path X ω) (C n ω) ≠ linePt (path X ω) y := by
  obtain ⟨Y, hm, hY, he⟩ := exists_measurable_version hX
  have hind' : ∀ n, IndepFun (path Y) (C n) P := fun n =>
    (hind.comp measurable_id (measurable_pi_apply n)).congr he (EventuallyEq.refl _ _)
  filter_upwards [he, ae_all_iff.2 fun n => ae_fix_independent hp hY hm (C n) (hC n) (hind' n),
    ae_isGoodPath hp one_pos hY] with ω h h1 hg n hn
  rw [h]
  exact (only_time hg hn (h1 n hn)).2

end MoT.Pf.S27_F7
