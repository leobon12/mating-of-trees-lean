import MoT.LevDrift
import MoT.Pf.S04_L2i

/-!
# 4.L2 at drift zero, the decomposition of the norm of three Brownian motions at its last visit of a level

The path before the last visit of `b`, read backwards, is a Brownian motion from `b` stopped on hitting zero, the path
after it is a fresh copy of the norm shifted by `b`, and the two are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.Pf.S04_L2

/-! ## The paths -/

def preP (x : Path) (l : ℝ≥0) : Path := x.comp ⟨fun u => l - u, continuous_const.sub continuous_id⟩

def postP (b : ℝ) (x : Path) (l : ℝ≥0) : Path :=
  ⟨fun u => x (l + u) - b, (x.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

def stopP (y : Path) : Path := y.comp ⟨fun u => min u (hitZero y), continuous_id.min continuous_const⟩

def PhiL (b : ℝ) (x : Path) : (ℝ≥0 × Path) × Path :=
  ((lastVisit x b, preP x (lastVisit x b)), postP b x (lastVisit x b))

def SmP (y : Path) : ℝ≥0 × Path := (hitZero y, stopP y)

lemma meas_preP : Measurable fun q : Path × ℝ≥0 => preP q.1 q.2 :=
  meas_path fun u => meas_ev2.comp (f := fun q : Path × ℝ≥0 => (q.2 - u, q.1))
    ((measurable_snd.sub_const u).prodMk measurable_fst)

lemma meas_postP (b : ℝ) : Measurable fun q : Path × ℝ≥0 => postP b q.1 q.2 :=
  meas_path fun u => (meas_ev2.comp (f := fun q : Path × ℝ≥0 => (q.2 + u, q.1))
    ((measurable_snd.add_const u).prodMk measurable_fst)).sub_const b

lemma meas_SmP : Measurable SmP := by
  refine meas_hitZero.prodMk (meas_path fun u => ?_)
  exact meas_ev2.comp (f := fun y : Path => (min u (hitZero y), y))
    ((measurable_const.min meas_hitZero).prodMk measurable_id)

/-! ## The level is visited a last time -/

def Good (b : ℝ) (x : Path) : Prop := {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}

lemma meas_good (b : ℝ) : MeasurableSet {x : Path | Good b x} := by
  have e : {x : Path | Good b x} = ({x : Path | x 0 = b} ∪ hits b 0) ∩ ⋃ n : ℕ, (hits b n)ᶜ := by
    ext x
    simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion, mem_compl_iff]
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨t, ht⟩
        rcases eq_or_ne t 0 with h | h
        · exact Or.inl (h ▸ ht)
        · exact Or.inr ⟨t, pos_iff_ne_zero.2 h, ht⟩
      · rintro (h | ⟨t, _, ht⟩)
        exacts [⟨0, h⟩, ⟨t, ht⟩]
    · constructor
      · rintro ⟨M, hM⟩
        obtain ⟨n, hn⟩ := exists_nat_ge M
        exact ⟨n, fun ⟨u, hu, eu⟩ => (not_lt.2 ((hM eu).trans hn)) hu⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, fun t ht => not_lt.1 fun h => hn ⟨t, h, ht⟩⟩
  rw [e]
  exact ((measurableSet_eq_fun (meas_ev 0) measurable_const).union (meas_hits b 0)).inter
    (MeasurableSet.iUnion fun n : ℕ => (meas_hits b n).compl)

lemma aemeas_Phi (b : ℝ) (μ : Measure Path) (h : ∀ᵐ x ∂μ, Good b x) : AEMeasurable (PhiL b) μ := by
  have hL : NullMeasurable (fun x : Path => lastVisit x b) μ := by
    refine measurable_of_Ioi (δ := NullMeasurableSpace Path μ) fun s => ?_
    have e : ((fun x : Path => lastVisit x b) ⁻¹' Ioi s : Set Path) =ᵐ[μ] hits b s := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [h] with x hx
      rw [mem_preimage, mem_Ioi, mem_hits_iff hx.1 hx.2]
    exact (meas_hits b s).nullMeasurableSet.congr e.symm
  have hL' : AEMeasurable (fun x : Path => lastVisit x b) μ := hL.aemeasurable
  have h1 : AEMeasurable (fun x : Path => (x, lastVisit x b)) μ := aemeasurable_id.prodMk hL'
  exact (hL'.prodMk (meas_preP.comp_aemeasurable h1)).prodMk ((meas_postP b).comp_aemeasurable h1)

/-! ## Finitely many values determine the law -/

def Pj {m n : ℕ} (t : Fin m → ℝ≥0) (s : Fin n → ℝ≥0) (z : (ℝ≥0 × Path) × Path) : ℝ≥0 × (Fin m → ℝ) × (Fin n → ℝ) :=
  (z.1.1, fun i => z.1.2 (t i), fun j => z.2 (s j))

lemma meas_Pj {m n : ℕ} (t : Fin m → ℝ≥0) (s : Fin n → ℝ≥0) : Measurable (Pj t s) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun _ => (meas_ev _).comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun _ => (meas_ev _).comp measurable_snd))

lemma ext_marg {μ ν : Measure ((ℝ≥0 × Path) × Path)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (m n : ℕ) (t : Fin m → ℝ≥0) (s : Fin n → ℝ≥0), StrictMono t → (∀ i, 0 < t i) → StrictMono s →
      (∀ j, 0 < s j) → μ.map (Pj t s) = ν.map (Pj t s)) : μ = ν := by
  classical
  set Q := {t : ℝ≥0 // 0 < t} with hQ
  set X : (ℝ≥0 × Path) × Path → (Unit ⊕ Q ⊕ Q) → ℝ := fun z =>
    Sum.elim (fun _ => (z.1.1 : ℝ)) (Sum.elim (fun q => z.1.2 q.1) (fun q => z.2 q.1)) with hX
  have hXm : Measurable X := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with _ | q | q
    · exact measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)
    · exact (meas_ev _).comp (measurable_snd.comp measurable_fst)
    · exact (meas_ev _).comp measurable_snd
  have hle : (inferInstance : MeasurableSpace ((ℝ≥0 × Path) × Path)) ≤ MeasurableSpace.comap X MeasurableSpace.pi := by
    have key : @Measurable _ _ (MeasurableSpace.comap X MeasurableSpace.pi) _
        (id : (ℝ≥0 × Path) × Path → (ℝ≥0 × Path) × Path) := by
      letI : MeasurableSpace ((ℝ≥0 × Path) × Path) := MeasurableSpace.comap X MeasurableSpace.pi
      have hc : ∀ i, Measurable fun z : (ℝ≥0 × Path) × Path => X z i := fun i =>
        (measurable_pi_apply i).comp (comap_measurable X)
      have hpath : ∀ (f : (ℝ≥0 × Path) × Path → Path), (∀ t : Q, Measurable fun z => f z t.1) → Measurable f := by
        intro f hf
        refine meas_path fun t => ?_
        rcases eq_or_ne t 0 with ht | ht
        · subst ht
          have hpos : ∀ n : ℕ, (0:ℝ≥0) < ((n:ℝ≥0) + 1)⁻¹ := fun n => by positivity
          refine measurable_of_tendsto_metrizable (fun n : ℕ => hf ⟨_, hpos n⟩)
            (tendsto_pi_nhds.2 fun z => ((f z).continuous.tendsto 0).comp ?_)
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
          simpa only [one_div] using this
        · exact hf ⟨t, pos_iff_ne_zero.2 ht⟩
      have h1 : Measurable fun z : (ℝ≥0 × Path) × Path => z.1.1 := by
        have := (hc (Sum.inl ())).real_toNNReal
        simpa only [hX, Sum.elim_inl, Real.toNNReal_coe] using this
      have h2 : Measurable fun z : (ℝ≥0 × Path) × Path => z.1.2 :=
        hpath _ fun t => hc (Sum.inr (Sum.inl t))
      have h3 : Measurable fun z : (ℝ≥0 × Path) × Path => z.2 :=
        hpath _ fun t => hc (Sum.inr (Sum.inr t))
      exact (h1.prodMk h2).prodMk h3
    intro u hu
    exact key hu
  have hmap : μ.map X = ν.map X := by
    refine IsProjectiveLimit.unique (P := fun J : Finset (Unit ⊕ Q ⊕ Q) => (μ.map X).map J.restrict)
      (fun J => rfl) (fun J => ?_)
    show (ν.map X).map J.restrict = (μ.map X).map J.restrict
    have hJm : Measurable (J.restrict : ((Unit ⊕ Q ⊕ Q) → ℝ) → _) := Finset.measurable_restrict J
    rw [Measure.map_map hJm hXm, Measure.map_map hJm hXm]
    set P : Finset ℝ≥0 := J.toRight.toLeft.map (Function.Embedding.subtype _) with hP
    set S : Finset ℝ≥0 := J.toRight.toRight.map (Function.Embedding.subtype _) with hS
    set t : Fin P.card → ℝ≥0 := fun i => P.orderEmbOfFin rfl i with ht
    set s : Fin S.card → ℝ≥0 := fun i => S.orderEmbOfFin rfl i with hs
    have htpos : ∀ i, 0 < t i := fun i => by
      have : t i ∈ P := P.orderEmbOfFin_mem rfl i
      obtain ⟨q, _, hq⟩ := Finset.mem_map.1 this
      rw [← hq]
      exact q.2
    have hspos : ∀ i, 0 < s i := fun i => by
      have : s i ∈ S := S.orderEmbOfFin_mem rfl i
      obtain ⟨q, _, hq⟩ := Finset.mem_map.1 this
      rw [← hq]
      exact q.2
    have key := h _ _ t s (P.orderEmbOfFin rfl).strictMono htpos (S.orderEmbOfFin rfl).strictMono hspos
    set H : ℝ≥0 × (Fin P.card → ℝ) × (Fin S.card → ℝ) → (J → ℝ) := fun e j =>
      Sum.elim (fun _ => (e.1 : ℝ)) (Sum.elim (fun q => ∑ i, if t i = q.1 then e.2.1 i else 0)
        (fun q => ∑ i, if s i = q.1 then e.2.2 i else 0)) j.1 with hH
    have hHm : Measurable H := by
      refine measurable_pi_iff.2 fun j => ?_
      obtain ⟨j, hj⟩ := j
      simp only [hH]
      rcases j with _ | q | q
      · exact measurable_coe_nnreal_real.comp measurable_fst
      · show Measurable fun e : ℝ≥0 × (Fin P.card → ℝ) × (Fin S.card → ℝ) => ∑ i, if t i = q.1 then e.2.1 i else 0
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : t i = q.1
        · simp only [hi, if_true]
          exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
        · simp only [hi, if_false]
          exact measurable_const
      · show Measurable fun e : ℝ≥0 × (Fin P.card → ℝ) × (Fin S.card → ℝ) => ∑ i, if s i = q.1 then e.2.2 i else 0
        refine Finset.measurable_sum _ fun i _ => ?_
        by_cases hi : s i = q.1
        · simp only [hi, if_true]
          exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
        · simp only [hi, if_false]
          exact measurable_const
    have hpick : ∀ {N : ℕ} (r : Fin N → ℝ≥0), Function.Injective r → ∀ (v : ℝ≥0 → ℝ) (a : ℝ≥0), (∃ i, r i = a) →
        ∑ i, (if r i = a then v (r i) else 0) = v a := by
      intro N r hr v a ⟨i, hi⟩
      rw [Finset.sum_eq_single i]
      · rw [if_pos hi, hi]
      · exact fun j _ hj => if_neg fun e => hj (hr (e.trans hi.symm))
      · exact fun h => absurd (Finset.mem_univ i) h
    have hfac : J.restrict ∘ X = H ∘ Pj t s := by
      funext z
      funext j
      obtain ⟨j, hj⟩ := j
      simp only [Function.comp_apply, Finset.restrict, hH, Pj, hX]
      rcases j with _ | q | q
      · rfl
      · have hmem : q.1 ∈ P := Finset.mem_map.2 ⟨q, Finset.mem_toLeft.2 (Finset.mem_toRight.2 hj), rfl⟩
        have hex : ∃ i, t i = q.1 := by
          have : q.1 ∈ Set.range (P.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hmem
          exact this
        simp only [Sum.elim_inr, Sum.elim_inl]
        exact (hpick t (P.orderEmbOfFin rfl).injective (fun u => z.1.2 u) q.1 hex).symm
      · have hmem : q.1 ∈ S := Finset.mem_map.2 ⟨q, Finset.mem_toRight.2 (Finset.mem_toRight.2 hj), rfl⟩
        have hex : ∃ i, s i = q.1 := by
          have : q.1 ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hmem
          exact this
        simp only [Sum.elim_inr]
        exact (hpick s (S.orderEmbOfFin rfl).injective (fun u => z.2 u) q.1 hex).symm
    rw [hfac, ← Measure.map_map hHm (meas_Pj t s), ← Measure.map_map hHm (meas_Pj t s), key]
  refine Measure.ext fun A hA => ?_
  obtain ⟨u, hu, rfl⟩ := hle A hA
  rw [← Measure.map_apply hXm hu, ← Measure.map_apply hXm hu, hmap]

/-! ## Test functions supported away from the earlier times -/

lemma restrict_eq_of_supported {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {α β : Measure E} [IsFiniteMeasure α] [IsFiniteMeasure β] {τ : E → ℝ≥0}
    (hτ : Continuous τ) (M : ℝ≥0)
    (h : ∀ (ε T : ℝ≥0), 0 < ε → ∀ F : E → ℝ≥0∞, Continuous F → (∀ z, F z ≤ 1) →
      (∀ z, F z ≠ 0 → M + ε < τ z ∧ τ z < T) → ∫⁻ z, F z ∂α = ∫⁻ z, F z ∂β) :
    α.restrict (τ ⁻¹' Ioi M) = β.restrict (τ ⁻¹' Ioi M) := by
  have hS : MeasurableSet (τ ⁻¹' Ioi M) := measurableSet_Ioi.preimage hτ.measurable
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  set C : ℝ≥0 := nndist f 0 + 1 with hC
  have hC0 : C ≠ 0 := by positivity
  have hfC : ∀ z, f z / C ≤ 1 := by
    intro z
    refine div_le_one_of_le₀ ?_ zero_le
    have h1 : nndist (f z) (0:ℝ≥0) ≤ nndist f 0 := BoundedContinuousFunction.nndist_coe_le_nndist (f := f) (g := 0) z
    rw [NNReal.nndist_zero_eq_val'] at h1
    exact h1.trans le_self_add
  set χ : ℕ → ℝ≥0 → ℝ≥0 := fun j l =>
    min 1 ((j:ℝ≥0) * (l - (M + ((j:ℝ≥0) + 1)⁻¹))) * min 1 ((j:ℝ≥0) * ((j:ℝ≥0) + 1 - l)) with hχ
  set F : ℕ → E → ℝ≥0∞ := fun j z => ((f z / C * χ j (τ z) : ℝ≥0) : ℝ≥0∞) with hF
  have hFc : ∀ j, Continuous (F j) := by
    intro j
    refine ENNReal.continuous_coe.comp ((f.continuous.div_const C).mul ?_)
    exact (continuous_const.min (continuous_const.mul (hτ.sub continuous_const))).mul
      (continuous_const.min (continuous_const.mul (continuous_const.sub hτ)))
  have hF1 : ∀ j z, F j z ≤ 1 := by
    intro j z
    rw [hF]
    exact ENNReal.coe_le_one_iff.2 (mul_le_one₀ (hfC z) zero_le (mul_le_one₀ (min_le_left _ _) zero_le (min_le_left _ _)))
  have heq : ∀ j, ∫⁻ z, F j z ∂α = ∫⁻ z, F j z ∂β := by
    intro j
    refine h (((j:ℝ≥0) + 1)⁻¹) ((j:ℝ≥0) + 1) (by positivity) (F j) (hFc j) (hF1 j) fun z hz => ?_
    have hχ0 : χ j (τ z) ≠ 0 := fun h0 => hz (by simp [hF, h0])
    rw [hχ] at hχ0
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hχ0
    constructor
    · refine tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 fun h0 => h1 ?_)
      simp [h0]
    · refine tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 fun h0 => h2 ?_)
      simp [h0]
  have hlim : ∀ z, Tendsto (fun j => F j z) atTop
      (𝓝 ((τ ⁻¹' Ioi M).indicator (fun z => ((f z / C : ℝ≥0) : ℝ≥0∞)) z)) := by
    intro z
    by_cases hz : M < τ z
    swap
    · rw [indicator_of_notMem (s := τ ⁻¹' Ioi M) hz]
      refine tendsto_const_nhds.congr fun j => ?_
      have h0 : τ z - (M + ((j:ℝ≥0) + 1)⁻¹) = 0 := tsub_eq_zero_of_le ((not_lt.1 hz).trans le_self_add)
      have h1 : χ j (τ z) = 0 := by
        simp only [hχ, h0, mul_zero, min_eq_right (zero_le : (0:ℝ≥0) ≤ 1), zero_mul]
      simp only [hF, h1, mul_zero, ENNReal.coe_zero]
    rw [indicator_of_mem (s := τ ⁻¹' Ioi M) hz]
    have hev : ∀ᶠ j : ℕ in atTop, F j z = ((f z / C : ℝ≥0) : ℝ≥0∞) := by
      have hinv : Tendsto (fun j : ℕ => ((j:ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
        simpa only [one_div] using this
      set D := τ z - M with hD
      have hD0 : 0 < D := tsub_pos_of_lt hz
      have h1 : ∀ᶠ j : ℕ in atTop, ((j:ℝ≥0) + 1)⁻¹ < D / 2 := hinv.eventually_lt_const (half_pos hD0)
      have h2 : ∀ᶠ j : ℕ in atTop, (D / 2)⁻¹ ≤ (j:ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      have h3 : ∀ᶠ j : ℕ in atTop, τ z ≤ (j:ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      have h4 : ∀ᶠ j : ℕ in atTop, (1:ℝ≥0) ≤ (j:ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      filter_upwards [h1, h2, h3, h4] with j h1 h2 h3 h4
      have e1 : (1:ℝ≥0) ≤ (j:ℝ≥0) * (τ z - (M + ((j:ℝ≥0) + 1)⁻¹)) := by
        have h5 : D / 2 ≤ τ z - (M + ((j:ℝ≥0) + 1)⁻¹) := by
          rw [← tsub_tsub, ← hD]
          refine le_tsub_of_add_le_right ?_
          calc D / 2 + ((j:ℝ≥0) + 1)⁻¹ ≤ D / 2 + D / 2 := by gcongr
            _ = D := add_halves D
        calc (1:ℝ≥0) = (D / 2)⁻¹ * (D / 2) := (inv_mul_cancel₀ (half_pos hD0).ne').symm
          _ ≤ (j:ℝ≥0) * (τ z - (M + ((j:ℝ≥0) + 1)⁻¹)) := mul_le_mul' h2 h5
      have e2 : (1:ℝ≥0) ≤ (j:ℝ≥0) * ((j:ℝ≥0) + 1 - τ z) := by
        have h5 : (1:ℝ≥0) ≤ (j:ℝ≥0) + 1 - τ z := by
          refine le_tsub_of_add_le_left ?_
          gcongr
        calc (1:ℝ≥0) = 1 * 1 := (one_mul 1).symm
          _ ≤ (j:ℝ≥0) * ((j:ℝ≥0) + 1 - τ z) := mul_le_mul' h4 h5
      have h5 : χ j (τ z) = 1 := by
        simp only [hχ, min_eq_left e1, min_eq_left e2, mul_one]
      simp only [hF, h5, mul_one]
    exact tendsto_const_nhds.congr' (hev.mono fun j h => h.symm)
  have hmain : ∫⁻ z, ((f z / C : ℝ≥0) : ℝ≥0∞) ∂α.restrict (τ ⁻¹' Ioi M)
      = ∫⁻ z, ((f z / C : ℝ≥0) : ℝ≥0∞) ∂β.restrict (τ ⁻¹' Ioi M) := by
    have hT : ∀ γ : Measure E, IsFiniteMeasure γ → Tendsto (fun j => ∫⁻ z, F j z ∂γ) atTop
        (𝓝 (∫⁻ z, ((f z / C : ℝ≥0) : ℝ≥0∞) ∂γ.restrict (τ ⁻¹' Ioi M))) := by
      intro γ _
      rw [← lintegral_indicator hS]
      exact tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun j => (hFc j).measurable)
        (fun j => Eventually.of_forall (hF1 j)) (by simp) (Eventually.of_forall hlim)
    exact tendsto_nhds_unique (hT α inferInstance) ((hT β inferInstance).congr fun j => (heq j).symm)
  have hback : ∀ z, (f z : ℝ≥0∞) = (C:ℝ≥0∞) * ((f z / C : ℝ≥0) : ℝ≥0∞) := fun z => by
    rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hC0]
  simp only [hback]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top, hmain]

/-! ## The two laws agree -/

/-- The laws of the three pieces have the same test integrals for times before the last visit. -/
theorem law_one {b : ℝ} (hb : 0 < b) :
    (W3.map (rpath 0)).map (PhiL b) = ((wiener.map (shiftp b)).map SmP).prod (W3.map (rpath 0)) := by
  have hgood : ∀ᵐ x ∂W3.map (rpath 0), Good b x :=
    (ae_map_iff (meas_rpath 0).aemeasurable (meas_good b)).2 (ae_visits hb)
  have hPhi := aemeas_Phi b _ hgood
  have hPhi' : AEMeasurable (fun ω => PhiL b (rpath 0 ω)) W3 := hPhi.comp_measurable (meas_rpath 0)
  set Z2 : Path × Om → (ℝ≥0 × Path) × Path := fun q => (SmP (shiftp b q.1), rpath 0 q.2) with hZ2
  have hZ2m : Measurable Z2 :=
    (meas_SmP.comp ((meas_shiftp b).comp measurable_fst)).prodMk ((meas_rpath 0).comp measurable_snd)
  have eμ : (W3.map (rpath 0)).map (PhiL b) = W3.map (fun ω => PhiL b (rpath 0 ω)) :=
    AEMeasurable.map_map_of_aemeasurable hPhi (meas_rpath 0).aemeasurable
  have eν : ((wiener.map (shiftp b)).map SmP).prod (W3.map (rpath 0)) = (wiener.prod W3).map Z2 := by
    rw [Measure.map_map meas_SmP (meas_shiftp b),
      Measure.map_prod_map _ _ (meas_SmP.comp (meas_shiftp b)) (meas_rpath 0)]
    rfl
  rw [eμ, eν]
  set μ := W3.map (fun ω => PhiL b (rpath 0 ω)) with hμ
  set ν := (wiener.prod W3).map Z2 with hν
  have : IsProbabilityMeasure ν := by
    have := Measure.isFiniteMeasure_map (wiener.prod W3) Z2
    exact ⟨by rw [hν, Measure.map_apply hZ2m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  -- after the lifetime the path before it vanishes
  set V : Set ((ℝ≥0 × Path) × Path) := {z | 0 < z.1.1 ∧ ∀ u, z.1.1 ≤ u → z.1.2 u = 0} with hV
  have hVm : MeasurableSet V := by
    set D : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hD
    have e : V = {z | 0 < z.1.1} ∩ ⋂ q : ℕ, {z | z.1.2 (z.1.1 + D q) = 0} := by
      ext z
      simp only [hV, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_right fun _ => ⟨fun h q => h _ le_self_add, fun h u hu => ?_⟩
      have hz : ∀ v : ℝ≥0, z.1.2 (z.1.1 + v) = 0 := by
        have : (fun v => z.1.2 (z.1.1 + v)) = fun _ => (0:ℝ) :=
          (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
            (z.1.2.continuous.comp (continuous_const.add continuous_id)) continuous_const (funext h)
        exact fun v => congrFun this v
      have := hz (u - z.1.1)
      rwa [add_tsub_cancel_of_le hu] at this
    rw [e]
    refine (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      (MeasurableSet.iInter fun q => ?_)
    exact measurableSet_eq_fun (meas_ev2.comp (f := fun z : (ℝ≥0 × Path) × Path => (z.1.1 + D q, z.1.2))
      (((measurable_fst.comp measurable_fst).add_const _).prodMk (measurable_snd.comp measurable_fst)))
      measurable_const
  have hVμ : ∀ᵐ z ∂μ, z ∈ V := by
    refine (ae_map_iff hPhi' hVm).2 ?_
    filter_upwards [ae_visits hb, W_zero_ae] with ω hv h0
    have h00 : rpath 0 ω 0 = 0 := by simp [h0]
    refine ⟨lastVisit_pos hb h00 hv.1 hv.2, fun u hu => ?_⟩
    show rpath 0 ω (lastVisit (rpath 0 ω) b - u) = 0
    have hu' : lastVisit (rpath 0 ω) b ≤ u := hu
    rw [tsub_eq_zero_of_le hu', h00]
  have hVν : ∀ᵐ z ∂ν, z ∈ V := by
    refine (ae_map_iff hZ2m.aemeasurable hVm).2 ?_
    have h1 : ∀ᵐ ω ∂wiener, 0 < hitZero (shiftp b ω) ∧ shiftp b ω (hitZero (shiftp b ω)) = 0 := by
      filter_upwards [ae_hits_zero hb, zero_ae] with ω hne h0
      have hcl : IsClosed {t | shiftp b ω t = 0} := isClosed_eq (shiftp b ω).continuous continuous_const
      have hm : shiftp b ω (hitZero (shiftp b ω)) = 0 := hcl.csInf_mem hne (OrderBot.bddBelow _)
      refine ⟨pos_iff_ne_zero.2 fun h => hb.ne' ?_, hm⟩
      rw [h, shiftp_apply, h0, add_zero] at hm
      exact hm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq
    refine ⟨hq.1, fun u hu => ?_⟩
    show shiftp b q.1 (min u (hitZero (shiftp b q.1))) = 0
    rw [min_eq_right (show hitZero (shiftp b q.1) ≤ u from hu)]
    exact hq.2
  refine ext_marg fun m n t s ht ht0 hs hs0 => ?_
  have : IsFiniteMeasure (μ.map (Pj t s)) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν.map (Pj t s)) := Measure.isFiniteMeasure_map _ _
  -- the cells between consecutive times
  have hdel : ∀ δ : ℝ≥0, 0 < δ → (∀ i, δ < t i) →
      (μ.map (Pj t s)).restrict (Prod.fst ⁻¹' Ioi δ) = (ν.map (Pj t s)).restrict (Prod.fst ⁻¹' Ioi δ) := by
    intro δ hδ hδt
    set C : Fin (m + 1) → Set ℝ≥0 := fun k =>
      {l | δ < l ∧ (∀ i : Fin m, (i:ℕ) < k → t i < l) ∧ (∀ i : Fin m, (k:ℕ) ≤ i → l ≤ t i)} with hC
    have hCm : ∀ k, MeasurableSet (C k) := by
      intro k
      have e : C k = Ioi δ ∩ ((⋂ i : Fin m, ⋂ _ : (i:ℕ) < k, Ioi (t i))
          ∩ ⋂ i : Fin m, ⋂ _ : (k:ℕ) ≤ i, Iic (t i)) := by
        ext l
        simp only [hC, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_iInter, mem_Iic]
      rw [e]
      exact measurableSet_Ioi.inter
        ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_Ioi).inter
          (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_Iic))
    have hcover : (⋃ k, C k) = Ioi δ := by
      ext l
      rw [mem_iUnion]
      refine ⟨fun ⟨k, hk⟩ => hk.1, fun hl => ?_⟩
      set c := (Finset.univ.filter fun i => t i < l).card with hc
      have hcm : c < m + 1 := by
        refine Nat.lt_succ_of_le ((Finset.card_le_univ _).trans ?_)
        simp
      have hiff : ∀ i : Fin m, (i:ℕ) < c ↔ t i < l := by
        intro i
        constructor
        · intro hi
          by_contra hn
          have hsub : (Finset.univ.filter fun i => t i < l) ⊆ Finset.Iio i := by
            intro j hj
            rw [Finset.mem_Iio]
            exact ht.lt_iff_lt.1 (lt_of_lt_of_le (Finset.mem_filter.1 hj).2 (not_lt.1 hn))
          have := Finset.card_le_card hsub
          rw [Fin.card_Iio] at this
          omega
        · intro hi
          have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun i => t i < l) := by
            intro j hj
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (ht.monotone (Finset.mem_Iic.1 hj)).trans_lt hi⟩
          have := Finset.card_le_card hsub
          rw [Fin.card_Iic] at this
          omega
      exact ⟨⟨c, hcm⟩, hl, fun i hi => (hiff i).1 hi, fun i hi => not_lt.1 fun h => not_lt.2 hi ((hiff i).2 h)⟩
    have hdisj : Pairwise (Function.onFun Disjoint C) := by
      intro k k' hkk
      rw [Function.onFun, Set.disjoint_left]
      intro l h1 h2
      refine hkk (Fin.ext ?_)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hi : (k:ℕ) < m := by omega
        exact lt_irrefl _ ((h2.2.1 ⟨k, hi⟩ h).trans_le (h1.2.2 ⟨k, hi⟩ le_rfl))
      · have hi : (k':ℕ) < m := by omega
        exact lt_irrefl _ ((h1.2.1 ⟨k', hi⟩ h).trans_le (h2.2.2 ⟨k', hi⟩ le_rfl))
    have hsum : ∀ γ : Measure (ℝ≥0 × (Fin m → ℝ) × (Fin n → ℝ)), γ.restrict (Prod.fst ⁻¹' Ioi δ)
        = Measure.sum fun k => γ.restrict (Prod.fst ⁻¹' C k) := by
      intro γ
      rw [← hcover, preimage_iUnion]
      exact Measure.restrict_iUnion (fun k k' h => (hdisj h).preimage _) fun k => (hCm k).preimage measurable_fst
    rw [hsum, hsum]
    refine congrArg _ (funext fun k => ?_)
    have hkm : (k:ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
    set τ : Fin ((k:ℕ) + 1) → ℝ≥0 := Fin.cons δ (fun i : Fin k => t (Fin.castLE hkm i)) with hτ
    have hτm : StrictMono τ := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      have e1 : τ i.succ = t (Fin.castLE hkm i) := by simp [hτ]
      rcases i with ⟨i, hi⟩
      rcases i with _ | i
      · have e0 : τ (Fin.castSucc ⟨0, hi⟩) = δ := rfl
        rw [e0, e1]
        exact hδt _
      · have e0 : τ (Fin.castSucc ⟨i + 1, hi⟩) = t (Fin.castLE hkm ⟨i, by omega⟩) := rfl
        rw [e0, e1]
        exact ht (Fin.lt_def.2 (by simp))
    have hτ0 : ∀ i, 0 < τ i := fun i =>
      lt_of_lt_of_le (show 0 < τ 0 from hδ) (hτm.monotone (Fin.zero_le i))
    obtain ⟨e, he, hesum⟩ := increments _ τ hτm hτ0
    set M : ℝ≥0 := ∑ i, e i with hM
    have hMτ : M = τ (Fin.last k) := by
      have : Finset.Iic (Fin.last (k:ℕ)) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [← hesum, this]
    have : IsFiniteMeasure (μ.map (Pj τ s)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (ν.map (Pj τ s)) := Measure.isFiniteMeasure_map _ _
    have hk : (μ.map (Pj τ s)).restrict (Prod.fst ⁻¹' Ioi M) = (ν.map (Pj τ s)).restrict (Prod.fst ⁻¹' Ioi M) := by
      refine restrict_eq_of_supported continuous_fst M fun ε T hε F hF hF1 hF0 => ?_
      have hFm : Measurable F := hF.measurable
      have hFj : Measurable fun z => F (Pj τ s z) := hFm.comp (meas_Pj _ _)
      have hL : ∫⁻ z, F z ∂μ.map (Pj τ s) = ∫⁻ ω, F (lastVisit (rpath 0 ω) b,
          fun i => rpath 0 ω (lastVisit (rpath 0 ω) b - ∑ j ∈ Finset.Iic i, e j),
          fun j => rpath 0 ω (lastVisit (rpath 0 ω) b + s j) - b) ∂W3 := by
        rw [lintegral_map hFm (meas_Pj _ _), hμ,
          lintegral_map' hFj.aemeasurable hPhi']
        refine lintegral_congr fun ω => ?_
        simp only [Pj, PhiL, hesum]
        rfl
      have hR : ∫⁻ z, F z ∂ν.map (Pj τ s)
          = ∫⁻ ω, Ha s F (hitZero (shiftp b ω)) (fun i => b + ω (∑ j ∈ Finset.Iic i, e j)) ∂wiener := by
        have hFP : Measurable fun q => F (Pj τ s (Z2 q)) := hFm.comp ((meas_Pj _ _).comp hZ2m)
        rw [lintegral_map hFm (meas_Pj _ _), hν, lintegral_map hFj hZ2m,
          lintegral_prod _ hFP.aemeasurable]
        refine lintegral_congr fun ω => ?_
        unfold Ha
        refine lintegral_congr fun ω' => ?_
        by_cases hin : M < hitZero (shiftp b ω)
        · have hmin : ∀ i, min (τ i) (hitZero (shiftp b ω)) = τ i := fun i =>
            min_eq_left ((hτm.monotone (Fin.le_last i)).trans (hMτ ▸ hin.le))
          have e1 : Pj τ s (Z2 (ω, ω')) = (hitZero (shiftp b ω), fun i => b + ω (∑ j ∈ Finset.Iic i, e j),
              fun j => ‖W ω' (s j)‖) := by
            refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
            · show shiftp b ω (min (τ i) (hitZero (shiftp b ω))) = _
              rw [hmin, shiftp_apply]
              show b + ω (τ i) = b + ω (∑ j ∈ Finset.Iic i, e j)
              rw [hesum]
            · show ‖(0:E3) + W ω' (s j)‖ = _
              rw [zero_add]
          rw [e1]
        · have h0 : ∀ x y, F (hitZero (shiftp b ω), x, y) = 0 := fun x y => by
            by_contra h
            exact hin (lt_of_le_of_lt le_self_add (hF0 _ h).1)
          rw [h0]
          exact h0 _ _
      rw [hL, hR]
      exact grid_limit e he hb s hs hs0 hε F hF hF1 hF0
    set H : ℝ≥0 × (Fin ((k:ℕ) + 1) → ℝ) × (Fin n → ℝ) → ℝ≥0 × (Fin m → ℝ) × (Fin n → ℝ) := fun q =>
      (q.1, fun i => if h : (i:ℕ) < k then q.2.1 (Fin.succ ⟨i, h⟩) else 0, q.2.2) with hH
    have hHm : Measurable H := by
      refine measurable_fst.prodMk ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_snd.comp measurable_snd))
      by_cases h : (i:ℕ) < k
      · simp only [h, dif_pos]
        exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
      · simp only [h, dif_neg, not_false_eq_true]
        exact measurable_const
    have hCM : C k ⊆ Ioi M := by
      intro l hl
      rw [mem_Ioi, hMτ]
      have hlast : ∀ (a : ℕ) (ha : a < (k:ℕ) + 1), τ ⟨a, ha⟩ < l := by
        intro a ha
        rcases a with _ | a
        · exact hl.1
        · have : (⟨a + 1, ha⟩ : Fin ((k:ℕ) + 1)) = Fin.succ ⟨a, by omega⟩ := rfl
          rw [this]
          simp only [hτ, Fin.cons_succ]
          exact hl.2.1 _ (show a < (k:ℕ) by omega)
      exact hlast _ (Fin.last (k:ℕ)).2
    have hrep : ∀ γ : Measure ((ℝ≥0 × Path) × Path), (∀ᵐ z ∂γ, z ∈ V) →
        (γ.map (Pj t s)).restrict (Prod.fst ⁻¹' C k)
          = (((γ.map (Pj τ s)).restrict (Prod.fst ⁻¹' Ioi M)).restrict (Prod.fst ⁻¹' C k)).map H := by
      intro γ hγ
      have hCk : MeasurableSet (Prod.fst ⁻¹' C k : Set (ℝ≥0 × (Fin m → ℝ) × (Fin n → ℝ))) :=
        (hCm k).preimage measurable_fst
      have hCk' : MeasurableSet (Prod.fst ⁻¹' C k : Set (ℝ≥0 × (Fin ((k:ℕ) + 1) → ℝ) × (Fin n → ℝ))) :=
        (hCm k).preimage measurable_fst
      rw [Measure.restrict_restrict_of_subset (preimage_mono hCM), Measure.restrict_map (meas_Pj _ _) hCk,
        Measure.restrict_map (meas_Pj _ _) hCk', Measure.map_map hHm (meas_Pj _ _)]
      refine Measure.map_congr ?_
      have hmem : ∀ᵐ z ∂γ.restrict (Pj τ s ⁻¹' (Prod.fst ⁻¹' C k)), z.1.1 ∈ C k :=
        ae_restrict_mem (hCk'.preimage (meas_Pj τ s))
      filter_upwards [hmem, ae_restrict_of_ae hγ] with z hz hzV
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show z.1.2 (t i) = dite ((i:ℕ) < k) _ _
      split_ifs with h
      · show z.1.2 (t i) = z.1.2 (τ (Fin.succ ⟨i, h⟩))
        simp only [hτ, Fin.cons_succ]
        rfl
      · exact hzV.2 _ (hz.2.2 i (not_lt.1 h))
    rw [hrep μ hVμ, hrep ν hVν, hk]
  -- let the first time tend to zero
  obtain ⟨δ0, hδ0, hδt⟩ : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ i, δ0 < t i := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact ⟨1, one_pos, fun i => absurd i.2 (by omega)⟩
    · refine ⟨t ⟨0, h⟩ / 2, half_pos (ht0 _), fun i => ?_⟩
      exact (NNReal.half_lt_self (ht0 _).ne').trans_le (ht.monotone (Fin.le_def.2 (Nat.zero_le _)))
  set δ : ℕ → ℝ≥0 := fun j => δ0 / ((j:ℝ≥0) + 1) with hδ
  have hδpos : ∀ j, 0 < δ j := fun j => div_pos hδ0 (by positivity)
  have hδle : ∀ j, δ j ≤ δ0 := fun j => div_le_self zero_le le_add_self
  have hδanti : Antitone δ := by
    intro i j hij
    simp only [hδ]
    gcongr
  have hδ0' : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul δ0
    rw [mul_zero] at h
    exact h.congr fun j => mul_one_div _ _
  have hpos : ∀ γ : Measure ((ℝ≥0 × Path) × Path), (∀ᵐ z ∂γ, z ∈ V) → ∀ A : Set (ℝ≥0 × (Fin m → ℝ) × (Fin n → ℝ)),
      MeasurableSet A → γ.map (Pj t s) A = ⨆ j, (γ.map (Pj t s)).restrict (Prod.fst ⁻¹' Ioi (δ j)) A := by
    intro γ hγ A hA
    have hmono : Monotone fun j => A ∩ Prod.fst ⁻¹' Ioi (δ j) := fun i j hij =>
      inter_subset_inter_right _ (preimage_mono (Ioi_subset_Ioi (hδanti hij)))
    simp only [Measure.restrict_apply hA]
    rw [← hmono.measure_iUnion]
    refine measure_congr ?_
    have h0 : ∀ᵐ q ∂γ.map (Pj t s), 0 < q.1 :=
      (ae_map_iff (meas_Pj t s).aemeasurable (measurableSet_lt measurable_const measurable_fst)).2
        (hγ.mono fun z hz => hz.1)
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h0] with q hq
    rw [mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.1⟩
    obtain ⟨j, hj⟩ := (hδ0'.eventually_lt_const hq).exists
    exact ⟨j, h, hj⟩
  refine Measure.ext fun A hA => ?_
  rw [hpos μ hVμ A hA, hpos ν hVν A hA]
  exact iSup_congr fun j => by rw [hdel (δ j) (hδpos j) fun i => (hδle j).trans_lt (hδt i)]

/-! ## The statement -/

lemma toC_eq {f : ℝ≥0 → ℝ} (g : Path) (h : ∀ u, g u = f u) : toC f = g := by
  have e : f = ⇑g := funext fun u => (h u).symm
  subst e
  unfold toC
  rw [dif_pos g.continuous]
  rfl

lemma norm_three (ω : Om) (t : ℝ≥0) : ‖(0:E3) + W ω t‖ = √(ω.1 t ^ 2 + ω.2.1 t ^ 2 + ω.2.2 t ^ 2) := by
  rw [zero_add, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp [W]

def scP (c : ℝ) (x : Path) : Path := c • x

lemma meas_scP (c : ℝ) : Measurable (scP c) := meas_path fun t => (meas_ev t).const_mul c

/-- The Wiener measure of the statement, built from the sequence space, is the Wiener measure of the helper files. -/
lemma lev_wiener : MoT.Lev.wiener = wiener := by
  classical
  have hB := MoT.Lev.isBrownianReal_stdBM
  have hpre := hB.toIsPreBrownianReal
  set P := LQGDimension.ExistAsm.stdP with hP
  set Y : ℝ≥0 → (ℕ → ℝ) → ℝ := fun t => (hpre.aemeasurable t).mk (MoT.Lev.stdBM t) with hY
  set D : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hD
  have hG : ∀ᵐ ω ∂P, Continuous (fun t => MoT.Lev.stdBM t ω) ∧ ∀ n, MoT.Lev.stdBM (D n) ω = Y (D n) ω :=
    Filter.Eventually.and hB.cont (ae_all_iff.2 fun n => (hpre.aemeasurable (D n)).ae_eq_mk)
  obtain ⟨G, hGae, hGm, hGp⟩ := Filter.Eventually.exists_measurable_mem hG
  set Φ : (ℕ → ℝ) → Path := fun ω => if ω ∈ G then MoT.Lev.toC (MoT.Lev.path MoT.Lev.stdBM ω) else 0 with hΦ
  have hΦt : ∀ t ω, Φ ω t = G.indicator (MoT.Lev.stdBM t) ω := fun t ω => by
    by_cases h : ω ∈ G
    · have hc : Continuous (MoT.Lev.path MoT.Lev.stdBM ω) := (hGp ω h).1
      simp only [hΦ, if_pos h, indicator_of_mem h, MoT.Lev.toC, dif_pos hc]
      rfl
    · simp only [hΦ, if_neg h, indicator_of_notMem h, ContinuousMap.zero_apply]
  have hΦm : Measurable Φ := meas_path fun t => by
    have ht : t ∈ closure (range D) := by
      rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range]; exact mem_univ _
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 ht
    choose n hn using hx
    simp only [hΦt]
    refine measurable_of_tendsto_metrizable (f := fun k => G.indicator (Y (D (n k))))
      (fun k => (hpre.aemeasurable _).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ G
    · simp only [indicator_of_mem h]
      have hl := ((hGp ω h).1.tendsto t).comp hxt
      refine hl.congr fun k => ?_
      show MoT.Lev.stdBM (x k) ω = _
      rw [← hn k, (hGp ω h).2]
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  have hae : (fun ω => MoT.Lev.toC (MoT.Lev.path MoT.Lev.stdBM ω)) =ᵐ[P] Φ := by
    filter_upwards [hGae] with ω h
    simp only [hΦ, if_pos h]
  have e : MoT.Lev.wiener = P.map Φ := Measure.map_congr hae
  have hcoe : Measurable fun f : Path => ⇑f := measurable_pi_iff.2 fun t => meas_ev t
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  refine e.trans (ext_path ?_)
  have h1 : IsProjectiveLimit ((P.map Φ).map fun f : Path => ⇑f) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) hcoe,
      Measure.map_map ((Finset.measurable_restrict I).comp hcoe) hΦm, ← (hpre.hasLaw I).map_eq]
    refine Measure.map_congr ?_
    filter_upwards [hGae] with ω h
    funext i
    show Φ ω i = MoT.Lev.stdBM i ω
    rw [hΦt, indicator_of_mem h]
  have h2 : IsProjectiveLimit (wiener.map fun f : Path => ⇑f) BrownianReal.projectiveFamily := fun I => by
    rw [Measure.map_map (Finset.measurable_restrict I) hcoe]
    exact (pre.hasLaw I).map_eq
  exact h1.unique h2

lemma condPos_eq {v : ℝ} (hv : 0 < v) : condPosLaw v 0 = (W3.map (rpath 0)).map (scP √v) := by
  rw [Measure.map_map (meas_scP _) (meas_rpath 0)]
  unfold condPosLaw W3
  rw [lev_wiener]
  refine congrArg (fun f : Om → Path => Measure.map f (wiener.prod (wiener.prod wiener))) (funext fun ω => toC_eq _ fun t => ?_)
  show √v * ‖(0:E3) + W ω t‖ = _
  rw [norm_three, ← Real.sqrt_mul hv.le]
  congr 1
  rw [zero_mul, add_zero, mul_pow, Real.sq_sqrt hv.le]
  ring

lemma stopped_eq {v b : ℝ} (hv : 0 < v) :
    stoppedLaw v 0 b = ((wiener.map (shiftp (b / √v))).map SmP).map (Prod.map id (scP √v)) := by
  have hc : 0 < √v := Real.sqrt_pos.2 hv
  have e1 : driftLaw v (-0) b = (wiener.map (shiftp (b / √v))).map (scP √v) := by
    rw [Measure.map_map (meas_scP _) (meas_shiftp _)]
    unfold driftLaw
    rw [lev_wiener]
    refine congrArg (fun f : Path → Path => Measure.map f wiener) (funext fun ω => toC_eq _ fun t => ?_)
    show √v * (b / √v + ω t) = _
    rw [mul_add, mul_div_cancel₀ _ hc.ne', neg_zero, zero_mul, add_zero]
  have hz : ∀ y : Path, hitZero (scP √v y) = hitZero y := fun y => by
    have : {t | scP √v y t = 0} = {t | y t = 0} := by
      ext t
      show √v * y t = 0 ↔ y t = 0
      rw [mul_eq_zero, or_iff_right hc.ne']
    unfold hitZero
    rw [this]
  have e2 : ∀ y : Path, (fun x : Path => (hitZero x, toC fun u => x (min u (hitZero x)))) (scP √v y)
      = Prod.map id (scP √v) (SmP y) := by
    intro y
    refine Prod.ext (hz y) (toC_eq _ fun u => ?_)
    show √v * y (min u (hitZero y)) = √v * y (min u (hitZero (scP √v y)))
    rw [hz]
  have hm : Measurable fun x : Path => (hitZero x, toC fun u => x (min u (hitZero x))) := by
    have : (fun x : Path => (hitZero x, toC fun u => x (min u (hitZero x)))) = SmP :=
      funext fun x => Prod.ext rfl (toC_eq _ fun _ => rfl)
    rw [this]
    exact meas_SmP
  unfold stoppedLaw
  rw [e1, Measure.map_map hm (meas_scP _), Measure.map_map (measurable_id.prodMap (meas_scP _)) meas_SmP]
  exact congrArg (fun f : Path → ℝ≥0 × Path => Measure.map f (wiener.map (shiftp (b / √v)))) (funext e2)

theorem l4_2_zero {v b : ℝ} (hv : 0 < v) (hb : 0 < b) :
    (∀ᵐ x ∂condPosLaw v 0, {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}) ∧
      (condPosLaw v 0).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x b, toC fun u => x (lastVisit x b - u)), toC fun u => x (lastVisit x b + u) - b)) =
        (stoppedLaw v 0 b).prod (condPosLaw v 0) := by
  have hc : 0 < √v := Real.sqrt_pos.2 hv
  set c := √v with hcdef
  have hb' : 0 < b / c := div_pos hb hc
  set P1 := W3.map (rpath 0) with hP1
  have : IsProbabilityMeasure P1 := by
    exact ⟨by rw [hP1, Measure.map_apply (meas_rpath 0) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hgood1 : ∀ᵐ x ∂P1, Good (b / c) x :=
    (ae_map_iff (meas_rpath 0).aemeasurable (meas_good _)).2 (ae_visits hb')
  have hset : ∀ x : Path, {t | scP c x t = b} = {t | x t = b / c} := fun x => by
    ext t
    show c * x t = b ↔ x t = b / c
    rw [eq_div_iff hc.ne', mul_comm]
  have hgood : ∀ᵐ x ∂P1.map (scP c), Good b x := by
    refine (ae_map_iff (meas_scP c).aemeasurable (meas_good b)).2 (hgood1.mono fun x hx => ?_)
    unfold Good
    rw [hset]
    exact hx
  rw [condPos_eq hv, ← hcdef, ← hP1]
  refine ⟨hgood, ?_⟩
  have efun : (fun x : Path => ((lastVisit x b, toC fun u => x (lastVisit x b - u)),
      toC fun u => x (lastVisit x b + u) - b)) = PhiL b := funext fun x =>
    Prod.ext (Prod.ext rfl (toC_eq _ fun _ => rfl)) (toC_eq _ fun _ => rfl)
  rw [efun]
  set Ψ : (ℝ≥0 × Path) × Path → (ℝ≥0 × Path) × Path := Prod.map (Prod.map id (scP c)) (scP c) with hΨ
  have hΨm : Measurable Ψ := (measurable_id.prodMap (meas_scP c)).prodMap (meas_scP c)
  have hcomm : PhiL b ∘ scP c = Ψ ∘ PhiL (b / c) := by
    funext x
    have hl : lastVisit (scP c x) b = lastVisit x (b / c) := by
      unfold lastVisit
      rw [hset]
    refine Prod.ext (Prod.ext hl ?_) ?_
    · show preP (scP c x) (lastVisit (scP c x) b) = scP c (preP x (lastVisit x (b / c)))
      rw [hl]
      rfl
    · show postP b (scP c x) (lastVisit (scP c x) b) = scP c (postP (b / c) x (lastVisit x (b / c)))
      rw [hl]
      ext u
      show c * x (lastVisit x (b / c) + u) - b = c * (x (lastVisit x (b / c) + u) - b / c)
      rw [mul_sub, mul_div_cancel₀ _ hc.ne']
  have hPhi1 := aemeas_Phi (b / c) P1 hgood1
  rw [AEMeasurable.map_map_of_aemeasurable (aemeas_Phi b _ hgood) (meas_scP c).aemeasurable, hcomm,
    ← AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable hPhi1]
  have h1 := law_one hb'
  rw [← hP1] at h1
  rw [h1, stopped_eq hv, ← hcdef]
  have : IsProbabilityMeasure ((wiener.map (shiftp (b / c))).map SmP) := by
    refine ⟨?_⟩
    rw [Measure.map_apply meas_SmP MeasurableSet.univ, preimage_univ,
      Measure.map_apply (meas_shiftp _) MeasurableSet.univ, preimage_univ, measure_univ]
  exact (Measure.map_prod_map _ _ (measurable_id.prodMap (meas_scP c)) (meas_scP c)).symm

end MoT.Pf.S04_L2
