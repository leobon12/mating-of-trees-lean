import IGBlueprint.S76QuantumData
import MoT.Pf.S17_N1a

/-!
# The curve in the clock of an area measure

For a space-filling curve `c` with the facts of N17.1 and a measure `μ` which is finite on compact sets, has no atoms, charges
open sets, does not charge the multiple points and gives infinite mass to the past and to the future of the time `0`, the signed
mass `t ↦ μ(c([0,t]))` is an order isomorphism of the line. The curve in this clock is parametrized by `μ`, and `μ` is the image of
Lebesgue measure under it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.Pf.S17_N17_3a

open MoT MoT.Sfc

/-- What the proof asks of the area. -/
structure GoodArea (c : Contour) (μ : Measure ℂ) : Prop where
  finite : ∀ K, IsCompact K → μ K < ⊤
  noAtom : ∀ z, μ {z} = 0
  pos : ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < μ U
  multiple : μ {z | (c.η ⁻¹' {z}).Nontrivial} = 0
  past_inf : μ (past c 0) = ⊤
  future_inf : μ (future c 0) = ⊤

variable {c : Contour} {μ : Measure ℂ}

theorem fin (hc : c.atArea) (hμ : GoodArea c μ) (s t : ℝ) : μ (c.interval s t) ≠ ⊤ :=
  (hμ.finite _ (isCompact_Icc.image hc.1.1)).ne

theorem split (hμ : GoodArea c μ) (hc : c.atArea) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    (μ (c.interval r t)).toReal = (μ (c.interval r s)).toReal + (μ (c.interval s t)).toReal := by
  have h1 : c.interval r t = c.interval r s ∪ c.interval s t := by
    unfold Contour.interval
    rw [← image_union, Icc_union_Icc_eq_Icc hrs hst]
  have h2 : μ (c.interval r s ∩ c.interval s t) = 0 := by
    refine measure_mono_null (t := {z | (c.η ⁻¹' {z}).Nontrivial} ∪ {c.η s}) ?_ (measure_union_null hμ.multiple (hμ.noAtom _))
    rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
    rcases eq_or_ne u v with h | h
    · have : u = s := le_antisymm hu.2 (h ▸ hv.1)
      exact Or.inr (by rw [this]; rfl)
    · exact Or.inl ⟨u, rfl, v, huv, h⟩
  have hmeas : MeasurableSet (c.interval s t) := (isCompact_Icc.image hc.1.1 : IsCompact (c.η '' Icc s t)).measurableSet
  have h3 := measure_union_add_inter (μ := μ) (c.interval r s) hmeas
  rw [h2, add_zero, ← h1] at h3
  rw [h3, ENNReal.toReal_add (fin hc hμ _ _) (fin hc hμ _ _)]

theorem clock_sub (hμ : GoodArea c μ) (hc : c.atArea) {s t : ℝ} (hst : s ≤ t) :
    clock μ c t - clock μ c s = (μ (c.interval s t)).toReal := by
  unfold clock
  by_cases hs : 0 ≤ s
  · rw [ite_eq_left hs, ite_eq_left (hs.trans hst), split hμ hc hs hst]
    ring
  · push Not at hs
    rw [ite_eq_right (not_le.2 hs)]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, split hμ hc hs.le ht]
      ring
    · push Not at ht
      rw [ite_eq_right (not_le.2 ht), split hμ hc hst ht.le]
      ring

theorem clock_zero (hμ : GoodArea c μ) : clock μ c 0 = 0 := by
  rw [clock, ite_eq_left le_rfl, Contour.interval, Icc_self, image_singleton, hμ.noAtom, ENNReal.toReal_zero]

theorem clock_strictMono (hμ : GoodArea c μ) (hc : c.atArea) (hf : ContourFacts c) : StrictMono (clock μ c) := by
  intro s t hst
  rw [← sub_pos, clock_sub hμ hc hst.le]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (fin hc hμ _ _)
  have hne : (c.interval s t).Nonempty := ⟨c.η s, s, left_mem_Icc.2 hst.le, rfl⟩
  rw [hf.regular s t hst] at hne
  exact (hμ.pos _ isOpen_interior (closure_nonempty_iff.1 hne)).trans_le (measure_mono interior_subset)

/-- The mass of the short intervals at a time goes to `0`. -/
theorem short (hμ : GoodArea c μ) (hc : c.atArea) (a b : ℝ) (t : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => μ (c.interval (t + a / (n + 1)) (t + b / (n + 1)))) atTop (𝓝 0) := by
  set I : ℕ → Set ℂ := fun n => c.interval (t + a / (n + 1)) (t + b / (n + 1)) with hI
  have hanti : Antitone I := by
    intro m n hmn
    have h1 : (m : ℝ) + 1 ≤ n + 1 := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have hm : (0 : ℝ) < m + 1 := by positivity
    refine image_mono (Icc_subset_Icc ?_ ?_)
    · have : -a / (n + 1) ≤ -a / (m + 1) := div_le_div_of_nonneg_left (neg_nonneg.2 ha) hm h1
      rw [neg_div, neg_div] at this
      linarith
    · have : b / (n + 1) ≤ b / (m + 1) := div_le_div_of_nonneg_left hb hm h1
      linarith
  have hlim : (⋂ n, I n) ⊆ {c.η t} := by
    intro z hz
    have hz' : ∀ n : ℕ, ∃ u ∈ Icc (t + a / (n + 1)) (t + b / (n + 1)), c.η u = z := fun n => mem_iInter.1 hz n
    choose u hu hcu using hz'
    have h0 : ∀ x : ℝ, Tendsto (fun n : ℕ => t + x / (n + 1)) atTop (𝓝 t) := fun x => by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
      simpa [div_eq_mul_inv] using this.const_add t
    have h1 : Tendsto u atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (h0 a) (h0 b) (fun n => (hu n).1) fun n => (hu n).2
    have h2 := (hc.1.1.tendsto t).comp h1
    have h3 : (c.η ∘ u) = fun _ => z := funext hcu
    rw [h3] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := I)
    (fun n => (isCompact_Icc.image hc.1.1 : IsCompact (I n)).measurableSet.nullMeasurableSet) hanti ⟨0, fin hc hμ _ _⟩
  rwa [measure_mono_null hlim (hμ.noAtom _)] at h

theorem clock_continuous (hμ : GoodArea c μ) (hc : c.atArea) (hf : ContourFacts c) : Continuous (clock μ c) := by
  have hmono := (clock_strictMono hμ hc hf).monotone
  refine continuous_iff_continuousAt.2 fun t => Metric.continuousAt_iff.2 fun ε hε => ?_
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have h1 := (short hμ hc (-1) 0 t (by norm_num) le_rfl).eventually_lt_const hε'
  have h2 := (short hμ hc 0 1 t le_rfl zero_le_one).eventually_lt_const hε'
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hd : (0 : ℝ) < 1 / (n + 1) := by positivity
  refine ⟨1 / (n + 1), hd, fun s hs => ?_⟩
  rw [zero_div, add_zero] at hn1 hn2
  rw [neg_div] at hn1
  have e1 := ENNReal.toReal_lt_of_lt_ofReal hn1
  have e2 := ENNReal.toReal_lt_of_lt_ofReal hn2
  rw [← clock_sub hμ hc (by linarith)] at e1
  rw [← clock_sub hμ hc (by linarith)] at e2
  rw [Real.dist_eq, abs_lt] at hs
  rw [Real.dist_eq, abs_lt]
  have h3 := hmono (show t + -(1 / (n + 1 : ℝ)) ≤ s by linarith)
  have h4 := hmono (show s ≤ t + 1 / (n + 1 : ℝ) by linarith)
  constructor <;> linarith

/-- An increasing sequence of intervals which exhausts a set of infinite mass has masses above every bound. -/
theorem large {A : ℕ → Set ℂ} (hA : Monotone A) (hfin : ∀ n, μ (A n) ≠ ⊤) (h : μ (⋃ n, A n) = ⊤) (B : ℝ) :
    ∃ n, B ≤ (μ (A n)).toReal := by
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hA
  rw [h] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_const_lt (show ENNReal.ofReal B < ⊤ from ENNReal.ofReal_lt_top)).exists
  refine ⟨n, ?_⟩
  rcases le_or_gt B 0 with h0 | h0
  · exact h0.trans ENNReal.toReal_nonneg
  · exact ((ENNReal.ofReal_lt_iff_lt_toReal h0.le (hfin n)).1 hn).le

theorem clock_surj (hμ : GoodArea c μ) (hc : c.atArea) (hf : ContourFacts c) : Function.Surjective (clock μ c) := by
  have hmono := (clock_strictMono hμ hc hf).monotone
  refine (clock_continuous hμ hc hf).surjective ?_ ?_
  · refine tendsto_atTop_atTop_of_monotone hmono fun B => ?_
    have hU : (⋃ n : ℕ, c.interval 0 n) = future c 0 := by
      unfold Contour.interval future
      rw [← image_iUnion]
      congr 1
      refine Subset.antisymm (iUnion_subset fun n => Icc_subset_Ici_self) fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.2 ⟨n, hx, hn⟩
    obtain ⟨n, hn⟩ := large (μ := μ) (A := fun n : ℕ => c.interval 0 n)
      (fun m n h => image_mono (Icc_subset_Icc_right (by exact_mod_cast h))) (fun n => fin hc hμ _ _)
      (hU ▸ hμ.future_inf) B
    refine ⟨n, ?_⟩
    rwa [clock, ite_eq_left n.cast_nonneg]
  · refine tendsto_atBot_atBot_of_monotone hmono fun B => ?_
    have hU : (⋃ n : ℕ, c.interval (-n) 0) = past c 0 := by
      unfold Contour.interval past
      rw [← image_iUnion]
      congr 1
      refine Subset.antisymm (iUnion_subset fun n => Icc_subset_Iic_self) fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (-x)
      exact mem_iUnion.2 ⟨n, by linarith, hx⟩
    obtain ⟨n, hn⟩ := large (μ := μ) (A := fun n : ℕ => c.interval (-n) 0)
      (fun m n h => image_mono (Icc_subset_Icc_left (neg_le_neg (by exact_mod_cast h)))) (fun n => fin hc hμ _ _)
      (hU ▸ hμ.past_inf) (-B)
    refine ⟨-n, ?_⟩
    by_cases h : (0 : ℝ) ≤ -n
    · have h0 : (n : ℝ) = 0 := le_antisymm (by linarith) n.cast_nonneg
      rw [h0, neg_zero] at hn
      rw [h0, neg_zero, clock_zero hμ]
      have h1 : μ (c.interval 0 0) = 0 := by rw [Contour.interval, Icc_self, image_singleton, hμ.noAtom]
      rw [h1, ENNReal.toReal_zero] at hn
      linarith
    · rw [clock, ite_eq_right h]
      linarith

/-! ## The curve in the new clock -/

theorem image_symm_Icc (τ : ℝ ≃o ℝ) (s t : ℝ) : τ.symm '' Icc s t = Icc (τ.symm s) (τ.symm t) := τ.symm.image_Icc s t

theorem interval_time (c : Contour) (τ : ℝ ≃o ℝ) (s t : ℝ) :
    (retime c τ.symm).interval s t = c.interval (τ.symm s) (τ.symm t) := by
  show (c.η ∘ τ.symm) '' Icc s t = c.η '' _
  rw [image_comp, image_symm_Icc]

theorem past_time (c : Contour) (τ : ℝ ≃o ℝ) (t : ℝ) : past (retime c τ.symm) t = past c (τ.symm t) := by
  show (c.η ∘ τ.symm) '' Iic t = c.η '' _
  rw [image_comp, τ.symm.image_Iic]

theorem future_time (c : Contour) (τ : ℝ ≃o ℝ) (t : ℝ) : future (retime c τ.symm) t = future c (τ.symm t) := by
  show (c.η ∘ τ.symm) '' Ici t = c.η '' _
  rw [image_comp, τ.symm.image_Ici]

theorem cut_time (c : Contour) (τ : ℝ ≃o ℝ) (t : ℝ) : cut (retime c τ.symm) t = cut c (τ.symm t) := by
  rw [cut, cut, past_time, future_time]

theorem preimage_time (c : Contour) (τ : ℝ ≃o ℝ) (A : Set ℂ) : (retime c τ.symm).η ⁻¹' A = τ '' (c.η ⁻¹' A) := by
  show (c.η ∘ τ.symm) ⁻¹' A = _
  rw [preimage_comp]
  exact (τ.toEquiv.image_eq_preimage_symm _).symm

theorem nontrivial_time (c : Contour) (τ : ℝ ≃o ℝ) :
    {z | ((retime c τ.symm).η ⁻¹' {z}).Nontrivial} = {z | (c.η ⁻¹' {z}).Nontrivial} := by
  ext z
  show (_ : Set ℝ).Nontrivial ↔ (_ : Set ℝ).Nontrivial
  rw [preimage_time]
  refine ⟨fun h => ?_, fun h => h.image τ.injective⟩
  have h2 := h.image τ.symm.injective
  rwa [← image_comp, show (τ.symm ∘ τ) = id from funext τ.symm_apply_apply, image_id] at h2

theorem atMark_time {c : Contour} {z : ℂ} (h : c.atMark z) (τ : ℝ ≃o ℝ) :
    (retime c τ.symm).atMark z ∧ (retime c τ.symm).through z = τ (c.through z) := by
  have h1 : (retime c τ.symm).η ⁻¹' {z} = {τ (c.through z)} := by
    rw [preimage_time, show c.η ⁻¹' {z} = {c.through z} from h, image_singleton]
  have h2 : (retime c τ.symm).through z = τ (c.through z) := by
    rw [Contour.through, h1, csInf_singleton]
  exact ⟨by rw [Contour.atMark, h2, h1], h2⟩

theorem proper_time {c : Contour} (h : c.proper) (τ : ℝ ≃o ℝ) : (retime c τ.symm).proper :=
  ⟨h.1.comp τ.symm.continuous, h.2.1.comp τ.symm.tendsto_atBot, h.2.2.comp τ.symm.tendsto_atTop⟩

theorem facts_time {c : Contour} (h : ContourFacts c) (τ : ℝ ≃o ℝ) : ContourFacts (retime c τ.symm) where
  regular s t hst := by rw [interval_time]; exact h.regular _ _ (τ.symm.strictMono hst)
  cover t := by rw [past_time, future_time]; exact h.cover _
  past_regular t := by rw [past_time]; exact h.past_regular _
  future_regular t := by rw [future_time]; exact h.future_regular _
  disjoint t := by rw [past_time, future_time]; exact h.disjoint _
  cut_past t := by rw [cut_time, past_time]; exact h.cut_past _
  cut_future t := by rw [cut_time, future_time]; exact h.cut_future _
  diff s t hst := by rw [past_time, past_time, interval_time]; exact h.diff _ _ (τ.symm.monotone hst)
  cut_off s t hst := by
    rw [cut_time, cut_time, interval_time]; exact h.cut_off _ _ (τ.symm.monotone hst)
  double u q v huq hqv he := by
    rw [cut_time]; exact h.double _ _ _ (τ.symm.strictMono huq) (τ.symm.strictMono hqv) he
  cut_null t := by rw [cut_time]; exact h.cut_null _
  multiple_null := by rw [nontrivial_time]; exact h.multiple_null
  balls s t hst := by
    obtain ⟨z, r, hr, hb⟩ := h.balls _ _ (τ.symm.strictMono hst)
    refine ⟨z, r, hr, fun u hu => ?_⟩
    have h1 := hb (show τ.symm u ∈ c.η ⁻¹' Metric.ball z r from hu)
    exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

theorem cut_mass (hμ : GoodArea c μ) (t : ℝ) : μ (cut c t) = 0 := by
  refine measure_mono_null (t := {z | (c.η ⁻¹' {z}).Nontrivial} ∪ {c.η t}) ?_ (measure_union_null hμ.multiple (hμ.noAtom _))
  rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
  rcases eq_or_ne u v with h | h
  · have : u = t := le_antisymm hu (h ▸ hv)
    exact Or.inr (by rw [this]; rfl)
  · exact Or.inl ⟨u, rfl, v, huv, h⟩

/-- A measure which gives every interval of a space-filling curve the length of the time interval is the image of Lebesgue
measure. -/
theorem eq_map (hcp : c.proper) (hcs : Function.Surjective c.η) (hn : ∀ z, μ {z} = 0) (hm : μ {z | (c.η ⁻¹' {z}).Nontrivial} = 0) (h : MeasureTime μ c) :
    μ = volume.map c.η := by
  have hcont : Continuous c.η := hcp.1
  have hcl : ∀ a : ℝ, IsClosed (c.η '' Iic a) := fun a => IGBlueprint.Lib.N32_3Fin.closed_contour hcp _ isClosed_Iic
  set g : ℂ → ℝ := fun z => sInf (c.η ⁻¹' {z}) with hg
  have hfib : ∀ z, c.η (g z) = z ∧ ∀ a, g z ≤ a ↔ z ∈ c.η '' Iic a := by
    intro z
    have hne : (c.η ⁻¹' {z}).Nonempty := hcs z
    have hbdd : BddBelow (c.η ⁻¹' {z}) := by
      have h1 : ∀ᶠ t in atBot, pt (c.η t) ≠ pt z :=
        hcp.2.1.eventually_ne (OnePoint.infty_ne_coe z)
      obtain ⟨b, hb⟩ := eventually_atBot.1 h1
      exact ⟨b, fun t ht => le_of_not_gt fun hlt => hb t hlt.le (congrArg pt ht)⟩
    have hmem : g z ∈ c.η ⁻¹' {z} := (isClosed_singleton.preimage hcont).csInf_mem hne hbdd
    refine ⟨hmem, fun a => ⟨fun hle => ⟨g z, hle, hmem⟩, ?_⟩⟩
    rintro ⟨t, ht, htz⟩
    exact (csInf_le hbdd htz).trans ht
  have hpre : ∀ a, g ⁻¹' Iic a = c.η '' Iic a := fun a => by
    ext z; exact (hfib z).2 a
  have hgm : Measurable g := measurable_of_Iic fun a => by rw [hpre]; exact (hcl a).measurableSet
  have h1 : μ.map g = volume := by
    refine (Measure.ext_of_Ioc (volume : Measure ℝ) (μ.map g) fun a b hab => ?_).symm
    rw [Measure.map_apply hgm measurableSet_Ioc, Real.volume_Ioc, ← h a b hab.le]
    have hset : g ⁻¹' Ioc a b = c.η '' Iic b \ c.η '' Iic a := by
      rw [← hpre, ← hpre, ← preimage_sdiff, Iic_sdiff_Iic]
    rw [hset]
    refine le_antisymm ?_ ?_
    swap
    · refine measure_mono ?_
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ⟨(lt_of_not_ge fun hle => hz ⟨t, hle, rfl⟩).le, ht⟩, rfl⟩
    · have hsub : c.interval a b ⊆ (c.η '' Iic b \ c.η '' Iic a) ∪ ({z | (c.η ⁻¹' {z}).Nontrivial} ∪ {c.η a}) := by
        rintro z ⟨t, ht, rfl⟩
        by_cases hz : c.η t ∈ c.η '' Iic a
        · obtain ⟨u, hu, hue⟩ := hz
          rcases eq_or_ne u t with he | he
          · have : t = a := le_antisymm (he ▸ hu) ht.1
            exact Or.inr (Or.inr (by rw [this]; rfl))
          · exact Or.inr (Or.inl ⟨u, hue, t, rfl, he⟩)
        · exact Or.inl ⟨⟨t, ht.2, rfl⟩, hz⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [measure_union_null hm (hn _), add_zero]
  have h2 : μ.map (c.η ∘ g) = μ := by
    rw [show c.η ∘ g = id from funext fun z => (hfib z).1, Measure.map_id]
  rw [← h1, Measure.map_map hcont.measurable hgm, h2]

/-- **The curve in the clock of `μ`.** -/
theorem clock_main (hc : c.atArea) (hf : ContourFacts c) (h0 : c.atMark 0) (hc0 : c.centered) (hμ : GoodArea c μ) :
    let η := clocked μ c
    MeasureTime μ η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
      (∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock μ c t) ∧ τ 0 = 0 ∧ c = retime η τ) ∧
      μ = volume.map η.η ∧ ContourFacts η ∧ μ {z | (η.η ⁻¹' {z}).Nontrivial} = 0 ∧ (∀ t, μ (cut η t) = 0) ∧
      ∀ z, c.atMark z → η.atMark z := by
  set τ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (clock μ c) (clock_strictMono hμ hc hf) (clock_surj hμ hc hf) with hτ
  have hτa : ∀ t, τ t = clock μ c t := fun t => rfl
  have hτ0 : τ 0 = 0 := by rw [hτa, clock_zero hμ]
  have hback : c = retime (retime c τ.symm) τ := by
    show c = ⟨(c.η ∘ τ.symm) ∘ τ⟩
    rw [Function.comp_assoc, show τ.symm ∘ τ = id from funext τ.symm_apply_apply, Function.comp_id]
  have hmt : MeasureTime μ (retime c τ.symm) := by
    intro s t hst
    rw [interval_time, ← ENNReal.ofReal_toReal (fin hc hμ _ _), ← clock_sub hμ hc (τ.symm.monotone hst), ← hτa, ← hτa,
      τ.apply_symm_apply, τ.apply_symm_apply]
  have hη : clocked μ c = retime c τ.symm := clocked_unique hmt τ hτ0 hback
  intro η
  have hη' : η = retime c τ.symm := hη
  have hmult : μ {z | (η.η ⁻¹' {z}).Nontrivial} = 0 := by rw [hη', nontrivial_time]; exact hμ.multiple
  have hsurj : Function.Surjective η.η := by rw [hη']; exact hc.2.1.comp τ.symm.surjective
  have hprop : η.proper := by rw [hη']; exact proper_time hc.1 τ
  have hfacts : ContourFacts η := by rw [hη']; exact facts_time hf τ
  have hmtη : MeasureTime μ η := by rw [hη']; exact hmt
  have hat : η.η 0 = 0 := by
    have hc00 : c.η 0 = 0 := by
      have h1 : c.through 0 ∈ c.η ⁻¹' {0} := by rw [show c.η ⁻¹' {0} = {c.through 0} from h0]; rfl
      rwa [show c.through 0 = 0 from hc0] at h1
    rw [hη']
    show c.η (τ.symm 0) = 0
    rw [show τ.symm 0 = 0 from by rw [← hτ0, τ.symm_apply_apply, hτ0], hc00]
  refine ⟨hmtη, hprop, hsurj, by rw [hη']; exact (atMark_time h0 τ).1, hat, ⟨τ, hτa, hτ0, by rw [hη']; exact hback⟩,
    ?_, hfacts, hmult, fun t => ?_, fun z hz => by rw [hη']; exact (atMark_time hz τ).1⟩
  · exact eq_map hprop hsurj hμ.noAtom hmult hmtη
  · rw [hη', cut_time]; exact cut_mass hμ _

end MoT.Pf.S17_N17_3a
