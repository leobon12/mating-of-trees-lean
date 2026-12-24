import IGBlueprint.S32Contour
import IGBlueprint.S76QuantumData

/-!
# 24.N6b1, part A: intervals on a bank, the quantile of a length measure, the uniform tag

* `cover`: intervals of the lengths `b n`, put one after another in the order of their labels, fill `(0,Y)` up to a null set.
* `quant μ t`: the point of `(0,∞)` at the length `t`; the image of Lebesgue measure on `(0, μ(ℝ))` is `μ` (`map_quant`).
* `uniform_scale`: a uniform point of `[0,1]`, times `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

/-! ## Intervals in the order of their labels -/

/-- The total length of the members with label smaller than `s`. -/
def below (J : ℕ → Prop) (l : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ := ∑' n, if J n ∧ l n < s then b n else 0

/-- The total length of the members with label at most `s`. -/
def upto (J : ℕ → Prop) (l : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ := ∑' n, if J n ∧ l n ≤ s then b n else 0

variable {J : ℕ → Prop} {l : ℕ → ℝ} {b : ℕ → ℝ≥0∞}

theorem below_le_upto (s : ℝ) : below J l b s ≤ upto J l b s :=
  ENNReal.tsum_le_tsum fun n => by
    by_cases h : J n ∧ l n < s
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.le⟩]
    · rw [ite_eq_right h]; exact zero_le

theorem upto_le_below {s t : ℝ} (h : s < t) : upto J l b s ≤ below J l b t :=
  ENNReal.tsum_le_tsum fun n => by
    by_cases h1 : J n ∧ l n ≤ s
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans_lt h⟩]
    · rw [ite_eq_right h1]; exact zero_le

theorem upto_mono {s t : ℝ} (h : s ≤ t) : upto J l b s ≤ upto J l b t := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (upto_le_below h).trans (below_le_upto t)

/-- Off the labels there is no difference. -/
theorem upto_eq_below {s : ℝ} (h : ∀ n, l n ≠ s) : upto J l b s = below J l b s :=
  tsum_congr fun n => by simp only [(h n).le_iff_lt]

theorem upto_eq (hl : ∀ n m, J n → J m → l n = l m → n = m) {n : ℕ} (hn : J n) : upto J l b (l n) = below J l b (l n) + b n := by
  have e : ∀ m, (if J m ∧ l m ≤ l n then b m else 0) = (if J m ∧ l m < l n then b m else 0) + if m = n then b n else 0 := fun m => by
    by_cases hm : m = n
    · subst hm; simp [hn]
    · by_cases h : J m
      · have h1 : l m ≠ l n := fun h2 => hm (hl m n h hn h2)
        simp [hm, h, h1.le_iff_lt]
      · simp [hm, h]
  unfold upto below
  rw [tsum_congr e, ENNReal.tsum_add, tsum_ite_eq]

/-- The interval of the member `n` on the bank. -/
def seg (J : ℕ → Prop) (l : ℕ → ℝ) (b : ℕ → ℝ≥0∞) (n : ℕ) : Set ℝ := Ioo (below J l b (l n)).toReal (upto J l b (l n)).toReal

/-- **The intervals fill the bank.** -/
theorem cover (hl : ∀ n m, J n → J m → l n = l m → n = m) {s Y : ℝ} (hY : below J l b s = ENNReal.ofReal Y) :
    volume.restrict (Ioo 0 Y) = Measure.sum fun n => if J n ∧ l n < s then volume.restrict (seg J l b n) else 0 := by
  let I : ℕ → Set ℝ := fun n => if J n ∧ l n < s then seg J l b n else ∅
  have hI : ∀ n, MeasurableSet (I n) := fun n => by
    dsimp only [I]; split_ifs
    · exact measurableSet_Ioo
    · exact .empty
  have hu : ∀ n, J n ∧ l n < s → upto J l b (l n) ≤ ENNReal.ofReal Y := fun n hn => hY ▸ upto_le_below hn.2
  have hut : ∀ n, J n ∧ l n < s → upto J l b (l n) ≠ ⊤ := fun n hn => ((hu n hn).trans_lt ENNReal.ofReal_lt_top).ne
  have hv : ∀ n, volume (I n) = if J n ∧ l n < s then b n else 0 := fun n => by
    dsimp only [I]; split_ifs with h
    · have h1 := hut n h
      have h2 : below J l b (l n) ≠ ⊤ := ne_top_of_le_ne_top h1 (below_le_upto _)
      rw [seg, Real.volume_Ioo, ← ENNReal.toReal_sub_of_le (below_le_upto _) h1, ENNReal.ofReal_toReal (ENNReal.sub_ne_top h1),
        upto_eq hl h.1, ENNReal.add_sub_cancel_left h2]
    · simp
  have key : ∀ n m, J n ∧ l n < s → J m ∧ l m < s → l n < l m → Disjoint (seg J l b n) (seg J l b m) := fun n m hn hm h => by
    refine disjoint_left.2 fun x h1 h2 => ?_
    exact absurd (h1.2.trans_le (ENNReal.toReal_mono (ne_top_of_le_ne_top (hut m hm) (below_le_upto _)) (upto_le_below h))) (not_lt.2 h2.1.le)
  have hd : Pairwise (Function.onFun Disjoint I) := fun n m hnm => by
    dsimp only [Function.onFun, I]
    split_ifs with h1 h2 h2
    · rcases lt_trichotomy (l n) (l m) with h | h | h
      · exact key n m h1 h2 h
      · exact absurd (hl n m h1.1 h2.1 h) hnm
      · exact (key m n h2 h1 h).symm
    all_goals simp
  have hs : (⋃ n, I n) ⊆ Ioo 0 Y := iUnion_subset fun n x hx => by
    dsimp only [I] at hx; split_ifs at hx with h
    · refine ⟨ENNReal.toReal_nonneg.trans_lt hx.1, hx.2.trans_le ?_⟩
      have hY0 : 0 < Y := by
        by_contra h0
        have h1 := hu n h
        rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0), nonpos_iff_eq_zero] at h1
        have h2 := ENNReal.toReal_nonneg.trans_lt (hx.1.trans hx.2)
        rw [h1] at h2; simp at h2
      exact ENNReal.toReal_le_of_le_ofReal hY0.le (hu n h)
    · exact absurd hx (notMem_empty x)
  have hm : volume (Ioo 0 Y) ≤ volume (⋃ n, I n) := by
    rw [measure_iUnion hd hI, tsum_congr hv, Real.volume_Ioo, sub_zero, ← hY]; exact le_rfl
  have h1 : (⋃ n, I n) =ᵐ[volume] Ioo 0 Y :=
    ae_eq_of_subset_of_measure_ge hs hm (MeasurableSet.iUnion hI).nullMeasurableSet (by simp)
  rw [← Measure.restrict_congr_set h1, Measure.restrict_iUnion hd hI]
  congr 1
  funext n
  dsimp only [I]; split_ifs <;> simp

/-! ## The quantile -/

/-- The point of the positive ray at the length `t` from the origin. -/
def quant (μ : Measure ℝ) (t : ℝ) : ℝ := sInf {x | 0 < x ∧ ENNReal.ofReal t ≤ μ (Ioc 0 x)}

theorem quant_le {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iic 0) = 0) {t x : ℝ} (ht : 0 < t) (ht' : t < (μ univ).toReal) :
    (0 < quant μ t) ∧ (0 < x → (quant μ t ≤ x ↔ ENNReal.ofReal t ≤ μ (Ioc 0 x))) := by
  set S : Set ℝ := {x | 0 < x ∧ ENNReal.ofReal t ≤ μ (Ioc 0 x)}
  have hb : BddBelow S := ⟨0, fun x hx => hx.1.le⟩
  have hu : μ univ = μ (Ioi 0) := by
    rw [← measure_add_measure_compl (measurableSet_Iic (a := (0 : ℝ))), h0, zero_add, compl_Iic]
  have hne : S.Nonempty := by
    have h1 : Tendsto (fun n : ℕ => μ (Ioc 0 (n : ℝ))) atTop (𝓝 (μ (⋃ n : ℕ, Ioc 0 (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop fun a b h => Ioc_subset_Ioc_right (by exact_mod_cast h)
    have h2 : (⋃ n : ℕ, Ioc 0 (n : ℝ)) = Ioi 0 := by
      ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge x).imp fun _ h' => ⟨h, h'⟩⟩
    rw [h2, ← hu] at h1
    have h3 : ENNReal.ofReal t < μ univ := (ENNReal.ofReal_lt_iff_lt_toReal ht.le (measure_ne_top _ _)).2 ht'
    obtain ⟨n, hn, hn0⟩ := ((h1.eventually (lt_mem_nhds h3)).and (eventually_gt_atTop 0)).exists
    exact ⟨n, by exact_mod_cast hn0, hn.le⟩
  have hq0 : 0 ≤ quant μ t := le_csInf hne fun x hx => hx.1.le
  have hq : ENNReal.ofReal t ≤ μ (Ioc 0 (quant μ t)) := by
    have h1 : Tendsto (fun n : ℕ => μ (Ioc 0 (quant μ t + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (μ (⋂ n : ℕ, Ioc 0 (quant μ t + 1 / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun n => measurableSet_Ioc.nullMeasurableSet) (fun a b h => Ioc_subset_Ioc_right ?_)
        ⟨0, measure_ne_top _ _⟩
      have := Nat.one_div_le_one_div (α := ℝ) h
      linarith
    have h2 : (⋂ n : ℕ, Ioc 0 (quant μ t + 1 / ((n : ℝ) + 1))) = Ioc 0 (quant μ t) := by
      ext x; simp only [mem_iInter, mem_Ioc]
      refine ⟨fun h => ⟨(h 0).1, ?_⟩, fun h n => ⟨h.1, h.2.trans (by have := Nat.one_div_pos_of_nat (α := ℝ) (n := n); linarith)⟩⟩
      have h3 : Tendsto (fun n : ℕ => quant μ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 (quant μ t)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (quant μ t)
      exact ge_of_tendsto' h3 fun n => (h n).2
    rw [h2] at h1
    refine ge_of_tendsto' h1 fun n => ?_
    obtain ⟨y, hy, hy'⟩ := exists_lt_of_csInf_lt hne (show sInf S < quant μ t + 1 / ((n : ℝ) + 1) from
      lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact hy.2.trans (measure_mono (Ioc_subset_Ioc_right hy'.le))
  have hq1 : 0 < quant μ t := hq0.lt_of_ne fun h => by
    rw [← h, Ioc_self, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hq
    exact absurd ht (not_lt.2 hq)
  exact ⟨hq1, fun hx => ⟨fun h => hq.trans (measure_mono (Ioc_subset_Ioc_right h)), fun h => csInf_le hb ⟨hx, h⟩⟩⟩

/-- **A uniform point of the length, read by its position.** -/
theorem map_quant {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iic 0) = 0) (hm : Measurable (quant μ)) :
    (volume.restrict (Ioo 0 (μ univ).toReal)).map (quant μ) = μ := by
  have hf : IsFiniteMeasure ((volume.restrict (Ioo 0 (μ univ).toReal)).map (quant μ)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 (μ univ).toReal)) := ⟨by simp⟩
    infer_instance
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic)]
  rcases le_or_gt x 0 with hx | hx
  · rw [measure_mono_null (Iic_subset_Iic.2 hx) h0]
    convert measure_empty (μ := volume)
    refine eq_empty_of_forall_notMem fun t ht => ?_
    exact absurd ((quant_le h0 ht.2.1 ht.2.2 (x := 0)).1.trans_le (show quant μ t ≤ x from ht.1)) (not_lt.2 hx)
  · have e0 : μ (Iic x) = μ (Ioc 0 x) := by
      rw [← Iic_union_Ioc_eq_Iic hx.le]
      refine le_antisymm ((measure_union_le _ _).trans (by rw [h0, zero_add])) (measure_mono subset_union_right)
    have hle : μ (Ioc 0 x) ≤ μ univ := measure_mono (subset_univ _)
    have e1 : quant μ ⁻¹' Iic x ∩ Ioo 0 (μ univ).toReal = Ioc 0 (μ (Ioc 0 x)).toReal ∩ Iio (μ univ).toReal := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2.1, (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (((quant_le h0 h2.1 h2.2).2 hx).1 h1)⟩, h2.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨((quant_le h0 h1.1 h2).2 hx).2 ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h1.2), h1.1, h2⟩
    have hc : (μ (Ioc 0 x)).toReal ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hle
    have e2 : volume (Ioc 0 (μ (Ioc 0 x)).toReal ∩ Iio (μ univ).toReal) = ENNReal.ofReal (μ (Ioc 0 x)).toReal := by
      refine le_antisymm ((measure_mono inter_subset_left).trans (by rw [Real.volume_Ioc, sub_zero])) ?_
      refine le_trans (by rw [Real.volume_Ioo, sub_zero]) (measure_mono (s := Ioo 0 (μ (Ioc 0 x)).toReal) fun t ht => ?_)
      exact ⟨⟨ht.1, ht.2.le⟩, ht.2.trans_le hc⟩
    rw [e1, e2, ENNReal.ofReal_toReal (measure_ne_top _ _), e0]

/-! ## The uniform tag -/

/-- `Y ∫_0^1 g(uY) du = ∫_0^Y g`, for every function. -/
theorem uniform_scale {Y : ℝ} (hY : 0 < Y) (g : ℝ → ℝ≥0∞) :
    ENNReal.ofReal Y * ∫⁻ u in Icc (0 : ℝ) 1, g (u * Y) = ∫⁻ y in Ioo 0 Y, g y := by
  have he : MeasurableEmbedding fun u : ℝ => u * Y := (Homeomorph.mulRight₀ Y hY.ne').measurableEmbedding
  have h1 : volume = ENNReal.ofReal Y • (volume : Measure ℝ).map fun u => u * Y := by
    rw [← abs_of_pos hY]; simpa [abs_of_pos hY] using (Real.smul_map_volume_mul_right hY.ne').symm
  have h2 : (fun u : ℝ => u * Y) ⁻¹' Icc 0 Y = Icc 0 1 := by
    ext u; simp only [mem_preimage, mem_Icc]
    exact ⟨fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩, fun h => ⟨by nlinarith [h.1], by nlinarith [h.2]⟩⟩
  conv_rhs => rw [restrict_Ioo_eq_restrict_Icc, h1, Measure.restrict_smul, lintegral_smul_measure, he.restrict_map, he.lintegral_map, h2]
  rfl

end MoT.S24N6C
