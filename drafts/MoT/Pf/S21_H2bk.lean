import MoT.Pf.S19_N19_Uc
import MoT.Pf.S21_H2ba
import MoT.Pf.S21_H2bo
import MoT.Pf.S21_H2o
import MoT.Pf.S21_H1a
import MoT.Sec19N3
import MoT.SfcOpen
import MoT.Pf.S19_N19_3
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_N19_3w
import MoT.Pf.S18_main
import MoT.Pf.S17_N1

/-!
# 21.H2, piece 2b: the banks of the blocks, from the cut of the halves

`h21_2_banks_of` is the statement of `MoT.Sec21H.h21_2_banks`, reduced to `FilledCut`, `ShoresAt`, `OrderAt` and `RayAt`
at the listed times. It also uses the anchor statements 18.1 and `curveLaw_balls`, the clock of Section 1 and the block
statement of 19.N19.3.
-/

namespace MoT.Pf.S21_H2b

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT MoT.Sfc MoT.Srf MoT.Anc MoT.S19 MoT.Sec21H MoT.Pf.S19_N19_U MoT.Pf.S21_H1
open scoped NNReal ENNReal unitInterval

/-! ### One length measure and one interval of it -/

section Length

variable {ν : Measure ℝ}

lemma lt_of_pos (hpos : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < ν (Ioo x y)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (hfin : ν (Iic x) < ⊤) : ν (Iic x) < ν (Iic y) := by
  have h1 : ν (Iic x) + ν (Ioo x y) ≤ ν (Iic y) := by
    rw [← measure_union _ measurableSet_Ioo]
    · exact measure_mono (union_subset (Iic_subset_Iic.2 hxy.le) fun w hw => hw.2.le)
    · exact Set.disjoint_left.2 fun w h1 h2 => not_lt.2 (mem_Iic.1 h1) h2.1
  exact (ENNReal.lt_add_right hfin.ne (hpos x y hx hxy hy).ne').trans_le h1

/-- **A bank of one piece.** `B` is the length on the bank in the chart, `u` sends the bank to the wall, and the length of
the bank seen on the wall is the length of the wall on `(α, β)`. -/
lemma bank_facts (hL : Lengthy ν) (hpos : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < ν (Ioo x y)) {B : Measure ℝ}
    (hB : B (Ioi 0)ᶜ = 0) {u : ℝ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hmono : StrictMonoOn u (Ioi 0)) (himg : u '' Ioi 0 = Ioo α β)
    (hmap : ∀ E, MeasurableSet E → B (u ⁻¹' E) = ν (E ∩ Ioo α β)) (hum : AEMeasurable u B) :
    ∃ w : ℝ → ℝ, w 0 = α ∧ (∀ r, 0 < r → w r = u r) ∧ (∀ r, 0 ≤ r → w r ∈ Ico (0 : ℝ) 1) ∧
      (∀ r, 0 ≤ r → ν (Iic α) + B (Ioc 0 r) = ν (Iic (w r))) ∧ ν (Iic α) < ⊤ ∧ (∀ r, B (Ioc 0 r) < ⊤) ∧
      ContinuousOn (fun r => B (Ioc 0 r)) (Ici 0) ∧ StrictMonoOn (fun r => B (Ioc 0 r)) (Ici 0) := by
  have hmem : ∀ r, 0 < r → u r ∈ Ioo α β := fun r hr => himg ▸ mem_image_of_mem u hr
  have hαfin : ν (Iic α) < ⊤ := hL.fin α (hαβ.trans_le hβ)
  have hres : ∀ S : Set ℝ, B (S ∩ Ioi 0) = B S := fun S => by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have : S ⊆ (S ∩ Ioi 0) ∪ (Ioi 0)ᶜ := fun x hx => by
      by_cases h : x ∈ Ioi (0 : ℝ)
      exacts [Or.inl ⟨hx, h⟩, Or.inr h]
    exact (measure_mono this).trans ((measure_union_le _ _).trans (by rw [hB, add_zero]))
  have hIoc : ∀ r, 0 < r → B (Ioc 0 r) = ν (Ioc α (u r)) := by
    intro r hr
    have h1 : u ⁻¹' Iic (u r) ∩ Ioi 0 = Ioc 0 r := by
      ext x
      constructor
      · rintro ⟨hx, hx0⟩
        exact ⟨hx0, (hmono.le_iff_le hx0 hr).1 hx⟩
      · rintro ⟨hx0, hx⟩
        exact ⟨(hmono.le_iff_le hx0 hr).2 hx, hx0⟩
    have h2 : Iic (u r) ∩ Ioo α β = Ioc α (u r) := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨hx'.1, hx⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨hx', hx, hx'.trans_lt (hmem r hr).2⟩
    rw [← h1, hres, hmap _ measurableSet_Iic, h2]
  set w : ℝ → ℝ := fun r => if 0 < r then u r else α with hw
  have hw0 : w 0 = α := by simp [hw]
  have hwp : ∀ r, 0 < r → w r = u r := fun r hr => by simp [hw, hr]
  have hwmem : ∀ r, 0 ≤ r → w r ∈ Ico (0 : ℝ) 1 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [hw0]; exact ⟨hα, hαβ.trans_le hβ⟩
    · rw [hwp r hr]
      exact ⟨hα.trans (hmem r hr).1.le, (hmem r hr).2.trans_le hβ⟩
  have hsum : ∀ r, 0 ≤ r → ν (Iic α) + B (Ioc 0 r) = ν (Iic (w r)) := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · simp [hw0]
    · rw [hwp r hr, hIoc r hr, ← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic (hmem r hr).1.le]
  have hfin : ∀ r, B (Ioc 0 r) < ⊤ := by
    intro r
    rcases le_or_gt r 0 with hr | hr
    · simp [Ioc_eq_empty (not_lt.2 hr)]
    · rw [hIoc r hr]
      exact (measure_mono Ioc_subset_Iic_self).trans_lt (hL.fin _ ((hmem r hr).2.trans_le hβ))
  have hatom : ∀ x : ℝ, B {x} = 0 := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · exact measure_mono_null (singleton_subset_iff.2 (notMem_Ioi.2 hx)) hB
    · have h1 : B (u ⁻¹' {u x}) = 0 := by
        rw [hmap _ (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (hL.atom _)
      exact measure_mono_null (singleton_subset_iff.2 (by simp)) h1
  refine ⟨w, hw0, hwp, hwmem, hsum, hαfin, hfin, ?_, ?_⟩
  · intro r₀ hr₀
    have : NullSingletonClass B := ⟨hatom⟩
    have : IsFiniteMeasure (B.restrict (Ioc 0 (r₀ + 1))) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hfin _⟩
    have h1 := continuous_real_Iic (B.restrict (Ioc 0 (r₀ + 1)))
    have h2 : ∀ r ≤ r₀ + 1, B (Ioc 0 r) = ENNReal.ofReal ((B.restrict (Ioc 0 (r₀ + 1))).real (Iic r)) := by
      intro r hr
      have h3 : B.restrict (Ioc 0 (r₀ + 1)) (Iic r) = B (Ioc 0 r) := by
        rw [Measure.restrict_apply measurableSet_Iic]
        congr 1
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          exact ⟨hx'.1, hx⟩
        · rintro ⟨hx, hx'⟩
          exact ⟨hx', hx, hx'.trans hr⟩
      rw [measureReal_def, h3, ENNReal.ofReal_toReal (hfin r).ne]
    have h4 : ContinuousAt (fun r => B (Ioc 0 r)) r₀ := by
      refine (ENNReal.continuous_ofReal.comp h1).continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds (lt_add_one r₀)] with r hr
      exact (h2 r hr.le).symm
    exact h4.continuousWithinAt
  · intro r hr r' hr' h
    have hr'0 : 0 < r' := lt_of_le_of_lt hr h
    have h1 : w r < w r' := by
      rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr0
      · rw [hw0, hwp r' hr'0]; exact (hmem r' hr'0).1
      · rw [hwp r hr0, hwp r' hr'0]; exact hmono hr0 hr'0 h
    have h2 := lt_of_pos hpos (hwmem r hr).1 h1 (hwmem r' hr').2.le (hL.fin _ (hwmem r hr).2)
    rw [← hsum r hr, ← hsum r' hr'] at h2
    exact (ENNReal.add_lt_add_iff_left hαfin.ne).1 h2

end Length

/-! ### The cut of one half, seen on one wall -/

/-- The pieces of one wall: disjoint intervals in the order of the labels, which carry the whole length. -/
lemma wall_pieces {ν : Measure ℝ} (hL : Lengthy ν) (hpos : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < ν (Ioo x y))
    {listed : ℕ → Prop} [DecidablePred listed] {lb α β : ℕ → ℝ} {T : ℕ → ℝ≥0∞} {μ : ℕ → Measure ℝ}
    (hα : ∀ m, listed m → 0 ≤ α m ∧ α m < β m ∧ β m ≤ 1)
    (hne : ∀ m m', listed m → listed m' → m ≠ m' → lb m ≠ lb m')
    (hpre : ∀ m, listed m → ν (Iic (α m)) = ∑' j, if listed j ∧ lb j < lb m then T j else 0)
    (htot : ∀ m, listed m → ν (Iic (β m)) = (∑' j, if listed j ∧ lb j < lb m then T j else 0) + T m)
    (hsum : (Measure.sum fun m => if listed m then μ m else 0) = ν)
    (hsupp : ∀ m, listed m → μ m (Ioo (α m) (β m))ᶜ = 0) :
    (∀ m, listed m → ∀ E, MeasurableSet E → μ m E = ν (E ∩ Ioo (α m) (β m))) ∧
      ν (Ioo (0 : ℝ) 1 \ ⋃ m ∈ {m | listed m}, Ioo (α m) (β m)) = 0 := by
  have hle : ∀ m m', listed m → listed m' → lb m < lb m' → β m ≤ α m' := by
    intro m m' hm hm' h
    have h1 : ν (Iic (β m)) ≤ ν (Iic (α m')) := by
      rw [htot m hm, hpre m' hm',
        ← tsum_ite_eq m (fun _ => T m), ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hj : j = m
      · subst hj
        simp [hm, h]
      · rw [if_neg hj, add_zero]
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 ⟨h1.1, h1.2.trans h⟩).elim
        · exact zero_le
        · exact le_rfl
    by_contra hc
    have h2 := lt_of_pos hpos (hα m' hm').1 (not_le.1 hc) (hα m hm).2.2
      (hL.fin _ ((hα m' hm').2.1.trans_le (hα m' hm').2.2))
    exact absurd h1 (not_le.2 h2)
  have hdisj : ∀ m j, listed m → listed j → j ≠ m → Disjoint (Ioo (α m) (β m)) (Ioo (α j) (β j)) := by
    intro m j hm hj hjm
    refine Set.disjoint_left.2 fun x h1 h2 => ?_
    rcases lt_or_gt_of_ne (hne j m hj hm hjm) with h | h
    · have := hle j m hj hm h
      linarith [h1.1, h2.2]
    · have := hle m j hm hj h
      linarith [h1.2, h2.1]
  have happ : ∀ E, MeasurableSet E → ν E = ∑' j, (if listed j then μ j else 0) E := fun E hE => by
    rw [← hsum, Measure.sum_apply _ hE]
  refine ⟨fun m hm E hE => ?_, ?_⟩
  · have h1 : μ m E = μ m (E ∩ Ioo (α m) (β m)) :=
      (measure_inter_conull (s := E) (hsupp m hm)).symm
    rw [h1, happ _ (hE.inter measurableSet_Ioo), tsum_eq_single m]
    · rw [if_pos hm]
    · intro j hj
      split_ifs with h
      · refine measure_mono_null ?_ (hsupp j h)
        exact fun x hx hx' => Set.disjoint_left.1 (hdisj m j hm h hj) hx.2 hx'
      · rfl
  · have hm : MeasurableSet (Ioo (0 : ℝ) 1 \ ⋃ m ∈ {m | listed m}, Ioo (α m) (β m)) :=
      measurableSet_Ioo.diff (MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_Ioo)
    rw [happ _ hm, ENNReal.tsum_eq_zero]
    intro j
    split_ifs with h
    · refine measure_mono_null ?_ (hsupp j h)
      exact fun x hx hx' => hx.2 (mem_biUnion (x := j) h hx')
    · rfl

/-- Almost every length is reached inside one of the pieces. -/
lemma cover_ae {ν : Measure ℝ} (hL : Lengthy ν) {J : Set ℕ} {α β : ℕ → ℝ} (hβ : ∀ m ∈ J, β m ≤ 1)
    (hnull : ν (Ioo (0 : ℝ) 1 \ ⋃ m ∈ J, Ioo (α m) (β m)) = 0) :
    ∀ᵐ l : ℝ, 0 < l → ∃ m ∈ J, ∃ x ∈ Ioo (α m) (β m), ν (Iic x) = ENNReal.ofReal l := by
  have : NullSingletonClass ν := ⟨hL.atom⟩
  set f : ℝ → ℝ := fun x => (ν (Iic x)).toReal with hf
  have hfc : ContinuousOn f (Iio 1) := by
    intro x hx
    obtain ⟨c, hxc, hc1⟩ := exists_between (mem_Iio.1 hx)
    have : IsFiniteMeasure (ν.restrict (Iic c)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hL.fin c hc1⟩
    have h1 := continuous_real_Iic (ν.restrict (Iic c))
    refine (h1.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Iic_mem_nhds hxc] with y hy
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
      inter_eq_left.2 (Iic_subset_Iic.2 hy)]
  set b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hb
  have hb1 : ∀ n, b n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hb]; linarith
  set N : ℕ → Set ℝ := fun n => Ioc 0 (f (b n)) \ ⋃ m ∈ J, f '' Ioo (α m) (β m) with hN
  have hsub : ∀ m ∈ J, Ioo (α m) (β m) ⊆ Iio 1 := fun m hm x hx => hx.2.trans_le (hβ m hm)
  have hNm : ∀ n, MeasurableSet (N n) := fun n => by
    refine measurableSet_Ioc.diff (MeasurableSet.biUnion (to_countable _) fun m hm => ?_)
    exact (isPreconnected_Ioo.image f (hfc.mono (hsub m hm))).ordConnected.measurableSet
  have hN0 : ∀ n, volume (N n) = 0 := by
    intro n
    refine volume_lengths (hL.fin _ (hb1 n)) hL.Iic_zero hnull (hNm n) diff_subset fun r hr hrN => ?_
    have hr0 : 0 < r := by
      by_contra h
      have h1 : f r = 0 := by
        simp only [hf]
        rw [measure_mono_null (Iic_subset_Iic.2 (not_lt.1 h)) hL.Iic_zero, ENNReal.toReal_zero]
      have h2 : 0 < f r := hrN.1.1
      exact h2.ne' h1
    refine ⟨⟨hr0, hr.trans_lt (hb1 n)⟩, fun h => ?_⟩
    obtain ⟨m, hm, hrm⟩ := mem_iUnion₂.1 h
    exact hrN.2 (mem_biUnion (x := m) hm (mem_image_of_mem f hrm))
  have hae : ∀ᵐ l : ℝ, ∀ n, l ∉ N n := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hN0 n)
  filter_upwards [hae] with l hl hl0
  obtain ⟨x, hx, hxl⟩ := hL.reach hl0
  obtain ⟨n, hn⟩ : ∃ n, x ≤ b n := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨n, by simp only [hb]; linarith⟩
  have hlf : l ≤ f (b n) := by
    rw [← hxl]
    exact ENNReal.toReal_mono (hL.fin _ (hb1 n)).ne (measure_mono (Iic_subset_Iic.2 hn))
  have h1 : l ∈ ⋃ m ∈ J, f '' Ioo (α m) (β m) := by
    by_contra h
    exact hl n ⟨⟨hl0, hlf⟩, h⟩
  obtain ⟨m, hm, y, hy, hyl⟩ := mem_iUnion₂.1 h1
  refine ⟨m, hm, y, hy, ?_⟩
  rw [← hyl]
  exact (ENNReal.ofReal_toReal (hL.fin _ (hsub m hm hy)).ne).symm

/-! ### The statement -/

/-- **21.H2, piece 2b**, reduced to the cut of the halves at the listed times. -/
theorem h21_2_banks_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (hfilled : ∀ t, FilledCut γ P h ξ t) (hray : ∀ t, RayAt γ P h ξ t)
    (hshores : ∀ t, ShoresAt γ P h ξ t) (horder : ∀ t, OrderAt γ P h ξ t) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let W := onSphere (win (halfImage η a e))
      (∀ V, IsComp W V → ∃ f b, BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) → ∀ i : Side,
        (∀ V, IsComp W V → BankChart γ (h x) η a e i F V) ∧
        ∀ᵐ l : ℝ, 0 < l → ∃ V, IsComp W V ∧ ∃ r > 0, ENNReal.ofReal l =
          bankBefore γ (h x) η a e F (chartSide e i) V + bankLen γ (chg γ hWin (localCoord (F V)) (h x)) (chartSide e i) (Ioc 0 r) := by
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℝ, range T' = range T ∪ range ((↑) : ℚ → ℝ) := by
    refine ⟨Sum.elim T ((↑) : ℚ → ℝ) ∘ (Denumerable.eqv (ℕ ⊕ ℚ)).symm, ?_⟩
    rw [(Denumerable.eqv (ℕ ⊕ ℚ)).symm.surjective.range_comp, Sum.elim_range]
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero⟩
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) T' 0).1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs,
    ae_all_iff.2 fun n => hfilled (T' n), ae_all_iff.2 fun n => hray (T' n), ae_all_iff.2 fun n => hshores (T' n),
    ae_all_iff.2 fun n => horder (T' n), ae_all_iff.2 fun n => MoT.Pf.S19_N19_3w.n19_3_blocks γ hγ P h ξ hC (T' n)]
    with x h18 hx hbx hfil hry hsh hor hbl
  intro a ha e
  rw [← hT'] at ha
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨S, hs⟩ := h18.exists
  obtain ⟨-, hp, hsu, -, -, τ, -, -, hξ⟩ := hx
  have hb : ∀ s t : ℝ, s < t → ∃ z, ∃ ρ > 0,
      (quantumCurve γ (h x) (ξ x)).η ⁻¹' Metric.ball z ρ ⊆ Ioo s t := by
    intro a b hab
    obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
    refine ⟨z, ρ, hρ, fun u hu => ?_⟩
    have h1 : τ.symm u ∈ Ioo (τ.symm a) (τ.symm b) := by
      refine hsub ?_
      show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
      rw [hξ]
      show (quantumCurve γ (h x) (ξ x)).η (τ (τ.symm u)) ∈ Metric.ball z ρ
      rw [τ.apply_symm_apply]
      exact hu
    exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩
  intro η W
  have hn : T' n ∈ markTimes η (TopologicalSpace.denseSeq ℂ) ∪ range T' ∪ range S :=
    Or.inl (Or.inr (mem_range_self n))
  obtain ⟨d, hd, hfill⟩ := hfil n e
  obtain ⟨hcomp, hshore, hpre⟩ := hsh n e d hd
  refine ⟨fun V hV => ?_, fun F hF i => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (hcomp V).1 hV
    obtain ⟨b, hbc, -⟩ := hfill m hm
    exact ⟨_, b, hbc⟩
  set A := outward η (T' n) e with hA
  have hU : ∀ m, (d.out m).isSome → IsComp W (d.piece m).U := fun m hm => (hcomp _).2 ⟨m, hm, rfl⟩
  have hpole : ∀ V, IsComp W V → pole ∉ V := by
    intro V hV hc
    obtain ⟨z, -, rfl⟩ := hV
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hc
    exact OnePoint.coe_ne_infty w hw
  have hch : ∀ m, (d.out m).isSome → ∃ G : SphereMap, G = (d.piece m).F ∧ ∃ v : ℝ, 0 < v ∧
      EqOn (F (d.piece m).U) (G ∘ atInfinity (mulChart (v : ℂ))) (closure half) ∧
      EqOn (localCoord (F (d.piece m).U)) (localCoord G ∘ mulChart v) QuantumZipper.H := by
    intro m hm
    refine ⟨_, rfl, ?_⟩
    obtain ⟨b, ⟨⟨x1, y1, hc1⟩, hb0, hb1, hbt, hbb⟩, -⟩ := hfill m hm
    obtain ⟨b', ⟨x2, y2, hc2⟩, hb0', hb1', hbt', hbb'⟩ := hF _ (hU m hm)
    have hVo : IsOpen (d.piece m).U := hc1.1.1.2.1.1
    have htr : (A.inBlock (d.piece m).U).trace ⊆ closure (d.piece m).U :=
      (((hbl n e).1 _ (hU m hm)).1.2.2).le
    obtain ⟨v, hv, heq, -⟩ := chart_unique hc1.1 hc2.1 (hpole _ (hU m hm)) hb0 hb1 hbt hb0' hb1' hbt'
      (hbb.trans hbb'.symm) (fun G hG => enters_inBlock hp hsu hb (T' n) e htr G (hG.trans hbb'))
    refine ⟨v, hv, ?_, heq⟩
    have h1 : EqOn (F (d.piece m).U) ((d.piece m).F ∘ atInfinity (mulChart (v : ℂ))) half := by
      rintro _ ⟨z, hz, rfl⟩
      have hvz : pt ((v : ℂ) * z) ∈ half := by
        refine ⟨(v : ℂ) * z, ?_, rfl⟩
        show (0 : ℝ) < ((v : ℂ) * z).im
        rw [Complex.im_ofReal_mul]
        exact mul_pos hv hz
      have m1 : F (d.piece m).U (pt z) ∈ (d.piece m).U := hc2.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
      have m2 : (d.piece m).F (pt ((v : ℂ) * z)) ∈ (d.piece m).U := hc1.1.1.2.2.1.mapsTo hvz
      have fin : ∀ p ∈ (d.piece m).U, p = pt (value p) := by
        intro p hp'
        induction p using OnePoint.rec with
        | infty => exact (hpole _ (hU m hm) hp').elim
        | coe w => rfl
      show F (d.piece m).U (pt z) = (d.piece m).F (pt ((v : ℂ) * z))
      rw [fin _ m1, fin _ m2]
      exact congrArg pt (heq hz)
    refine h1.of_subset_closure hc2.1.2 ?_ subset_closure Subset.rfl
    exact hc1.1.2.comp (continuous_dil (Complex.ofReal_ne_zero.2 hv.ne')).continuousOn (dil_mapsTo hv)
  have hreal : ∀ y : ℝ, realPt y ∈ closure half := IGBlueprint.Lib.N9_8.realPt_mem_closure_half
  have h0mem : pt 0 ∈ closure half := by simpa [realPt] using hreal 0
  have hpmem : pole ∈ closure half := IGBlueprint.Lib.N17_2Chart.pole_mem
  have hex : ∀ m, ∃ w : ℝ, 0 < w ∧ ((d.out m).isSome →
      EqOn (F (d.piece m).U) ((d.piece m).F ∘ atInfinity (mulChart (w : ℂ))) (closure half)) := by
    intro m
    by_cases hm : (d.out m).isSome
    · obtain ⟨G, rfl, w, hw, h1, -⟩ := hch m hm
      exact ⟨w, hw, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h => absurd h hm⟩
  choose v hv0 hveq using hex
  set ν : Measure ℝ := wallLen γ (h x) (walk (γ ^ 2) η (T' n) i) with hν
  set κ : Side := chartSide e i with hκ
  have hcol : e.select κ.opp κ = i := by rw [hκ]; cases e <;> cases i <;> rfl
  have hwalls : halfWalls e ![walk (γ ^ 2) η (T' n) .left, walk (γ ^ 2) η (T' n) .right]
      = fun s => walk (γ ^ 2) η (T' n) (e.select s.opp s) := by
    funext s; cases e <;> cases s <;> rfl
  have hwκ : walk (γ ^ 2) η (T' n) (e.select κ.opp κ) = walk (γ ^ 2) η (T' n) i := by rw [hcol]
  have hL : Lengthy ν := lengthy hs hn i
  have hpos : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < ν (Ioo x y) := (hs.common (T' n) hn i).2.2.1
  -- the pieces of the given cut
  have hpiece : ∀ m, (d.out m).isSome → d.idx m = 0 ∧
      IsPiece planeRegion (fun s => walk (γ ^ 2) η (T' n) (e.select s.opp s)) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c, hr, hp', -⟩ := hd.1 m l g hg
    unfold RawChain.single at hr
    split_ifs at hr with h0
    have hc := congrArg (fun z => z.2.2) (Option.some.inj hr)
    dsimp only at hc
    rw [← hc, hwalls] at hp'
    exact ⟨h0, hp'⟩
  -- the same cut in the charts `F`
  let d' : CutData := ⟨d.idx, fun m => ⟨(d.piece m).U, F (d.piece m).U, (d.piece m).a, (d.piece m).b,
    fun s y => (d.piece m).u s (v m * y)⟩,
    fun m => (d.out m).map fun lg => (lg.1, chg γ hWin (localCoord (F (d.piece m).U)) (h x))⟩
  have hsome : ∀ m, (d'.out m).isSome = (d.out m).isSome := fun m => Option.isSome_map
  have hlab : ∀ m, lab d'.out m = lab d.out m := fun m => by
    show ((Option.map _ (d.out m)).map Prod.fst).getD 0 = ((d.out m).map Prod.fst).getD 0
    rw [Option.map_map]
    rfl
  have hfield : ∀ m, (d.out m).isSome → fieldAt d'.out m = chg γ hWin (localCoord (F (d.piece m).U)) (h x) := by
    intro m hm
    obtain ⟨lg, hlg⟩ := Option.isSome_iff_exists.1 hm
    show ((Option.map _ (d.out m)).map Prod.snd).getD 0 = _
    rw [hlg]
    rfl
  have hruns : ∀ m, (d.out m).isSome → ∀ s,
      ChordChart (F (d.piece m).U) (d.piece m).U
        ((walk (γ ^ 2) η (T' n) (e.select s.opp s)).run ((d.piece m).a s))
        ((walk (γ ^ 2) η (T' n) (e.select s.opp s)).run ((d.piece m).b s)) ∧
      RunsAlong (F (d.piece m).U) s (walk (γ ^ 2) η (T' n) (e.select s.opp s)) ((d.piece m).a s) ((d.piece m).b s)
        (fun y => (d.piece m).u s (v m * y)) := by
    intro m hm s
    obtain ⟨⟨-, h1, h2⟩, ha0, hab, hb1, huc, hum, huimg, hrun⟩ := (hpiece m hm).2.2 s
    obtain ⟨b', ⟨x2, y2, hc2⟩, -⟩ := hF _ (hU m hm)
    have hw := hv0 m
    have hmaps : MapsTo (fun y => v m * y) (Ioi 0) (Ioi 0) := fun y hy => mul_pos hw hy
    refine ⟨⟨hc2.1, ?_, ?_⟩, ha0, hab, hb1, huc.comp (continuousOn_const.mul continuousOn_id) hmaps,
      fun y hy z hz hyz => hum (hmaps hy) (hmaps hz) (mul_lt_mul_of_pos_left hyz hw), ?_, fun y hy => ?_⟩
    · rw [hveq m hm h0mem, Function.comp_apply, dil_pt, mul_zero]
      exact h1
    · rw [hveq m hm hpmem]
      exact h2
    · have h3 : (fun y => v m * y) '' Ioi 0 = Ioi 0 := by
        refine Subset.antisymm hmaps.image_subset fun y hy => ?_
        exact ⟨y / v m, div_pos hy hw, mul_div_cancel₀ _ hw.ne'⟩
      rw [← huimg]
      conv_rhs => rw [← h3, image_image]
    · rw [hveq m hm (hreal _), Function.comp_apply]
      show (d.piece m).F (atInfinity (mulChart (v m : ℂ)) (pt ((s.sign * y : ℝ) : ℂ))) = _
      rw [dil_pt, ← Complex.ofReal_mul, mul_left_comm]
      exact hrun _ (hmaps hy)
  have hd' : IsHalfCut γ (h x, ![walk (γ ^ 2) η (T' n) .left, walk (γ ^ 2) η (T' n) .right]) e d' := by
    refine ⟨fun m l g hg => ?_, fun m m' hm hm' hi hUU => ?_, fun j l h' c hr p hp' => ?_, fun m m' hm hm' => ?_⟩
    · obtain ⟨lg, hlg, heq⟩ := Option.map_eq_some_iff.1 hg
      have hm : (d.out m).isSome := by rw [hlg]; rfl
      obtain ⟨l', h', c, hr, hp', -⟩ := hd.1 m lg.1 lg.2 hlg
      have hr' := hr
      unfold RawChain.single at hr'
      split_ifs at hr' with h0
      have hc := congrArg (fun z => z.2.2) (Option.some.inj hr')
      have hh := congrArg (fun z => z.2.1) (Option.some.inj hr')
      dsimp only at hc hh
      refine ⟨l', h', c, hr, ?_, ?_⟩
      · rw [← hc, hwalls]
        exact ⟨(hpiece m hm).2.1, hruns m hm⟩
      · rw [← hh]
        exact (Prod.ext_iff.1 heq).2.symm
    · rw [hsome] at hm hm'
      exact hd.2.1 m m' hm hm' hi hUU
    · obtain ⟨m, hm, h1, h2⟩ := hd.2.2.1 j l h' c hr p hp'
      exact ⟨m, by rw [hsome]; exact hm, h1, h2⟩
    · rw [hsome] at hm hm'
      rw [hlab, hlab]
      exact hd.2.2.2 m m' hm hm'
  obtain ⟨-, hshore', hpre'⟩ := hsh n e d' hd'
  -- the order of the blocks
  have hne_first : ∀ U U', IsComp W U → IsComp W U' → U ≠ U' → A.firstIn U ≠ A.firstIn U' := by
    intro U U' h1 h2 hUU heq
    have hblk : ∀ V, IsComp W V → A.firstIn V < A.lastIn V := by
      intro V hV
      obtain ⟨b, ⟨x2, y2, hc2⟩, -⟩ := hF V hV
      exact (block_ends hc2.1.1.2.1.1 ((hbl n e).1 V hV).1).2.2
    have h3 := (hbl n e).2.1 U U' h1 h2 hUU
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min (hblk U h1) (heq ▸ hblk U' h2))
    exact Set.disjoint_left.1 h3 ⟨hy1, hy2.trans_le (min_le_left _ _)⟩ ⟨heq ▸ hy1, hy2.trans_le (min_le_right _ _)⟩
  have hlab_iff : ∀ m m', (d.out m).isSome → (d.out m').isSome →
      (lab d.out m < lab d.out m' ↔ (d.piece m).a .left < (d.piece m').a .left) := by
    intro m m' hm hm'
    rw [hd.2.2.2 m m' hm hm', (hpiece m hm).1, (hpiece m' hm').1]
    simp
  have hord : ∀ m m', (d.out m).isSome → (d.out m').isSome → (d.piece m).U ≠ (d.piece m').U →
      (lab d.out m < lab d.out m' ↔ A.firstIn (d.piece m).U < A.firstIn (d.piece m').U) := by
    intro m m' hm hm' hUU
    rw [hlab_iff m m' hm hm']
    exact hor n e _ _ (hpiece m hm).2 (hpiece m' hm').2 (hU m hm) (hU m' hm') hUU
  have hUinj : ∀ m m', (d.out m).isSome → (d.out m').isSome → (d.piece m).U = (d.piece m').U → m = m' :=
    fun m m' hm hm' hUU => hd.2.1 m m' hm hm' ((hpiece m hm).1.trans (hpiece m' hm').1.symm) hUU
  have hlabne : ∀ m m', (d'.out m).isSome → (d'.out m').isSome → m ≠ m' → lab d'.out m ≠ lab d'.out m' := by
    intro m m' hm hm' hmm
    rw [hsome] at hm hm'
    rw [hlab, hlab]
    have hUU : (d.piece m).U ≠ (d.piece m').U := fun h => hmm (hUinj m m' hm hm' h)
    rcases lt_or_gt_of_ne (hne_first _ _ (hU m hm) (hU m' hm') hUU) with h1 | h1
    · exact ((hord m m' hm hm' hUU).2 h1).ne
    · exact ((hord m' m hm' hm hUU.symm).2 h1).ne'
  -- the lengths
  have hB0 : ∀ g : HField, bankLen γ g κ (Ioi 0)ᶜ = 0 := fun g => by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
  have hum : ∀ m, (d.out m).isSome → ∀ g : HField, AEMeasurable ((d'.piece m).u κ) (bankLen γ g κ) := by
    intro m hm g
    unfold bankLen
    exact (hruns m hm κ).2.2.2.2.1.aemeasurable measurableSet_Ioi
  have hwall : halfWalls e ![walk (γ ^ 2) η (T' n) .left, walk (γ ^ 2) η (T' n) .right] κ
      = walk (γ ^ 2) η (T' n) i := by rw [hwalls]; exact hwκ
  have hwp := wall_pieces hL hpos (listed := fun m => (d'.out m).isSome = true) (lb := lab d'.out)
    (α := fun m => (d.piece m).a κ) (β := fun m => (d.piece m).b κ)
    (T := fun m => bankTotal γ (fieldAt d'.out m) κ)
    (μ := fun m => (bankLen γ (fieldAt d'.out m) κ).map ((d'.piece m).u κ))
    (fun m hm => by
      rw [hsome] at hm
      have h1 := (hruns m hm κ).2
      exact ⟨h1.1, h1.2.1, h1.2.2.1⟩)
    hlabne
    (fun m hm => by
      have h1 := (hpre' κ m hm).1
      rwa [hwall] at h1)
    (fun m hm => by
      have h1 := (hpre' κ m hm).2
      rwa [hwall] at h1)
    ((hshore' κ).trans (by rw [hwall]))
    (fun m hm => by
      rw [hsome] at hm
      have h1 := (hruns m hm κ).2
      have h2 : (d'.piece m).u κ ⁻¹' (Ioo ((d.piece m).a κ) ((d.piece m).b κ))ᶜ ⊆ (Ioi 0)ᶜ := by
        intro y hy hy0
        exact hy (h1.2.2.2.2.2.1 ▸ mem_image_of_mem _ hy0)
      rw [Measure.map_apply_of_aemeasurable (hum m hm _) measurableSet_Ioo.compl]
      exact measure_mono_null h2 (hB0 _))
  obtain ⟨hμ, hnull⟩ := hwp
  have hbank : ∀ m, (d.out m).isSome →
      let B := bankLen γ (chg γ hWin (localCoord (F (d.piece m).U)) (h x)) κ
      ∃ w : ℝ → ℝ, w 0 = (d.piece m).a κ ∧ (∀ r, 0 < r → w r = (d'.piece m).u κ r) ∧ (∀ r, 0 ≤ r → w r ∈ Ico (0 : ℝ) 1) ∧
        (∀ r, 0 ≤ r → ν (Iic ((d.piece m).a κ)) + B (Ioc 0 r) = ν (Iic (w r))) ∧ ν (Iic ((d.piece m).a κ)) < ⊤ ∧
        (∀ r, B (Ioc 0 r) < ⊤) ∧ ContinuousOn (fun r => B (Ioc 0 r)) (Ici 0) ∧
        StrictMonoOn (fun r => B (Ioc 0 r)) (Ici 0) := by
    intro m hm B
    have h1 := (hruns m hm κ).2
    refine bank_facts hL hpos (hB0 _) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 (fun E hE => ?_) (hum m hm _)
    have h2 := hμ m (by rw [hsome]; exact hm) E hE
    rw [hfield m hm, Measure.map_apply_of_aemeasurable (hum m hm _) hE] at h2
    exact h2
  -- the blocks before a block
  have htimes : ∀ U, IsComp W U → ∀ s, s ∈ timesIn η (T' n) e U ↔ 0 < s ∧ pt (η.η (T' n + e.sign * s)) ∈ U := by
    intro U hUc s
    refine ⟨fun hs' => ⟨hs'.1.lt_of_ne fun h0 => ?_, hs'.2⟩, fun hs' => ⟨hs'.1.le, hs'.2⟩⟩
    obtain ⟨m, hm, rfl⟩ := (hcomp U).1 hUc
    obtain ⟨z, hz, hUz⟩ := (hpiece m hm).2.1
    have h1 : pt (η.η (T' n)) ∈ (d.piece m).U := by simpa [← h0] using hs'.2
    rw [hUz] at h1
    refine (connectedComponentIn_subset _ _ h1).2 (Or.inl ?_)
    have h2 := (hs.ends (T' n) hn (e.select Side.left.opp .left)).1
    exact h2 ▸ ⟨0, unitInterval.zero_mem, rfl⟩
  have htne : ∀ U, IsComp W U → ∃ s, s ∈ timesIn η (T' n) e U := by
    intro U hUc
    obtain ⟨t, ht, htU⟩ := (((hbl n e).1 U hUc).1).1
    obtain ⟨y, hy, rfl⟩ := exists_phr (a := T' n) (e := e) hp ht
    rw [run_outward hp hy] at htU
    unfold outFun at htU
    split_ifs at htU with hy1
    · exact ⟨y / (1 - y), div_nonneg hy.1 (by linarith), by rwa [mul_div_assoc] at htU⟩
    · exact (hpole U hUc htU).elim
  have hearl : ∀ U U', IsComp W U → IsComp W U' → U ≠ U' → (Earlier η (T' n) e U' U ↔ A.firstIn U' < A.firstIn U) := by
    intro U U' h1 h2 hUU
    have key : ∀ V V', IsComp W V → IsComp W V' → A.firstIn V < A.firstIn V' → Earlier η (T' n) e V V' := by
      intro V V' k1 k2 k3 s hs1 t ht1
      exact (hbl n e).2.2.1 V V' k1 k2 k3 s ((htimes V k1 s).1 hs1) t ((htimes V' k2 t).1 ht1)
    refine ⟨fun hE => ?_, key U' U h2 h1⟩
    rcases lt_or_gt_of_ne (hne_first _ _ h2 h1 hUU.symm) with h3 | h3
    · exact h3
    · obtain ⟨s, hs1⟩ := htne U h1
      obtain ⟨t, ht1⟩ := htne U' h2
      exact absurd (hE t ht1 s hs1) (not_lt.2 (key U U' h1 h2 h3 s hs1 t ht1).le)
  have hbefore : ∀ m, (d.out m).isSome →
      bankBefore γ (h x) η (T' n) e F κ (d.piece m).U = ν (Iic ((d.piece m).a κ)) := by
    intro m hm
    have h1 := (hpre' κ m (by rw [hsome]; exact hm)).1
    rw [hwall] at h1
    show _ = ν (Iic ((d'.piece m).a κ))
    rw [h1]
    set J : Set ℕ := {j | (d'.out j).isSome = true ∧ lab d'.out j < lab d'.out m} with hJ
    have h2 : prefixLen γ d'.out κ m = ∑' j : J, bankTotal γ (fieldAt d'.out j) κ := by
      rw [tsum_subtype J (fun j => bankTotal γ (fieldAt d'.out j) κ)]
      refine tsum_congr fun j => ?_
      rw [indicator_apply]
      rfl
    have hJm : ∀ j ∈ J, (d.out j).isSome ∧ lab d.out j < lab d.out m := fun j hj => by
      have h3 := hj.1
      have h4 := hj.2
      rw [hsome] at h3
      rw [hlab, hlab] at h4
      exact ⟨h3, h4⟩
    have hJU : ∀ j ∈ J, (d.piece j).U ≠ (d.piece m).U := fun j hj hUU => by
      have h3 := hUinj j m (hJm j hj).1 hm hUU
      exact (h3 ▸ (hJm j hj).2).false
    let f : J → {V' : Region // IsComp (onSphere (win (halfImage η (T' n) e))) V' ∧ V' ≠ (d.piece m).U ∧
        Earlier η (T' n) e V' (d.piece m).U} := fun j =>
      ⟨(d.piece j).U, hU j (hJm j j.2).1, hJU j j.2,
        (hearl _ _ (hU m hm) (hU j (hJm j j.2).1) (hJU j j.2).symm).2
          ((hord j m (hJm j j.2).1 hm (hJU j j.2)).1 (hJm j j.2).2)⟩
    have hf : Function.Bijective f := by
      refine ⟨fun j k hjk => Subtype.ext ?_, fun V' => ?_⟩
      · exact hUinj j k (hJm j j.2).1 (hJm k k.2).1 (congrArg Subtype.val hjk)
      · obtain ⟨V', hV', hVV, hE⟩ := V'
        obtain ⟨j, hj, rfl⟩ := (hcomp V').1 hV'
        have h3 := (hord j m hj hm hVV).2 ((hearl _ _ (hU m hm) hV' hVV.symm).1 hE)
        refine ⟨⟨j, by rw [hsome]; exact hj, by rw [hlab, hlab]; exact h3⟩, rfl⟩
    rw [h2]
    unfold bankBefore
    rw [← (Equiv.ofBijective f hf).tsum_eq]
    refine tsum_congr fun j => ?_
    rw [hfield j (hJm j j.2).1]
    rfl
  refine ⟨fun V hV => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (hcomp V).1 hV
    obtain ⟨b, ⟨⟨x1, y1, hc1⟩, -, -, hbt, hbb⟩, hend⟩ := hfill m hm
    have hland := block_landing (c := η) (a := T' n) (e := e) hp hsu hb hc1.1 hc1.1.1.2.1.1 (hpole _ (hU m hm))
      ((hbl n e).1 _ (hU m hm)).1 hbt hbb hend
    have hsub : landing η (T' n) e (F (d.piece m).U) ⊆
        (fun q => (atInfinity (mulChart (v m : ℂ)) q.1, q.2)) ⁻¹' landing η (T' n) e (d.piece m).F := by
      have hvne : (v m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hv0 m).ne'
      refine closure_minimal (fun q hq => subset_closure ⟨hq.1, ?_, ?_⟩)
        (isClosed_closure.preimage (((continuous_dil hvne).comp continuous_fst).prodMk continuous_snd))
      · obtain ⟨z, hz, hzq⟩ := hq.2.1
        refine ⟨(v m : ℂ) * z, ?_, by show _ = atInfinity (mulChart (v m : ℂ)) q.1; rw [← hzq]; rfl⟩
        show (0 : ℝ) < ((v m : ℂ) * z).im
        rw [Complex.im_ofReal_mul]
        exact mul_pos (hv0 m) hz
      · exact (hveq m hm (subset_closure hq.2.1)).symm.trans hq.2.2
    obtain ⟨w, hw0, hwp, hwmem, hsum, hfin0, hfin, hcont, hmono⟩ := hbank m hm
    refine ⟨fun u w1 w2 h1 h2 => ?_, fun u h1 s hs1 => hland.2 u (hsub h1) s hs1, ?_, hfin, hcont, hmono,
      fun r hr => ?_⟩
    · have hinj : Function.Injective (atInfinity (mulChart (v m : ℂ))) :=
        ((Homeomorph.mulLeft₀ (v m : ℂ) (Complex.ofReal_ne_zero.2 (hv0 m).ne')).onePointCongr).injective
      exact hinj (hland.1 u _ _ (hsub h1) (hsub h2))
    · rw [hbefore m hm]; exact hfin0
    · have h1 : F (d.piece m).U (realPt (κ.sign * r)) = (walk (γ ^ 2) η (T' n) i).run (w r) := by
        rcases hr.eq_or_lt with rfl | hr
        · rw [hw0, mul_zero, ← hwκ, show realPt 0 = pt 0 by simp [realPt]]
          exact (hruns m hm κ).1.2.1
        · rw [hwp r hr, ← hwκ]
          exact (hruns m hm κ).2.2.2.2.2.2.2 r hr
      rw [h1, hry n i (w r) (hwmem r hr), hbefore m hm, hL.Icc_eq, hsum r hr]
  · filter_upwards [cover_ae hL (J := {m | (d.out m).isSome = true}) (α := fun m => (d.piece m).a κ)
      (β := fun m => (d.piece m).b κ) (fun m hm => (hruns m hm κ).2.2.2.1)
      (by simpa only [hsome] using hnull)] with l hl hl0
    obtain ⟨m, hm, y, hy, hyl⟩ := hl hl0
    obtain ⟨w, hw0, hwp, hwmem, hsum, -⟩ := hbank m hm
    obtain ⟨r, hr, hry'⟩ : y ∈ (d'.piece m).u κ '' Ioi 0 := by
      rw [(hruns m hm κ).2.2.2.2.2.2.1]; exact hy
    refine ⟨(d.piece m).U, hU m hm, r, hr, ?_⟩
    rw [hbefore m hm, hsum r (le_of_lt hr), hwp r hr, hry', hyl]

end MoT.Pf.S21_H2b
