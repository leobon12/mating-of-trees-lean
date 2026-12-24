import MoT.S34J1C
import MoT.GENF
import MoT.S33P1

/-! # Definitions and lemmas for `S34J1D` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.Sk03 MoT.For MoT.Zip MoT.Sk33 QuantumZipper.CA

variable {γ : ℝ} {f : HField}

theorem Zrange (hγ : Range γ) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

theorem drift_pos (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < wedgeDrift γ 2 := by
  unfold wedgeDrift
  exact div_pos (by nlinarith [hγ.1, hγ.2]) hγ.1

theorem ex_of_ae {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, p x := by
  by_contra hne
  push Not at hne
  have h1 : volume (Ioo a b) = 0 := measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-! ## Another opening mark -/

section Lock
attribute [local irreducible] openAt resize

theorem meas_first (γ : ℝ) : Measurable fun q : (ℝ × ℝ) × HField => openAt γ .left (resize γ (q.1.1 + q.1.2) q.2) q.1.2 := by
  have a1 : Measurable fun q : (ℝ × ℝ) × HField => resize γ (q.1.1 + q.1.2) q.2 :=
    (measurable_resize γ).comp ((measurable_fst.fst.add measurable_fst.snd).prodMk measurable_snd)
  exact (measurable_openAt γ .left).comp (a1.prodMk measurable_fst.snd)

theorem meas_second (γ l : ℝ) : Measurable fun q : ℝ × HField => openAt γ .left (resize γ l q.2) q.1 := by
  have a1 : Measurable fun q : ℝ × HField => resize γ l q.2 := (measurable_resize γ).comp (measurable_const.prodMk measurable_snd)
  exact (measurable_openAt γ .left).comp (a1.prodMk measurable_fst)

theorem meas_third (γ d : ℝ) : Measurable fun g : HField => openAt γ .left g d := by
  have a1 : Measurable fun g : HField => (g, d) := measurable_id.prodMk measurable_const
  exact (measurable_openAt γ .left).comp a1

theorem meas_fourth (γ l : ℝ) : Measurable (resize γ l) := by
  have a1 : Measurable fun g : HField => (l, g) := measurable_const.prodMk measurable_id
  exact (measurable_resize γ).comp a1

theorem reroot (hγ : Range γ) {A : Set HField} (hA : MeasurableSet A)
    (hdil : ∀ a : ℝ, 0 < a → ∀ f, chg γ hWin (mulChart a) f ∈ A ↔ f ∈ A) (hae : ∀ᵐ f ∂diskField γ 2, f ∈ A) :
    ∃ l : ℝ, 0 < l ∧ ∀ᵐ h ∂diskSeed γ, ∀ᵐ d ∂(volume : Measure ℝ), 0 < d → d < l → openAt γ .left (resize γ l h) d ∈ A := by
  have hP := MoT.GEN.isProb_diskSeed (Zrange hγ)
  let F : Bead γ → Prop := Quot.lift (fun p : Dec hWin 0 => p.1 ∈ A) (by
    rintro p _ ⟨a, ha, rfl⟩
    exact propext (hdil a ha p.1).symm)
  let B : Set (Bead γ) := {b | F b}
  have hB : MeasurableSet B := by
    have : MeasurableSet (Quot.mk _ ⁻¹' B : Set (Dec hWin 0)) := measurable_fst hA
    exact this
  have hBA : ∀ g, Bead.of γ g ∈ B ↔ g ∈ A := fun g => Iff.rfl
  obtain ⟨C, hC, h33⟩ := MoT.S33P1.disk_open hγ
  have h1 := h33 .left (fun q => Bᶜ.indicator 1 q.2.2.1) ((measurable_one.indicator hB.compl).comp measurable_snd.snd.fst)
  have h0 : ∫⁻ g, Bᶜ.indicator (1 : Bead γ → ℝ≥0∞) (Bead.of γ g) ∂diskField γ 2 = 0 := by
    rw [← lintegral_zero (μ := diskField γ 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with g hg
    exact indicator_of_notMem (show Bead.of γ g ∉ Bᶜ from fun h => h ((hBA g).2 hg)) _
  -- the bad set, with all parameters
  have hφ := meas_first γ
  set S : Set ((ℝ × ℝ) × HField) := (fun q => openAt γ .left (resize γ (q.1.1 + q.1.2) q.2) q.1.2) ⁻¹' Aᶜ with hS
  have hSm : MeasurableSet S := hφ hA.compl
  set K : ℝ × ℝ → ℝ≥0∞ := fun q => diskSeed γ (Prod.mk q ⁻¹' S) with hK
  have hKm : Measurable K := measurable_measure_prodMk_left hSm
  have h2 : ∀ a d : ℝ, ∫⁻ g, Bᶜ.indicator (1 : Bead γ → ℝ≥0∞) (Bead.of γ (openAt γ .left g d)) ∂diskAt γ 2 (a + d) = K (a, d) := fun a d => by
    have m1 := meas_fourth γ (a + d)
    have m2 := meas_third γ d
    have m3 : Measurable fun g => Bᶜ.indicator (1 : Bead γ → ℝ≥0∞) (Bead.of γ (openAt γ .left g d)) :=
      (measurable_one.indicator hB.compl).comp ((Bead.measurable_of γ).comp m2)
    have e0 := lintegral_map (μ := diskSeed γ) m3 m1
    rw [diskAt_eq_resize, e0, hK]
    have e : ∀ h, Bᶜ.indicator (1 : Bead γ → ℝ≥0∞) (Bead.of γ (openAt γ .left (resize γ (a + d) h) d)) =
        (Prod.mk (a, d) ⁻¹' S).indicator 1 h := fun h => by
      by_cases hh : openAt γ .left (resize γ (a + d) h) d ∈ A
      · rw [indicator_of_notMem (show Bead.of γ (openAt γ .left (resize γ (a + d) h) d) ∉ Bᶜ from fun h' => h' ((hBA _).2 hh)),
          indicator_of_notMem (show h ∉ Prod.mk (a, d) ⁻¹' S from fun h' => h' hh)]
      · rw [indicator_of_mem (show Bead.of γ (openAt γ .left (resize γ (a + d) h) d) ∈ Bᶜ from fun h' => hh ((hBA _).1 h')),
          indicator_of_mem (show h ∈ Prod.mk (a, d) ⁻¹' S from hh)]
        rfl
    simp only [e]
    exact lintegral_indicator_one (measurable_prodMk_left hSm)
  simp only [h2] at h1
  rw [h0] at h1
  have m3 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (C * (q.1 + q.2) ^ (-1 - pIdx γ)) * K q := by
    refine Measurable.mul (ENNReal.measurable_ofReal.comp ?_) hKm
    exact ((measurable_fst.add measurable_snd).pow_const _).const_mul _
  have h3 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0)) m3)).1 h1.symm
  set Pr : ℝ → ℝ → Prop := fun a d => 0 < a → 0 < d → K (a, d) = 0 with hPr
  have hPm : MeasurableSet {q : ℝ × ℝ | Pr q.1 q.2} := by
    have : {q : ℝ × ℝ | Pr q.1 q.2} = {q | 0 < q.1}ᶜ ∪ ({q | 0 < q.2}ᶜ ∪ K ⁻¹' {0}) := by
      ext q; simp only [hPr, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]; tauto
    rw [this]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      ((measurableSet_lt measurable_const measurable_snd).compl.union (hKm (measurableSet_singleton 0)))
  have h4 : ∀ᵐ a ∂(volume : Measure ℝ), ∀ᵐ d ∂(volume : Measure ℝ), Pr a d := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h3] with a ha
    by_cases h0a : 0 < a
    · have h5 := (lintegral_eq_zero_iff (m3.comp measurable_prodMk_left)).1 (ha h0a)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h5] with d hd _ h0d
      have h6 := hd h0d
      rcases mul_eq_zero.1 (show ENNReal.ofReal (C * (a + d) ^ (-1 - pIdx γ)) * K (a, d) = 0 from h6) with h7 | h7
      · have : 0 < C * (a + d) ^ (-1 - pIdx γ) := mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
        exact absurd (ENNReal.ofReal_eq_zero.1 h7) (not_le.2 this)
      · exact h7
    · exact Eventually.of_forall fun d h => absurd h h0a
  have h5 : ∀ᵐ l ∂(volume : Measure ℝ), ∀ᵐ d ∂(volume : Measure ℝ), Pr (l - d) d := by
    have hm : MeasurableSet {q : ℝ × ℝ | Pr (q.2 - q.1) q.1} := ((measurable_snd.sub measurable_fst).prodMk measurable_fst) hPm
    refine (Measure.ae_ae_comm (p := fun d l => Pr (l - d) d) hm).1 ?_
    filter_upwards [(Measure.ae_ae_comm (p := Pr) hPm).1 h4] with d hd
    exact (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae hd
  obtain ⟨l, hl, h6⟩ := ex_of_ae h5 one_pos
  refine ⟨l, hl.1, ?_⟩
  have hm : MeasurableSet {q : ℝ × HField | 0 < q.1 → q.1 < l → openAt γ .left (resize γ l q.2) q.1 ∈ A} := by
    have a1 := meas_second γ l
    have : {q : ℝ × HField | 0 < q.1 → q.1 < l → openAt γ .left (resize γ l q.2) q.1 ∈ A} = {q | 0 < q.1}ᶜ ∪ ({q | q.1 < l}ᶜ ∪
        (fun q : ℝ × HField => openAt γ .left (resize γ l q.2) q.1) ⁻¹' A) := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [this]
    exact (measurableSet_lt measurable_const measurable_fst).compl.union
      ((measurableSet_lt measurable_fst measurable_const).compl.union (a1 hA))
  refine (Measure.ae_ae_comm (p := fun (d : ℝ) (h : HField) => 0 < d → d < l → openAt γ .left (resize γ l h) d ∈ A) hm).1 ?_
  filter_upwards [h6] with d hd
  by_cases h0d : 0 < d ∧ d < l
  · have h7 := hd (by linarith [h0d.2]) h0d.1
    have h8 : ∀ᵐ h ∂diskSeed γ, h ∉ Prod.mk (l - d, d) ⁻¹' S := measure_eq_zero_iff_ae_notMem.1 h7
    filter_upwards [h8] with h hh _ _
    by_contra hne
    refine hh ?_
    show openAt γ .left (resize γ (l - d + d) h) d ∉ A
    rwa [sub_add_cancel]
  · exact Eventually.of_forall fun h a b => absurd ⟨a, b⟩ h0d

end Lock

/-! ## The whole line -/

theorem field_off (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ f ∂diskField γ 2, GoodOn γ {0}ᶜ f := by
  have h := ((MoT.Sk03.S2f_of hγ).2.1 _ (drift_pos hγ)).2
  filter_upwards [MoT.Sk03.A2b_of hγ (flat isOpen_compl_singleton) h, (MoT.S03A5.diffuse_support hγ).2 _ _ _ (flat isOpen_compl_singleton) h] with f h1 h2
  exact ⟨h1, h2⟩

theorem openPos_left (g : HField) (d : ℝ) : openPos γ .left g d = quant (rootLen γ g) (ENNReal.ofReal d) := by
  unfold openPos quant
  simp only [along_left, Side.sign, neg_neg, one_mul]
  rfl

/-! ## The root -/

theorem seed_ac (hγ : γ ∈ Ioo (0 : ℝ) 2) : maxZero γ (wedgeDrift γ 2) ≪ diskSeed γ ∧ diskSeed γ ≪ maxZero γ (wedgeDrift γ 2) := by
  have hP := MoT.GEN.isProb_diskSeed hγ
  refine ⟨?_, S04C3.norm_ac⟩
  set μ := weight (maxZero γ (wedgeDrift γ 2)) fun h => perimeter γ h ^ (2 * wedgeDrift γ 2 / γ) with hμ
  have e : diskSeed γ = (μ univ)⁻¹ • μ := rfl
  have h0 : (μ univ)⁻¹ ≠ 0 := fun h => by
    have := hP.measure_univ
    rw [e, h, zero_smul] at this
    simp at this
  rw [e]
  refine Measure.AbsolutelyContinuous.smul_right ?_ h0
  rw [hμ]
  unfold weight
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (((S04C3.meas_perimeter γ).pow_const _).ennreal_ofReal).aemeasurable
  · filter_upwards [((MoT.S04C1.tails hγ).2.1 _ (drift_pos hγ)).2.1] with h hh
    have h1 : 0 < perimeter γ h := ENNReal.toReal_pos ((hh.2.2 .left).1.trans_le le_self_add).ne'
      (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h1 _)).ne'

theorem field_eq (γ : ℝ) : diskField γ 2 =
    ((maxZero γ (wedgeDrift γ 2)).prod (maxInt 2 (wedgeDrift γ 2))).map fun p => shift p.1 p.2 := S04C3.bead_prod latH zero_le_two _

instance (γ c : ℝ) : IsProbabilityMeasure (maxZero γ c) := S04C3.prob_zero latH γ zero_le_two c

end MoT.S34J1
