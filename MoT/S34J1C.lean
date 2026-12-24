import MoT.S34J1B
import MoT.S04C3B
import MoT.Sk33Def

/-!
# Pieces 34.J1 and 35.S3b, part C: quantiles of a length, the opening mark

* `mass_quant`: for a finite measure on the line without atoms the point `sInf {s | d ≤ ν(-∞,s]}` has exactly the mass `d` before it;
* `measurable_openAt`: the disk in the chart with the opening mark at the length `d` is a Borel function of the disk and of `d`;
* `aff_good`: the good event and the affine charts, for a part of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.Sk03 MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {f : HField}

/-! ## Quantiles -/

/-- The first point with mass `d` up to it. -/
def quant (ν : Measure ℝ) (d : ℝ≥0∞) : ℝ := sInf {s | d ≤ ν (Iic s)}

section Quant
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℝ≥0∞}

theorem quant_set (h0 : 0 < d) (h1 : d < ν univ) : {s | d ≤ ν (Iic s)}.Nonempty ∧ BddBelow {s | d ≤ ν (Iic s)} := by
  constructor
  · obtain ⟨s, hs⟩ := ((tendsto_measure_Iic_atTop ν).eventually (lt_mem_nhds h1)).exists
    exact ⟨s, hs.le⟩
  · have hA : Antitone fun n : ℕ => Iic (-(n : ℝ)) := fun n m h => Iic_subset_Iic.2 (neg_le_neg (Nat.cast_le.2 h))
    have hE : ⋂ n : ℕ, Iic (-(n : ℝ)) = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      have : x ≤ -(n : ℝ) := mem_iInter.1 hx n
      linarith
    have hT := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iic (-(n : ℝ))) (fun n => measurableSet_Iic.nullMeasurableSet) hA ⟨0, measure_ne_top _ _⟩
    rw [hE, measure_empty] at hT
    obtain ⟨n, hs⟩ := (hT.eventually (gt_mem_nhds h0)).exists
    set s := -(n : ℝ)
    replace hs : ν (Iic s) < d := hs
    refine ⟨s, fun t ht => ?_⟩
    by_contra hlt
    exact (lt_of_le_of_lt (le_trans (show d ≤ ν (Iic t) from ht) (measure_mono (Iic_subset_Iic.2 (not_le.1 hlt).le))) hs).false

theorem mass_quant (ha : ∀ x, ν {x} = 0) (h0 : 0 < d) (h1 : d < ν univ) : ν (Iic (quant ν d)) = d := by
  obtain ⟨hne, hb⟩ := quant_set h0 h1
  apply le_antisymm
  · have e : ν (Iic (quant ν d)) = ν (Iio (quant ν d)) := by
      rw [← Iio_union_right]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [ha, add_zero])) (measure_mono subset_union_left)
    rw [e]
    have hU : Iio (quant ν d) = ⋃ n : ℕ, Iic (quant ν d - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hm : Monotone fun n : ℕ => Iic (quant ν d - 1 / ((n : ℝ) + 1)) := fun n m h => Iic_subset_Iic.2
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by have : (n : ℝ) ≤ m := Nat.cast_le.2 h
                                                                     linarith)) _)
    rw [hU, hm.measure_iUnion]
    refine iSup_le fun n => ?_
    by_contra hlt
    have : quant ν d ≤ quant ν d - 1 / ((n : ℝ) + 1) := csInf_le hb (not_le.1 hlt).le
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have hI : Iic (quant ν d) = ⋂ n : ℕ, Iic (quant ν d + 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_iInter, mem_Iic]
      constructor
      · intro hx n
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro h
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (h n).trans (by linarith)
    have hm : Antitone fun n : ℕ => Iic (quant ν d + 1 / ((n : ℝ) + 1)) := fun n m h => Iic_subset_Iic.2
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by have : (n : ℝ) ≤ m := Nat.cast_le.2 h
                                                                      linarith)) _)
    rw [hI, hm.measure_iInter (fun n => measurableSet_Iic.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne (show quant ν d < quant ν d + 1 / ((n : ℝ) + 1) by linarith)
    exact le_trans hs (measure_mono (Iic_subset_Iic.2 hlt.le))

end Quant

/-- The first point at which a monotone family of measurable functions is above a level is measurable. -/
theorem measurable_first {X : Type} [MeasurableSpace X] {Φ : X → ℝ → ℝ≥0∞} (hm : ∀ s, Measurable fun x => Φ x s) (hmono : ∀ x, Monotone (Φ x))
    {z : X → ℝ≥0∞} (hz : Measurable z) : Measurable fun x => sInf {s | z x ≤ Φ x s} := by
  have hS : ∀ s : ℝ, MeasurableSet {x | z x ≤ Φ x s} := fun s => measurableSet_le hz (hm s)
  set E : Set X := (⋃ n : ℕ, {x | z x ≤ Φ x n}) ∩ ⋃ n : ℕ, {x | z x ≤ Φ x (-(n : ℝ))}ᶜ with hE
  have hEm : MeasurableSet E := (MeasurableSet.iUnion fun n => hS _).inter (MeasurableSet.iUnion fun n => (hS _).compl)
  have h1 : ∀ x ∉ E, sInf {s | z x ≤ Φ x s} = 0 := fun x hx => by
    by_cases ha : ∃ n : ℕ, z x ≤ Φ x n
    · have hb : ∀ n : ℕ, z x ≤ Φ x (-(n : ℝ)) := fun n => by
        by_contra hne
        exact hx ⟨mem_iUnion.2 ha, mem_iUnion.2 ⟨n, hne⟩⟩
      refine Real.sInf_of_not_bddBelow fun ⟨m, hm⟩ => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-m)
      have : m ≤ -(n : ℝ) := hm (hb n)
      linarith
    · have : {s | z x ≤ Φ x s} = ∅ := eq_empty_of_forall_notMem fun s hs => by
        obtain ⟨n, hn⟩ := exists_nat_ge s
        exact ha ⟨n, le_trans hs (hmono x hn)⟩
      rw [this, Real.sInf_empty]
  have h2 : ∀ x ∈ E, ∀ q, sInf {s | z x ≤ Φ x s} < q ↔ ∃ r : ℚ, (r : ℝ) < q ∧ z x ≤ Φ x r := fun x hx q => by
    obtain ⟨ha, hb⟩ := hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    obtain ⟨m, hm⟩ := mem_iUnion.1 hb
    have hbd : BddBelow {s | z x ≤ Φ x s} := ⟨-(m : ℝ), fun t ht => by
      by_contra hlt
      exact hm (le_trans (show z x ≤ Φ x t from ht) (hmono x (not_le.1 hlt).le))⟩
    constructor
    · intro h
      obtain ⟨s, hs, hsq⟩ := exists_lt_of_csInf_lt (s := {s | z x ≤ Φ x s}) ⟨(n : ℝ), hn⟩ h
      obtain ⟨r, hr, hrq⟩ := exists_rat_btwn hsq
      exact ⟨r, hrq, le_trans hs (hmono x hr.le)⟩
    · rintro ⟨r, hr, hr'⟩
      exact (csInf_le hbd hr').trans_lt hr
  refine measurable_of_Iio fun q => ?_
  have e : (fun x => sInf {s | z x ≤ Φ x s}) ⁻¹' Iio q =
      (E ∩ ⋃ r : ℚ, ⋃ _ : (r : ℝ) < q, {x | z x ≤ Φ x r}) ∪ (Eᶜ ∩ {_x | 0 < q}) := by
    ext x
    by_cases hx : x ∈ E
    · simp [hx, h2 x hx q]
    · simp [hx, h1 x hx]
  rw [e]
  exact (hEm.inter (MeasurableSet.iUnion fun r : ℚ => MeasurableSet.iUnion fun _ => hS r)).union (hEm.compl.inter (MeasurableSet.const _))

/-! ## The opening mark -/

theorem measurable_rootLen (γ : ℝ) : Measurable (rootLen γ) := by
  have h := ((MoT.S03A2M.choice_borel γ).2 hWin univ (flat isOpen_univ)).1
  rwa [show (edgeLen γ univ : HField → Measure ℝ) = rootLen γ from funext fun f => (rootLen_eq γ f).symm] at h

theorem along_le (e : Side) (s : ℝ) : MeasurableSet {y | along e y ≤ s} := by
  unfold along; exact measurableSet_le (by fun_prop) measurable_const

theorem measurable_openPos (γ : ℝ) (e : Side) : Measurable fun q : HField × ℝ => openPos γ e q.1 q.2 := by
  have h1 : ∀ s : ℝ, Measurable fun q : HField × ℝ => rootLen γ q.1 {y | along e y ≤ s} := fun s =>
    (Measure.measurable_coe (along_le e s)).comp ((measurable_rootLen γ).comp measurable_fst)
  have h2 : ∀ q : HField × ℝ, Monotone fun s : ℝ => rootLen γ q.1 {y | along e y ≤ s} := fun q s t hst =>
    measure_mono fun y hy => le_trans (show along e y ≤ s from hy) hst
  have h3 : Measurable fun q : HField × ℝ => ENNReal.ofReal q.2 := measurable_snd.ennreal_ofReal
  exact (measurable_first h1 h2 h3).const_mul _

theorem openAt_eq (γ : ℝ) (e : Side) (g : HField) (z : ℝ) : openAt γ e g z = chg γ hWin (affChart 1 (openPos γ e g z)) g := rfl

theorem measurable_openAt (γ : ℝ) (e : Side) : Measurable fun q : HField × ℝ => openAt γ e q.1 q.2 := by
  have h : Measurable fun q : HField × (HField × ℝ) => chg γ hWin (affChart 1 (openPos γ e q.2.1 q.2.2)) q.1 :=
    measurable_aff (Ω := HField × ℝ) γ (a := fun _ => 1) (b := fun q => openPos γ e q.1 q.2) measurable_const (measurable_openPos γ e)
      fun _ => one_pos
  have h2 : Measurable fun q : HField × ℝ => (q.1, q) := measurable_fst.prodMk measurable_id
  have h3 := h.comp h2
  simp only [Function.comp_def] at h3
  simp only [openAt_eq]
  exact h3

theorem measurable_resize (γ : ℝ) : Measurable fun q : ℝ × HField => resize γ q.1 q.2 :=
  S04C3.meas_shift measurable_snd (((measurable_fst.div ((S04C3.meas_perimeter γ).comp measurable_snd)).log).const_mul _)

/-! ## Affine charts for a part of the line -/

/-- The length is good on the part `J`. -/
def GoodOn (γ : ℝ) (J : Set ℝ) (f : HField) : Prop := EdgeGood γ J f ∧ diffuseSupport J (edgeLen γ J f)

theorem aff_good (hγ : γ ∈ Ioo 0 2) {J : Set ℝ} (hJ : IsOpen J) (H : GoodOn γ J f) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    GoodOn γ {x | a * x + b ∈ J} (chg γ hWin (affChart a b) f) := by
  have ho : IsOpen {x : ℝ | a * x + b ∈ J} := hJ.preimage (by fun_prop)
  have hc : EdgeChart (affChart a b) hWin hWin {x | a * x + b ∈ J} J (fun x => a * x + b) := by
    refine ⟨conf_aff b ha, flat ho, fun x hx => ⟨hx, ?_⟩⟩
    have h1 : ContinuousAt (affChart a b) (x : ℂ) := by unfold affChart; fun_prop
    have h2 : affChart a b x = ((a * x + b : ℝ) : ℂ) := by unfold affChart; push_cast; rfl
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨-, -, h3, h4⟩ := S03A4.edge_chart hγ (flat hJ) H.1 hc
  have him : ∀ B : Set ℝ, (fun x => a * x + b) '' B = (fun y => (y - b) / a) ⁻¹' B := fun B => by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [ha.ne'] using hx
    · intro hy
      exact ⟨_, hy, by field_simp; ring⟩
  refine ⟨h3, fun x => ?_, fun B hB hBo hne => ?_⟩
  · by_cases hx : x ∈ {x | a * x + b ∈ J}
    · rw [h4 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.2.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hx) h3.lim.1
  · rw [h4 B hB hBo.measurableSet]
    refine H.2.2 _ ?_ ?_ (hne.image _)
    · rintro _ ⟨x, hx, rfl⟩; exact hB hx
    · rw [him]; exact hBo.preimage (by fun_prop)

theorem goodOn_dil (hγ : γ ∈ Ioo 0 2) {a : ℝ} (ha : 0 < a) : GoodOn γ {0}ᶜ (chg γ hWin (mulChart a) f) ↔ GoodOn γ {0}ᶜ f := by
  have h1 : ∀ {g : HField} {a : ℝ}, 0 < a → GoodOn γ {0}ᶜ g → GoodOn γ {0}ᶜ (chg γ hWin (affChart a 0) g) := fun {g a} ha H => by
    have := aff_good hγ isOpen_compl_singleton H 0 ha
    have e : {x : ℝ | a * x + 0 ∈ ({0}ᶜ : Set ℝ)} = {0}ᶜ := by ext x; simp [ha.ne']
    rwa [e] at this
  rw [chg_id_mul]
  refine ⟨fun H => ?_, h1 ha⟩
  have := h1 (inv_pos.2 ha) H
  rwa [chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * 0 + 0 = 0 by ring, chg_aff_one] at this

end MoT.S34J1
