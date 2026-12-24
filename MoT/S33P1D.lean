import MoT.S33P1B
import MoT.Sk33Def

/-!
# 33.P1, part D: the length of the rooted disk on the whole line

`Nice γ h`: the length exists on all of `ℝ`, is finite, without atoms, and positive on intervals. Such a field is a `GoodBead`. By 24.5 the
disk of perimeter `l` is nice: seen from a second sample `c` the point `0` is an ordinary point, and both lengths have the same mass `l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For

variable {γ l : ℝ} {h : HField}

/-- A field with a good finite length on the whole line. -/
structure Nice (γ : ℝ) (h : HField) : Prop where
  ev : EdgeEvent γ univ h
  fin : rootLen γ h univ < ⊤
  atom : ∀ x, rootLen γ h {x} = 0
  supp : ∀ p q : ℚ, p < q → 0 < rootLen γ h (Ioo (p : ℝ) q)

theorem edgeLen_univ (γ : ℝ) (h : HField) : edgeLen γ univ h = rootLen γ h := edgeLen_half γ _ h

/-- Off a point the length on the whole line is the length off this point. -/
theorem root_off (H : EdgeEvent γ univ h) (c : ℝ) : edgeLen γ {c}ᶜ h = (rootLen γ h).restrict {c}ᶜ := by
  have h1 : Vg {c}ᶜ (edgeSeq γ h) ((edgeLen γ univ h).restrict {c}ᶜ) := Vg.restrict H.lim isOpen_compl_singleton (subset_univ _)
  rw [edgeLen_univ] at h1
  exact Vg.unique isOpen_compl_singleton (edgeLen_spec h1) h1

theorem root_eq (H : EdgeEvent γ univ h) (h0 : rootLen γ h {0} = 0) : rootLen γ h = qLen γ h := by
  rw [← edgeLen_zero, root_off H]
  exact (Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h0)).symm

theorem Nice.whole (H : Nice γ h) : rootLen γ h = qLen γ h := root_eq H.ev (H.atom 0)

theorem Nice.pos (H : Nice γ h) {B : Set ℝ} (hB : IsOpen B) (hn : B.Nonempty) : 0 < rootLen γ h B := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB x hx
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine (H.supp p q (by exact_mod_cast hp2.trans hq1)).trans_le (measure_mono fun y hy => hb ?_)
  rw [Real.ball_eq_Ioo]
  exact ⟨hp1.trans hy.1, hy.2.trans hq2⟩

/-- The length follows the affine charts. -/
theorem root_aff (hγ : γ ∈ Ioo 0 2) (H : EdgeEvent γ univ h) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    EdgeEvent γ univ (chg γ hWin (affChart a b) h) ∧ rootLen γ (chg γ hWin (affChart a b) h) = (rootLen γ h).map fun x => (x - b) / a := by
  have h1 := aff_event hγ isOpen_univ H b ha
  rwa [preimage_univ, edgeLen_univ, edgeLen_univ] at h1

theorem Nice.aff (hγ : γ ∈ Ioo 0 2) (H : Nice γ h) {a : ℝ} (b : ℝ) (ha : 0 < a) : Nice γ (chg γ hWin (affChart a b) h) := by
  obtain ⟨h1, h2⟩ := root_aff hγ H.ev b ha
  have hc : Continuous fun x : ℝ => (x - b) / a := by fun_prop
  refine ⟨h1, ?_, fun x => ?_, fun p q hpq => ?_⟩
  · rw [h2, Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ]
    exact H.fin
  · rw [h2, Measure.map_apply hc.measurable (measurableSet_singleton x)]
    refine measure_mono_null (fun y hy => ?_) (H.atom (a * x + b))
    have : (y - b) / a = x := hy
    rw [mem_singleton_iff, ← this]
    field_simp
    ring
  · rw [h2, Measure.map_apply hc.measurable measurableSet_Ioo]
    refine H.pos (isOpen_Ioo.preimage hc) ?_
    have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
    refine ⟨a * ((p + q) / 2) + b, ?_⟩
    have : (a * (((p : ℝ) + q) / 2) + b - b) / a = (p + q) / 2 := by field_simp; ring
    show (a * (((p : ℝ) + q) / 2) + b - b) / a ∈ Ioo _ _
    rw [this]
    constructor <;> linarith

/-- A nice field is a good bead. -/
theorem Nice.good (hγ : γ ∈ Ioo 0 2) (H : Nice γ h) : Sk33.GoodBead γ h where
  whole := H.whole
  banks s := by
    rw [bankTotal_eq, ← H.whole]
    refine ⟨H.pos ?_ ⟨s.sign, ?_⟩, (measure_mono (subset_univ _)).trans_lt H.fin⟩
    · exact isOpen_lt continuous_const (by fun_prop)
    · cases s <;> simp [Side.ray, Side.sign]
  diffuse := ⟨H.atom, fun B _ hB hn => H.pos hB hn⟩
  chart _ b ha := (root_aff hγ H.ev b ha).2

/-- **From two opening marks to the whole line.** -/
theorem nice_of (hγ : γ ∈ Ioo 0 2) (H : h ∈ Fin γ l) (hd : diffuseSupport {0}ᶜ (qLen γ h)) {c : ℝ} (hc : c ≠ 0) (H' : at0 γ h c ∈ Fin γ l) :
    Nice γ h ∧ rootLen γ h univ = ENNReal.ofReal l := by
  have e1 : chg γ hWin (affChart 1 (-c)) (at0 γ h c) = h := by
    unfold at0
    rw [chg_comp γ (S35S4B.confOnto_aff c one_pos).conf (S35S4B.confOnto_aff (-c) one_pos).conf,
      show affChart 1 c ∘ affChart 1 (-c) = id by funext z; simp [affChart], chg_id]
  have h1 := aff_event hγ open_zero H'.1 (-c) one_pos
  have e2 : (fun x : ℝ => 1 * x + -c) ⁻¹' {0}ᶜ = {c}ᶜ := by ext x; simp
  rw [e1, e2, edgeLen_zero] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 : edgeLen γ {c}ᶜ h univ = ENNReal.ofReal l := by
    rw [h3, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, H'.2]
  have hev : EdgeEvent γ univ h := by
    refine edge_glue (flat_half isOpen_univ) (W := fun _ => hWin) (B := fun i : ℕ => if i = 0 then {0}ᶜ else {c}ᶜ) (fun _ => le_rfl)
      (fun i => ?_) (fun x _ => ?_) fun i => ?_
    · exact flat_half (by split_ifs <;> exact isOpen_compl_singleton)
    · by_cases hx : x = 0
      · exact mem_iUnion.2 ⟨1, by simp [hx, hc.symm]⟩
      · exact mem_iUnion.2 ⟨0, by simp [hx]⟩
    · have hr : restrictField hWin h = h := Lib.N21_2.restrictField_self h
      rw [hr]
      split_ifs
      · exact H.1
      · exact h2
  have r0 := root_off hev 0
  have rc := root_off hev c
  rw [edgeLen_zero] at r0
  have hcc : rootLen γ h {c} = 0 := by
    have : qLen γ h {c} = rootLen γ h {c} := by
      rw [r0, Measure.restrict_apply (measurableSet_singleton c), inter_eq_left.2 (by simpa using hc.symm)]
    rw [← this, hd.1]
  have ht : rootLen γ h univ = ENNReal.ofReal l := by
    rw [← measure_add_measure_compl (measurableSet_singleton c), hcc, zero_add, ← h4, rc, Measure.restrict_apply_univ]
  have h00 : rootLen γ h {0} = 0 := by
    have h5 : rootLen γ h {0}ᶜ = ENNReal.ofReal l := by rw [← H.2, r0, Measure.restrict_apply_univ]
    have h6 := measure_compl (μ := rootLen γ h) (isOpen_compl_singleton (x := (0 : ℝ))).measurableSet (by rw [h5]; exact ENNReal.ofReal_ne_top)
    rwa [compl_compl, h5, ht, tsub_self] at h6
  have hw := root_eq hev h00
  refine ⟨⟨hev, by rw [ht]; exact ENNReal.ofReal_lt_top, fun x => by rw [hw]; exact hd.1 x, fun p q hpq => ?_⟩, ht⟩
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  rw [hw]
  refine (hd.2 (Ioo (p : ℝ) q ∩ {0}ᶜ) inter_subset_right (isOpen_Ioo.inter open_zero) ?_).trans_le (measure_mono inter_subset_left)
  by_cases h7 : ((p : ℝ) + q) / 2 = 0
  · exact ⟨(p + 3 * q) / 4, ⟨by linarith, by linarith⟩, fun h8 => by have : ((p : ℝ) + 3 * q) / 4 = 0 := h8; linarith⟩
  · exact ⟨_, ⟨by linarith, by linarith⟩, h7⟩

/-- **The disk of perimeter `l` is nice.** -/
theorem ae_nice (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) :
    ∀ᵐ h ∂diskAt γ 2 l, Nice γ h ∧ rootLen γ h univ = ENNReal.ofReal l := by
  filter_upwards [hR.good, ae_at0 hγ hl hR] with h h1 h2
  have h3 : ∀ᵐ c ∂qLen γ h, c ≠ 0 := by
    rw [ae_iff]; simpa using h1.2.2.1 0
  have h4 : (ae (qLen γ h)).NeBot := by
    rw [ae_neBot]
    intro h5
    have := h1.2.1.2
    rw [h5] at this
    exact (ENNReal.ofReal_pos.2 hl).ne this
  obtain ⟨c, hc, hc'⟩ := (h3.and h2).exists
  exact nice_of (range_mem hγ) h1.2.1 h1.2.2 hc hc'

end MoT.S33P1
