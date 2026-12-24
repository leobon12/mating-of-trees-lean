import MoT.S34J1Def
import MoT.S03A4
import MoT.SrfGroup

/-!
# Pieces 34.J1 and 35.S3b, part A: two good charts give every chart

`Full2.nice`: if the length of `f` is good on the whole line and at the root, then it is good in the chart of every real Möbius map, and is the image
of the length of `f`. Deterministic, from 3.A4 (`edge_chart`) and the gluing of 3.A2 (`edge_glue`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S34J1

open MoT.Anc MoT.Sk03 QuantumZipper.CA

variable {γ : ℝ} {f : HField} {p q r s : ℝ}

theorem flat {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem conf_mob (h : 0 < p * s - q * r) : Conf (realMobius p q r s) hWin hWin := by
  refine ⟨fun z hz => ?_, (bijOn_realMobius_H h).injOn, (bijOn_realMobius_H h).mapsTo⟩
  have h0 := realMobius_denom_ne_zero h hz
  unfold realMobius
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) * z + q) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * z + s) z := by fun_prop
  exact (h1.div h2 h0).differentiableWithinAt

theorem edgeChart_mob (h : 0 < p * s - q * r) :
    EdgeChart (realMobius p q r s) hWin hWin {x | r * x + s ≠ 0} univ (lineMob p q r s) := by
  have ho : IsOpen {x : ℝ | r * x + s ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  refine ⟨conf_mob h, flat ho, fun x hx => ⟨mem_univ _, ?_⟩⟩
  have hx' : (r : ℂ) * x + s ≠ 0 := by exact_mod_cast hx
  have h1 : ContinuousAt (realMobius p q r s) (x : ℂ) := by
    unfold realMobius
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hx'
  have h2 : realMobius p q r s x = (lineMob p q r s x : ℂ) := by unfold realMobius lineMob; push_cast; rfl
  rw [← h2]
  exact h1.tendsto.mono_left nhdsWithin_le_nhds

/-- The part of the line which one chart sees. -/
theorem part_mob (hγ : γ ∈ Ioo 0 2) (h : 0 < p * s - q * r) (hf : EdgeGood γ univ f) :
    EdgeGood γ {x | r * x + s ≠ 0} (chg γ hWin (realMobius p q r s) f) ∧
      ∀ B ⊆ {x | r * x + s ≠ 0}, MeasurableSet B →
        edgeLen γ {x | r * x + s ≠ 0} (chg γ hWin (realMobius p q r s) f) B = edgeLen γ univ f (lineMob p q r s '' B) :=
  (S03A4.edge_chart hγ (flat isOpen_univ) hf (edgeChart_mob h)).2.2

theorem chg_eqOn {g₁ g₂ : ℂ → ℂ} (h : EqOn g₁ g₂ IGBlueprint.H) (f : HField) : chg γ hWin g₁ f = chg γ hWin g₂ f := by
  have hd := h.deriv hWin.isOpen
  exact Lib.N21_2Fin.pullAdd_congr_window f h fun z hz => by simp only [corr, hd hz]

theorem mul_div_add (a b A : ℂ) {D : ℂ} (h : D ≠ 0) : a * (A / D) + b = (a * A + b * D) / D := by
  rw [add_div, mul_div_cancel_right₀ _ h, mul_div_assoc]

theorem mob_comp {p' q' r' s' : ℝ} (h' : 0 < p' * s' - q' * r') :
    EqOn (realMobius p q r s ∘ realMobius p' q' r' s')
      (realMobius (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s')) IGBlueprint.H := fun z hz => by
  have h0 := realMobius_denom_ne_zero h' hz
  simp only [realMobius, Function.comp_apply]
  rw [mul_div_add _ _ _ h0, mul_div_add _ _ _ h0, div_div_div_cancel_right₀ h0]
  push_cast
  congr 1 <;> ring

theorem mob_neg (p q r s : ℝ) : realMobius (-p) (-q) (-r) (-s) = realMobius p q r s := by
  funext z
  simp only [realMobius]
  push_cast
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

theorem chg_mob_mob {p' q' r' s' : ℝ} (h : 0 < p * s - q * r) (h' : 0 < p' * s' - q' * r') (f : HField) :
    chg γ hWin (realMobius p' q' r' s') (chg γ hWin (realMobius p q r s) f) =
      chg γ hWin (realMobius (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s')) f := by
  rw [chg_comp γ (conf_mob h) (conf_mob h')]
  exact chg_eqOn (mob_comp h') f

/-- `f` in the chart of a Möbius map, read from the chart `-1/z`. -/
theorem chg_turned (h : 0 < p * s - q * r) (f : HField) :
    chg γ hWin (realMobius p q r s) f = chg γ hWin (realMobius (-r) (-s) p q) (turned γ f) := by
  unfold turned
  rw [chg_mob_mob (by norm_num) (by linarith), ← mob_neg p q r s]
  congr 2 <;> ring

theorem edge_mono {I J : Set ℝ} (hI : IsOpen I) (hIJ : I ⊆ J) (hf : EdgeGood γ J f) :
    edgeLen γ I f = (edgeLen γ J f).restrict I := by
  have h := (S03A4.edge_restrict (W := hWin) le_rfl (flat hI) hIJ hf.lim).2
  rwa [Lib.N21_2.restrictField_self] at h

/-- Two open parts of the line. -/
theorem edge_union {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hu : I ∪ J = univ) (h1 : EdgeGood γ I f) (h2 : EdgeGood γ J f) :
    EdgeGood γ univ f := by
  have hE : S03A1B.EdgeEvent γ univ f := by
    refine S03A2.edge_glue (flat isOpen_univ) (W := fun _ => hWin) (B := fun n : ℕ => if n = 0 then I else J) (fun _ => le_rfl)
      (fun n => ?_) (fun x _ => ?_) fun n => ?_
    · by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
      exacts [flat hI, flat hJ]
    · rcases (hu ▸ mem_univ x : x ∈ I ∪ J) with hx | hx
      exacts [mem_iUnion.2 ⟨0, by simpa using hx⟩, mem_iUnion.2 ⟨1, by simpa using hx⟩]
    · rw [Lib.N21_2.restrictField_self]
      by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false]
      exacts [⟨h1.lim, h1.bands⟩, ⟨h2.lim, h2.bands⟩]
  refine ⟨hE.lim, hE.bands, fun x _ => ?_⟩
  rcases (hu ▸ mem_univ x : x ∈ I ∪ J) with hx | hx
  exacts [h1.test x hx, h2.test x hx]

theorem lineMob_meas (p q r s : ℝ) : Measurable (lineMob p q r s) := by unfold lineMob; fun_prop

theorem inv_den (h : 0 < p * s - q * r) {x : ℝ} (hx : r * x + s ≠ 0) :
    -r * lineMob p q r s x + p ≠ 0 ∧ lineMob s (-q) (-r) p (lineMob p q r s x) = x := by
  have h1 : -r * lineMob p q r s x + p = (p * s - q * r) / (r * x + s) := by unfold lineMob; field_simp; ring
  have h2 : s * lineMob p q r s x + -q = (p * s - q * r) * x / (r * x + s) := by
    have h3 : lineMob p q r s x * (r * x + s) = p * x + q := div_mul_cancel₀ _ hx
    rw [eq_div_iff hx]; linear_combination s * h3
  have h3 : -r * lineMob p q r s x + p ≠ 0 := by rw [h1]; exact div_ne_zero h.ne' hx
  refine ⟨h3, ?_⟩
  conv_lhs => unfold lineMob
  change (s * lineMob p q r s x + -q) / (-r * lineMob p q r s x + p) = x
  rw [h2, h1, div_div_div_cancel_right₀ hx, mul_div_cancel_left₀ _ h.ne']

theorem image_mob (h : 0 < p * s - q * r) (B : Set ℝ) :
    lineMob p q r s '' (B ∩ {x | r * x + s ≠ 0}) = lineMob s (-q) (-r) p ⁻¹' B ∩ {y | -r * y + p ≠ 0} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨h1, h2⟩ := inv_den h hx'
    exact ⟨by rw [mem_preimage, h2]; exact hx, h1⟩
  · rintro ⟨hy, hy'⟩
    obtain ⟨h1, h2⟩ := inv_den (p := s) (q := -q) (r := -r) (s := p) (by linarith) hy'
    simp only [neg_neg] at h1 h2
    exact ⟨_, ⟨hy, h1⟩, h2⟩

/-- A line has at most one root of `r x + s`, so a set of such points is null for a measure without atoms. -/
theorem null_root {ν : Measure ℝ} (hν : ∀ x, ν {x} = 0) (hrs : r ≠ 0 ∨ s ≠ 0) : ν {x | r * x + s ≠ 0}ᶜ = 0 := by
  by_cases hr : r = 0
  · have : {x : ℝ | r * x + s ≠ 0}ᶜ = ∅ := by
      ext x; simpa [hr] using hrs
    rw [this]; exact measure_empty
  · refine measure_mono_null (fun x hx => ?_) (hν (-s / r))
    have : r * x + s = 0 := by simpa using hx
    show x = -s / r
    rw [eq_div_iff hr]; linarith

/-- **Two good charts give every chart.** -/
theorem Full2.mob (hγ : γ ∈ Ioo 0 2) (H : Full2 γ f) (h : 0 < p * s - q * r) :
    Full1 γ (chg γ hWin (realMobius p q r s) f) ∧
      edgeLen γ univ (chg γ hWin (realMobius p q r s) f) = (edgeLen γ univ f).map (lineMob s (-q) (-r) p) := by
  set f' := chg γ hWin (realMobius p q r s) f with hf'
  have hI : IsOpen {x : ℝ | r * x + s ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hK : IsOpen {x : ℝ | p * x + q ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨a1, a2⟩ := part_mob hγ h H.1.1
  have h' : 0 < -r * q - -s * p := by linarith
  obtain ⟨b1, b2⟩ := part_mob hγ h' H.2.1
  rw [← chg_turned h f] at b1 b2
  have hu : {x : ℝ | r * x + s ≠ 0} ∪ {x | p * x + q ≠ 0} = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hx
    have : p * s - q * r = 0 := by linear_combination p * hx.1 - r * hx.2
    exact h.ne' this
  have hE := edge_union hI hK hu a1 b1
  have r1 : ∀ B ⊆ {x : ℝ | r * x + s ≠ 0}, MeasurableSet B → edgeLen γ univ f' B = edgeLen γ univ f (lineMob p q r s '' B) :=
    fun B hB hm => by rw [← a2 B hB hm, edge_mono hI (subset_univ _) hE, Measure.restrict_eq_self _ hB]
  have r2 : ∀ B ⊆ {x : ℝ | p * x + q ≠ 0}, MeasurableSet B →
      edgeLen γ univ f' B = edgeLen γ univ (turned γ f) (lineMob (-r) (-s) p q '' B) :=
    fun B hB hm => by rw [← b2 B hB hm, edge_mono hK (subset_univ _) hE, Measure.restrict_eq_self _ hB]
  have h0 : ∀ x, edgeLen γ univ f' {x} = 0 := fun x => by
    rcases (hu ▸ mem_univ x : x ∈ {x : ℝ | r * x + s ≠ 0} ∪ {x | p * x + q ≠ 0}) with hx | hx
    · rw [r1 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.1.2.1 _
    · rw [r2 _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.2.2.1 _
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at h; simp at h
  have hrp : -r ≠ 0 ∨ p ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [neg_eq_zero.1 hc.1, hc.2] at h; simp at h
  have key : ∀ B, MeasurableSet B → edgeLen γ univ f' B = edgeLen γ univ f (lineMob s (-q) (-r) p ⁻¹' B) := fun B hB => by
    rw [← measure_inter_conull (null_root h0 hrs), r1 _ inter_subset_right (hB.inter hI.measurableSet), image_mob h,
      measure_inter_conull (null_root H.1.2.1 hrp)]
  refine ⟨⟨hE, h0, fun B _ hB hne => ?_⟩, Measure.ext fun B hB => ?_⟩
  · -- a nonempty open set meets the part which the first chart sees in an open set
    rw [key B hB.measurableSet, ← measure_inter_conull (null_root H.1.2.1 hrp)]
    have hO : IsOpen {y : ℝ | -r * y + p ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    have hc : ContinuousOn (lineMob s (-q) (-r) p) {y : ℝ | -r * y + p ≠ 0} := by
      unfold lineMob
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => hy
    have hop : IsOpen (lineMob s (-q) (-r) p ⁻¹' B ∩ {y : ℝ | -r * y + p ≠ 0}) := by
      rw [inter_comm]; exact hc.isOpen_inter_preimage hO hB
    refine H.1.2.2 _ (subset_univ _) hop ?_
    rw [← image_mob h]
    refine Nonempty.image _ ?_
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have hsub : B ⊆ {x : ℝ | r * x + s ≠ 0}ᶜ := fun x hx hx' => by
      have : x ∈ (∅ : Set ℝ) := hem ▸ ⟨hx, hx'⟩
      exact this
    have hv : volume B = 0 := measure_mono_null hsub (null_root (fun x => Real.volume_singleton) hrs)
    exact (hB.measure_pos volume hne).ne' hv
  · rw [Measure.map_apply (lineMob_meas _ _ _ _) hB, key B hB]

theorem rootLen_eq (γ : ℝ) (f : HField) : For.rootLen γ f = edgeLen γ univ f := (edgeLen_half γ univ f).symm

theorem Full2.nice (hγ : γ ∈ Ioo 0 2) (H : Full2 γ f) : Nice γ f := by
  refine ⟨?_, by rw [rootLen_eq]; exact H.1.2, fun p q r s h => by rw [rootLen_eq, rootLen_eq]; exact (H.mob hγ h).2⟩
  rw [rootLen_eq]
  have h1 : edgeLen γ univ f (Icc (-1) 1) < ⊤ := H.1.1.lim.2.1 _ isCompact_Icc (subset_univ _)
  have h2 : edgeLen γ univ (turned γ f) (Icc (-1) 1) < ⊤ := H.2.1.lim.2.1 _ isCompact_Icc (subset_univ _)
  have h3 : edgeLen γ univ (turned γ f) = (edgeLen γ univ f).map (lineMob 0 (- -1) (-1) 0) := (H.mob hγ (by norm_num)).2
  rw [h3, Measure.map_apply (lineMob_meas _ _ _ _) measurableSet_Icc] at h2
  refine (measure_mono (t := Icc (-1) 1 ∪ lineMob 0 (- -1) (-1) 0 ⁻¹' Icc (-1) 1) fun x _ => ?_).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩))
  by_cases hx : |x| ≤ 1
  · exact Or.inl (abs_le.1 hx)
  · refine Or.inr (abs_le.1 (?_ : |lineMob 0 (- -1) (-1) 0 x| ≤ 1))
    push Not at hx
    have : lineMob 0 (- -1) (-1) 0 x = -x⁻¹ := by unfold lineMob; rw [zero_mul, zero_add, add_zero, neg_neg, neg_one_mul, one_div, inv_neg]
    rw [this, abs_neg, abs_inv]
    exact inv_le_one_of_one_le₀ hx.le

/-- The event does not depend on the chart. -/
theorem Full2.chart (hγ : γ ∈ Ioo 0 2) (H : Full2 γ f) (h : 0 < p * s - q * r) : Full2 γ (chg γ hWin (realMobius p q r s) f) := by
  refine ⟨(H.mob hγ h).1, ?_⟩
  unfold turned
  rw [chg_mob_mob h (by norm_num)]
  exact (H.mob hγ (by linarith)).1

end MoT.S34J1
