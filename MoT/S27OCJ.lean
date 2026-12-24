import MoT.S16C3BA
import MoT.S27OCH

/-!
# Piece 27.O2, part J: almost every labelled wedge is good; the properties used do not depend on the presentation of the chain

`Good.same`, `Rooted.same`: two lists of fields with the same chain of surfaces. `ae_Good`: the sample of the wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s : Side} {r r' : RawChain HField}

theorem qLen_zero (γ : ℝ) (h : HField) : qLen γ h {0} = 0 := by
  unfold qLen qLenOn
  split_ifs with he
  · have := he.choose_spec.1
    rwa [compl_compl] at this
  · simp

theorem Nic.dil {h : HField} (H : Nic γ h) {a : ℝ} (ha : 0 < a) : Nic γ (chg γ hWin (mulChart a) h) where
  len := H.len.chg ha
  diffuse := by
    refine ⟨fun x => ?_, fun B hB ho hne => ?_⟩
    · by_cases hx : x = 0
      · subst hx; exact qLen_zero _ _
      · rw [H.len a ha {x} (by simpa using fun e => hx e.symm) (measurableSet_singleton x), image_singleton]
        exact H.diffuse.1 _
    · rw [H.len a ha B hB ho.measurableSet]
      refine H.diffuse.2 _ ?_ ((Homeomorph.mulLeft₀ a ha.ne').isOpenMap _ ho) (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      exact mul_ne_zero ha.ne' (hB hx)
  fin s x := by rw [H.len.initial ha]; exact H.fin s _

theorem tsum_occ (r : RawChain HField) (P : ℕ → Prop) (v : ℕ → ℝ≥0∞) :
    (∑' j, if (r j).isSome ∧ P j then v j else 0) = ∑' j : {j // (r j).isSome}, if P j then v j else 0 := by
  have h := tsum_subtype {j | (r j).isSome} fun j => if P j then v j else 0
  refine Eq.trans (tsum_congr fun j => ?_) h.symm
  by_cases hj : (r j).isSome <;> simp [indicator, hj]

theorem Good.same_data (H : Good γ r) (h : plainBeads γ r = plainBeads γ r') : ∃ e : {m // (r m).isSome} ≃ {m // (r' m).isSome},
    (∀ m, Nic γ (fieldAt r' (e m))) ∧ (∀ m s, bankTotal γ (fieldAt r' (e m)) s = bankTotal γ (fieldAt r m) s) ∧
    (∀ m s, before γ r' s (e m) = before γ r s m) ∧ ∀ m m' : {m // (r m).isSome}, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m') := by
  obtain ⟨e, h1, h2⟩ := S16C3B.sameBeads h
  have h3 : ∀ m s, bankTotal γ (fieldAt r' (e m)) s = bankTotal γ (fieldAt r m) s := fun m s => by
    obtain ⟨a, ha, h4⟩ := h1 m
    rw [h4, (H.bead m m.2).len.total ha]
  refine ⟨e, fun m => ?_, h3, fun m s => ?_, h2⟩
  · obtain ⟨a, ha, h4⟩ := h1 m
    rw [h4]; exact (H.bead m m.2).dil ha
  · unfold before
    rw [tsum_occ, tsum_occ, ← e.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [h3]
    simp only [h2]

theorem Good.same (H : Good γ r) (h : plainBeads γ r = plainBeads γ r') : Good γ r' := by
  obtain ⟨e, h1, h2, h3, h4⟩ := H.same_data h
  have h5 : ∀ {i : ℕ} (hi : (r' i).isSome), ∃ m, (e m : ℕ) = i := fun {i} hi => ⟨e.symm ⟨i, hi⟩, by rw [e.apply_symm_apply]⟩
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_, fun s i hi => ?_, fun s y => ?_⟩
  · obtain ⟨m, rfl⟩ := h5 hi; exact h1 m
  · obtain ⟨m, rfl⟩ := h5 hi
    obtain ⟨m', rfl⟩ := h5 hj
    have k1 : lab r m = lab r m' := le_antisymm (not_lt.1 fun h => absurd ((h4 _ _).1 h) (by rw [hij]; exact lt_irrefl _))
      (not_lt.1 fun h => absurd ((h4 _ _).1 h) (by rw [hij]; exact lt_irrefl _))
    rw [Subtype.ext (H.labels m m' m.2 m'.2 k1)]
  · obtain ⟨m, rfl⟩ := h5 hi; rw [h3]; exact H.start s m m.2
  · obtain ⟨i, hi, hy⟩ := H.top s y
    exact ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2, by rw [h3, h2]; exact hy⟩

theorem Rooted.same (H : Good γ r) (h : plainBeads γ r = plainBeads γ r') {G : Forest γ s} (hG : Rooted γ r s G) : Rooted γ r' s G := by
  obtain ⟨e, h1, h2, h3, h4⟩ := H.same_data h
  refine ⟨hG.reg, hG.dense, fun v hv => ?_⟩
  obtain ⟨i, hi, k1, k2⟩ := hG.root v hv
  exact ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2, by rw [h3]; exact k1, by rw [h3, h2]; exact k2⟩

/-! ## The labelled wedge -/

theorem single_some {h : HField} {i : ℕ} (hi : (RawChain.single h i).isSome) : i = 0 := by
  by_contra h0; simp [RawChain.single, h0] at hi

theorem single_before (h : HField) (s : Side) (i : ℕ) (hi : (RawChain.single h i).isSome) : before γ (RawChain.single h) s i = 0 := by
  unfold before
  rw [ENNReal.tsum_eq_zero]
  intro j
  refine ite_eq_right fun hj => ?_
  rw [single_some hi, single_some hj.1] at hj
  exact lt_irrefl _ hj.2

/-- Infinitely many small beads: some bead ends after `y`. -/
theorem top_of_sum {b : ℕ → ℝ≥0∞} (h : (∑' i, if (r i).isSome then b i else 0) = ⊤) (y : ℝ) :
    ∃ i, (r i).isSome ∧ ENNReal.ofReal y < (∑' j, if (r j).isSome ∧ lab r j < lab r i then b j else 0) + b i ∨ ∃ i j, i ≠ j ∧ (r i).isSome ∧ (r j).isSome ∧ lab r i = lab r j := by
  by_cases hl : ∃ i j, i ≠ j ∧ (r i).isSome ∧ (r j).isSome ∧ lab r i = lab r j
  · exact ⟨0, .inr hl⟩
  have h1 : ENNReal.ofReal y < ∑' i, if (r i).isSome then b i else 0 := by rw [h]; exact ENNReal.ofReal_lt_top
  rw [ENNReal.tsum_eq_iSup_sum] at h1
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 h1
  set S' := S.filter fun i => (r i).isSome with hS'
  have h2 : ∑ i ∈ S, (if (r i).isSome then b i else 0) = ∑ i ∈ S', b i := by rw [hS', Finset.sum_filter]
  rw [h2] at hS
  have hne : S'.Nonempty := by
    by_contra h3
    rw [Finset.not_nonempty_iff_eq_empty.1 h3, Finset.sum_empty] at hS
    exact absurd hS not_lt_zero
  obtain ⟨i, hi, hmax⟩ := S'.exists_max_image (lab r) hne
  have his : (r i).isSome := (Finset.mem_filter.1 hi).2
  refine ⟨i, .inl ⟨his, hS.trans_le ?_⟩⟩
  rw [← Finset.sum_erase_add _ _ hi]
  refine add_le_add_left ?_ _
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (ENNReal.sum_le_tsum (S'.erase i))
  obtain ⟨hji, hj'⟩ := Finset.mem_erase.1 hj
  have hjs := (Finset.mem_filter.1 hj').2
  rw [ite_eq_left ⟨hjs, lt_of_le_of_ne (hmax j hj') fun e => hl ⟨j, i, hji, hjs, his, e⟩⟩]

theorem ae_nic (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ r ∂rawWedge γ W, ∀ i, (r i).isSome → Nic γ (fieldAt r i) := by
  filter_upwards [MoT.GEN.ae_wedge_area_length hγ hW] with r h i hi
  obtain ⟨⟨l, f⟩, hx⟩ := Option.isSome_iff_exists.1 hi
  have e : fieldAt r i = f := by simp [fieldAt, hx]
  obtain ⟨-, h2, -, h4⟩ := h i l f hx
  rw [e]; exact ⟨S16RB.len_of_readings h2, h2.diffuse, h4⟩

/-- One bead, with infinite banks. -/
def Big (γ : ℝ) (r : RawChain HField) : Prop := ∀ i s, (r i).isSome → before γ r s i = 0 ∧ bankTotal γ (fieldAt r i) s = ⊤

/-- Finite banks. -/
def Small (γ : ℝ) (r : RawChain HField) : Prop := ∀ i s, (r i).isSome → bankTotal γ (fieldAt r i) s < ⊤

theorem Small.same (H : Good γ r) (h : plainBeads γ r = plainBeads γ r') (hb : Small γ r) : Small γ r' := fun i s hi => by
  obtain ⟨e, h1, h2, h3, h4⟩ := H.same_data h
  obtain ⟨m, rfl⟩ : ∃ m, (e m : ℕ) = i := ⟨e.symm ⟨i, hi⟩, by rw [e.apply_symm_apply]⟩
  rw [h2]; exact hb m s m.2

/-- **The labelled wedge is good**; it is thick or thin. -/
theorem ae_Good (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    (∀ᵐ r ∂rawWedge γ W, Good γ r ∧ Big γ r) ∨ ∀ᵐ r ∂rawWedge γ W, Good γ r ∧ Small γ r := by
  have h0 := ae_nic hγ hW
  by_cases hw : γ ^ 2 / 2 ≤ W
  · have e : rawWedge γ W = (thickField γ W).map RawChain.single := ite_eq_left hw
    have h1 : ∀ᵐ r ∂rawWedge γ W, ∃ h, RawChain.single h = r ∧ ∀ s, bankTotal γ h s = ⊤ := by
      have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
      have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
      rw [e]
      filter_upwards [S16C3B.ae_map_exists (RawChain.measurable_single (X := HField)) (MoT.GEN.ae_thick_bank hγ hw)] with r ⟨h, hh, hr⟩
      exact ⟨h, hr, hh.2⟩
    left
    filter_upwards [h0, h1] with r a ⟨h, hr, b⟩
    subst hr
    have hf : ∀ i, (RawChain.single h i).isSome → fieldAt (RawChain.single h) i = h := fun i hi => by
      rw [single_some hi]; simp [fieldAt, RawChain.single]
    refine ⟨⟨a, fun i j hi hj _ => by rw [single_some hi, single_some hj], fun s i hi => by rw [single_before h s i hi]; exact ENNReal.zero_lt_top,
      fun s y => ⟨0, by simp [RawChain.single], ?_⟩⟩, fun i s hi => ⟨single_before h s i hi, by rw [hf i hi, b]⟩⟩
    rw [hf 0 (by simp [RawChain.single]), b, add_top]; exact ENNReal.ofReal_lt_top
  · have e : rawWedge γ W = thinRaw γ W := ite_eq_right hw
    have h1 := MoT.GEN.ae_thin hγ hW (not_le.1 hw)
    rw [← e] at h1
    right
    filter_upwards [h0, h1] with r a ⟨b1, b2, _, b4⟩
    refine ⟨⟨a, b2, fun s i hi => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) ((b4 s).1 (lab r i)), fun s y => ?_⟩, fun i s hi => ((b1 i hi).2.2 s).2⟩
    · by_cases hj : (r j).isSome ∧ lab r j < lab r i
      · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩]
      · rw [ite_eq_right hj]; exact zero_le
    · obtain ⟨i, h | h⟩ := top_of_sum (r := r) (b := fun i => bankTotal γ (fieldAt r i) s) (b4 s).2 y
      · exact ⟨i, h⟩
      · obtain ⟨k, j, hij, hi, hj, hl⟩ := h
        exact absurd (b2 k j hi hj hl) hij

end MoT.S27OC
