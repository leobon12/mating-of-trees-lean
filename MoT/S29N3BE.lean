import MoT.S29N3BD
import MoT.S33J1I

/-!
# Piece 29.N3b, part E: almost every position on the line is inside a bead (deterministic)

`inner_ae`: at almost every position `y > 0` of the line of side `e`, the contour at the time `τ_y` is at an inner point of the bank `e` of a bead of the
middle: the beads before a bead `j` fill the positions up to the beginning of `j`, by the sum of their lengths, and no point of the closed chain is
behind all beads.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33P4 MoT.S33J1
open MoT.S29N3A (place place_mem place_bead)

variable {γ : ℝ} {r : RawChain HField} {s : Side} {n m : ℕ}

/-! ## Beginning and end of a bead on a bank -/

/-- The length of the bank before the bead `n`. -/
def before (γ : ℝ) (r : RawChain HField) (s : Side) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n then bankTotal γ (fieldAt r j) s else 0

theorem pos_zero : bankPos γ r s n 0 = before γ r s n := by unfold bankPos before; simp

theorem pos_sup : ⨆ y : ℝ, bankPos γ r s n y = before γ r s n + bankTotal γ (fieldAt r n) s := by
  unfold bankPos before; rw [← ENNReal.add_iSup, S33J1.iSup_bank]

theorem before_le (hn : (r n).isSome) (h : lab r n < lab r m) : before γ r s n + bankTotal γ (fieldAt r n) s ≤ before γ r s m := by
  have h1 : (∑' j, if j = n then bankTotal γ (fieldAt r n) s else 0) = bankTotal γ (fieldAt r n) s := tsum_ite_eq n _
  unfold before
  rw [← h1, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hj : j = n
  · subst hj; simp [hn, h]
  · rw [ite_eq_right hj, add_zero]
    by_cases hj2 : (r j).isSome ∧ lab r j < lab r n
    · rw [ite_eq_left hj2, ite_eq_left ⟨hj2.1, hj2.2.trans h⟩]
    · rw [ite_eq_right hj2]; exact zero_le

/-- Right continuity at the opening mark. -/
theorem pos_start (hf : ∀ y, 0 < y → bankPos γ r s n y < ⊤) {a : ℝ≥0∞} (ha : before γ r s n < a) : ∃ y > 0, bankPos γ r s n y < a := by
  have h1 : bankLen γ (fieldAt r n) s (Ioc 0 1) ≠ ⊤ := ((le_add_left le_rfl).trans_lt (hf 1 one_pos)).ne
  have h2 : ⋂ q > (0 : ℝ), Ioc (0 : ℝ) q = ∅ := by
    ext z
    simp only [mem_Ioc, mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hz : 0 < z
    · exact ⟨z / 2, half_pos hz, fun h => by linarith [h.2]⟩
    · exact ⟨1, one_pos, fun h => hz h.1⟩
  have h3 := tendsto_measure_biInter_gt (μ := bankLen γ (fieldAt r n) s) (s := fun q : ℝ => Ioc 0 q) (a := 0)
    (fun q _ => measurableSet_Ioc.nullMeasurableSet) (fun i j _ hij => Ioc_subset_Ioc_right hij) ⟨1, one_pos, h1⟩
  rw [h2, measure_empty] at h3
  have h4 : Tendsto (bankPos γ r s n) (𝓝[>] 0) (𝓝 (before γ r s n + 0)) := tendsto_const_nhds.add h3
  rw [add_zero] at h4
  obtain ⟨y, hy, hy'⟩ := ((h4.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
  exact ⟨y, hy', hy⟩

/-- The bank vector at a position inside the bead. -/
theorem vec_inside (hn : (r n).isSome) (hf : ∀ y, 0 < y → bankPos γ r s n y < ⊤) {y : ℝ} (h1 : before γ r s n < ENNReal.ofReal y)
    (h2 : ENNReal.ofReal y < before γ r s n + bankTotal γ (fieldAt r n) s) : ∃ z, 0 < z ∧ bankVec γ r s y n = realPt (s.sign * z) := by
  rw [← pos_sup] at h2
  obtain ⟨z, hz⟩ := lt_iSup_iff.1 h2
  have hz0 : 0 < z := by
    by_contra h
    exact not_lt.2 ((S31B4.bankPos_mono r s n (not_lt.1 h)).trans (pos_zero.le.trans h1.le)) hz
  obtain ⟨q, hq, hq'⟩ := pos_start hf h1
  refine ⟨sInf {w | 0 < w ∧ ENNReal.ofReal y ≤ bankPos γ r s n w}, lt_of_lt_of_le hq (le_csInf ⟨z, hz0, hz.le⟩ fun w hw => ?_), ?_⟩
  · by_contra h
    exact not_lt.2 (hw.2.trans (S31B4.bankPos_mono r s n (not_le.1 h).le)) hq'
  · unfold bankVec
    rw [ite_eq_left hn, ite_eq_right (by rw [pos_zero]; exact not_le.2 h1), ite_eq_left ⟨z, hz0, hz.le⟩]

/-- The bank vector behind the bead. -/
theorem vec_behind (hn : (r n).isSome) {y : ℝ} (h : before γ r s n + bankTotal γ (fieldAt r n) s < ENNReal.ofReal y) : bankVec γ r s y n = pole := by
  have h1 : ∀ z, bankPos γ r s n z < ENNReal.ofReal y := fun z => (le_iSup (bankPos γ r s n) z).trans_lt (pos_sup ▸ h)
  unfold bankVec
  rw [ite_eq_left hn, ite_eq_right (not_le.2 (h1 0)), ite_eq_right]
  rintro ⟨z, -, hz⟩; exact not_lt.2 hz (h1 z)

/-- No point of the closed chain is behind all beads. -/
theorem not_behind {q : Pos} (hq : q ∈ pts γ r (noForest γ)) (hn : (r n).isSome) : ∃ j, (r j).isSome ∧ q.2.1 j ≠ pole := by
  have h0 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  rcases hq with rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, ⟨-, i, hi, hS⟩, rfl⟩) | ⟨s, G, t, h, -⟩) | ⟨s, G, v, z, h, -⟩
  · exact ⟨n, hn, h0⟩
  · exact ⟨i, hi, by simp only [beadPt, ite_true]; exact OnePoint.coe_ne_infty _⟩
  · exact ⟨i, hi, by simp only [cutPt, hS, and_false, ite_false]; exact h0⟩
  · simp [noForest] at h
  · simp [noForest] at h

/-! ## The positions before one bead -/

/-- Position `y` is inside the bead `n`. -/
def Inside (γ : ℝ) (r : RawChain HField) (s : Side) (n : ℕ) (y : ℝ) : Prop :=
  (r n).isSome ∧ before γ r s n < ENNReal.ofReal y ∧ ENNReal.ofReal y < before γ r s n + bankTotal γ (fieldAt r n) s

/-- **The beads before `m` fill the positions up to `m`.** -/
theorem fill (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) (hm : before γ r s m < ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo 0 (before γ r s m).toReal), ∃ n, Inside γ r s n y := by
  let P : ℕ → Prop := fun j => (r j).isSome ∧ lab r j < lab r m
  let a : ℕ → ℝ := fun j => (before γ r s j).toReal
  let I : ℕ → Set ℝ := fun j => if P j then Ioo (a j) (before γ r s j + bankTotal γ (fieldAt r j) s).toReal else ∅
  have hIP : ∀ {j y}, y ∈ I j → P j ∧ y ∈ Ioo (a j) (before γ r s j + bankTotal γ (fieldAt r j) s).toReal := fun {j y} hy => by
    by_cases hj : P j
    · exact ⟨hj, by simpa only [I, hj, ite_true] using hy⟩
    · simp only [I, hj, ite_false] at hy; exact absurd hy (notMem_empty y)
  have hfin : ∀ j, P j → before γ r s j + bankTotal γ (fieldAt r j) s < ⊤ := fun j hj => (before_le hj.1 hj.2).trans_lt hm
  have hsub : ∀ j, I j ⊆ Ioo 0 (before γ r s m).toReal := fun j y hy => by
    obtain ⟨hj, h1, h2⟩ := hIP hy
    exact ⟨ENNReal.toReal_nonneg.trans_lt h1, h2.trans_le (ENNReal.toReal_mono hm.ne (before_le hj.1 hj.2))⟩
  have hmeas : ∀ j, MeasurableSet (I j) := fun j => by
    by_cases hj : P j
    · simp only [I, hj, ite_true]; exact measurableSet_Ioo
    · simp only [I, hj, ite_false]; exact MeasurableSet.empty
  have hdis : Pairwise (Function.onFun Disjoint I) := by
    have key : ∀ i j, lab r i < lab r j → ∀ y, y ∈ I i → y ∈ I j → False := fun i j hij y hi hj => by
      obtain ⟨pi, -, h2⟩ := hIP hi
      obtain ⟨pj, h3, -⟩ := hIP hj
      have := ENNReal.toReal_mono ((le_self_add).trans_lt (hfin j pj)).ne (before_le (γ := γ) (s := s) pi.1 hij)
      exact absurd h3 (not_lt.2 (h2.le.trans this))
    refine fun i j hij => disjoint_left.2 fun y hi hj => ?_
    rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
    · exact key i j h y hi hj
    · exact hij (hl i j (hIP hi).1.1 (hIP hj).1.1 h)
    · exact key j i h y hj hi
  have hvol : volume (⋃ j, I j) = before γ r s m := by
    rw [measure_iUnion hdis hmeas]
    unfold before
    refine tsum_congr fun j => ?_
    by_cases hj : P j
    · have h1 := hfin j hj
      simp only [I, hj, ite_true]
      rw [ite_eq_left (show (r j).isSome ∧ lab r j < lab r m from hj), Real.volume_Ioo, ENNReal.toReal_add (le_self_add.trans_lt h1).ne
        ((le_add_left le_rfl).trans_lt h1).ne, add_sub_cancel_left, ENNReal.ofReal_toReal ((le_add_left le_rfl).trans_lt h1).ne]
    · simp only [I, hj, ite_false, measure_empty]
      rw [ite_eq_right (show ¬ ((r j).isSome ∧ lab r j < lab r m) from hj)]
  have hae : (⋃ j, I j) =ᵐ[volume] Ioo 0 (before γ r s m).toReal := by
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset hsub) ?_ (MeasurableSet.iUnion hmeas).nullMeasurableSet (by simp)
    rw [hvol, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hm.ne]
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae.mem_iff] with y hy hy'
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hy.2 hy')
  obtain ⟨pj, h1, h2⟩ := hIP hj
  exact ⟨j, pj.1, (ENNReal.lt_ofReal_iff_toReal_lt (le_self_add.trans_lt (hfin j pj)).ne).2 h1, (ENNReal.ofReal_lt_iff_lt_toReal hy'.1.le (hfin j pj).ne).2 h2⟩

/-- Almost every position is inside a bead, or behind all. -/
theorem inside_ae (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) (hf : ∀ m, (r m).isSome → before γ r s m < ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), (∃ n, Inside γ r s n y) ∨
      ∀ m, (r m).isSome → before γ r s m + bankTotal γ (fieldAt r m) s < ENNReal.ofReal y := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ m, (r m).isSome → y ∈ Ioo 0 (before γ r s m).toReal → ∃ n, Inside γ r s n y := ae_all_iff.2 fun m => by
    by_cases hm : (r m).isSome
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (fill hl (hf m hm))] with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h hm
  have h2 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ m, y ≠ (before γ r s m).toReal ∧ y ≠ (before γ r s m + bankTotal γ (fieldAt r m) s).toReal :=
    ae_all_iff.2 fun m => (Measure.ae_ne volume _).and (Measure.ae_ne volume _)
  filter_upwards [h1, h2] with y h1 h2 (hy : 0 < y)
  by_cases h : ∃ n, Inside γ r s n y
  · exact .inl h
  refine .inr fun m hm => ?_
  have h3 : (before γ r s m).toReal < y := lt_of_le_of_ne (not_lt.1 fun h3 => h (h1 m hm ⟨hy, h3⟩)) (h2 m).1.symm
  have h4 : before γ r s m < ENNReal.ofReal y := (ENNReal.lt_ofReal_iff_toReal_lt (hf m hm).ne).2 h3
  have h5 : before γ r s m + bankTotal γ (fieldAt r m) s ≤ ENNReal.ofReal y := not_lt.1 fun h5 => h ⟨m, hm, h4, h5⟩
  refine lt_of_le_of_ne h5 fun h6 => (h2 m).2 ?_
  rw [h6, ENNReal.toReal_ofReal hy.le]

/-! ## The positions on the line of a forest -/

variable {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}

theorem mid_labels (W : Glue γ x t d φ) (hn : (d.out n).isSome) (hm : (d.out m).isSome) (h : lab d.out n = lab d.out m) : n = m := by
  by_contra hne
  have hp : ∀ {n}, (d.out n).isSome → IsPiece half (wall x.2) (d.piece n) := fun {n} hn => by
    obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨l', h', c', h1, h2, -⟩ := W.list.1 n l g hq
    obtain ⟨-, rfl, rfl⟩ := S33J1.one_some h1
    exact h2
  have key : ∀ {i j}, (d.out i).isSome → (d.out j).isSome → lab d.out i = lab d.out j → ¬ (d.piece i).b .left ≤ (d.piece j).a .left :=
    fun {i j} hi hj hij hle => by
      refine absurd ((W.list.2.2.2 i j hi hj).2 (.inr ⟨(idx_zero W hi).trans (idx_zero W hj).symm, ?_⟩)) (by rw [hij]; exact lt_irrefl _)
      exact ((hp hi).2 .left).2.2.1.trans_le hle
  rcases ordered W hn hm (hp hn) (hp hm) hne with h1 | h1
  · exact key hn hm h (h1 .left)
  · exact key hm hn h.symm (h1 .left)

/-- **Almost every position is inside a bank of a bead.** -/
theorem inner_ae (W : Glue γ x t d φ) (e : Side) (hf : ∀ n y, (d.out n).isSome → 0 < y → bankPos γ d.out e n y < ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∃ n z, 0 < z ∧ (place γ x φ (Lev.lineTime (forestOf γ x e).path y)).2.1 n = realPt (e.sign * z) := by
  obtain ⟨p, hp, -⟩ := dense_mid W.shape e le_rfl zero_lt_one le_rfl
  obtain ⟨n₀, hn₀, -, -⟩ := W.list.2.2.1 0 0 x.1 (fun _ => x.2) (by simp [one, RawChain.single]) p hp
  have h0 : ∀ m, (d.out m).isSome → before γ d.out e m < ⊤ := fun m hm =>
    (pos_zero.symm.le.trans (S31B4.bankPos_mono _ _ _ zero_le_one)).trans_lt (hf m 1 hm one_pos)
  filter_upwards [inside_ae (fun i j hi hj => mid_labels W hi hj) h0, ae_restrict_mem measurableSet_Ioi] with y h1 (hy : 0 < y)
  have hb : ∀ n, (place γ x φ (Lev.lineTime (forestOf γ x e).path y)).2.1 n = bankVec γ d.out e y n := fun n => by
    have := (S31B4.welded_bank (fun s => S31B4.forest_good γ x s) W.weld e n).2 y hy.le
    rw [W.out] at this; exact this
  rcases h1 with ⟨n, hn, h2, h3⟩ | h1
  · obtain ⟨z, hz, e1⟩ := vec_inside hn (fun y hy => hf n y hn hy) h2 h3
    exact ⟨n, z, hz, (hb n).trans e1⟩
  · exfalso
    have hq := place_mem W (Lev.lineTime (forestOf γ x e).path y)
    rw [W.out] at hq
    obtain ⟨j, hj, hj'⟩ := not_behind hq hn₀
    exact hj' ((hb j).trans (vec_behind hj (h1 j hj)))

end MoT.S29N3B
