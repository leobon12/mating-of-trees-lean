import MoT.S22C1C
import MoT.S22C1F
import MoT.S22G6AB
import MoT.S04C2BF
import MoT.S12E1C

/-!
# 22.C1, part G: the closed range of the area sums is the set of the residual times

`area_block`: the area of a bead in any chart is the duration of its traversal. `tame_path`: the sums are nondecreasing and right continuous with left limits.
`range_eq`: for one sample, the closure of the values of the sums is the set of the residual times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Lev MoT.SkB

namespace MoT.S22C1

open MoT.S05M5

variable {γ K β : ℝ}

/-- The paths of the sums of a good chain. -/
theorem tame_path {n : ℕ} {r : RawChain (DBead γ n)} (H : Tame K β r) :
    Monotone (fun v : ℝ≥0 => (tot K β v r).toReal) ∧ IsCadlag fun v : ℝ≥0 => (tot K β v r).toReal := by
  let ρ : Measure ℝ := Measure.sum fun j : Occ r => area γ (ob r j) • Measure.dirac (lam K β r j).toReal
  have h1 : ∀ v : ℝ, 0 ≤ v → ρ (Iic v) = tot K β v r := fun v hv => by
    rw [Measure.sum_apply _ measurableSet_Iic, tot_occ]
    refine tsum_congr fun j => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    have h2 : lam K β r j ≤ ENNReal.ofReal v ↔ (lam K β r j).toReal ≤ v := ENNReal.le_ofReal_iff_toReal_le (H.fin j).ne hv
    by_cases h3 : (lam K β r j).toReal ≤ v
    · rw [ite_eq_left (h2.2 h3), indicator_of_mem (show _ ∈ Iic v from h3), Pi.one_apply, mul_one]
    · rw [ite_eq_right fun h => h3 (h2.1 h), indicator_of_notMem (show _ ∉ Iic v from h3), mul_zero]
  have h2 := S04C2B.cadlag_of_measure (ρ := ρ) fun v => by
    obtain ⟨N, hN⟩ := exists_nat_ge v
    refine ((measure_mono (Iic_subset_Iic.2 hN)).trans_lt ?_).ne
    rw [h1 N N.cast_nonneg]; exact H.sum N
  have h3 : (fun v : ℝ≥0 => (ρ (Iic (v : ℝ))).toReal) = fun v : ℝ≥0 => (tot K β v r).toReal := funext fun v => by rw [h1 v v.coe_nonneg]
  rwa [h3] at h2

variable {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
  {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

/-- **The area of a bead, in any chart, is the duration of its traversal.** -/
theorem area_block (hr : IsHalf γ h η a e r) (hL : ∀ V p, IsComp (openHalf η a e) V → IsBlock γ h (outward η a e) V p →
    ∃ F b, BeadLift γ h η a e V p F b) (hR : ∀ r V F b, HalfLift γ h η a e r V F b → HalfRead γ h η a e r V b)
    {U : Region} (hU : IsComp (openHalf η a e) U) {p : Dec hWin 1} (hp : IsBlock γ h (outward η a e) U p) :
    qArea γ p.1 univ = volume (beadTimes η a e U) := by
  have h1 : ∀ U', ∃ q, IsComp (openHalf η a e) U' → IsBlock γ h (outward η a e) U' q := fun U' => by
    by_cases h' : IsComp (openHalf η a e) U'
    · obtain ⟨V, h2, h3⟩ := hr
      obtain ⟨n, ⟨hn, rfl⟩, -⟩ := h3 U' h'
      obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hn
      exact ⟨q, fun _ => (h2 n l q hq).2.2⟩
    · exact ⟨p, fun h => absurd h h'⟩
  choose q hq using h1
  obtain ⟨r', V, F, b, hl, hf⟩ := exists_list hr hL (fun U' => if U' = U then p else q U') fun U' hU' => by
    show IsBlock γ h (outward η a e) U' (if U' = U then p else q U')
    split_ifs with h2
    · rw [h2]; exact hp
    · exact hq U' hU'
  obtain ⟨n, ⟨hn, hnU⟩, -⟩ := hl.all U hU
  obtain ⟨⟨l, p'⟩, hp'⟩ := Option.isSome_iff_exists.1 hn
  have h2 : p'.1 = p.1 := by
    have h3 := hf n hn
    rw [hnU, ite_eq_left rfl] at h3
    rw [← h3]; simp [fieldAt, forget, RawChain.map, hp']
  have hB := (hl.entry n l p' hp').2
  have hcl := (hR _ _ _ _ hl).clock n l p' hp'
  have hm : MeasurableSet (beadTimes η a e (V n)) := isClosed_closure.measurableSet
  have hae : AEMeasurable (fun u => value (b n u)) (volume.restrict (beadTimes η a e (V n))) :=
    IGBlueprint.Lib.N34_4.OfChordMeas.measurable_value.comp_aemeasurable (hB.cont.aemeasurable hm)
  rw [← h2, hcl, Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, hnU]

theorem comp_pole {U : Region} (hU : IsComp (openHalf η a e) U) : pole ∉ U := by
  obtain ⟨z, -, hz⟩ := hU
  intro hmem
  rw [hz] at hmem
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
  exact OnePoint.coe_ne_infty w hw

/-- The area of the normal form of a good bead of the half. -/
theorem area_bead (hl : HalfLift γ h η a e r V F b) (hL : ∀ V p, IsComp (openHalf η a e) V → IsBlock γ h (outward η a e) V p →
    ∃ F b, BeadLift γ h η a e V p F b) (hR : ∀ r V F b, HalfLift γ h η a e r V F b → HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2)
    (HT : Tame K β (r.map (DBead.mk γ))) {n : ℕ} (hn : n ∈ occ r) :
    len (area γ) (r.map (DBead.mk γ)) n = ENNReal.ofReal (cl η a e V n - op η a e V n) := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have hB := (hl.entry n l p hp).2
  have h1 : r.map (DBead.mk γ) n = some (l, DBead.mk γ p) := by simp [RawChain.map, hp]
  have h2 : DBead.mk γ p ∈ Fine γ := by
    have h3 := HT.fine ⟨n, by rw [h1]; rfl⟩
    have h4 : some (l, DBead.mk γ p) = some (_, ob (r.map (DBead.mk γ)) ⟨n, by rw [h1]; rfl⟩) := h1.symm.trans (eq_some _ ⟨n, by rw [h1]; rfl⟩)
    have h5 : DBead.mk γ p = _ := congrArg Prod.snd (Option.some.inj h4)
    rw [h5]; exact h3
  obtain ⟨c, hc, h3⟩ := (DBead.mk_eq_iff γ _ _).1 (mk_nf h2).symm
  have h4 : IsBlock γ h (outward η a e) (V n) (nf γ (DBead.mk γ p)) := by
    rw [h3]; exact S22G6A.block_mul hB.isBlock (comp_pole hB.comp) hc
  have h5 : len (area γ) (r.map (DBead.mk γ)) n = area γ (DBead.mk γ p) := by simp [len, h1]
  rw [h5]
  unfold area
  rw [area_block hl.isHalf hL hR hB.comp h4, (read_times (hR _ _ _ _ hl) hk hn).2.2, Real.volume_Icc]

/-- **The closed range of the sums is the set of the residual times.** -/
theorem range_eq (hl : HalfLift γ h η a e r V F b) (hL : ∀ V p, IsComp (openHalf η a e) V → IsBlock γ h (outward η a e) V p →
    ∃ F b, BeadLift γ h η a e V p F b) (hR : ∀ r V F b, HalfLift γ h η a e r V F b → HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2)
    (HT : Tame K β (r.map (DBead.mk γ))) :
    closure (range fun v : ℝ≥0 => (tot K β v (r.map (DBead.mk γ))).toReal) = Res (occ r) (op η a e V) (cl η a e V) := by
  have HR := hR _ _ _ _ hl
  have HI := read_ivl HR hk
  set s := r.map (DBead.mk γ) with hs
  have hso : ∀ n, (s n).isSome ↔ n ∈ occ r := fun n => by simp [hs, RawChain.map, occ]
  have hsl : ∀ n, lab s n = lab r n := lab_map _ r
  have ht : ∀ v : ℝ, tot K β v s = ∑' n, if n ∈ occ r ∧ lam K β s n ≤ ENNReal.ofReal v then ENNReal.ofReal (cl η a e V n - op η a e V n) else 0 := by
    refine fun v => tsum_congr fun n => ?_
    by_cases hn : n ∈ occ r
    · rw [area_bead hl hL hR hk HT hn]
      exact if_congr (and_congr_left fun _ => hso n) rfl rfl
    · rw [ite_eq_right fun h => hn ((hso n).1 h.1), ite_eq_right fun h => hn h.1]
  have hmono : ∀ {n m}, n ∈ occ r → m ∈ occ r → cl η a e V n < op η a e V m → lam K β s n < lam K β s m := fun {n m} hn hm h1 =>
    HT.mono ⟨n, (hso n).2 hn⟩ ⟨m, (hso m).2 hm⟩ (by rw [hsl, hsl]; exact (read_order HR hk hn hm).2 h1)
  have hle : ∀ {n m}, n ∈ occ r → m ∈ occ r → cl η a e V m ≤ cl η a e V n → lam K β s m ≤ lam K β s n := fun {n m} hn hm h1 => by
    by_cases hnm : m = n
    · rw [hnm]
    · exact (hmono hm hn (HI.le_iff hn hm h1 hnm)).le
  have hfin : ∀ v : ℝ≥0, tot K β v s ≠ ⊤ := fun v => by
    obtain ⟨N, hN⟩ := exists_nat_ge (v : ℝ)
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (HT.sum N)).ne
    by_cases h1 : (s n).isSome ∧ lam K β s n ≤ ENNReal.ofReal v
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal hN)⟩]
    · rw [ite_eq_right h1]; exact zero_le
  refine Subset.antisymm (closure_minimal ?_ Ivl.isClosed_res) (HI.res_subset_closure.trans (closure_mono ?_))
  · rintro _ ⟨v, rfl⟩
    show (tot K β v s).toReal ∈ _
    set D : Set ℝ := insert 0 (cl η a e V '' {n | n ∈ occ r ∧ lam K β s n ≤ ENNReal.ofReal v}) with hD
    have hDR : D ⊆ Res (occ r) (op η a e V) (cl η a e V) := by
      rintro t (rfl | ⟨n, hn, rfl⟩)
      · exact ⟨le_rfl, fun n hn h1 => absurd h1.1 (not_lt.2 (HI.pos n hn).le)⟩
      · exact HI.closing hn.1
    have hub : ∀ t ∈ D, t ≤ (tot K β v s).toReal := by
      rintro t (rfl | ⟨n, hn, rfl⟩)
      · exact ENNReal.toReal_nonneg
      · rw [← ENNReal.ofReal_le_iff_le_toReal (hfin v), ← HI.sum_len (HI.closing hn.1), ht]
        refine ENNReal.tsum_le_tsum fun m => ?_
        by_cases h1 : m ∈ occ r ∧ cl η a e V m ≤ cl η a e V n
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, (hle hn.1 h1.1 h1.2).trans hn.2⟩]
        · rw [ite_eq_right h1]; exact zero_le
    have hne : D.Nonempty := ⟨0, Or.inl rfl⟩
    have hbd : BddAbove D := ⟨_, hub⟩
    have hst : sSup D ∈ Res (occ r) (op η a e V) (cl η a e V) := closure_minimal hDR Ivl.isClosed_res (csSup_mem_closure hne hbd)
    have h2 : (tot K β v s).toReal = sSup D := by
      refine le_antisymm (ENNReal.toReal_le_of_le_ofReal hst.1 ?_) (csSup_le hne hub)
      rw [← HI.sum_len hst, ht]
      refine ENNReal.tsum_le_tsum fun m => ?_
      by_cases h1 : m ∈ occ r ∧ lam K β s m ≤ ENNReal.ofReal v
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, le_csSup hbd (Or.inr ⟨m, h1, rfl⟩)⟩]
      · rw [ite_eq_right h1]; exact zero_le
    rw [h2]; exact hst
  · rintro _ ⟨n, hn, rfl⟩
    have hf := (HT.fin ⟨n, (hso n).2 hn⟩).ne
    refine ⟨(lam K β s n).toNNReal, ?_⟩
    have e1 : ENNReal.ofReal (((lam K β s n).toNNReal : ℝ≥0) : ℝ) = lam K β s n := by
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hf]
    have h1 : tot K β (((lam K β s n).toNNReal : ℝ≥0) : ℝ) s = ENNReal.ofReal (cl η a e V n) := by
      rw [ht, ← HI.sum_len (HI.closing hn)]
      refine tsum_congr fun m => if_congr (and_congr_right fun hm => ?_) rfl rfl
      rw [e1]
      refine ⟨fun h2 => ?_, hle hn hm⟩
      by_contra h3
      push Not at h3
      exact absurd (hmono hn hm (HI.le_iff hm hn h3.le fun h4 => by subst h4; exact lt_irrefl _ h3)) (not_lt.2 h2)
    show (tot K β _ s).toReal = _
    rw [h1, ENNReal.toReal_ofReal (HI.closing hn).1]

end MoT.S22C1
