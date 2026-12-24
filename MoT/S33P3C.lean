import MoT.S33P3CE
import MoT.S33P3CF

/-!
# Piece 33.P3c: one side on one sample

Text: `paper/parts/47-orient.tex` 243 to 321. **Main theorem** `side_shape`.

The proof does not follow the plan bead by bead. 33.M3 is used for the segments `[0,N]`, `N = 1, 2, ...`, only (`ae_rev`): the disks of the circles alone,
listed by disconnection, have a process `Z = -W` which on `[0,τ_N]` is the backward process of M3 read backwards. Then `Y = Z - (perimeters of the closed beads)`,
and the shape of `Y` follows for *every* good exterior chain (`Side1`). So the exceptional set depends on the forest alone, and 33.P2 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {e : Side} {r : RawChain HField} {i j : ℕ}

/-! ## The lengths of a good chain -/

theorem good_perim {g : HField} (hg : GoodBead γ g) : perim γ g = bankA γ e g + bankD γ e g := by
  have hm : MeasurableSet (Side.ray .left) := by unfold Side.ray; exact measurableSet_lt measurable_const (by fun_prop)
  have h1 : (univ : Set ℝ) = (Side.ray .left ∪ Side.ray .right) ∪ {0} := by
    ext y
    simp only [Side.ray, Side.sign, mem_univ, mem_union, mem_ofPred_eq, mem_singleton_iff, true_iff]
    rcases lt_trichotomy y 0 with h | h | h
    · left; left; linarith
    · right; exact h
    · left; right; linarith
  have h2 : Disjoint (Side.ray .left) (Side.ray .right) := disjoint_left.2 fun y hy hy' => by
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy hy'; linarith
  have hb : ∀ s : Side, bankTotal γ g s = qLen γ g s.ray := fun s => by
    have hms : Measurable fun y : ℝ => s.sign * y := by fun_prop
    rw [bankTotal, bankLen, Measure.restrict_apply_univ, Measure.map_apply hms measurableSet_Ioi]
    rfl
  have h3 : rootLen γ g univ = bankTotal γ g .left + bankTotal γ g .right := by
    rw [hb, hb, ← hg.whole, ← measure_union' h2 hm]
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    rw [h1]; exact (measure_union_le _ _).trans (by rw [hg.diffuse.1, add_zero])
  unfold perim bankA bankD
  rw [h3, ENNReal.toReal_add (hg.banks .left).2.ne (hg.banks .right).2.ne]
  cases e
  · exact add_comm _ _
  · rfl

theorem iSup_bank (g : HField) (s : Side) : ⨆ y : ℝ, bankLen γ g s (Ioc 0 y) = bankTotal γ g s := by
  have hm : Monotone fun y : ℝ => Ioc (0 : ℝ) y := fun y z h => Ioc_subset_Ioc_right h
  rw [← hm.measure_iUnion]
  have : ⋃ y : ℝ, Ioc (0 : ℝ) y = Ioi 0 := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨y, h1, le_rfl⟩⟩
  rw [this, bankTotal, bankLen, Measure.restrict_apply measurableSet_Ioi, inter_self, Measure.restrict_apply_univ]

section chain
variable (H : GoodExt γ e r)
include H

theorem a_pos (hi : (r i).isSome) : 0 < bankA γ e (fieldAt r i) :=
  ENNReal.toReal_pos ((H.bead i hi).banks e.opp).1.ne' ((H.bead i hi).banks e.opp).2.ne

theorem d_pos (hi : (r i).isSome) : 0 < bankD γ e (fieldAt r i) := ENNReal.toReal_pos ((H.bead i hi).banks e).1.ne' ((H.bead i hi).banks e).2.ne

/-- The perimeters of the beads up to the bead `i` have a finite sum. -/
theorem perim_summable (hi : (r i).isSome) : Summable ({j | (r j).isSome ∧ lab r j ≤ lab r i}.indicator fun j => perim γ (fieldAt r j)) := by
  have h0 : ∀ j, 0 ≤ {j | (r j).isSome ∧ lab r j ≤ lab r i}.indicator (fun j => perim γ (fieldAt r j)) j := fun j =>
    indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) j
  have h1 := ENNReal.summable_toReal (H.summable i hi).ne
  refine h1.congr fun j => ?_
  rw [indicator_apply]
  by_cases h : (r j).isSome ∧ lab r j ≤ lab r i
  · rw [ite_eq_left h, ite_eq_left (show j ∈ {j | (r j).isSome ∧ lab r j ≤ lab r i} from h)]
    exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  · rw [ite_eq_right h, ite_eq_right (show j ∉ {j | (r j).isSome ∧ lab r j ≤ lab r i} from h), ENNReal.toReal_zero]

theorem part_summable (hi : (r i).isSome) {f : ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, (r j).isSome → f j ≤ perim γ (fieldAt r j)) {J : Set ℕ}
    (hJ : J ⊆ {j | (r j).isSome ∧ lab r j ≤ lab r i}) : Summable (J.indicator f) := by
  refine Summable.of_nonneg_of_le (fun j => indicator_nonneg (fun _ _ => h0 _) j) (fun j => ?_) (perim_summable H hi)
  by_cases h : j ∈ J
  · rw [indicator_of_mem h, indicator_of_mem (hJ h)]; exact h1 j (hJ h).1
  · rw [indicator_of_notMem h]; exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) j

theorem a_le (j : ℕ) (hj : (r j).isSome) : bankA γ e (fieldAt r j) ≤ perim γ (fieldAt r j) := by
  rw [good_perim (e := e) (H.bead j hj)]; linarith [d_pos H hj]

theorem d_le (j : ℕ) (hj : (r j).isSome) : bankD γ e (fieldAt r j) ≤ perim γ (fieldAt r j) := by
  rw [good_perim (e := e) (H.bead j hj)]; linarith [a_pos H hj]

/-- The end of a glued interval is the sum of the glued banks up to it. -/
theorem glued_sum (hi : (r i).isSome) :
    HasSum ({j | (r j).isSome ∧ lab r j ≤ lab r i}.indicator fun j => bankA γ e (fieldAt r j)) (gluedEnd γ e r i) := by
  have h0 : ∀ j, 0 ≤ bankA γ e (fieldAt r j) := fun j => ENNReal.toReal_nonneg
  set f : ℕ → ℝ := fun j => bankA γ e (fieldAt r j) with hf
  have hlt := part_summable H hi h0 (a_le H) (J := {j | (r j).isSome ∧ lab r j < lab r i}) fun j hj => ⟨hj.1, hj.2.le⟩
  have h1 : (∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) e.opp else 0) =
      ENNReal.ofReal (∑' j, {j | (r j).isSome ∧ lab r j < lab r i}.indicator f j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => indicator_nonneg (fun _ _ => h0 _) j) hlt]
    refine tsum_congr fun j => ?_
    by_cases h : (r j).isSome ∧ lab r j < lab r i
    · rw [ite_eq_left h, indicator_of_mem (show j ∈ {j | (r j).isSome ∧ lab r j < lab r i} from h)]
      exact (ENNReal.ofReal_toReal ((H.bead j h.1).banks e.opp).2.ne).symm
    · rw [ite_eq_right h, indicator_of_notMem (show j ∉ {j | (r j).isSome ∧ lab r j < lab r i} from h), ENNReal.ofReal_zero]
  have hA0 : 0 ≤ ∑' j, {j | (r j).isSome ∧ lab r j < lab r i}.indicator f j := tsum_nonneg fun j => indicator_nonneg (fun _ _ => h0 _) j
  have h2 : bankTotal γ (fieldAt r i) e.opp = ENNReal.ofReal (f i) := (ENNReal.ofReal_toReal ((H.bead i hi).banks e.opp).2.ne).symm
  have h3 : gluedEnd γ e r i = ∑' j, {j | (r j).isSome ∧ lab r j < lab r i}.indicator f j + f i := by
    unfold gluedEnd bankPos
    rw [← ENNReal.add_iSup, iSup_bank, h1, h2, ← ENNReal.ofReal_add hA0 (h0 _), ENNReal.toReal_ofReal (add_nonneg hA0 (h0 _))]
  rw [h3]
  refine (hlt.hasSum.add (hasSum_ite_eq i (f i))).congr_fun fun j => ?_
  by_cases hj : j = i
  · subst hj
    rw [indicator_of_mem (show j ∈ {k | (r k).isSome ∧ lab r k ≤ lab r j} from ⟨hi, le_rfl⟩), indicator_of_notMem fun h => lt_irrefl _ h.2]
    simp
  · rw [ite_eq_right hj, add_zero, indicator_apply, indicator_apply]
    refine if_congr (and_congr_right fun h => ⟨fun h' => ?_, le_of_lt⟩) rfl rfl
    exact h'.lt_of_ne fun h'' => hj (H.labels j i h hi h'')

theorem glued_lt (hi : (r i).isSome) (hj : (r j).isSome) (h : lab r j < lab r i) : gluedEnd γ e r j < gluedEnd γ e r i := by
  have h0 : ∀ k ∈ {k | (r k).isSome}, 0 < bankA γ e (fieldAt r k) := fun k hk => a_pos H hk
  have := hasSum_le (ind_add (J := {k | (r k).isSome ∧ lab r k ≤ lab r j}) (K := {k | (r k).isSome ∧ lab r k ≤ lab r i}) h0 (fun _ h => h.1)
    (fun k hk => ⟨hk.1, hk.2.trans h.le⟩) ⟨hi, le_rfl⟩ fun h' => absurd h'.2 (not_le.2 h))
    ((glued_sum H hj).add (hasSum_ite_eq i (bankA γ e (fieldAt r i)))) (glued_sum H hi)
  linarith [a_pos H hi]

theorem glued_le (hi : (r i).isSome) (hj : (r j).isSome) : gluedEnd γ e r j ≤ gluedEnd γ e r i ↔ lab r j ≤ lab r i := by
  constructor
  · intro h; by_contra hc; exact absurd (glued_lt H hj hi (not_le.1 hc)) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (glued_lt H hi hj h).le
    · rw [H.labels j i hj hi h]

/-- The glued intervals are not bounded. -/
theorem exists_far (y : ℝ) : ∃ i, (r i).isSome ∧ y < gluedEnd γ e r i := by
  by_contra hc
  push Not at hc
  have h1 : Ioi (max y 0) ⊆ Ioi (0 : ℝ) \ ⋃ i ∈ {i | (r i).isSome}, Ioo (gluedEnd γ e r i - bankA γ e (fieldAt r i)) (gluedEnd γ e r i) := by
    intro z hz
    have hz' : max y 0 < z := hz
    refine ⟨(le_max_right _ _).trans_lt hz', fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨i, hi, h2⟩ := h
    linarith [hc i hi, h2.2, le_max_left y 0]
  have h2 := measure_mono_null h1 H.null
  rw [Real.volume_Ioi] at h2
  exact ENNReal.top_ne_zero h2

theorem beads_of : Beads {i | (r i).isSome} (gluedEnd γ e r) (fun i => bankA γ e (fieldAt r i)) (fun i => bankD γ e (fieldAt r i)) where
  a_pos _ hi := a_pos H hi
  d_pos _ hi := d_pos H hi
  inj i hi j hj h := H.labels i j hi hj (le_antisymm ((glued_le H hj hi).1 h.le) ((glued_le H hi hj).1 h.ge))
  sum i hi := by
    have : {j | j ∈ {i | (r i).isSome} ∧ gluedEnd γ e r j ≤ gluedEnd γ e r i} = {j | (r j).isSome ∧ lab r j ≤ lab r i} := by
      ext j; exact and_congr_right fun hj => glued_le H hi hj
    rw [this]; exact glued_sum H hi
  summable y := by
    obtain ⟨i, hi, hy⟩ := exists_far H y
    exact part_summable H hi (fun _ => ENNReal.toReal_nonneg) (d_le H) fun j hj => ⟨hj.1, (glued_le H hi hj.1).1 (hj.2.trans hy.le)⟩

end chain

/-! ## The process of the side -/

theorem side_one (H : GoodExt γ e r) {F : Forest γ e} (R : Rev (pIdx γ) F.path) :
    Side1 (pIdx γ) F.path {i | (r i).isSome} (gluedEnd γ e r) (fun i => bankA γ e (fieldAt r i)) (fun i => bankD γ e (fieldAt r i))
      (sideProc γ e r F) := by
  have B := beads_of H
  have hfin : ∀ t, wts (fun i : {i | (r i).isSome} => Lev.lineTime F.path (gluedEnd γ e r i))
      (fun i : {i | (r i).isSome} => bankA γ e (fieldAt r i) + bankD γ e (fieldAt r i)) (Iic t) ≠ ⊤ :=
    (⟨R, B, fun _ => rfl⟩ : Side1 (pIdx γ) F.path _ _ _ _ _).mass_ne
  refine ⟨R, B, fun u => ?_⟩
  have hπ : Measurable fun q : ℝ≥0 × ℝ × RDisk γ => (q.1, q.2.1) := by fun_prop
  have hN : (sideList γ e r F).map (fun q => (q.1, q.2.1)) = circ F.path + Measure.sum fun i : {i | (r i).isSome} =>
      Measure.dirac (Lev.lineTime F.path (gluedEnd γ e r i), bankA γ e (fieldAt r i) + bankD γ e (fieldAt r i)) := by
    rw [sideList, Measure.map_add _ _ hπ, Measure.map_sum hπ.aemeasurable, Measure.map_sum hπ.aemeasurable]
    congr 1
    · exact congrArg _ (funext fun v => Measure.map_dirac' hπ _)
    · refine congrArg _ (funext fun i => (Measure.map_dirac' hπ _).trans ?_)
      dsimp only
      rw [good_perim (e := e) (H.bead i i.2)]
  rw [sideProc, downPath, comp_list R.toSums _ _ _ hN hfin]

/-- **The shape of one side on one sample.** -/
theorem shape_of (H : GoodExt γ e r) {F : Forest γ e} (R : Rev (pIdx γ) F.path) : SideShape γ e r F := by
  have S := side_one H R
  have hp : ∀ i, (r i).isSome → perim γ (fieldAt r i) = bankA γ e (fieldAt r i) + bankD γ e (fieldAt r i) := fun i hi => good_perim (H.bead i hi)
  exact
  { zero := S.at_zero
    cadlag := S.cadlag
    circle_jump := fun v hv => S.circle_jump hv
    bead_jump := fun i hi => by rw [hp i hi]; exact ⟨S.bead_jump hi, add_pos (a_pos H hi) (d_pos H hi)⟩
    only := fun u hu => S.only hu
    circle_inj := fun v hv w hw h => cl_inj R.good hv hw h
    bead_inj := fun i j hi hj h => S.bead_inj hi hj h
    disjoint := fun v hv i hi => cl_ne R.good hv (S.beads.A_pos hi).le
    bead_min := fun i hi w hw => S.bead_min hi hw
    circle_min := fun v hv => S.circle_min hv
    removed := fun u => (hasSum_subtype_iff_indicator (s := closed F.path {i | (r i).isSome} (gluedEnd γ e r) u)).2 (S.removed u)
    circle_pass := fun v hv => S.circle_pass hv
    bead_pass := fun i hi => by rw [hp i hi]; exact S.bead_pass hi }

/-- **33.P3c, one side on one sample** (47-orient.tex 243 to 321). For every law of good exterior chains and the independent forest, almost surely
`SideShape`: the list by disconnection is the entire jump list of `Y`; the exterior beads are exactly its new minima; `-inf Y` is the sum of the real banks
of the completed beads; the passage rule. -/
theorem side_shape : ∀ {γ : ℝ} (hγ : Range γ) (e : Side) (μ : Measure (Chain (Bead γ))) (hμ : GoodLaw γ e μ),
    ∀ᵐ q ∂μ.prod (For.forestLaw γ e), ∀ r, plainBeads γ r = q.1 → SideShape γ e r q.2 := by
  intro γ hγ e μ hμ
  have := hμ.1
  have hγ' : γ ∈ Ioo (√2) 2 := hγ
  have h1 : ∀ᵐ F ∂forestLaw γ e, Rev (pIdx γ) F.path := ae_rev (index_range hγ') (MoT.S27FO.path_isPosStable (s := e) hγ')
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.2, Measure.quasiMeasurePreserving_snd.ae h1] with q h2 h3 r hr
  exact shape_of (h2 r hr) h3

end MoT.S33P3C
