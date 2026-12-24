import MoT.S31B2BD

/-!
# Piece 31.B2b: the triple after a cut, identity on one sample

**A shorter way than the plan.** The plan shows that the chain after the cut is a good chain independent of the shifted forest and applies the inverse map
33.P5a to it. Here nothing is said about the law of the chain after the cut. Both samples `x`, `x'` have the properties `SideShape` (33.P3c) almost surely,
and the process of `x'` is `Y_{u+·} - Y_u`, since both are the compensated sums of the lists. The starting time of a circle is the limit of its passages,
which 33.P3c reads from the process; so the circles of `x'` are the circles of `x` which begin after `u`, at the same shifted times (part C). The forest is
the compensated sum of its jumps (27.F1), so it is the shifted one. 33.P5a, 33.M3, 33.P2 and 28.C5 are not used directly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2B

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk31

variable {γ : ℝ} {x x' : HField × Curve} {e : Side} {u u' : ℝ≥0} {r r' : RawChain HField}

theorem forest_ext {A B : Forest γ e} (h1 : A.path = B.path) (h2 : A.disk = B.disk) : A = B := by
  cases A; cases B; cases h1; cases h2; rfl

theorem Data.proc_eq (D : Data γ x e u r) (t : ℝ≥0) :
    sideProc γ e r (forestOf γ x e) t = -MoT.Pf.S27_F1.Phi 1 (pIdx γ) (proj (cutList γ x e)) t := by
  rw [D.list, ← comp_eq]; rfl

theorem Data.net (D : Data γ x e u r) : netPath γ x e = sideProc γ e r (forestOf γ x e) := by
  show downPath γ (cutList γ x e) = _
  rw [D.list]; rfl

theorem right_shift {Y : ℝ≥0 → ℝ} (h : IsCadlag Y) (u t : ℝ≥0) : ContinuousWithinAt (fun t => Y (u + t) - Y u) (Ioi t) t := by
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  have h1 : ContinuousWithinAt Y (Ioi (u + t)) (u + t) := h.isRightContinuous (u + t)
  exact h1.comp (f := fun t => u + t) (by fun_prop) fun s hs => add_lt_add_right (show t < s from hs) u

/-- The two sides of a sample and of the second sample. -/
theorem two (D : Data γ x e u r) (D' : Data γ x' e u' r') (hL : cutList γ x' e = shiftList u (cutList γ x e)) :
    Two r r' (forestOf γ x e) (forestOf γ x' e) u := by
  have hR := D.reg
  rw [← D.list] at hR
  have hs := hL
  rw [D.list, D'.list, sideList_eq, sideList_eq] at hs
  refine ⟨D.S, D'.S, D.good, D'.good, fun i hi => ENNReal.toReal_pos (((D'.ext.bead i hi).banks e).1.ne') ((D'.ext.bead i hi).banks e).2.ne,
    congrFun ?_, fun T q h => ?_, fun T q hT h => ?_⟩
  · refine eq_of_rat D'.S.cadlag.isRightContinuous (right_shift D.S.cadlag u) fun q => ?_
    have h0 : Conv (pIdx γ) (proj (cutList γ x e)) u := by have := hR.2 0; simpa using this
    rw [D'.proc_eq, D.proc_eq, D.proc_eq, hL, proj_shift, phi_shift hR.1 h0 (hR.2 q)]
    ring
  · obtain ⟨j, hj⟩ := entry_iff.1 h
    obtain ⟨i, -, h1, h2⟩ := atom_fwd hs j (D'.disk j)
    rw [hj] at h1 h2
    exact entry_iff.2 ⟨i, Prod.ext h1 h2⟩
  · obtain ⟨i, hi⟩ := entry_iff.1 h
    obtain ⟨j, h1, h2⟩ := atom_bwd hs i (D.disk i) (by rw [hi]; exact lt_add_of_pos_right u hT)
    rw [hi] at h1 h2
    exact entry_iff.2 ⟨j, Prod.ext (add_left_cancel h1).symm h2.symm⟩

/-- **The forest of the second sample is the shifted forest.** -/
theorem forest_eq (D : Data γ x e u r) (D' : Data γ x' e u' r') (H : Two r r' (forestOf γ x e) (forestOf γ x' e) u) :
    forestOf γ x' e = shiftForest u (forestOf γ x e) := by
  set F := forestOf γ x e with hF
  set F' := forestOf γ x' e with hF'
  have h1 : proj (encList F') = shiftList u (proj (encList F)) := by
    unfold encList Lev.markMeasure
    rw [proj_sum, proj_sum, shift_sum]
    have hp : ∀ v : Lev.jumps F'.path, u < u + (v : ℝ≥0) := fun v => lt_add_of_pos_right u (MoT.Pf.S27_F1.pos_of_jump (show 0 < Lev.jump F'.path v from v.2).ne')
    refine S33P4.sum_dirac_congr (fun v => ⟨⟨u + v, (H.down v.2).1⟩, hp v⟩) ⟨fun v w h => ?_, fun v => ?_⟩ fun v => ?_
    · have := congrArg (fun q => ((q.1 : Lev.jumps F.path) : ℝ≥0)) h
      exact Subtype.ext (add_left_cancel this)
    · obtain ⟨v', hv', h2⟩ := H.up v.1.2 v.2
      exact ⟨⟨v', hv'⟩, Subtype.ext (Subtype.ext h2.symm)⟩
    · exact Prod.ext (add_tsub_cancel_left _ _) (H.down v.2).2.1
  have h2 : F'.path = fun t => F.path (u + t) - F.path u := funext fun t => by
    rw [D'.path t, ← hF', h1, phi_shift D.fin (D.conv u) (D.conv (u + t)), ← D.path, ← D.path]
  refine forest_ext h2 (funext fun t => ?_)
  show F'.disk t = if t ∈ Lev.jumps (fun t => F.path (u + t) - F.path u) then F.disk (u + t) else default
  rw [← h2]
  split_ifs with ht
  · exact (H.down ht).2.2.symm
  · exact F'.off t ht

/-- Every entry of the record belongs to a disk of the chord. -/
theorem Data.bubble (D : Data γ x e u r) {T : ℝ≥0} {q : ℝ × RDisk γ} (h : Entry r (forestOf γ x e) T q) :
    ∃ U b, IsBubble (capOf x.2) e U b ∧ closeNat γ x U = T ∧ RDisk.mk γ (bubbleField γ x.1 b) = q.2 := by
  rcases h with ⟨v, hv, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · obtain ⟨U, b, hb, -, h1, h2, -⟩ := D.mat.circle v hv
    exact ⟨U, b, hb, h1, h2⟩
  · obtain ⟨U, b, hb, -, h1, h2, -⟩ := D.mat.bead i hi
    exact ⟨U, b, hb, h1, h2⟩

/-- Every disk of the chord is an entry; its real bank is the old minimum of `Y` minus the value at its time. -/
theorem Data.entry (D : Data γ x e u r) {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x.2) e U b) :
    0 < closeNat γ x U ∧ (∃ l, Entry r (forestOf γ x e) (closeNat γ x U) (l, RDisk.mk γ (bubbleField γ x.1 b))) ∧
      openLen γ e x.1 b = max (sInf (sideProc γ e r (forestOf γ x e) '' Ico 0 (closeNat γ x U)) - sideProc γ e r (forestOf γ x e) (closeNat γ x U)) 0 := by
  by_cases ho : b.op = ⊥
  · obtain ⟨v, hv, h1⟩ := (D.mat.all U b hb).1 ho
    obtain ⟨U₁, b₁, hb₁, -, h2, h3, -⟩ := D.mat.circle v hv
    obtain rfl := D.close _ _ _ _ hb₁ hb (h2.trans h1.symm)
    refine ⟨by rw [h1]; exact circle_time_pos D.S hv, ⟨_, .inl ⟨v, hv, h1.symm, Prod.ext rfl (h3.symm.trans (D.chart _ _ _ hb₁ hb).1)⟩⟩, ?_⟩
    obtain ⟨w, hw, hw'⟩ := D.S.circle_min v hv
    rw [← h1] at hw hw'
    rw [openLen_circle γ e x.1 ho, max_eq_right]
    have hbd : BddBelow (sideProc γ e r (forestOf γ x e) '' Ico 0 (closeNat γ x U₁)) :=
      (S33J1.bdd D.S.cadlag 0 (closeNat γ x U₁)).mono (image_mono Ico_subset_Icc_self)
    linarith [csInf_le hbd (mem_image_of_mem _ (⟨bot_le, hw⟩ : w ∈ Ico 0 (closeNat γ x U₁)))]
  · obtain ⟨i, hi, h1⟩ := (D.mat.all U b hb).2 ho
    obtain ⟨U₁, b₁, hb₁, -, h2, h3, -, h4⟩ := D.mat.bead i hi
    obtain rfl := D.close _ _ _ _ hb₁ hb (h2.trans h1.symm)
    refine ⟨by rw [h1]; exact bead_time_pos D.S hi, ⟨_, .inr ⟨i, hi, h1.symm, Prod.ext rfl (h3.symm.trans (D.chart _ _ _ hb₁ hb).1)⟩⟩, ?_⟩
    rw [← (D.chart _ _ _ hb₁ hb).2, h4, h1, bead_bank D.S hi, add_sub_cancel_left, max_eq_left]
    exact ENNReal.toReal_nonneg

/-- `d_r(u)` is the old minimum of the shifted process minus its value. -/
theorem realLen_shift {Y Y' : ℝ≥0 → ℝ} (hc : IsCadlag Y') (h : ∀ t, Y' t = Y (u + t) - Y u) {T : ℝ≥0} (hT : 0 < T) :
    realLen (fun t : ℝ => Y t.toNNReal) ((u + T : ℝ≥0) : ℝ) u = max (sInf (Y' '' Ico 0 T) - Y' T) 0 := by
  have e1 : (fun t : ℝ => Y t.toNNReal) '' Ico (u : ℝ) ((u + T : ℝ≥0) : ℝ) = (OrderIso.addLeft (Y u)) '' (Y' '' Ico 0 T) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h0 : 0 ≤ t := u.2.trans ht.1
      lift t to ℝ≥0 using h0
      have h1 : u ≤ t := NNReal.coe_le_coe.1 ht.1
      have h2 : t < u + T := NNReal.coe_lt_coe.1 ht.2
      refine ⟨_, ⟨t - u, ⟨bot_le, (tsub_lt_iff_left h1).2 h2⟩, rfl⟩, ?_⟩
      simp only [OrderIso.addLeft_apply, h, add_tsub_cancel_of_le h1, Real.toNNReal_coe]
      ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨((u + t : ℝ≥0) : ℝ), ⟨NNReal.coe_le_coe.2 le_self_add, NNReal.coe_lt_coe.2 (add_lt_add_right ht.2 u)⟩, ?_⟩
      simp only [OrderIso.addLeft_apply, h, Real.toNNReal_coe]
      ring
  have hbd : BddBelow (Y' '' Ico 0 T) := (S33J1.bdd hc 0 T).mono (image_mono Ico_subset_Icc_self)
  have hne : (Y' '' Ico 0 T).Nonempty := ⟨_, mem_image_of_mem _ (⟨le_rfl, hT⟩ : (0 : ℝ≥0) ∈ Ico 0 T)⟩
  unfold realLen
  rw [e1, ← OrderIso.map_csInf' _ hne hbd]
  simp only [OrderIso.addLeft_apply, Real.toNNReal_coe, h T]
  congr 1
  ring

/-- **31.B2b. The triple, identity on one sample.** -/
theorem triple : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0) (H' : Shifted γ P h c h' c' u),
    ∀ᵐ ω ∂P, Triple γ (h ω, c ω) (h' ω, c' ω) u := by
  intro γ Ω _ P h h' c c' hγ H u H'
  filter_upwards [ae_data hγ H u, ae_data hγ H'.setting 0, H'.lists] with ω h1 h2 h3
  have hL : ∀ e, cutList γ (h' ω, c' ω) e = shiftList u (cutList γ (h ω, c ω) e) := fun e => by
    cases e
    · exact congrArg Prod.fst h3
    · exact congrArg Prod.snd h3
  refine ⟨fun e => ?_, fun e U' b' hb' => ?_, fun e U b hb hu => ?_⟩
  · obtain ⟨r, D⟩ := h1 e
    obtain ⟨r', D'⟩ := h2 e
    exact forest_eq D D' (two D D' (hL e))
  · obtain ⟨r, D⟩ := h1 e
    obtain ⟨r', D'⟩ := h2 e
    have T := two D D' (hL e)
    obtain ⟨h4, ⟨l, h5⟩, h6⟩ := D'.entry hb'
    obtain ⟨U, b, hb, h7, h8⟩ := D.bubble (T.fwd _ _ h5)
    refine ⟨U, b, hb, h7, h8.symm, ?_⟩
    rw [h6, h7, ← realLen_shift T.S'.cadlag T.proc h4, ← D.net]
    rfl
  · obtain ⟨r, D⟩ := h1 e
    obtain ⟨r', D'⟩ := h2 e
    have T := two D D' (hL e)
    obtain ⟨-, ⟨l, h5⟩, -⟩ := D.entry hb
    have e1 : closeNat γ (h ω, c ω) U = u + (closeNat γ (h ω, c ω) U - u) := (add_tsub_cancel_of_le hu.le).symm
    rw [e1] at h5
    obtain ⟨U', b', hb', h7, -⟩ := D'.bubble (T.bwd _ _ (tsub_pos_of_lt hu) h5)
    exact ⟨U', b', hb', by rw [h7]; exact e1⟩

end MoT.S31B2B
