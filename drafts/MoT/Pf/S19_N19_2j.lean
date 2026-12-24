import MoT.Pf.S19_N19_2i
import IGBlueprint.S34Projection
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N1_1LiftMeas

/-!
The order of the labels of the disks, and measurable versions of the entrance times. The list of the disks is a list up to a
change of labels which keeps their order, and the order of the entrance times is the order in which the contour visits the first
targets of the disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp Gd arm arm_cont)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (Fit swp exists_smp)

namespace MoT.Pf.S19_N19_2

/-! ### Lists up to the order of the labels -/

/-- The chain of a list does not change when the labels keep their order. -/
theorem beads_relabel (γ : ℝ) (occ : ℕ → Prop) [DecidablePred occ] (l l' : ℕ → ℝ) (o : ℕ → Dec hWin 1)
    (h : ∀ n m, occ n → occ m → (l n < l m ↔ l' n < l' m)) :
    beads γ (fun n => if occ n then some (l n, o n) else none)
      = beads γ (fun n => if occ n then some (l' n, o n) else none) := by
  unfold beads
  refine Quotient.sound ?_
  set r : RawChain (DBead γ 1) := RawChain.map (DBead.mk γ) fun n => if occ n then some (l n, o n) else none with hr
  set r' : RawChain (DBead γ 1) := RawChain.map (DBead.mk γ) fun n => if occ n then some (l' n, o n) else none with hr'
  change SameChain r r'
  have v : ∀ (a : ℕ → ℝ) (n : ℕ), RawChain.map (DBead.mk γ) (fun n => if occ n then some (a n, o n) else none) n
      = if occ n then some (a n, DBead.mk γ (o n)) else none := fun a n => by
    unfold RawChain.map
    by_cases hn : occ n <;> simp [hn]
  have hs : ∀ (a : ℕ → ℝ) (n : ℕ),
      (RawChain.map (DBead.mk γ) (fun n => if occ n then some (a n, o n) else none) n).isSome ↔ occ n := fun a n => by
    rw [v]; by_cases hn : occ n <;> simp [hn]
  have hg : ∀ (a : ℕ → ℝ) (n : ℕ)
      (p : (RawChain.map (DBead.mk γ) (fun n => if occ n then some (a n, o n) else none) n).isSome),
      (RawChain.map (DBead.mk γ) (fun n => if occ n then some (a n, o n) else none) n).get p
        = (a n, DBead.mk γ (o n)) := fun a n p => by
    have hn := (hs a n).1 p
    refine Option.get_of_mem p ?_
    rw [v, ite_eq_left hn]
    rfl
  refine ⟨Equiv.subtypeEquivRight fun n => (hs l n).trans (hs l' n).symm, fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (hg l n.1 n.2)).trans (congrArg Prod.snd (hg l' n.1 _)).symm
  · have A : ∀ x : {n // (r n).isSome}, ((r x.1).get x.2).1 = l x.1 := fun x => congrArg Prod.fst (hg l x.1 x.2)
    have B : ∀ x : {n // (r' n).isSome}, ((r' x.1).get x.2).1 = l' x.1 := fun x => congrArg Prod.fst (hg l' x.1 x.2)
    rw [A n, A m]
    refine (h n.1 m.1 ((hs l n.1).1 n.2) ((hs l m.1).1 m.2)).trans ?_
    exact Iff.of_eq (congrArg₂ (· < ·) (B ⟨n.1, (hs l' n.1).2 ((hs l n.1).1 n.2)⟩).symm
      (B ⟨m.1, (hs l' m.1).2 ((hs l m.1).1 m.2)⟩).symm)

/-- A label which is read from the order alone. -/
def Lam (b : ℕ → ℕ → Bool) (n : ℕ) : ℝ := (∑' m, if b m n then (2⁻¹ : ℝ≥0∞) ^ m else 0).toReal

theorem measurable_Lam (n : ℕ) : Measurable fun b : ℕ → ℕ → Bool => Lam b n := by
  refine (Measurable.tsum fun m => ?_).ennreal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun b : ℕ → ℕ → Bool => b m n := (measurable_pi_apply n).comp (measurable_pi_apply m)
  exact h (measurableSet_singleton true)

theorem Lam_top (b : ℕ → ℕ → Bool) (n : ℕ) : (∑' m, if b m n then (2⁻¹ : ℝ≥0∞) ^ m else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' m, (2⁻¹ : ℝ≥0∞) ^ m) ?_ (ENNReal.tsum_le_tsum fun m => ?_)
  · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  · split_ifs <;> simp

theorem Lam_lt_iff (occ : ℕ → Prop) (t : ℕ → ℝ) (b : ℕ → ℕ → Bool) (hb : ∀ m n, b m n = decide (occ m ∧ occ n ∧ t m < t n))
    (ht : ∀ n m, occ n → occ m → t n = t m → n = m) {n m : ℕ} (hn : occ n) (hm : occ m) :
    Lam b n < Lam b m ↔ t n < t m := by
  have key : ∀ n m, occ n → occ m → t n < t m → Lam b n < Lam b m := by
    intro n m hn hm h
    unfold Lam
    refine (ENNReal.toReal_lt_toReal (Lam_top b n) (Lam_top b m)).2 ?_
    refine ENNReal.tsum_lt_tsum (i := n) (Lam_top b n) (fun j => ?_) ?_
    · by_cases hj : b j n = true
      · have : b j m = true := by
          rw [hb, decide_eq_true_iff] at hj ⊢
          exact ⟨hj.1, hm, hj.2.2.trans h⟩
        rw [ite_eq_left hj, ite_eq_left this]
      · rw [ite_eq_right hj]; exact zero_le
    · have h1 : ¬ b n n = true := by
        rw [hb, decide_eq_true_iff]
        exact fun h => lt_irrefl _ h.2.2
      have h2 : b n m = true := by
        rw [hb, decide_eq_true_iff]
        exact ⟨hn, hm, h⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
  refine ⟨fun h => ?_, key n m hn hm⟩
  rcases lt_trichotomy (t n) (t m) with h1 | h1 | h1
  · exact h1
  · rw [ht n m hn hm h1] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (key m n hm hn h1)).elim

/-! ### Entrance times as measurable functions -/

/-- The first entrance time, read at the rational times. -/
def first (A : Curve) (V : Window) : ℝ :=
  (⨅ q : ℚ, if (q : ℝ) ∈ unitInterval ∧ A.run q ∈ onSphere V then ENNReal.ofReal q else ⊤).toReal

theorem isOpen_onSphere (V : Window) : IsOpen (onSphere V) :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ V.isOpen

theorem first_eq (A : Curve) (V : Window) : first A V = A.firstIn (onSphere V) := by
  have hc : Continuous A.run := by
    have e : A.run = fun t => A.rep (projIcc 0 1 zero_le_one t) := by
      funext t
      unfold Curve.run
      split_ifs with h h'
      · rw [projIcc_of_mem _ h]
      · rw [projIcc_of_le_left _ h'.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra hc
          exact h ⟨not_lt.1 h', (not_le.1 hc).le⟩
        rw [projIcc_of_right_le _ h1]; rfl
    rw [e]
    exact A.rep.continuous.comp continuous_projIcc
  have ho := hc.isOpen_preimage _ (isOpen_onSphere V)
  set S := A.inRegion (onSphere V) with hS
  change first A V = sInf S
  have hb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hge : ∀ q : ℚ, (q : ℝ) ∈ unitInterval ∧ A.run q ∈ onSphere V → (q : ℝ) ∈ S := fun q h => h
  have dense : ∀ t ∈ S, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, (q : ℝ) ∈ S ∧ (q : ℝ) < t + ε := by
    intro t ht ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho t ht.2
    set η := min δ ε with hη
    have hη0 : 0 < η := lt_min hδ hε
    have hlt : max 0 (t - η) < min 1 (t + η) := by
      refine max_lt (lt_min one_pos (by linarith [ht.1.1])) (lt_min ?_ (by linarith))
      linarith [ht.1.2]
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have h3 := (le_max_left 0 (t - η)).trans_lt h1
    have h4 := (le_max_right 0 (t - η)).trans_lt h1
    have h5 := h2.trans_le (min_le_left 1 (t + η))
    have h6 := h2.trans_le (min_le_right 1 (t + η))
    refine ⟨q, ⟨⟨h3.le, h5.le⟩, hball ?_⟩, h6.trans_le (by linarith [min_le_right δ ε])⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left δ ε], by linarith [min_le_left δ ε]⟩
  unfold first
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have : ∀ q : ℚ, (if (q : ℝ) ∈ unitInterval ∧ A.run q ∈ onSphere V then ENNReal.ofReal q else ⊤) = ⊤ := fun q => by
      refine ite_eq_right fun h => ?_
      have := hge q h
      rw [h0] at this
      exact this
    rw [iInf_congr this, iInf_const, h0, Real.sInf_empty, ENNReal.toReal_top]
  · have h0 : 0 ≤ sInf S := le_csInf hne fun t ht => ht.1.1
    have e : (⨅ q : ℚ, if (q : ℝ) ∈ unitInterval ∧ A.run q ∈ onSphere V then ENNReal.ofReal q else ⊤)
        = ENNReal.ofReal (sInf S) := by
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0 : ℝ) < ε := hε
        obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + ε / 2 by linarith)
        obtain ⟨q, hq, hql⟩ := dense t ht (ε / 2) (by linarith)
        refine iInf_le_of_le q ?_
        rw [ite_eq_left (show (q : ℝ) ∈ unitInterval ∧ A.run q ∈ onSphere V from hq), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add h0 ε.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · split_ifs with h
        · exact ENNReal.ofReal_le_ofReal (csInf_le hb (hge q h))
        · exact le_top
    rw [e, ENNReal.toReal_ofReal h0]

theorem measurableSet_mem_onSphere : MeasurableSet {p : Sph × Window | p.1 ∈ onSphere p.2} := by
  have e : {p : Sph × Window | p.1 ∈ onSphere p.2}
      = ⋃ n : ℕ, ⋃ r : ℚ, (pt '' Metric.ball (TopologicalSpace.denseSeq ℂ n) r) ×ˢ
          {V : Window | Metric.closedBall (TopologicalSpace.denseSeq ℂ n) r ⊆ points V} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨z, hz, hzp⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 p.2.isOpen z hz
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < ε / 4 by linarith)
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
      refine ⟨n, r, ⟨z, Metric.mem_ball.2 (hn.trans h1), hzp⟩, fun w hw => hball ?_⟩
      have h3 := Metric.mem_closedBall.1 hw
      have h4 := dist_triangle w (TopologicalSpace.denseSeq ℂ n) z
      rw [dist_comm (TopologicalSpace.denseSeq ℂ n) z] at h4
      rw [Metric.mem_ball]
      linarith
    · rintro ⟨n, r, ⟨z, hz, hzp⟩, hsub⟩
      exact ⟨z, hsub (Metric.ball_subset_closedBall hz), hzp⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun r => MeasurableSet.prod ?_ ?_
  · exact ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ Metric.isOpen_ball).measurableSet
  · exact IGBlueprint.Lib.N2_3.measurableSet_subset_window (ProperSpace.isCompact_closedBall _ _)

theorem measurable_first {α : Type} [MeasurableSpace α] {A : α → Curve} (hA : Measurable A) {W : α → Window}
    (hW : Measurable W) : Measurable fun a => first (A a) (W a) := by
  refine (Measurable.iInf fun q => ?_).ennreal_toReal
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact ((IGBlueprint.Lib.N1_1.measurable_run q).comp hA |>.prodMk hW) measurableSet_mem_onSphere

/-! ### The disks of one typical curve -/

namespace Setting

variable {k : ℝ} (s : Setting k)

/-- A measurable version of the disk. -/
theorem exists_win (n : ℕ) : ∃ f : Walls → Window, Measurable f ∧ ∀ᵐ g ∂plaw (sd k), s.occ n g →
    f (s.Wa g) = s.win n (s.Wa g) := by
  have hk := s.flow
  obtain ⟨-, ⟨-, fB, hfB, hfBe⟩, -⟩ := N36_2Fin.Fie.act_read (s.base n) s.version
    ((s.base n).geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk (s.base n).sites hg) s.j0
  refine ⟨fB, hfB, ?_⟩
  filter_upwards [hfBe] with g h2 hg
  have h2' : fB (s.Wa g) = N36_2Fin.Fie.Bw k (s.d n) s.q s.L s.R s.j0 g := h2
  rw [h2']
  exact ite_eq_left hg.1

/-- Every target is visited once. -/
theorem mark_ae : ∀ᵐ g ∂plaw (sd k), ∀ i, (ctr k g).atMark (s.d i) := by
  have hk := s.flow
  have hL : ∀ i, ∃ L, Smp k (s.d i) (π / 2) L := fun i => exists_smp hk (s.d i) (π / 2)
  have hR : ∀ i, ∃ R, Smp k (s.d i) (-π / 2) R := fun i => exists_smp hk (s.d i) (-π / 2)
  choose L hL using hL
  choose R hR using hR
  exact (IGBlueprint.n34_5 k (plaw (sd k)) s.d s.d id L R hk (isProb_plaw (good hk)) hL hR).1

variable {s}
variable {g : PlaneField}

/-- The contour reaches the first target of a disk of the future after time zero, and the future half is then in the disk. -/
theorem time (T : s.Typ g) (M : ∀ i, (ctr k g).atMark (s.d i)) {n : ℕ} (hn : s.occ n g) :
    0 ≤ (ctr k g).through (s.d n) ∧ (ctr k g).η ((ctr k g).through (s.d n)) = s.d n := by
  set c := ctr k g with hc
  have hW : s.d n ∈ points (c.openSide (s.q s.j0) .right) :=
    (fut_iff T n).1 hn.1
  have hfin : s.d n ∈ (c.side 0 .right).finiteTrace := by
    have h1 : points (c.openSide (s.q s.j0) .right) = interior (c.side (s.q s.j0) .right).finiteTrace := rfl
    rw [h1, s.q0] at hW
    exact interior_subset hW
  have htr : s.d n ∈ c.η '' Ici 0 := by
    rw [← halfImage_zero T.area T.cent] at hfin
    exact hfin
  obtain ⟨t, ht0, hte⟩ := htr
  have htt : t = c.through (s.d n) := by
    have : t ∈ c.η ⁻¹' {s.d n} := hte
    rw [M n] at this
    exact this
  exact ⟨htt ▸ ht0, htt ▸ hte⟩

/-- One increasing parametrization of the future half by the times of the contour. -/
theorem common (T : s.Typ g) (M : ∀ i, (ctr k g).atMark (s.d i)) :
    ∃ σ : ℝ≥0 → ℝ, Monotone σ ∧ ∀ n, s.occ n g →
      σ (Real.toNNReal ((ctr k g).through (s.d n))) ∈ (s.half' g).inRegion (onSphere (s.win n (s.Wa g))) := by
  set c := ctr k g with hc
  have hG : c ∈ Gd := T.mem
  set F : ℝ → Sph := arm (s.q s.j0) .right c with hF
  have hFc : ContinuousOn F unitInterval := arm_cont hG _ _
  have hraw : ∀ u : unitInterval, IGBlueprint.Lib.N5_2.rawOf F u = F u := by
    have h : ∃ p : RawCurve, ∀ u : unitInterval, p u = F u :=
      ⟨⟨fun u => F u, hFc.comp_continuous continuous_subtype_val Subtype.prop⟩, fun _ => rfl⟩
    exact Classical.epsilon_spec h
  have h0 : F 0 = pt (c.η 0) := by
    rw [hF]; unfold arm
    rw [ite_eq_left (zero_lt_one' ℝ), s.q0, show c.through 0 = 0 from T.cent]
    simp
  have h1 : F 1 = pole := by
    rw [hF]; unfold arm
    exact ite_eq_right (lt_irrefl _)
  have hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1 := by
    refine IGBlueprint.Lib.N5_2.clock_pos_of_ne _ (a := 0) (b := 1) ?_
    rw [hraw, hraw]
    change F 0 ≠ F 1
    rw [h0, h1]
    exact OnePoint.coe_ne_infty _
  have hu : ∀ x : ℝ≥0, (x : ℝ) / (1 + x) ∈ unitInterval := fun x => by
    have h := x.coe_nonneg
    exact ⟨div_nonneg h (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  refine ⟨fun x => (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) ⟨_, hu x⟩ : ℝ), ?_, ?_⟩
  · intro x y hxy
    refine IGBlueprint.Lib.N4_3Rep.Phi_mono _ (show (x : ℝ) / (1 + x) ≤ y / (1 + y) from ?_)
    have hx := x.coe_nonneg
    have hy := y.coe_nonneg
    have h : (x : ℝ) ≤ y := hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro n hn
    have hdisk := (disk T hn.1).1
    obtain ⟨ht0, hte⟩ := time T M hn
    rw [← hc] at ht0 hte
    have hA : s.half' g = Curve.ofFun F := rfl
    set x := Real.toNNReal (c.through (s.d n)) with hx
    have hxv : (x : ℝ) = c.through (s.d n) := Real.coe_toNNReal _ ht0
    refine ⟨(IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) ⟨_, hu x⟩).2, ?_⟩
    rw [hA, IGBlueprint.Lib.N5_2.run_Phi hFc hL]
    change F ((x : ℝ) / (1 + x)) ∈ onSphere (s.win n (s.Wa g))
    have hx0 := x.coe_nonneg
    have hlt : (x : ℝ) / (1 + x) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have harg : (x : ℝ) / (1 + x) / (1 - (x : ℝ) / (1 + x)) = x := by
      have h1 : (1 : ℝ) + x ≠ 0 := by positivity
      rw [one_sub_div h1, add_sub_cancel_right, div_div_div_cancel_right₀ h1, div_one]
    have e : F ((x : ℝ) / (1 + x)) = pt (s.d n) := by
      rw [hF]; unfold arm
      rw [ite_eq_left hlt, s.q0, show c.through 0 = 0 from T.cent]
      simp only [Side.sign, one_mul, zero_add]
      rw [harg, hxv, hte]
    rw [e]
    exact ⟨s.d n, hdisk, rfl⟩

/-- **The entrance times of the disks are in the order of the first targets.** -/
theorem lab_lt (T : s.Typ g) (M : ∀ i, (ctr k g).atMark (s.d i)) {n m : ℕ} (hn : s.occ n g) (hm : s.occ m g) :
    s.lab n g < s.lab m g ↔ (ctr k g).through (s.d n) < (ctr k g).through (s.d m) := by
  have key : ∀ n m, s.occ n g → s.occ m g → (ctr k g).through (s.d n) < (ctr k g).through (s.d m) →
      s.lab n g < s.lab m g := by
    intro n m hn hm h
    obtain ⟨-, hc1, -, ob1, -⟩ := disk T hn.1
    obtain ⟨-, hc2, -, ob2, -⟩ := disk T hm.1
    have hd : Disjoint (onSphere (s.win n (s.Wa g))) (onSphere (s.win m (s.Wa g))) := by
      have hpt : Function.Injective pt := OnePoint.coe_injective
      refine (disjoint_image_iff hpt).2 (Set.disjoint_left.2 fun x hx hx' => ?_)
      have e : points (s.win n (s.Wa g)) = points (s.win m (s.Wa g)) := by
        rw [hc1] at hx
        rw [hc2] at hx'
        rw [hc1, hc2, connectedComponentIn_eq hx, connectedComponentIn_eq hx']
      rcases lt_trichotomy n m with hnm | hnm | hnm
      · exact hm.2 n hnm (e ▸ (disk T hn.1).1)
      · rw [hnm] at h; exact lt_irrefl _ h
      · exact hn.2 m hnm (e.symm ▸ (disk T hm.1).1)
    -- the same parametrization serves both disks
    obtain ⟨σ0, hσ0, H⟩ : ∃ σ0 : ℝ≥0 → ℝ, Monotone σ0 ∧ ∀ i, s.occ i g →
        σ0 (Real.toNNReal ((ctr k g).through (s.d i))) ∈ (s.half' g).inRegion (onSphere (s.win i (s.Wa g))) :=
      common T M
    refine firstIn_lt (isOpen_onSphere _) (isOpen_onSphere _) hd ob1.2.1 ob2.2.1 (H n hn) (H m hm)
      (hσ0 (Real.toNNReal_le_toNNReal h.le))
  refine ⟨fun h => ?_, key n m hn hm⟩
  rcases lt_trichotomy ((ctr k g).through (s.d n)) ((ctr k g).through (s.d m)) with h1 | h1 | h1
  · exact h1
  · have e : s.d n = s.d m := by rw [← (time T M hn).2, ← (time T M hm).2, h1]
    rw [s.d_inj e] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (key m n hm hn h1)).elim

end Setting

end MoT.Pf.S19_N19_2
