import MoT.Pf.S19_N19_2e
import MoT.Pf.S19_N19_2f
import IGBlueprint.Lib.N34_4JointMeas
import IGBlueprint.Lib.N34_4SideRead
import IGBlueprint.Lib.N48_1FinTurn
import IGBlueprint.Lib.N36_2FinVisMis
import IGBlueprint.Lib.N34_4RoomField
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 19.N19.2, helpers: the disks as functions of the walls

The charts of the disks and the occupied indices are measurable functions of the walls, on either half of the curve; the field
in the chart of a disk is read from the walls and the field off another disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical Distributions
open TopologicalSpace (Opens Compacts)
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N34_4 MoT MoT.Sfc
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp flp Dsk)
open IGBlueprint.Lib.N48_1Fin (turn_ae)
open IGBlueprint.Lib.N30_2Meas (idxv measurable_idxv index_eq_idxv)

namespace MoT.Pf.S19_N19_2

local instance : BorelSpace IGBlueprint.Sph := ⟨rfl⟩

private theorem measurable_unpack_sph : Measurable IGBlueprint.unpack := by
  have hp : Continuous packed := by
    unfold packed squeeze pt
    exact OnePoint.continuous_coe.comp (by fun_prop)
  have hinj : Injective packed := IGBlueprint.Lib.N34_3.packed_injective
  have he : MeasurableEmbedding packed := hp.measurableEmbedding hinj
  have h : IGBlueprint.unpack
      = extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, IGBlueprint.Lib.N34_3.unpack_packed]
      rfl
    · rw [extend_apply' _ _ _ hx]
      unfold IGBlueprint.unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

/-- A field whose values at the tests are measurable functions is a measurable function. -/
theorem exists_field_of {W : Type} [MeasurableSpace W] {U : Window} (g : Test U → W → ℝ) (hg : ∀ φ, Measurable (g φ)) :
    ∃ N : W → Fld U, Measurable N ∧ ∀ w (Y : Fld U), (∀ φ, g φ w = Y φ) → N w = Y := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  set ev : Fld U → (ℕ × ℕ → ℝ) := fun T j => T (LQGMetric.distGen U j) with hev
  have hevm : Measurable ev := measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have hemb : MeasurableEmbedding ev := hevm.measurableEmbedding (LQGMetric.injective_distOn_pairings (U := U))
  obtain ⟨d, hdm, hd⟩ := hemb.exists_measurable_extend (g := fun T : Fld U => T) measurable_id (fun _ => ⟨0⟩)
  refine ⟨fun w => d fun j => g (LQGMetric.distGen U j) w, hdm.comp (measurable_pi_iff.2 fun j => hg _), fun w Y h => ?_⟩
  have e : (fun j => g (LQGMetric.distGen U j) w) = ev Y := funext fun j => h _
  show d _ = Y
  rw [e]
  exact congrFun hd Y

/-- The change of coordinates of a field into the chart of a lens is a function of the field and the code. -/
theorem reader_chart {D : Type} [MeasurableSpace D] (C : Code D) (z : ℂ) (γ : ℝ) :
    ∃ N : PlaneField × D → Fld hWin, Measurable N ∧ ∀ (d : D) (l : Lens), C.Of d l z → ∀ φ : PlaneField,
      N (φ, d) = chg γ hWin (localCoord (l.chartAt z)) φ := by
  have key : ∀ ψ : Test hWin, ∃ g : PlaneField × D → ℝ, Measurable g ∧ ∀ (d : D) (l : Lens), C.Of d l z → ∀ φ : PlaneField,
      g (φ, d) = chg γ hWin (localCoord (l.chartAt z)) φ ψ := by
    intro ψ
    obtain ⟨K, E, τ, hE, hτ, hcov, hread⟩ := exists_push C z ψ
    have htot : ∀ d : D, ∃ n, d ∈ E n ∨ ((∀ m, d ∉ E m) ∧ n = 0) := by
      intro d
      by_cases h : ∃ n, d ∈ E n
      · exact h.imp fun n hn => Or.inl hn
      · exact ⟨0, Or.inr ⟨fun m hm => h ⟨m, hm⟩, rfl⟩⟩
    set I : D → ℝ := fun d => ∫ u, (Q γ * logRead C d u) * ψ u with hI
    have hIm : Measurable I := by
      have h1 : Measurable fun p : D × ℂ => (Q γ * logRead C p.1 p.2) * ψ p.2 :=
        (measurable_const.mul (measurable_logRead C)).mul (ψ.continuous.measurable.comp measurable_snd)
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    refine ⟨fun q => q.1 (planeTest (K (Nat.find (htot q.2))) (τ (Nat.find (htot q.2)) q.2)) + I q.2, ?_, ?_⟩
    · exact Measurable.find
        (f := fun n (q : PlaneField × D) => q.1 (planeTest (K n) (τ n q.2)) + I q.2)
        (p := fun n (q : PlaneField × D) => q.2 ∈ E n ∨ ((∀ m, q.2 ∉ E m) ∧ n = 0))
        (fun n => (measurable_eval_planeTest (K n) (fun q : PlaneField × D => q.1) measurable_fst (fun q => τ n q.2)
          ((hτ n).comp measurable_snd)).add (hIm.comp measurable_snd))
        (fun n => by
          have h1 : MeasurableSet {d : D | d ∈ E n ∨ ((∀ m, d ∉ E m) ∧ n = 0)} := by
            have h2 : MeasurableSet {d : D | ∀ m, d ∉ E m} := by
              rw [ofPred_forall]
              exact MeasurableSet.iInter fun m => (hE m).compl
            exact (hE n).union (h2.inter (MeasurableSet.const (n = 0)))
          exact measurable_snd h1)
        (fun q => htot q.2)
    · intro d l h φ
      have hmem : d ∈ E (Nat.find (htot d)) := by
        rcases Nat.find_spec (htot d) with h1 | ⟨hno, -⟩
        · exact h1
        · obtain ⟨n, hn⟩ := hcov d l h
          exact absurd hn (hno n)
      obtain ⟨-, htest⟩ := hread _ d l h hmem
      have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
      have hpw : points hWin = H := rfl
      set F : ℂ → ℂ := fun v => l.project v + z with hF
      have hbij : IsConformalBijection F (points hWin) (points (l.window z)) := lens_conformal h.valid z h.inj
      have hcont : ContinuousOn (corr γ F) (points hWin) := by
        have h1 : ContinuousOn (deriv F) H := (hbij.1.deriv hH).continuousOn
        refine continuousOn_const.mul (h1.norm.log fun v hv => ?_)
        exact norm_ne_zero_iff.2 (deriv_ne_zero_of_conformal hbij hv)
      have e1 : EqOn (localCoord (l.chartAt z)) F (points hWin) := fun u hu => by
        show value (l.chartAt z (pt u)) = F u
        rw [N34_5FinPrj.chartAt_pt h.valid z hu]
        rfl
      have e2 : EqOn (corr γ (localCoord (l.chartAt z))) (corr γ F) (points hWin) := fun u hu => by
        unfold corr
        rw [Filter.EventuallyEq.deriv_eq (e1.eventuallyEq_of_mem (hH.mem_nhds hu))]
      have e3 : chg γ hWin (localCoord (l.chartAt z)) φ = pullAdd hWin F (corr γ F) φ :=
        IGBlueprint.Lib.N8_2Arc.pullAdd_congr e1 e2 φ
      show φ (planeTest (K (Nat.find (htot d))) (τ (Nat.find (htot d)) d)) + I d = _
      rw [e3, pullAdd_conformal_apply hbij hcont φ ψ, htest, hI]
      refine congrArg _ (integral_congr_ae (Eventually.of_forall fun u => ?_))
      by_cases hu : u ∈ H
      · show (Q γ * logRead C d u) * ψ u = corr γ F u * ψ u
        rw [logRead_eq C z h hu]
        rfl
      · have : ψ u = 0 := image_eq_zero_of_notMem_tsupport fun hm => hu (ψ.tsupport_subset hm)
        show (Q γ * logRead C d u) * ψ u = corr γ F u * ψ u
        rw [this, mul_zero, mul_zero]
  choose g hgm hg using key
  obtain ⟨N, hN, hNe⟩ := exists_field_of g hgm
  exact ⟨N, hN, fun d l h φ => hNe _ _ fun ψ => hg ψ d l h φ⟩

/-! ### The sheet index of the walls -/

/-- The index which grounds the second ray, read from its angles. -/
def gi (w : Walls) : ℤ := limUnder atTop fun n : ℕ => -idxv ((w.2 n).U 0)

theorem measurable_gi : Measurable gi := by
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have h0 : Measurable fun w : Walls => w.2 n := (measurable_pi_apply n).comp measurable_snd
  exact (measurable_of_countable (fun j : ℤ => -j)).comp
    (measurable_idxv.comp ((N30_2Rec.measurable_rayU 0).comp h0))

theorem gi_eq {w : Walls} {B : PlaneRay} {N : ℤ} (hB : Nice B) (h : w.2 = (B.addIndex N).sequence) : gi w = w.2.groundIndex := by
  have h1 : Tendsto (fun n : ℕ => -idxv ((w.2 n).U 0)) atTop (𝓝 (w.2.groundIndex)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hB.exit_tendsto.eventually_ge_atTop 0] with n hn
    have h4 : (w.2 n).U 0 = (B.addIndex N).U 0 := by
      rw [h, N32_3Fin.seq_U, min_eq_right hn]
    rw [h4, h, N29_7Fin.groundIndex_sequence hB, ← index_eq_idxv, N26_1Fin.index_addIndex,
      N29_7Fin.index_zero hB.full.can.1, zero_add]
  exact h1.limUnder_eq

def addR (n : ℤ) (r : Ray) : Ray := r.addIndex n

theorem measurable_addR : Measurable fun x : ℤ × Ray => addR x.1 x.2 :=
  measurable_from_prod_countable_right fun n =>
    measurable_pi_iff.2 fun m => (N26_1Fin.measurable_addIndex n).comp (measurable_pi_apply m)

/-- The walls after the colors are exchanged. -/
def flp' (w : Walls) : Walls := (addR (gi w) w.2, addR (gi w - 1) w.1)

theorem measurable_flp' : Measurable flp' :=
  (measurable_addR.comp (measurable_gi.prodMk measurable_snd)).prodMk
    (measurable_addR.comp ((measurable_gi.sub_const 1).prodMk measurable_fst))

/-- The walls on the sheet of the half. -/
def sw (e : Side) (w : Walls) : Walls := e.select (flp' w) w

theorem measurable_sw (e : Side) : Measurable (sw e) := by
  cases e
  · exact measurable_flp'
  · exact measurable_id

/-- The constant added to the section on the sheet of the half. -/
def cs (k : ℝ) (e : Side) (w : Walls) : ℝ := e.select (π * chi k + ((gi w - 1 : ℤ) : ℝ) * (sd k).r) 0

theorem measurable_cs (k : ℝ) (e : Side) : Measurable (cs k e) := by
  cases e
  · exact measurable_const.add
      (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (measurable_gi.sub_const 1)).mul measurable_const)
  · exact measurable_const

namespace Setting

variable {k : ℝ} (s : Setting k)

/-- The field on the sheet of the half: the future of `sh e g` is the half `e` of `g`. -/
def sh (k : ℝ) (e : Side) (g : PlaneField) : PlaneField := e.select (swp k g) g

theorem measurable_sh (hk : flowing k) (e : Side) : Measurable (sh k e) := by
  cases e
  · exact measurable_swp hk
  · exact measurable_id

theorem ae_sh (hk : flowing k) (e : Side) {p : PlaneField → Prop} (h : ∀ᵐ g ∂plaw (sd k), p g) :
    ∀ᵐ g ∂plaw (sd k), p (sh k e g) := by
  cases e
  · change ∀ᵐ g ∂plaw (sd k), p (swp k g)
    rw [← law_swp hk] at h
    exact ae_of_ae_map (measurable_swp hk).aemeasurable h
  · exact h

/-- On the sheet of a half the walls and the section are read from the walls. -/
theorem sheet_ae : ∀ᵐ g ∂plaw (sd k), ∀ e, s.Wa (sh k e g) = sw e (s.Wa g) ∧
    s.sc (sh k e g) = shift (s.sc g) (cs k e (s.Wa g)) := by
  have hk := s.flow
  have hl : Smp k 0 (π / 2) (s.L s.j0) := by
    have := ((s.base 0).left s.j0).2
    rwa [s.q0] at this
  have hr : Smp k 0 (-π / 2) (s.R s.j0) := by
    have := ((s.base 0).right s.j0).2
    rwa [s.q0] at this
  filter_upwards [swp_walls hk hl hr, turn_ae hk hl hr] with g h1 t e
  obtain ⟨A, B, N, nA, nB, w1, -, -⟩ := t.walls
  have hgi : gi (s.Wa g) = (s.Wa g).2.groundIndex :=
    gi_eq (B := B) (N := N) nB (congrArg Prod.snd w1)
  cases e
  · constructor
    · change s.Wa (swp k g) = flp' (s.Wa g)
      refine h1.1.trans ?_
      unfold flp' flp addR
      rw [hgi]
      rfl
    · change s.sc (swp k g) = shift (s.sc g) (π * chi k + ((gi (s.Wa g) - 1 : ℤ) : ℝ) * (sd k).r)
      rw [hgi]
      exact h1.2.2
  · refine ⟨rfl, ?_⟩
    change s.sc g = shift (s.sc g) 0
    ext ψ
    rw [N21_2.shift_apply, zero_mul, add_zero]

/-- **The charts of the disks are read from the walls.** -/
theorem exists_code (n : ℕ) : ∃ C : Code Walls, ∀ᵐ g ∂plaw (sd k), g ∈ s.fut n →
    C.Of (s.Wa g) (s.lw n (s.Wa g)) (s.q s.j0) := by
  have hk := s.flow
  have hcell := (s.base 0).cells s.j0 (s.d n)
  obtain ⟨⟨-, f, hf, hfe⟩, -, -⟩ := hcell
  have hΦ : ∀ y, Measurable fun w => unpack ((f w).2.1 (pt y)) := fun y =>
    measurable_unpack_sph.comp ((measurable_pi_apply (pt y)).comp (measurable_fst.comp (measurable_snd.comp hf)))
  refine ⟨⟨fun w y => unpack ((f w).2.1 (pt y)), fun w => (f w).2.2, fun w => (f w).1, hΦ,
    measurable_snd.comp (measurable_snd.comp hf), measurable_fst.comp hf⟩, ?_⟩
  have hfut : ∀ᵐ g ∂plaw (sd k), g ∈ s.fut n ↔ s.d n ∈ points ((ctr k g).openSide (s.q s.j0) .right) := by
    filter_upwards [s.typ_ae] with g T using fut_iff T n
  have hset : (plaw (sd k)).restrict (s.fut n)
      = (plaw (sd k)).restrict {x | s.d n ∈ points ((ctr k x).openSide (s.q s.j0) .right)} :=
    Measure.restrict_congr_set (hfut.mono fun _ h => propext h)
  have hd : ∀ᵐ g ∂(plaw (sd k)).restrict (s.fut n), Dsk k (s.d n) s.q s.L s.R s.j0 g :=
    N36_2Fin.dsk_ae (s.base n) ((s.base n).geo.mono fun _ hg =>
      chainStep_of_grow growStep _ _ _ _ _ _ hk (s.base n).sites hg) s.j0
  rw [← hset] at hfe
  have hfut' : NullMeasurableSet (s.fut n) (plaw (sd k)) := N34_5Fin.null_act (s.base n) s.j0
  filter_upwards [(ae_restrict_iff'₀ hfut').1 hfe, (ae_restrict_iff'₀ hfut').1 hd] with g h1 h2 hg
  have hc := h1 hg
  have D := h2 hg
  have hv : (s.lw n (s.Wa g)).valid := D.valid
  have hinj : InjOn (s.lw n (s.Wa g)).project H := D.inj
  have hc' : f (s.Wa g) = (s.lw n (s.Wa g)).chartCode := hc
  refine ⟨hv, ?_, congrArg Prod.fst hc', fun y hy => ?_, congrArg (fun c => c.2.2) hc'⟩
  · intro a ha b hb hab
    have hdom : points (s.lw n (s.Wa g)).dom = (s.lw n (s.Wa g)).liftMap '' H := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · obtain ⟨p, ⟨u, hu, rfl⟩, he⟩ := hv.1.2.2.1.surjOn (mem_image_of_mem pt hx)
        exact ⟨u, hu, OnePoint.coe_injective he⟩
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨y, hy, he⟩ := hv.1.2.2.1.mapsTo (mem_image_of_mem pt hu)
        have e' : y = (s.lw n (s.Wa g)).liftMap u := OnePoint.coe_injective he
        exact e' ▸ hy
    rw [hdom] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv', rfl⟩ := hb
    have : (s.lw n (s.Wa g)).project u = (s.lw n (s.Wa g)).project v := add_right_cancel hab
    rw [hinj hu hv' this]
  · have hpt : pt y ∈ closure half := image_closure_subset_closure_image OnePoint.continuous_coe ⟨y, hy.1, rfl⟩
    have h3 := congrArg (fun c => c.2.1 (pt y)) hc'
    have h4 : (f (s.Wa g)).2.1 (pt y) = (s.lw n (s.Wa g)).chart (pt y) := h3.trans (ite_eq_left hpt)
    show unpack ((f (s.Wa g)).2.1 (pt y)) = unpack ((s.lw n (s.Wa g)).chart (pt y))
    rw [h4]

/-- **The occupied indices are read from the walls.** -/
theorem exists_occ (n : ℕ) : ∃ O : Set Walls, MeasurableSet O ∧ ∀ᵐ g ∂plaw (sd k), (s.Wa g ∈ O ↔ s.occ n g) := by
  have hk := s.flow
  obtain ⟨⟨-, fa, hfa, hfae⟩, ⟨-, fB, hfB, hfBe⟩, -⟩ := N36_2Fin.Fie.act_read (s.base n) s.version
    ((s.base n).geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk (s.base n).sites hg) s.j0
  refine ⟨{w | fa w = true ∧ ∀ i < n, s.d i ∉ points (fB w)}, ?_, ?_⟩
  · have h1 : MeasurableSet {w : Walls | fa w = true} := hfa (measurableSet_singleton true)
    have h2 : MeasurableSet {w : Walls | ∀ i < n, s.d i ∉ points (fB w)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hfB (N34_4.measurableSet_mem_window (s.d i))).compl
    exact h1.inter h2
  · filter_upwards [hfae, hfBe] with g h1 h2
    have h1' : fa (s.Wa g) = decide (g ∈ s.fut n) := h1
    have h2' : fB (s.Wa g) = N36_2Fin.Fie.Bw k (s.d n) s.q s.L s.R s.j0 g := h2
    show (fa (s.Wa g) = true ∧ ∀ i < n, s.d i ∉ points (fB (s.Wa g))) ↔ s.occ n g
    rw [h1', decide_eq_true_iff]
    refine and_congr_right fun hg => ?_
    have h3 : N36_2Fin.Fie.Bw k (s.d n) s.q s.L s.R s.j0 g = s.win n (s.Wa g) := ite_eq_left hg
    rw [h2', h3]

/-- The future halves of a field and of the field with the exchanged colors are disjoint. -/
theorem disjoint_halves : ∀ᵐ g ∂plaw (sd k), Disjoint (s.Wg g) (s.Wg (sh k .left g)) := by
  have hk := s.flow
  filter_upwards [s.typ_ae, ae_sh s.flow .left s.typ_ae, swp_order hk] with g T T' hord
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have ho : IsOpen (s.Wg g ∩ s.Wg (sh k .left g)) :=
    ((ctr k g).openSide (s.q s.j0) .right).isOpen.inter ((ctr k (sh k .left g)).openSide (s.q s.j0) .right).isOpen
  obtain ⟨y, hy, hyd⟩ := N32_1Fin.dense_dy.inter_open_nonempty _ ho (nonempty_iff_ne_empty.2 hne)
  obtain ⟨n, hn⟩ : y ∈ range s.d := s.d_range ▸ hyd
  rw [← hn] at hy
  have h1 : g ∈ s.fut n := (fut_iff T n).2 hy.1
  have h2 : sh k .left g ∈ s.fut n := (fut_iff T' n).2 hy.2
  have h0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := s.q0 ▸ zero_mem
  have o := hord 0 h0 (s.d n) (s.d_mem n)
  have e1 : (ctr k g).through 0 < (ctr k g).through (s.d n) := by
    have := h1
    change (ctr k g).through (s.q s.j0) < (ctr k g).through (s.d n) at this
    rwa [s.q0] at this
  have e2 : (ctr k (swp k g)).through 0 < (ctr k (swp k g)).through (s.d n) := by
    have := h2
    change (ctr k (swp k g)).through (s.q s.j0) < (ctr k (swp k g)).through (s.d n) at this
    rwa [s.q0] at this
  exact lt_asymm e1 (o.1 e2)

/-- The windows of two different occupied disks, on any two halves, are disjoint. -/
theorem disjoint_disks : ∀ᵐ g ∂plaw (sd k), ∀ (n0 n : ℕ) (e : Side), s.occ n0 g → s.occ n (sh k e g) →
    (e, n) ≠ (Side.right, n0) → Disjoint (points (s.win n (s.Wa (sh k e g)))) (points (s.win n0 (s.Wa g))) := by
  filter_upwards [s.typ_ae, ae_sh s.flow .left s.typ_ae, s.disjoint_halves] with g T T' hd n0 n e h0 h1 hne
  have c0 := (disk T h0.1).2.1
  cases e
  · have c1 := (disk T' h1.1).2.1
    refine hd.symm.mono ?_ ?_
    · rw [c1]; exact connectedComponentIn_subset _ _
    · rw [c0]; exact connectedComponentIn_subset _ _
  · change s.occ n g at h1
    change Disjoint (points (s.win n (s.Wa g))) (points (s.win n0 (s.Wa g)))
    have c1 := (disk T h1.1).2.1
    by_contra hcon
    obtain ⟨x, hx1, hx0⟩ := not_disjoint_iff.1 hcon
    have e1 : points (s.win n (s.Wa g)) = points (s.win n0 (s.Wa g)) := by
      rw [c1] at hx1
      rw [c0] at hx0
      rw [c1, c0, connectedComponentIn_eq hx1, connectedComponentIn_eq hx0]
    have hn : n ≠ n0 := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hn with h | h
    · exact h0.2 n h (e1 ▸ (disk T h1.1).1)
    · exact h1.2 n0 h (e1.symm ▸ (disk T h0.1).1)

/-- The field off a disk. -/
def offp (n0 : ℕ) (g : PlaneField) : Patch := offDisk (s.lw n0 (s.Wa g)) (s.q s.j0) (s.sc g)

/-- **The filling of a disk is read from the walls and the field off another disk.** -/
theorem exists_read (n0 n : ℕ) (e : Side) (hne : (e, n) ≠ (Side.right, n0)) :
    ∃ F : Walls × Patch → Curve, Measurable F ∧ ∀ᵐ g ∂plaw (sd k), s.occ n0 g → s.occ n (sh k e g) →
      F (s.Wa g, s.offp n0 g) = s.fil n (sh k e g) := by
  have hk := s.flow
  obtain ⟨C, hC⟩ := s.exists_code n
  set C' : Code Walls := ⟨fun w => C.Φ (sw e w), fun w => C.a (sw e w), fun w => C.δ (sw e w),
    fun y => (C.hΦ y).comp (measurable_sw e), C.ha.comp (measurable_sw e), C.hδ.comp (measurable_sw e)⟩ with hC'
  choose g hgm hg using fun φ : HTest => reader_off C' (s.q s.j0) φ (cs k e) (measurable_cs k e) k
  obtain ⟨N, hN, hNe⟩ := exists_field_of g hgm
  refine ⟨fun x => plainFill (dual k) (-N x), (meas_fill_neg hk).comp hN, ?_⟩
  filter_upwards [s.sheet_ae, ae_sh hk e hC, s.disjoint_disks] with x hsh hc hdis h0 h1
  obtain ⟨hw, hsc⟩ := hsh e
  have O := hc h1.1
  have O' : C'.Of (s.Wa x) (s.lw n (s.Wa (sh k e x))) (s.q s.j0) := by
    refine ⟨O.valid, O.inj, ?_, ?_, ?_⟩
    · show C.δ (sw e (s.Wa x)) = _
      rw [← hw]; exact O.dom
    · show EqOn (C.Φ (sw e (s.Wa x))) _ _
      rw [← hw]; exact O.lift
    · show C.a (sw e (s.Wa x)) = _
      rw [← hw]; exact O.arg
  have hsub : points (s.win n (s.Wa (sh k e x))) ⊆ points (s.offp n0 x).dom := by
    have h2 := hdis n0 n e h0 h1 hne
    have h3 : Disjoint (points (s.win n (s.Wa (sh k e x)))) (closure (points (s.win n0 (s.Wa x)))) :=
      h2.closure_right (s.win n (s.Wa (sh k e x))).isOpen
    have h4 : points (s.offp n0 x).dom = (closure (points (s.win n0 (s.Wa x))))ᶜ :=
      isClosed_closure.isOpen_compl.interior_eq
    rw [h4]
    exact h3.subset_compl_right
  have e1 : N (s.Wa x, s.offp n0 x) = s.raw n (sh k e x) := by
    refine hNe _ _ fun φ => hg φ (s.Wa x) (s.offp n0 x) _ O' (s.sc (sh k e x)) hsub fun ψ hψ => ?_
    have hψ' : tsupport ψ ⊆ points (s.offp n0 x).dom := hψ.trans hsub
    have h5 : (s.offp n0 x).read ψ = s.sc x ψ := by
      rw [Patch.read, ite_eq_left hψ']
      show restrictField (s.offp n0 x).dom (s.sc x) (asTest (s.offp n0 x).dom ψ) = _
      rw [N2_3R.restrictField_apply (le_top : (s.offp n0 x).dom ≤ ⊤)]
      refine congrArg _ ?_
      ext z
      rw [N2_3.coe_asTest _ (subset_univ _), N2_3.coe_asTest _ hψ']
    rw [h5, hsc, N21_2.shift_apply, N21_2.shift_apply]
    show s.sc x ψ + cs k e (s.Wa x) * ((0 : PlaneField) ψ + 1 * _) = _
    rw [show (0 : PlaneField) ψ = 0 from rfl, zero_add, one_mul]
  show plainFill (dual k) (-N (s.Wa x, s.offp n0 x)) = _
  rw [e1]
  rfl

end Setting

end MoT.Pf.S19_N19_2
