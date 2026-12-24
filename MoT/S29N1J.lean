import MoT.S29N1Def
import MoT.S29N0
import MoT.S03A2M

/-!
# Piece 29.N1, part J: the area swept by the chord is a Borel function of field and chord

A component is reached by finite chains of balls from a countable list, so that all is decided by the chord at countably many times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S29N1

open MoT.For MoT.Zip

/-! ## Balls -/

theorem exists_enum : ∃ e : ℕ → ℕ × ℚ, Function.Surjective e := exists_surjective_nat _

/-- The balls with centre in a dense sequence and rational radius, in a list. -/
def cen (i : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ (exists_enum.choose i).1
def cball (i : ℕ) : Set ℂ := Metric.ball (cen i) (exists_enum.choose i).2

theorem cball_open (i : ℕ) : IsOpen (cball i) := Metric.isOpen_ball
theorem cball_conn (i : ℕ) : IsPreconnected (cball i) := (convex_ball _ _).isPreconnected

theorem cen_mem {i : ℕ} {z : ℂ} (h : z ∈ cball i) : cen i ∈ cball i := Metric.mem_ball_self (dist_nonneg.trans_lt h)

theorem exists_cball {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ∃ i, z ∈ cball i ∧ cball i ⊆ O := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show 0 < ε / 3 by linarith)
  obtain ⟨q, h2, h3⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
  obtain ⟨i, hi⟩ := exists_enum.choose_spec (k, q)
  have hi' : cball i = Metric.ball (TopologicalSpace.denseSeq ℂ k) q := by unfold cball cen; rw [hi]
  refine ⟨i, by rw [hi']; exact hk.trans h2, fun w hw => h1 ?_⟩
  rw [hi', Metric.mem_ball] at hw
  rw [Metric.mem_ball]
  calc dist w z ≤ dist w (TopologicalSpace.denseSeq ℂ k) + dist (TopologicalSpace.denseSeq ℂ k) z := dist_triangle _ _ _
    _ < q + ε / 3 := add_lt_add hw (by rwa [dist_comm])
    _ < ε := by linarith

/-- `j` is reached from `z` by a chain of `n + 1` balls off `L`. -/
def Reach (L : Set ℂ) (z : ℂ) : ℕ → ℕ → Prop
  | 0, j => z ∈ cball j ∧ Disjoint (cball j) L
  | n + 1, j => ∃ i, Reach L z n i ∧ (cball i ∩ cball j).Nonempty ∧ Disjoint (cball j) L

theorem comp_reach {L : Set ℂ} (hL : IsClosed L) {z : ℂ} (hz : z ∉ L) (w : ℂ) : w ∈ connectedComponentIn Lᶜ z ↔ ∃ n j, Reach L z n j ∧ w ∈ cball j := by
  have hsub : ∀ n j, Reach L z n j → cball j ⊆ connectedComponentIn Lᶜ z := fun n => by
    induction n with
    | zero => rintro j ⟨h1, h2⟩; exact (cball_conn j).subset_connectedComponentIn h1 (subset_compl_iff_disjoint_right.2 h2)
    | succ n ih =>
      rintro j ⟨i, h1, ⟨w, h2, h3⟩, h4⟩
      rw [connectedComponentIn_eq (ih i h1 h2)]
      exact (cball_conn j).subset_connectedComponentIn h3 (subset_compl_iff_disjoint_right.2 h4)
  refine ⟨fun hw => ?_, fun ⟨n, j, h1, h2⟩ => hsub n j h1 h2⟩
  let A : Set ℂ := ⋃ (n) (j) (_ : Reach L z n j), cball j
  have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun j => isOpen_iUnion fun _ => cball_open j
  let A' : Set ℂ := ⋃ (j) (_ : Disjoint (cball j) L ∧ Disjoint (cball j) A), cball j
  have hA' : IsOpen A' := isOpen_iUnion fun j => isOpen_iUnion fun _ => cball_open j
  have mA : ∀ {w}, w ∈ A ↔ ∃ n j, Reach L z n j ∧ w ∈ cball j := fun {w} => by simp only [A, mem_iUnion, exists_prop]
  have mA' : ∀ {w}, w ∈ A' ↔ ∃ j, (Disjoint (cball j) L ∧ Disjoint (cball j) A) ∧ w ∈ cball j := fun {w} => by simp only [A', mem_iUnion, exists_prop]
  have hcov : connectedComponentIn Lᶜ z ⊆ A ∪ A' := fun w hw => by
    obtain ⟨j, h1, h2⟩ := exists_cball hL.isOpen_compl (connectedComponentIn_subset _ _ hw)
    have h3 := subset_compl_iff_disjoint_right.1 h2
    by_cases h4 : Disjoint (cball j) A
    · exact .inr (mA'.2 ⟨j, ⟨h3, h4⟩, h1⟩)
    · obtain ⟨w', h5, h6⟩ := not_disjoint_iff.1 h4
      obtain ⟨n, i, h7, h8⟩ := mA.1 h6
      exact .inl (mA.2 ⟨n + 1, j, ⟨i, h7, ⟨w', h8, h5⟩, h3⟩, h1⟩)
  have hzA : z ∈ A := by
    obtain ⟨j, h1, h2⟩ := exists_cball hL.isOpen_compl hz
    exact mA.2 ⟨0, j, ⟨h1, subset_compl_iff_disjoint_right.1 h2⟩, h1⟩
  have hd : Disjoint A A' := disjoint_left.2 fun w h1 h2 => by
    obtain ⟨j, h3, h4⟩ := mA'.1 h2; exact disjoint_left.1 h3.2 h4 h1
  exact mA.1 ((isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hA' hd hcov ⟨z, mem_connectedComponentIn hz, hzA⟩) hw)

/-! ## The domains -/

variable {c : Curve}

theorem late_closed (h : Drives (capOf c) c) (T : ℝ≥0) : IsClosed (lateTrace c T) := by
  have hc := S29N0.eta_cont h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  have h1 : pt q ≠ pole := OnePoint.coe_ne_infty q
  obtain ⟨O, O', hO, hO', h2, h3, h4⟩ := t2_separation h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((h.gen.2.2.2 h.life).eventually (hO'.mem_nhds h3))
  have h5 : IsClosed ((capOf c).η '' Icc T (max T M)) := (isCompact_Icc.image hc).isClosed
  have h6 : q ∉ (capOf c).η '' Icc T (max T M) := fun ⟨r, hr, e⟩ => hq ⟨r, hr.1, e⟩
  filter_upwards [(hO.preimage OnePoint.continuous_coe).mem_nhds h2, h5.isOpen_compl.mem_nhds h6] with z hz1 hz2
  rintro ⟨r, hr, rfl⟩
  exact disjoint_left.1 h4 hz1 (hM r (not_lt.1 fun h => hz2 ⟨r, ⟨hr, h.le.trans (le_max_right _ _)⟩, rfl⟩))

theorem late_im (h : Drives (capOf c) c) {T : ℝ≥0} {z : ℂ} (hz : z ∈ lateTrace c T) : 0 ≤ z.im := by
  obtain ⟨t, -, rfl⟩ := hz
  exact h.gen.2.1 t (by rw [h.life]; exact le_top)

/-- The times of a dense sequence. -/
def dt (k : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 k

theorem free_iff (h : Drives (capOf c) c) (T : ℝ≥0) (j : ℕ) : Disjoint (cball j) (lateTrace c T) ↔ ∀ k, (capOf c).η (T + dt k) ∉ cball j := by
  constructor
  · intro h1 k h2; exact disjoint_left.1 h1 h2 ⟨T + dt k, mem_Ici.2 (le_add_of_nonneg_right zero_le), rfl⟩
  · intro h1
    refine disjoint_left.2 ?_
    rintro _ h2 ⟨s, hs, rfl⟩
    have hc : Continuous fun r => (capOf c).η (T + r) := (S29N0.eta_cont h).comp (continuous_const.add continuous_id)
    obtain ⟨_, h3, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ((cball_open j).preimage hc) ⟨s - T, by
      show (capOf c).η (T + (s - T)) ∈ cball j; rwa [add_tsub_cancel_of_le hs]⟩
    exact h1 k h3

theorem mem_lateDom (h : Drives (capOf c) c) (T : ℝ≥0) (z : ℂ) : z ∈ lateDom c T ↔ (∃ j, z ∈ cball j ∧ Disjoint (cball j) (lateTrace c T)) ∧
    (¬ ∃ n j, Reach (lateTrace c T) z n j ∧ -Complex.I ∈ cball j) ∧ ∀ k, ¬ ∃ n j, Reach (lateTrace c T) z n j ∧ (capOf c).η (dt k) ∈ cball j := by
  have hL := late_closed h T
  have h1 : z ∉ lateTrace c T ↔ ∃ j, z ∈ cball j ∧ Disjoint (cball j) (lateTrace c T) :=
    ⟨fun hz => (exists_cball hL.isOpen_compl hz).imp fun j hj => ⟨hj.1, subset_compl_iff_disjoint_right.1 hj.2⟩, fun ⟨j, h2, h3⟩ => disjoint_left.1 h3 h2⟩
  rw [← h1]
  refine and_congr_right fun hz => ?_
  simp only [← comp_reach hL hz]
  have ho : IsOpen (connectedComponentIn (lateTrace c T)ᶜ z) := hL.isOpen_compl.connectedComponentIn
  constructor
  · intro h2
    refine ⟨fun h3 => ?_, fun k h3 => (h2 h3).2 ⟨_, rfl⟩⟩
    have : 0 < (-Complex.I).im := (h2 h3).1
    simp at this; linarith
  · rintro ⟨h2, h3⟩ w hw
    constructor
    · by_contra hw'
      have hw' : w.im ≤ 0 := not_lt.1 hw'
      obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 ho w hw
      have h5 : w - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ connectedComponentIn (lateTrace c T)ᶜ z := h4 (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]; exact half_lt_self hε)
      have h6 : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
      rw [connectedComponentIn_eq h5] at h2
      refine h2 (h6.subset_connectedComponentIn ?_ (fun q hq hq' => not_lt.2 (late_im h hq') hq) ?_)
      · show (w - ((ε / 2 : ℝ) : ℂ) * Complex.I).im < 0
        simp; linarith
      · show (-Complex.I).im < 0
        simp
    · rintro ⟨s, rfl⟩
      obtain ⟨_, h4, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (ho.preimage (S29N0.eta_cont h)) ⟨s, hw⟩
      exact h3 k h4

/-- Off the chord, `lateDom` does not cut a connected set. -/
theorem lateDom_const {T : ℝ≥0} {B : Set ℂ} (hB : IsPreconnected B) (hd : Disjoint B (range (capOf c).η)) {z w : ℂ} (hz : z ∈ B) (hw : w ∈ B)
    (h : z ∈ lateDom c T) : w ∈ lateDom c T := by
  have h1 : B ⊆ (lateTrace c T)ᶜ := fun q hq hq' => disjoint_left.1 hd hq (image_subset_range _ _ hq')
  have h2 := hB.subset_connectedComponentIn hz h1 hw
  exact ⟨h1 hw, by rw [← connectedComponentIn_eq h2]; exact h.2⟩

theorem lateTrace_zero : lateTrace c 0 = range (capOf c).η := by
  unfold lateTrace; rw [show Ici (0 : ℝ≥0) = univ from Ici_bot, image_univ]

/-- The balls which lie in the swept area. -/
def In (T : ℝ≥0) (c : Curve) (i : ℕ) : Prop := Disjoint (cball i) (lateTrace c 0) ∧ cen i ∈ lateDom c 0 ∧ cen i ∉ lateDom c T

theorem swept_union (h : Drives (capOf c) c) (T : ℝ≥0) : lateDom c 0 \ lateDom c T = ⋃ i, ⋃ (_ : In T c i), cball i := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, h3, h4⟩ := exists_cball (late_closed h 0).isOpen_compl h1.1
    have h5 := subset_compl_iff_disjoint_right.1 h4
    have h6 : Disjoint (cball i) (range (capOf c).η) := by rwa [← lateTrace_zero]
    exact ⟨i, ⟨h5, lateDom_const (cball_conn i) h6 h3 (cen_mem h3) h1, fun h7 => h2 (lateDom_const (cball_conn i) h6 (cen_mem h3) h3 h7)⟩, h3⟩
  · rintro ⟨i, ⟨h5, h1, h2⟩, h3⟩
    have h6 : Disjoint (cball i) (range (capOf c).η) := by rwa [← lateTrace_zero]
    exact ⟨lateDom_const (cball_conn i) h6 (cen_mem h3) h3 h1, fun h7 => h2 (lateDom_const (cball_conn i) h6 h3 (cen_mem h3) h7)⟩

/-! ## Measurability -/

theorem drives_of (c : S29N0.Chords) : Drives (capOf c) c := capOf_spec c.2

theorem meas_at (t : ℝ≥0) : Measurable fun c : S29N0.Chords => (capOf (c : Curve)).η t := (S29N0.measurable_cut 1).2.1.comp measurable_prodMk_right

theorem meas_ex {X : Type} [MeasurableSpace X] {p : ℕ → X → Prop} (h : ∀ j, MeasurableSet {c | p j c}) : MeasurableSet {c | ∃ j, p j c} := by
  have := MeasurableSet.iUnion h
  convert this using 1; ext c; simp

theorem meas_all {X : Type} [MeasurableSpace X] {p : ℕ → X → Prop} (h : ∀ j, MeasurableSet {c | p j c}) : MeasurableSet {c | ∀ j, p j c} := by
  have := MeasurableSet.iInter h
  convert this using 1; ext c; simp

theorem meas_free (T : ℝ≥0) (j : ℕ) : MeasurableSet {c : S29N0.Chords | Disjoint (cball j) (lateTrace c T)} := by
  simp only [free_iff (drives_of _)]
  exact meas_all fun k => (cball_open j).measurableSet.compl.preimage (meas_at _)

theorem meas_reach (T : ℝ≥0) (z : ℂ) (n j : ℕ) : MeasurableSet {c : S29N0.Chords | Reach (lateTrace c T) z n j} := by
  induction n generalizing j with
  | zero => exact (MeasurableSet.const _).inter (meas_free T j)
  | succ n ih => exact meas_ex fun i => (ih i).inter ((MeasurableSet.const _).inter (meas_free T j))

theorem meas_lateDom (T : ℝ≥0) (z : ℂ) : MeasurableSet {c : S29N0.Chords | z ∈ lateDom c T} := by
  simp only [mem_lateDom (drives_of _)]
  refine MeasurableSet.inter (meas_ex fun j => (MeasurableSet.const _).inter (meas_free T j)) (MeasurableSet.inter (MeasurableSet.compl ?_) ?_)
  · exact meas_ex fun n => meas_ex fun j => (meas_reach T z n j).inter (MeasurableSet.const _)
  · exact meas_all fun k => MeasurableSet.compl (meas_ex fun n => meas_ex fun j =>
      (meas_reach T z n j).inter ((cball_open j).measurableSet.preimage (meas_at (dt k))))

theorem meas_In (T : ℝ≥0) (i : ℕ) : MeasurableSet {c : S29N0.Chords | In T c i} :=
  (meas_free 0 i).inter ((meas_lateDom 0 _).inter (meas_lateDom T _).compl)

/-- The first `n` balls, those which count. -/
def some_balls (T : ℝ≥0) (n : ℕ) (c : Curve) : Finset ℕ := (Finset.range n).filter fun i => In T c i

theorem mem_balls {T : ℝ≥0} {n i : ℕ} : i ∈ some_balls T n c ↔ i < n ∧ In T c i := by simp [some_balls]

theorem meas_balls (T : ℝ≥0) (n : ℕ) : Measurable fun c : S29N0.Chords => some_balls T n c := by
  refine measurable_to_countable' fun S => ?_
  have h : MeasurableSet {c : S29N0.Chords | ∀ i, (i ∈ S ↔ i < n ∧ In T c i)} := meas_all fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i < n
    · simpa [h1, h2] using meas_In T i
    · simp [h1, h2]
    · have e : {c : S29N0.Chords | (i ∈ S ↔ i < n ∧ In T c i)} = {c : S29N0.Chords | In T c i}ᶜ := by ext c; simp [h1, h2]
      rw [e]; exact (meas_In T i).compl
    · simp [h1, h2]
  convert h using 1
  ext c
  show some_balls T n c = S ↔ ∀ i, (i ∈ S ↔ i < n ∧ In T c i)
  rw [Finset.ext_iff]
  exact forall_congr' fun i => by rw [mem_balls]; exact Iff.comm

theorem meas_fin (γ : ℝ) : Measurable fun q : HField × Finset ℕ => qArea γ q.1 (⋃ i ∈ q.2, cball i) := by
  refine measurable_from_prod_countable_left fun S => ?_
  exact (Measure.measurable_coe (MeasurableSet.biUnion S.countable_toSet fun i _ => (cball_open i).measurableSet)).comp ((S03A2M.choice_borel γ).1 hWin).1

theorem swept_sup (h : Drives (capOf c) c) (γ : ℝ) (f : HField) (T : ℝ≥0) :
    sweptArea γ (f, c) T = ⨆ n, qArea γ f (⋃ i ∈ some_balls T n c, cball i) := by
  unfold sweptArea
  rw [swept_union h]
  have h1 : (⋃ i, ⋃ (_ : In T c i), cball i) = ⋃ n, ⋃ i ∈ some_balls T n c, cball i := by
    ext z; simp only [mem_iUnion, exists_prop, mem_balls]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i + 1, i, ⟨Nat.lt_succ_self i, h1⟩, h2⟩, fun ⟨_, i, ⟨_, h1⟩, h2⟩ => ⟨i, h1, h2⟩⟩
  rw [h1]
  refine Monotone.measure_iUnion fun m n hmn => ?_
  show (⋃ i ∈ some_balls T m c, cball i) ⊆ ⋃ i ∈ some_balls T n c, cball i
  intro z hz
  simp only [mem_iUnion, exists_prop, mem_balls] at hz ⊢
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := hz
  exact ⟨i, ⟨h1.trans_le hmn, h2⟩, h3⟩

theorem meas_swept (γ : ℝ) (T : ℝ≥0) : Measurable fun p : HField × S29N0.Chords => sweptArea γ (p.1, (p.2 : Curve)) T := by
  simp only [swept_sup (drives_of _)]
  refine Measurable.iSup fun n => ?_
  exact (meas_fin γ).comp (f := fun p : HField × S29N0.Chords => (p.1, some_balls T n p.2)) (measurable_fst.prodMk ((meas_balls T n).comp measurable_snd))

/-- **The swept area is measurable.** -/
theorem aem_swept (γ : ℝ) (T : ℝ≥0) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → HField × Curve} (hX : AEMeasurable X P)
    (hc : ∀ᵐ ω ∂P, (X ω).2 ∈ S29N0.Chords) : AEMeasurable (fun ω => sweptArea γ (X ω) T) P := by
  let f : HField × Curve → ℝ≥0∞ := fun x => if x.2 ∈ S29N0.Chords then sweptArea γ x T else 0
  have hS : MeasurableSet {x : HField × Curve | x.2 ∈ S29N0.Chords} := (S29N0.measurable_cut 1).1.preimage measurable_snd
  have hf : Measurable f := by
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · have h1 : Measurable fun x : {x : HField × Curve | x.2 ∈ S29N0.Chords} => ((x.1.1, ⟨x.1.2, x.2⟩) : HField × S29N0.Chords) :=
        (measurable_fst.comp measurable_subtype_coe).prodMk ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
      convert (meas_swept γ T).comp h1 using 1
      funext x
      exact ite_eq_left x.2
    · convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
      funext x
      exact ite_eq_right x.2
  refine (hf.comp_aemeasurable hX).congr ?_
  filter_upwards [hc] with ω h
  simp only [f, Function.comp, h, ite_true]

end MoT.S29N1
