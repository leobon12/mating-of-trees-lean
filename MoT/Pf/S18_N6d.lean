import MoT.Pf.S18_N6c
import MoT.Pf.S18_WalkSets
import MoT.Pf.S18_WalkTime

/-!
# The clauses of 18.N18.6 at typical times

The clauses on walks and mergers (all but the matching of the lengths) hold at the marked points together with almost
every finite family of quantum times. For fixed points they hold for almost every curve, the set of curve and points
where they hold is Borel, and the points at typical quantum times are independent of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N6

open MoT MoT.Sfc MoT.Pf.S18_WalkMeas MoT.Pf.S18_WalkSets IGBlueprint.Lib.N32_3Fin
open MoT.Pf.S17_N17_3b

/-! ## Several typical points -/

/-- The law of `n` independent points with law `κ a`, also where `κ a` is not sigma-finite. -/
def tupleKernel {α : Type*} [MeasurableSpace α] (κ : Kernel α ℂ) : (n : ℕ) → Kernel α (Fin n → ℂ)
  | 0 => Kernel.const α (Measure.dirac fun i => i.elim0)
  | n + 1 => (κ ×ₖ tupleKernel κ n).map fun q => Fin.cons q.1 q.2

theorem measurable_finCons {n : ℕ} : Measurable fun q : ℂ × (Fin n → ℂ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℂ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

instance {α : Type*} [MeasurableSpace α] (κ : Kernel α ℂ) [IsSFiniteKernel κ] (n : ℕ) :
    IsSFiniteKernel (tupleKernel κ n) := by
  induction n with
  | zero => unfold tupleKernel; infer_instance
  | succ n ih => unfold tupleKernel; infer_instance

theorem tupleKernel_eq {α : Type*} [MeasurableSpace α] (κ : Kernel α ℂ) [IsSFiniteKernel κ] (a : α)
    [SigmaFinite (κ a)] (n : ℕ) : tupleKernel κ n a = Measure.pi fun _ : Fin n => κ a := by
  induction n with
  | zero =>
    simp only [tupleKernel, Kernel.const_apply]
    exact (Measure.pi_of_empty _ _).symm
  | succ n ih =>
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => κ a) 0).symm
    rw [tupleKernel, Kernel.map_apply _ measurable_finCons, Kernel.prod_apply, ih, ← h.map_eq]
    congr 1
    funext q
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem sigmaFinite_area {c : Contour} (hc : c.proper) : SigmaFinite (volume.map c.η) := by
  refine ⟨⟨⟨fun k => Metric.closedBall 0 k, fun _ => trivial, fun k => ?_, Metric.iUnion_closedBall_nat 0⟩⟩⟩
  have hO : (pt '' Metric.closedBall (0 : ℂ) k)ᶜ ∈ 𝓝 pole :=
    (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
      (fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty x hx)
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 (hc.2.1 hO)
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 (hc.2.2 hO)
  rw [Measure.map_apply hc.1.measurable Metric.isClosed_closedBall.measurableSet]
  refine lt_of_le_of_lt (measure_mono fun t ht => ?_) (measure_Icc_lt_top (a := a) (b := b))
  refine ⟨le_of_not_ge fun h => ha t h ⟨c.η t, ht, rfl⟩, le_of_not_ge fun h => hb t h ⟨c.η t, ht, rfl⟩⟩

/-- A Borel property of the curve and finitely many points which holds almost surely at all fixed points holds at the
points visited at almost every family of quantum times. -/
theorem ae_typical_pi {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (n : ℕ) (B : Set (Contour × (Fin n → ℂ)))
    (hB : MeasurableSet B) (h0 : ∀ p : Fin n → ℂ, ∀ᵐ c ∂curveLaw γ, (c, p) ∉ B) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, (ξ x, fun k => (quantumCurve γ (h x) (ξ x)).η (s k)) ∉ B := by
  have := hC.prob
  have hcurve : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  obtain ⟨κ, hκ, hκe⟩ := sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
  set ρ := tupleKernel κ n with hρ
  have hprod : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ρ p.1 (Prod.mk p.2 ⁻¹' B) = 0 := by
    have hS : MeasurableSet {p : PlaneField × Contour | ρ p.1 (Prod.mk p.2 ⁻¹' B) = 0} := by
      have hs : MeasurableSet {x : (PlaneField × Contour) × (Fin n → ℂ) | (x.1.2, x.2) ∈ B} :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB
      have hm := Kernel.measurable_kernel_prodMk_left (κ := ρ.comap (Prod.fst : PlaneField × Contour → PlaneField)
        measurable_fst) hs
      exact measurableSet_eq_fun hm measurable_const
    have h1 : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ᵐ c ∂curveLaw γ, ρ h (Prod.mk c ⁻¹' B) = 0 := by
      refine Eventually.of_forall fun h => ?_
      have h2 : (curveLaw γ).prod (ρ h) B = 0 := by
        rw [Measure.prod_apply_symm hB]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p => ?_)
        exact measure_eq_zero_iff_ae_notMem.2 (h0 p)
      exact (Measure.measure_prod_null hB).1 h2
    exact (Measure.ae_prod_iff_ae_ae hS).2 h1
  have hX : ∀ᵐ x ∂P, ρ (h x) (Prod.mk (ξ x) ⁻¹' B) = 0 := by
    have hXm : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
    have hlaw : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
    rw [← hlaw] at hprod
    exact ae_of_ae_map hXm hprod
  filter_upwards [hX, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC,
    MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x hx hq ha hg
  set η := quantumCurve γ (h x) (ξ x) with hη
  have hcont : Continuous η.η := hq.2.1.1
  have hmap : planeArea γ (h x) = volume.map η.η := ha.1
  have hprop : η.proper := by
    obtain ⟨-, -, -, -, -, τ, -, -, hξ⟩ := hq
    change ξ x = retime η τ at hξ
    obtain ⟨-, hat, -⟩ := hg
    have e : η.η = (ξ x).η ∘ τ.symm := by
      funext u
      rw [hξ]
      simp [retime]
    refine ⟨hcont, ?_, ?_⟩
    · rw [e]
      exact hat.1.2.1.comp τ.symm.tendsto_atBot
    · rw [e]
      exact hat.1.2.2.comp τ.symm.tendsto_atTop
  have hsf := sigmaFinite_area hprop
  have hκx : κ (h x) = volume.map η.η := by
    rw [← hmap]
    ext Z _
    rw [hκe]
    rfl
  have : SigmaFinite (κ (h x)) := hκx ▸ hsf
  rw [hρ, tupleKernel_eq, hκx, ← Measure.pi_map_pi (fun _ => hcont.measurable.aemeasurable), ← volume_pi] at hx
  have hm : Measurable fun s : Fin n → ℝ => fun k => η.η (s k) :=
    measurable_pi_iff.2 fun k => hcont.measurable.comp (measurable_pi_apply k)
  exact ae_of_ae_map hm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hx)

/-! ## The points visited more than once -/

theorem measurable_eval (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp
    (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η))))

/-- The points visited at two times, read from the rational times. -/
def Multi : Set (Contour × ℂ) :=
  ⋃ (a : ℚ) (b : ℚ) (d : ℚ) (e : ℚ) (_ : a < b ∧ b < d ∧ d < e),
    {x : Contour × ℂ | x.2 ∈ S17_N7.vis (fun t => x.1.η t) a b} ∩ {x | x.2 ∈ S17_N7.vis (fun t => x.1.η t) d e}

theorem measurableSet_multi : MeasurableSet Multi :=
  MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
      (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t)
        (fun t => measurable_eval (t : ℝ)) a b).inter
      (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t)
        (fun t => measurable_eval (t : ℝ)) d e)

theorem mem_multi {c : Contour} (hc : Continuous c.η) (w : ℂ) :
    (c, w) ∈ Multi ↔ (c.η ⁻¹' {w}).Nontrivial := by
  unfold Multi
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨a, b, d, e, ⟨hab, hbd, hde⟩, h1, h2⟩
    have h3 : (b : ℝ) < d := by exact_mod_cast hbd
    rw [S17_N7.vis_eq hc (by exact_mod_cast hab)] at h1
    rw [S17_N7.vis_eq hc (by exact_mod_cast hde)] at h2
    obtain ⟨u, hu, hu'⟩ := h1
    obtain ⟨v, hv, hv'⟩ := h2
    exact ⟨u, hu', v, hv', (lt_of_le_of_lt hu.2 (lt_of_lt_of_le h3 hv.1)).ne⟩
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := h.exists_lt
    obtain ⟨b, hub, hbv⟩ := exists_rat_btwn huv
    obtain ⟨d, hbd, hdv⟩ := exists_rat_btwn hbv
    obtain ⟨a, ha⟩ := exists_rat_lt u
    obtain ⟨e, he⟩ := exists_rat_gt v
    have h1 : (a : ℝ) < b := ha.trans hub
    have h2 : (d : ℝ) < e := hdv.trans he
    refine ⟨a, b, d, e, ⟨by exact_mod_cast h1, by exact_mod_cast hbd, by exact_mod_cast h2⟩, ?_, ?_⟩
    · rw [S17_N7.vis_eq hc h1]
      exact ⟨u, ⟨ha.le, hub.le⟩, hu⟩
    · rw [S17_N7.vis_eq hc h2]
      exact ⟨v, ⟨hdv.le, he.le⟩, hv⟩

/-! ## The clauses as a Borel set -/

/-- The sequence of the points `p` followed by the marks `z`. -/
def joined (z : ℕ → ℂ) {n : ℕ} (p : Fin n → ℂ) (m : ℕ) : ℂ := if h : m < n then p ⟨m, h⟩ else z (m - n)

theorem range_joined (z : ℕ → ℂ) {n : ℕ} (p : Fin n → ℂ) (f : ℂ → ℝ) :
    (range fun m => f (joined z p m)) = range (fun m => f (z m)) ∪ range (fun k => f (p k)) := by
  ext t
  constructor
  · rintro ⟨m, rfl⟩
    by_cases h : m < n
    · exact Or.inr ⟨⟨m, h⟩, by simp only [joined, dite_eq_left h]⟩
    · exact Or.inl ⟨m - n, by simp only [joined, dite_eq_right h]⟩
  · rintro (⟨m, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨m + n, ?_⟩
      have h : ¬ m + n < n := by omega
      simp only [joined, dite_eq_right h, Nat.add_sub_cancel]
    · exact ⟨k, by simp only [joined, dite_eq_left k.2, Fin.eta]⟩

theorem measurable_joined (z : ℕ → ℂ) (n m : ℕ) : Measurable fun p : Fin n → ℂ => joined z p m := by
  unfold joined
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

attribute [local irreducible] walkFrom IGBlueprint.Curve.merger in
/-- The clauses at the marks and at `n` further points are a Borel property of the curve and the points. -/
theorem exists_goodSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (z : ℕ → ℂ) (n : ℕ) :
    ∃ B : Set (Contour × (Fin n → ℂ)), MeasurableSet B ∧ ∀ᵐ c ∂curveLaw γ, ∀ p : Fin n → ℂ,
      ((c, p) ∈ B ↔ MarksGood γ c (range fun m => c.through (joined z p m))) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨Bf, hBf, hf⟩ := exists_frontierSet γ hγ
  obtain ⟨Bb, hBb, hb⟩ := exists_betweenSet γ hγ
  set w : ℕ → Contour × (Fin n → ℂ) → Contour × ℂ := fun m x => (x.1, joined z x.2 m) with hw
  have mw : ∀ m, Measurable (w m) := fun m =>
    measurable_fst.prodMk ((measurable_joined z n m).comp measurable_snd)
  set T : ℕ → Contour × (Fin n → ℂ) → ℝ := fun m x => fst (joined z x.2 m) x.1 with hT
  have mT : ∀ m, Measurable (T m) := fun m =>
    Measurable.comp (g := fun q : Contour × ℂ => fst q.2 q.1) S18_N8.meas_fst_joint (mw m)
  set A : Side → ℕ → Contour × (Fin n → ℂ) → Curve := fun i m x => walkFrom (γ ^ 2) i (w m x) with hA
  have mA : ∀ i m, Measurable (A i m) := fun i m =>
    Measurable.comp (g := walkFrom (γ ^ 2) i) (measurable_walkFrom hk i) (mw m)
  have mne : ∀ m m', MeasurableSet {x | T m x ≠ T m' x} := fun m m' =>
    (measurableSet_eq_fun (mT m) (mT m')).compl
  have mlt : ∀ m m', MeasurableSet {x | T m x < T m' x} := fun m m' => measurableSet_lt (mT m) (mT m')
  have : Countable Side := Finite.to_countable
  set B1 : Set (Contour × (Fin n → ℂ)) := ⋂ m, (w m ⁻¹' Multi)ᶜ ∩ w m ⁻¹' Bf with hB1
  set B2 : Set (Contour × (Fin n → ℂ)) := ⋂ (m) (m'), {x | T m x ≠ T m' x}ᶜ ∪
    ⋂ i, (fun x => (A i m x, A i m' x)) ⁻¹' {q : Curve × Curve | ∃ r, IsLeast (q.1.tailPairs q.2) r} with hB2
  set B3 : Set (Contour × (Fin n → ℂ)) := ⋂ (m) (m'), {x | T m x < T m' x}ᶜ ∪
    (fun x => (x.1, joined z x.2 m, joined z x.2 m')) ⁻¹' Bb with hB3
  set B4 : Set (Contour × (Fin n → ℂ)) := ⋂ (m) (m') (m''), {x | T m x < T m' x}ᶜ ∪ {x | T m' x < T m'' x}ᶜ ∪
    ⋂ i, (fun x => (A i m x, A i m'' x, A i m' x)) ⁻¹'
      {q : Curve × Curve × Curve | q.1.run (q.1.merger q.2.1).1 ∈ q.2.2.trace} with hB4
  set B5 : Set (Contour × (Fin n → ℂ)) := ⋂ (_ : γ ^ 2 ≤ 2) (m) (m') (i),
    A i m ⁻¹' {a : Curve | a.Simple} ∩
      (fun x => (A i m x, A i.opp m' x)) ⁻¹' {q : Curve × Curve | Disjoint q.1.openTrace q.2.openTrace} with hB5
  set B6 : Set (Contour × (Fin n → ℂ)) := ⋂ (_ : γ ^ 2 ≤ 2) (m) (m'), {x | T m x ≠ T m' x}ᶜ ∪
    ⋂ i, (fun x => (A i m x, A i m' x)) ⁻¹' {q : Curve × Curve |
      Disjoint (q.1.run '' Ico 0 (q.1.merger q.2).1) (q.2.run '' Ico 0 (q.1.merger q.2).2)} with hB6
  have m1 : MeasurableSet B1 := MeasurableSet.iInter fun m =>
    ((mw m) measurableSet_multi).compl.inter ((mw m) hBf)
  have m2 : MeasurableSet B2 := MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' =>
    (mne m m').compl.union (MeasurableSet.iInter fun i => ((mA i m).prodMk (mA i m')) measurableSet_hasLeast)
  have m3 : MeasurableSet B3 := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' => (mlt m m').compl.union ?_
    exact (measurable_fst.prodMk (((measurable_joined z n m).comp measurable_snd).prodMk
      ((measurable_joined z n m').comp measurable_snd))) hBb
  have m4 : MeasurableSet B4 := MeasurableSet.iInter fun m => MeasurableSet.iInter fun m' =>
    MeasurableSet.iInter fun m'' => ((mlt m m').compl.union (mlt m' m'').compl).union
      (MeasurableSet.iInter fun i => ((mA i m).prodMk ((mA i m'').prodMk (mA i m'))) measurableSet_through)
  have m5 : MeasurableSet B5 := MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun m' => MeasurableSet.iInter fun i =>
      ((mA i m) measurableSet_simple).inter (((mA i m).prodMk (mA i.opp m')) measurableSet_disjOpen)
  have m6 : MeasurableSet B6 := MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun m' => (mne m m').compl.union
      (MeasurableSet.iInter fun i => ((mA i m).prodMk (mA i m')) measurableSet_disjInitial)
  refine ⟨B1 ∩ B2 ∩ B3 ∩ B4 ∩ B5 ∩ B6, ((((m1.inter m2).inter m3).inter m4).inter m5).inter m6, ?_⟩
  filter_upwards [ae_good hγ, walkFrom_eq hγ, hf, hb] with c ⟨hat, _⟩ hwk hfc hbc p
  have hcont : Continuous c.η := hat.1.1
  have eT : ∀ m, T m (c, p) = c.through (joined z p m) := fun m => fst_eq hat _
  have eA : ∀ i m, A i m (c, p) = walk (γ ^ 2) c (c.through (joined z p m)) i := fun i m => hwk _ i
  have hfib : ∀ v : ℂ, c.η (c.through v) = v ∧ (c.η ⁻¹' {c.η (c.through v)} = {c.through v} ↔ (c, v) ∉ Multi) := by
    intro v
    have hne : (c.η ⁻¹' {v}).Nonempty := hat.2.1 v
    have hcl : IsClosed (c.η ⁻¹' {v}) := isClosed_singleton.preimage hcont
    have hbd : BddBelow (c.η ⁻¹' {v}) := by
      have hO : (pt '' {v})ᶜ ∈ 𝓝 pole :=
        (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_singleton, isCompact_singleton⟩).mem_nhds
          (fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty x hx)
      obtain ⟨a, ha⟩ := mem_atBot_sets.1 (hat.1.2.1 hO)
      exact ⟨a, fun t ht => le_of_not_ge fun h => ha t h ⟨v, rfl, congrArg pt (Eq.symm ht)⟩⟩
    have hmem : c.η (c.through v) = v := hcl.csInf_mem hne hbd
    refine ⟨hmem, ?_⟩
    rw [hmem, mem_multi hcont, not_nontrivial_iff]
    exact ⟨fun h => h ▸ subsingleton_singleton, fun h => h.eq_singleton_of_mem (show c.through v ∈ c.η ⁻¹' {v} from hmem)⟩
  have hleast : ∀ a b : Curve, (∃ r, IsLeast (a.tailPairs b) r) ↔ IsLeast (a.tailPairs b) (a.merger b) :=
    fun a b => ⟨fun h => by
      unfold IGBlueprint.Curve.merger
      exact Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩
  simp only [hB1, hB2, hB3, hB4, hB5, hB6, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage,
    mem_ofPred_eq, eT, eA, hleast]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    constructor
    · rintro t ⟨m, rfl⟩
      exact (hfib _).2.2 (h1 m).1
    · rintro t ⟨m, rfl⟩
      exact (hfc _).1 (h1 m).2
    · rintro s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst i
      exact (h2 m m').resolve_left (not_not_intro hst) i
    · rintro s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst
      exact (hbc _ _ hst).1 ((h3 m m').resolve_left (not_not_intro hst))
    · rintro s ⟨m, rfl⟩ u ⟨m', rfl⟩ t ⟨m'', rfl⟩ hsu hut i
      rcases h4 m m' m'' with (h | h) | h
      · exact absurd hsu h
      · exact absurd hut h
      · exact h i
    · rintro hk2 s ⟨m, rfl⟩ t ⟨m', rfl⟩ i
      exact h5 hk2 m m' i
    · rintro hk2 s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst i
      exact (h6 hk2 m m').resolve_left (not_not_intro hst) i
  · intro hg
    have hS : ∀ m, c.through (joined z p m) ∈ range fun m => c.through (joined z p m) := fun m => ⟨m, rfl⟩
    refine ⟨⟨⟨⟨⟨fun m => ⟨(hfib _).2.1 (hg.single _ (hS m)), (hfc _).2 (hg.frontier _ (hS m))⟩, fun m m' => ?_⟩,
      fun m m' => ?_⟩, fun m m' m'' => ?_⟩, fun hk2 m m' i => hg.low hk2 _ (hS m) _ (hS m') i⟩, fun hk2 m m' => ?_⟩
    · by_cases h : c.through (joined z p m) = c.through (joined z p m')
      · exact Or.inl (not_not_intro h)
      · exact Or.inr fun i => hg.merge _ (hS m) _ (hS m') h i
    · by_cases h : c.through (joined z p m) < c.through (joined z p m')
      · exact Or.inr ((hbc _ _ h).2 (hg.between _ (hS m) _ (hS m') h))
      · exact Or.inl h
    · by_cases h : c.through (joined z p m) < c.through (joined z p m')
      · by_cases h' : c.through (joined z p m') < c.through (joined z p m'')
        · exact Or.inr fun i => hg.through _ (hS m) _ (hS m') _ (hS m'') h h' i
        · exact Or.inl (Or.inr h')
      · exact Or.inl (Or.inl h)
    · by_cases h : c.through (joined z p m) = c.through (joined z p m')
      · exact Or.inl (not_not_intro h)
      · exact Or.inr fun i => hg.lowMerge hk2 _ (hS m) _ (hS m') h i

/-! ## Passing to the quantum clock -/

/-- The clauses are unchanged by a change of clock which keeps the walks. -/
theorem marksGood_retime {γ : ℝ} {c d : Contour} (τ : ℝ ≃o ℝ) (hd : c = retime d τ) {a : ℕ → ℝ}
    (hw : ∀ m i, walk (γ ^ 2) d (τ (a m)) i = walk (γ ^ 2) c (a m) i) (hg : MarksGood γ c (range a)) :
    MarksGood γ d (range fun m => τ (a m)) := by
  have hc : ∀ u, c.η u = d.η (τ u) := fun u => by rw [hd]; rfl
  have himg : ∀ I : Set ℝ, c.η '' I = d.η '' (τ '' I) := fun I => by
    rw [image_image]
    exact image_congr fun u _ => hc u
  have hpast : ∀ t, MoT.Sfc.past d (τ t) = MoT.Sfc.past c t := fun t => by
    unfold MoT.Sfc.past
    rw [himg, τ.image_Iic]
  have hfut : ∀ t, MoT.Sfc.future d (τ t) = MoT.Sfc.future c t := fun t => by
    unfold MoT.Sfc.future
    rw [himg, τ.image_Ici]
  have hcut : ∀ t, MoT.Sfc.cut d (τ t) = MoT.Sfc.cut c t := fun t => by
    unfold MoT.Sfc.cut
    rw [hpast, hfut]
  have hint : ∀ s t, d.interval (τ s) (τ t) = c.interval s t := fun s t => by
    unfold IGBlueprint.Contour.interval
    rw [himg, τ.image_Icc]
  have hmem : ∀ m, a m ∈ range a := fun m => ⟨m, rfl⟩
  constructor
  · rintro t ⟨m, rfl⟩
    show d.η ⁻¹' {d.η (τ (a m))} = {τ (a m)}
    refine eq_singleton_iff_unique_mem.2 ⟨rfl, fun u hu => ?_⟩
    have h1 : τ.symm u ∈ c.η ⁻¹' {c.η (a m)} := by
      show c.η (τ.symm u) = c.η (a m)
      rw [hc, hc, τ.apply_symm_apply]
      exact hu
    rw [hg.single _ (hmem m), mem_singleton_iff] at h1
    rw [← h1, τ.apply_symm_apply]
  · rintro t ⟨m, rfl⟩
    rw [hcut, hw, hw]
    exact hg.frontier _ (hmem m)
  · rintro s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst i
    rw [hw, hw]
    exact hg.merge _ (hmem m) _ (hmem m') (fun h => hst (congrArg τ h)) i
  · rintro s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst
    simp only [hint, hw]
    exact hg.between _ (hmem m) _ (hmem m') (τ.lt_iff_lt.1 hst)
  · rintro s ⟨m, rfl⟩ u ⟨m', rfl⟩ t ⟨m'', rfl⟩ hsu hut i
    rw [hw, hw, hw]
    exact hg.through _ (hmem m) _ (hmem m') _ (hmem m'') (τ.lt_iff_lt.1 hsu) (τ.lt_iff_lt.1 hut) i
  · rintro hk s ⟨m, rfl⟩ t ⟨m', rfl⟩ i
    rw [hw, hw]
    exact hg.low hk _ (hmem m) _ (hmem m') i
  · rintro hk s ⟨m, rfl⟩ t ⟨m', rfl⟩ hst i
    rw [hw, hw]
    exact hg.lowMerge hk _ (hmem m) _ (hmem m') (fun h => hst (congrArg τ h)) i

/-- What holds for every fixed sequence of points, and is a Borel property of the finitely many moving ones, holds
for the curve at the marks together with the points of almost every finite family of quantum times. -/
theorem ae_joined {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ)
    (Q : Contour → (ℕ → ℂ) → Prop) (B : Set (Contour × (Fin n → ℂ))) (hB : MeasurableSet B)
    (hiff : ∀ᵐ c ∂curveLaw γ, ∀ p : Fin n → ℂ, ((c, p) ∈ B ↔ Q c (joined z p)))
    (hQ : ∀ w : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, Q c w) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      Q (ξ x) (joined z fun k => (quantumCurve γ (h x) (ξ x)).η (s k)) := by
  have h0 : ∀ p : Fin n → ℂ, ∀ᵐ c ∂curveLaw γ, (c, p) ∉ Bᶜ := fun p => by
    filter_upwards [hiff, hQ (joined z p)] with c h1 h2
    exact not_not_intro ((h1 p).2 h2)
  have hξ : ∀ᵐ x ∂P, ∀ p : Fin n → ℂ, ((ξ x, p) ∈ B ↔ Q (ξ x) (joined z p)) := by
    rw [← hC.curve.2] at hiff
    exact ae_of_ae_map hC.curve.1 hiff
  filter_upwards [ae_typical_pi γ hγ P h ξ hC n Bᶜ hB.compl h0, hξ] with x hx hxi
  filter_upwards [hx] with s hs
  exact (hxi _).1 (not_not.1 hs)

/-- Almost every finite family of quantum times consists of times which are the only visits of their points. -/
theorem ae_once_pi {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ k, (quantumCurve γ (h x) (ξ x)).through
      ((quantumCurve γ (h x) (ξ x)).η (s k)) = s k := by
  filter_upwards [S18_WalkTime.ae_once_time γ hγ P h ξ hC] with x hx
  refine ae_all_iff.2 fun k => ?_
  have h1 : ∀ᵐ s : Fin n → ℝ, (quantumCurve γ (h x) (ξ x)).η ⁻¹' {(quantumCurve γ (h x) (ξ x)).η (s k)} = {s k} := by
    rw [volume_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) k).ae hx
  filter_upwards [h1] with s hs
  unfold IGBlueprint.Contour.through
  rw [hs, csInf_singleton]

/-- At points which the space filling curve visits once, the quantum clock moves the visit times and keeps the
walks. -/
theorem ae_transfer {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ w : ℕ → ℂ,
      (∀ m, (ξ x).η ⁻¹' {(ξ x).η ((ξ x).through (w m))} = {(ξ x).through (w m)}) →
      ∃ τ : ℝ ≃o ℝ, ξ x = retime (η x) τ ∧ (∀ m, (η x).through (w m) = τ ((ξ x).through (w m))) ∧
        ∀ m i, walk (γ ^ 2) (η x) (τ ((ξ x).through (w m))) i = walk (γ ^ 2) (ξ x) ((ξ x).through (w m)) i := by
  intro η
  have hwf : ∀ᵐ x ∂P, ∀ v i, walkFrom (γ ^ 2) i (ξ x, v) = walk (γ ^ 2) (ξ x) ((ξ x).through v) i := by
    have h := walkFrom_eq hγ
    rw [← hC.curve.2] at h
    exact ae_of_ae_map hC.curve.1 h
  filter_upwards [S18_WalkTime.walk_quantum γ hγ P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    MoT.Pf.S17_N17_3.ae_coupled hγ hC, hwf] with x hwq hq hg hwf w hone
  obtain ⟨-, -, -, -, -, τ, -, -, hret⟩ := hq
  change ξ x = retime (η x) τ at hret
  have hξu : ∀ u, (ξ x).η u = (η x).η (τ u) := fun u => by rw [hret]; rfl
  obtain ⟨-, hat, -⟩ := hg
  set a : ℕ → ℝ := fun m => (ξ x).through (w m) with ha
  have hfib : ∀ m, (η x).η ⁻¹' {w m} = {τ (a m)} ∧ (η x).η (τ (a m)) = w m := by
    intro m
    have h1 := hone m
    have h2 : (ξ x).η (a m) = w m := by
      have hne : ((ξ x).η ⁻¹' {w m}).Nonempty := hat.2.1 _
      have hcl : IsClosed ((ξ x).η ⁻¹' {w m}) := isClosed_singleton.preimage hat.1.1
      have hbd : BddBelow ((ξ x).η ⁻¹' {w m}) := by
        have hO : (pt '' {w m})ᶜ ∈ 𝓝 pole :=
          (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_singleton, isCompact_singleton⟩).mem_nhds
            (fun ⟨y, _, hy⟩ => OnePoint.coe_ne_infty y hy)
        obtain ⟨b, hb⟩ := mem_atBot_sets.1 (hat.1.2.1 hO)
        exact ⟨b, fun t ht => le_of_not_ge fun hh => hb t hh ⟨_, rfl, congrArg pt (Eq.symm ht)⟩⟩
      exact hcl.csInf_mem hne hbd
    have h3 : (η x).η (τ (a m)) = w m := (hξu _).symm.trans h2
    refine ⟨eq_singleton_iff_unique_mem.2 ⟨h3, fun u hu => ?_⟩, h3⟩
    have h4 : τ.symm u ∈ (ξ x).η ⁻¹' {(ξ x).η (a m)} := by
      show (ξ x).η (τ.symm u) = (ξ x).η (a m)
      rw [hξu, τ.apply_symm_apply, h2]
      exact hu
    rw [show a m = (ξ x).through (w m) from rfl, h1, mem_singleton_iff] at h4
    rw [show a m = (ξ x).through (w m) from rfl, ← h4, τ.apply_symm_apply]
  refine ⟨τ, hret, fun m => ?_, fun m i => ?_⟩
  · unfold IGBlueprint.Contour.through
    rw [(hfib m).1, csInf_singleton]
    rfl
  · have h1 : (η x).η ⁻¹' {(η x).η (τ (a m))} = {τ (a m)} := by
      rw [(hfib m).2]
      exact (hfib m).1
    change walk (γ ^ 2) (η x) (τ (a m)) i = walk (γ ^ 2) (ξ x) (a m) i
    rw [hwq (τ (a m)) h1 i, (hfib m).2, hwf]

/-- The set of the times of the joined points, under the quantum clock. -/
theorem range_times {c : Contour} (z : ℕ → ℂ) {n : ℕ} {s : Fin n → ℝ} {f : ℕ → ℝ}
    (hf : ∀ m, c.through (joined z (fun k => c.η (s k)) m) = f m) (hs : ∀ k, c.through (c.η (s k)) = s k) :
    range f = markTimes c z ∪ range s := by
  have e : range f = range fun m => c.through (joined z (fun k => c.η (s k)) m) :=
    congrArg range (funext fun m => (hf m).symm)
  rw [e, range_joined z _ c.through]
  exact congrArg₂ _ rfl (congrArg range (funext hs))

/-- **18.N18.6 at the marks and almost every finite family of quantum times**, except the matching of the lengths. -/
theorem marks_typical {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, MarksGood γ (η x) (markTimes (η x) z ∪ range s) := by
  intro η
  obtain ⟨B, hB, hiff⟩ := exists_goodSet γ hγ z n
  filter_upwards [ae_joined γ hγ P h ξ hC z n (fun c w => MarksGood γ c (range fun m => c.through (w m))) B hB hiff
    (fun w => marks_good γ hγ w), ae_once_pi γ hγ P h ξ hC n, ae_transfer γ hγ P h ξ hC] with x hx hon htr
  filter_upwards [hx, hon] with s hs hos
  obtain ⟨τ, hret, hthr, hw⟩ := htr (joined z fun k => (η x).η (s k)) fun m => hs.single _ ⟨m, rfl⟩
  have hres := marksGood_retime τ hret hw hs
  rwa [range_times z hthr hos] at hres

attribute [local irreducible] walkFrom IGBlueprint.Curve.merger in
/-- The order of the mergers is a Borel property of the curve and the points. -/
theorem exists_orderSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (z : ℕ → ℂ) (n : ℕ) :
    ∃ B : Set (Contour × (Fin n → ℂ)), MeasurableSet B ∧ ∀ᵐ c ∂curveLaw γ, ∀ p : Fin n → ℂ,
      ((c, p) ∈ B ↔ ∀ a b d : ℕ, c.through (joined z p a) < c.through (joined z p b) →
        c.through (joined z p b) < c.through (joined z p d) → ∀ i : Side,
          ((walk (γ ^ 2) c (c.through (joined z p a)) i).merger (walk (γ ^ 2) c (c.through (joined z p b)) i)).1 ≤
            ((walk (γ ^ 2) c (c.through (joined z p a)) i).merger
              (walk (γ ^ 2) c (c.through (joined z p d)) i)).1) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  set w : ℕ → Contour × (Fin n → ℂ) → Contour × ℂ := fun m x => (x.1, joined z x.2 m) with hw
  have mw : ∀ m, Measurable (w m) := fun m =>
    measurable_fst.prodMk ((measurable_joined z n m).comp measurable_snd)
  set T : ℕ → Contour × (Fin n → ℂ) → ℝ := fun m x => fst (joined z x.2 m) x.1 with hT
  have mT : ∀ m, Measurable (T m) := fun m =>
    Measurable.comp (g := fun q : Contour × ℂ => fst q.2 q.1) S18_N8.meas_fst_joint (mw m)
  set A : Side → ℕ → Contour × (Fin n → ℂ) → Curve := fun i m x => walkFrom (γ ^ 2) i (w m x) with hA
  have mA : ∀ i m, Measurable (A i m) := fun i m =>
    Measurable.comp (g := walkFrom (γ ^ 2) i) (measurable_walkFrom hk i) (mw m)
  have mm : ∀ i m m', Measurable fun x => ((A i m x).merger (A i m' x)).1 := fun i m m' =>
    measurable_fst.comp (Measurable.comp (g := fun q : Curve × Curve => q.1.merger q.2) CurveMeas.measurable_merger
      ((mA i m).prodMk (mA i m')))
  have : Countable Side := Finite.to_countable
  set E : Set (Contour × (Fin n → ℂ)) := ⋂ (a) (b) (d), {x | T a x < T b x}ᶜ ∪ {x | T b x < T d x}ᶜ ∪
    ⋂ i, {x | ((A i a x).merger (A i b x)).1 ≤ ((A i a x).merger (A i d x)).1} with hE
  have mE : MeasurableSet E := MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun d => ((measurableSet_lt (mT a) (mT b)).compl.union
      (measurableSet_lt (mT b) (mT d)).compl).union
      (MeasurableSet.iInter fun i => measurableSet_le (mm i a b) (mm i a d))
  refine ⟨E, mE, ?_⟩
  filter_upwards [ae_good hγ, walkFrom_eq hγ] with c ⟨hat, _⟩ hwk p
  have eT : ∀ m, T m (c, p) = c.through (joined z p m) := fun m => fst_eq hat _
  have eA : ∀ i m, A i m (c, p) = walk (γ ^ 2) c (c.through (joined z p m)) i := fun i m => hwk _ i
  simp only [hE, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, eT, eA]
  constructor
  · intro hh a b d h1 h2 i
    rcases hh a b d with (h | h) | h
    · exact absurd h1 h
    · exact absurd h2 h
    · exact h i
  · intro hh a b d
    by_cases h1 : c.through (joined z p a) < c.through (joined z p b)
    · by_cases h2 : c.through (joined z p b) < c.through (joined z p d)
      · exact Or.inr (hh a b d h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

/-- **The order of the mergers** at the marks and almost every finite family of quantum times. -/
theorem merger_order_typical {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      ∀ a ∈ markTimes (η x) z ∪ range s, ∀ u ∈ markTimes (η x) z ∪ range s, ∀ t ∈ markTimes (η x) z ∪ range s,
        a < u → u < t → ∀ i : Side,
          let A := walk (γ ^ 2) (η x) a i
          let B := walk (γ ^ 2) (η x) t i
          let C := walk (γ ^ 2) (η x) u i
          (A.merger C).1 ≤ (A.merger B).1 := by
  intro η
  obtain ⟨B, hB, hiff⟩ := exists_goodSet γ hγ z n
  obtain ⟨E, hE, hifE⟩ := exists_orderSet γ hγ z n
  have hord : ∀ w : ℕ → ℂ, ∀ᵐ c ∂curveLaw γ, ∀ a b d : ℕ, c.through (w a) < c.through (w b) →
      c.through (w b) < c.through (w d) → ∀ i : Side,
        ((walk (γ ^ 2) c (c.through (w a)) i).merger (walk (γ ^ 2) c (c.through (w b)) i)).1 ≤
          ((walk (γ ^ 2) c (c.through (w a)) i).merger (walk (γ ^ 2) c (c.through (w d)) i)).1 := fun w =>
    merger_order_marks γ hγ w
  filter_upwards [ae_joined γ hγ P h ξ hC z n (fun c w => MarksGood γ c (range fun m => c.through (w m))) B hB hiff
      (fun w => marks_good γ hγ w),
    ae_joined γ hγ P h ξ hC z n _ E hE hifE hord, ae_once_pi γ hγ P h ξ hC n,
    ae_transfer γ hγ P h ξ hC] with x hx ho hon htr
  filter_upwards [hx, ho, hon] with s hs hso hos
  obtain ⟨τ, -, hthr, hw⟩ := htr (joined z fun k => (η x).η (s k)) fun m => hs.single _ ⟨m, rfl⟩
  intro a ha u hu t ht hau hut i
  rw [← range_times z hthr hos] at ha hu ht
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hu
  obtain ⟨k, rfl⟩ := ht
  dsimp only at hau hut ⊢
  rw [hw, hw, hw]
  exact hso l m k (τ.lt_iff_lt.1 hau) (τ.lt_iff_lt.1 hut) i

end MoT.Pf.S18_N6
