import MoT.Pf.S17_N1a
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N32_2FinLaw
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1Side

/-!
# N17.1: facts on the contour

The deterministic part is in `MoT.Pf.S17_N1a`. Here: the curve of `curveLaw γ` almost surely has non-empty interior in every
time interval (from 32.2), visits a prescribed point once (32.3), and its cut at time `0` is the union of the two walks (32.3).
The statements about the law are transferred from the field through countable conditions on the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Pf.S17_N1

open MoT.Sfc
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (meas_eval exists_trees reduce_law)
open IGBlueprint.Lib.N32_3Fin (ae_pull good_ctr id_law sd' meas_sd' side_eq trace_side)

/-! ### Countable conditions on the curve -/

def disk (n m : ℕ) : Set ℂ := Metric.ball (denseSeq ℂ n) (1 / (m + 1))

theorem exists_disk {W : Set ℂ} (hW : IsOpen W) {x : ℂ} (hx : x ∈ W) : ∃ n m, x ∈ disk n m ∧ disk n m ⊆ W := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hW x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt x (show (0 : ℝ) < 1 / (m + 1) by positivity)
  refine ⟨n, m, hn, fun y hy => h ?_⟩
  have h1 : dist y (denseSeq ℂ n) < 1 / (m + 1) := hy
  calc dist y x ≤ dist y (denseSeq ℂ n) + dist x (denseSeq ℂ n) := dist_triangle_right _ _ _
    _ < r := by linarith

/-- The curve meets `O` at a rational time of `I`. -/
def Meets (c : Contour) (I : Set ℝ) (O : Set ℂ) : Prop := ∃ s : ℚ, (s : ℝ) ∈ I ∧ c.η s ∈ O

/-- The point `w` lies on the closed set of values at times of `I`. -/
def On (c : Contour) (I : Set ℝ) (w : ℂ) : Prop := ∀ j : ℕ, Meets c I (Metric.ball w (1 / (j + 1)))

/-- The open set `U` lies in the closed set of values at times of `I`. -/
def Sub (c : Contour) (I : Set ℝ) (U : Set ℂ) : Prop := ∀ k : ℕ, denseSeq ℂ k ∈ U → On c I (denseSeq ℂ k)

theorem meas_meets (I : Set ℝ) {O : Set ℂ} (hO : IsOpen O) : Measurable fun c : Contour => Meets c I O :=
  Measurable.exists fun s => measurable_const.and
    (measurableSet_setOfPred.1 (hO.measurableSet.preimage (meas_eval (s : ℝ))))

theorem meas_on (I : Set ℝ) (w : ℂ) : Measurable fun c : Contour => On c I w :=
  Measurable.forall fun _ => meas_meets I Metric.isOpen_ball

theorem meas_sub (I : Set ℝ) (U : Set ℂ) : Measurable fun c : Contour => Sub c I U :=
  Measurable.forall fun _ => measurable_const.imp (meas_on I _)

theorem rat_dense {I : Set ℝ} (hI : I ⊆ closure (interior I)) : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)) :=
  hI.trans (closure_minimal ((Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_interior).trans
    (closure_mono (inter_subset_inter_left _ interior_subset))) isClosed_closure)

theorem dense_Iic (a : ℝ) : Iic a ⊆ closure (Iic a ∩ range ((↑) : ℚ → ℝ)) :=
  rat_dense (by rw [interior_Iic, closure_Iio])

theorem dense_Ici (a : ℝ) : Ici a ⊆ closure (Ici a ∩ range ((↑) : ℚ → ℝ)) :=
  rat_dense (by rw [interior_Ici, closure_Ioi])

theorem dense_Icc {a b : ℝ} (h : a < b) : Icc a b ⊆ closure (Icc a b ∩ range ((↑) : ℚ → ℝ)) :=
  rat_dense (by rw [interior_Icc, closure_Ioo h.ne])

theorem meets_iff {c : Contour} (hc : Continuous c.η) {I : Set ℝ} (hI : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)))
    {O : Set ℂ} (hO : IsOpen O) : Meets c I O ↔ (c.η '' I ∩ O).Nonempty := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨_, mem_image_of_mem _ hs, h⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    obtain ⟨v, hv, hvI, s, rfl⟩ := mem_closure_iff.1 (hI hu) _ (hO.preimage hc) h
    exact ⟨s, hvI, hv⟩

theorem on_iff {c : Contour} (hc : Continuous c.η) {I : Set ℝ} (hI : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)))
    (hI' : IsClosed (c.η '' I)) (w : ℂ) : On c I w ↔ w ∈ c.η '' I := by
  constructor
  · intro h
    rw [← hI'.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, hy, hy'⟩ := (meets_iff hc hI Metric.isOpen_ball).1 (h j)
    have h1 : dist y w < 1 / (j + 1) := hy'
    exact ⟨y, hy, by rw [dist_comm]; linarith⟩
  · intro h j
    exact (meets_iff hc hI Metric.isOpen_ball).2 ⟨w, h, Metric.mem_ball_self (by positivity)⟩

theorem sub_iff {c : Contour} (hc : Continuous c.η) {I : Set ℝ} (hI : I ⊆ closure (I ∩ range ((↑) : ℚ → ℝ)))
    (hI' : IsClosed (c.η '' I)) {U : Set ℂ} (hU : IsOpen U) : Sub c I U ↔ U ⊆ c.η '' I := by
  constructor
  · intro h
    refine ((denseRange_denseSeq ℂ).open_subset_closure_inter hU).trans (closure_minimal ?_ hI')
    rintro _ ⟨hk, k, rfl⟩
    exact (on_iff hc hI hI' _).1 (h k hk)
  · exact fun h k hk => (on_iff hc hI hI' _).2 (h hk)

/-! ### The samples over the field -/

theorem samples {k : ℝ} (hk : flowing k) (z : ℂ) : ∃ L R : PlaneField → Ray,
    ordinarySample (plaw (sd k)) (.plane (period k)) k z (π / 2) id L ∧
      ordinarySample (plaw (sd k)) (.plane (period k)) k z (-π / 2) id R := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L, -, hL, -⟩ := exists_sample (good hk) hF z (π / 2)
  obtain ⟨R, -, hR, -⟩ := exists_sample (good hk) hF z (-π / 2)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  refine ⟨L, R, ?_, ?_⟩
  · have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (π / 2) id L := ⟨hb, id_law k, hL⟩
    rwa [sd_r hk] at this
  · have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (-π / 2) id R := ⟨hb, id_law k, hR⟩
    rwa [sd_r hk] at this

theorem law_eq {k : ℝ} (hk : flowing k) :
    contourLaw k = ((plaw (sd k)).map (reduceField (period k))).map (planeContour k) := by
  have h : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    have := reduce_law hk
    rw [sd_r hk] at this
    exact this
  rw [h]; rfl

theorem meas_reduce (k : ℝ) : Measurable (reduceField (U := ⊤) (period k)) :=
  IGBlueprint.Lib.N21_2.measurable_reduce _

theorem to_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : Contour → Prop} (hp : Measurable p)
    (h : ∀ᵐ x ∂plaw (sd (γ ^ 2)), p (ordinaryContour (γ ^ 2) x)) : ∀ᵐ c ∂curveLaw γ, p c := by
  have hk := flowing_sq hγ
  have hm : Measurable (planeContour (γ ^ 2)) := (n32_2 _ hk).1.1
  have hs : MeasurableSet {c | p c} := measurableSet_setOfPred.2 hp
  unfold curveLaw
  rw [law_eq hk, ae_map_iff hm.aemeasurable hs]
  exact (ae_map_iff (meas_reduce _).aemeasurable (hm hs)).2 h

theorem model_good {k : ℝ} (hk : flowing k) :
    ∀ᵐ x ∂plaw (sd k), (ordinaryContour k x).atArea ∧ (ordinaryContour k x).centered := by
  have h := (n32_2 k hk).2
  rw [law_eq hk] at h
  exact ae_of_ae_map (meas_reduce _).aemeasurable (ae_of_ae_map (n32_2 _ hk).1.1.aemeasurable h)

/-! ### (a) -/

def Reg (c : Contour) : Prop := ∀ a b : ℚ, a < b → ∃ n m, Sub c (Icc (a : ℝ) b) (disk n m)

theorem meas_reg : Measurable Reg :=
  Measurable.forall fun _ => Measurable.forall fun _ => measurable_const.imp
    (Measurable.exists fun _ => Measurable.exists fun _ => meas_sub _ _)

theorem regular_of {c : Contour} (hc : Continuous c.η) (h : Reg c) (s t : ℝ) (hst : s < t) :
    c.interval s t = closure (interior (c.interval s t)) := by
  refine Subset.antisymm ?_ (closure_minimal interior_subset (isClosed_interval hc s t))
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hc u ε hε
  have hlt : max s (u - δ) < min t (u + δ) :=
    max_lt (lt_min hst (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith))
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  obtain ⟨n, m, hsub⟩ := h a b (by exact_mod_cast hb1)
  have hD := (sub_iff (U := disk n m) hc (dense_Icc hb1) (isClosed_interval hc a b) Metric.isOpen_ball).1 hsub
  have hw : denseSeq ℂ n ∈ disk n m := Metric.mem_ball_self (by positivity)
  obtain ⟨v, hv, hve⟩ := hD hw
  have hsa : s < a := (le_max_left _ _).trans_lt ha1
  have hbt : (b : ℝ) < t := hb2.trans_le (min_le_left _ _)
  refine ⟨_, interior_maximal (hD.trans (image_mono (Icc_subset_Icc hsa.le hbt.le))) Metric.isOpen_ball hw, ?_⟩
  rw [dist_comm, ← hve]
  refine hcont v ?_
  have h1 : u - δ < v := ((le_max_right _ _).trans_lt ha1).trans_le hv.1
  have h2 : v < u + δ := (hv.2.trans_lt hb2).trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem reg_of_realizes {k : ℝ} {c : Contour} {z : SeedList} {L R : Tree} (h : c.realizes k z L R) : Reg c := by
  intro a b hab
  have hc : Continuous c.η := h.1.1.1
  obtain ⟨-, T, hT, -, hr, hz⟩ := h.2.2.1.1
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨m, h1, h2⟩ := exists_between hab'
  obtain ⟨i, hi⟩ := hT.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
  obtain ⟨j, hj⟩ := hT.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h2)
  have hij : T i < T j := hi.2.trans hj.1
  have thr : ∀ l, c.through (z l) = T l := fun l => by
    have : T l ∈ c.η ⁻¹' {z l} := hz l
    rw [h.2.2.2.1 l] at this
    exact (mem_singleton_iff.1 this).symm
  have hB := (h.2.2.2.2 i j ((hr i j).2 hij)).1
  rw [thr, thr] at hB
  have hne : (interior (c.interval (T i) (T j))).Nonempty := by
    have : c.η (T i) ∈ c.interval (T i) (T j) := mem_image_of_mem _ ⟨le_rfl, hij.le⟩
    rw [hB] at this
    exact closure_nonempty_iff.1 ⟨_, this⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, l, -, hsub⟩ := exists_disk isOpen_interior hx
  refine ⟨n, l, (sub_iff (U := disk n l) hc (dense_Icc hab') (isClosed_interval hc a b) Metric.isOpen_ball).2 ?_⟩
  exact hsub.trans (interior_subset.trans (image_mono (Icc_subset_Icc hi.1.le hj.2.le)))

theorem model_reg {k : ℝ} (hk : flowing k) : ∀ᵐ x ∂plaw (sd k), Reg (ordinaryContour k x) := by
  obtain ⟨z, L, R, ht⟩ := exists_trees hk
  filter_upwards [(n32_2 k hk).1.2 (plaw (sd k)) z id L R ht] with x hx
  exact reg_of_realizes hx

/-- N17.1 (a) to (e). -/
theorem n17_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ c.centered ∧ ContourFacts c := by
  filter_upwards [curveLaw_good hγ, to_law hγ meas_reg (model_reg (flowing_sq hγ))] with c h1 h2
  exact ⟨h1.1, h1.2, facts h1.1 (regular_of h1.1.1.1 h2)⟩

/-- The words of `Sfc.curveLaw_balls`. -/
theorem n17_1_balls (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, (∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) ∧
      (∀ s t, s < t → c.interval s t = closure (interior (c.interval s t))) ∧
      ∀ t e, halfImage c t e = closure (interior (halfImage c t e)) := by
  filter_upwards [n17_1 γ hγ] with c h
  refine ⟨h.2.2.balls, h.2.2.regular, fun t e => ?_⟩
  cases e
  exacts [h.2.2.past_regular t, h.2.2.future_regular t]

/-! ### A prescribed point is visited once -/

def Once (c : Contour) (z : ℂ) : Prop := ∀ a b : ℚ, a < b → ¬(On c (Iic (a : ℝ)) z ∧ On c (Ici (b : ℝ)) z)

theorem meas_once (z : ℂ) : Measurable fun c : Contour => Once c z :=
  Measurable.forall fun _ => Measurable.forall fun _ => measurable_const.imp ((meas_on _ z).and (meas_on _ z)).not

theorem once_iff {c : Contour} (hc : c.atArea) (z : ℂ) : c.atMark z ↔ Once c z := by
  have hcont := hc.1.1
  have h1 : ∀ a : ℝ, On c (Iic a) z ↔ z ∈ c.η '' Iic a := fun a =>
    on_iff hcont (dense_Iic a) (isClosed_image hc.1 isClosed_Iic) z
  have h2 : ∀ b : ℝ, On c (Ici b) z ↔ z ∈ c.η '' Ici b := fun b =>
    on_iff hcont (dense_Ici b) (isClosed_image hc.1 isClosed_Ici) z
  constructor
  · intro h a b hab ⟨ha, hb⟩
    obtain ⟨u, hu, hue⟩ := (h1 _).1 ha
    obtain ⟨v, hv, hve⟩ := (h2 _).1 hb
    have e1 : u ∈ c.η ⁻¹' {z} := hue
    have e2 : v ∈ c.η ⁻¹' {z} := hve
    rw [h] at e1 e2
    have huv : u = v := (mem_singleton_iff.1 e1).trans (mem_singleton_iff.1 e2).symm
    have : (a : ℝ) < b := by exact_mod_cast hab
    have hu : u ≤ a := hu
    have hv : (b : ℝ) ≤ v := hv
    linarith
  · intro h
    obtain ⟨u, hu⟩ := hc.2.1 z
    have key : ∀ v w, c.η v = z → c.η w = z → ¬v < w := by
      intro v w hv hw hvw
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hvw
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      exact h a b (by exact_mod_cast hb1) ⟨(h1 _).2 ⟨v, ha1.le, hv⟩, (h2 _).2 ⟨w, hb2.le, hw⟩⟩
    have e : c.η ⁻¹' {z} = {u} := by
      refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 hu)
      exact le_antisymm (not_lt.1 (key u v hu hv)) (not_lt.1 (key v u hv hu))
    show c.η ⁻¹' {z} = {sInf (c.η ⁻¹' {z})}
    rw [e, csInf_singleton]

/-- (e), prescribed point: it is visited once. -/
theorem n17_1_once (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℂ) : ∀ᵐ c ∂curveLaw γ, c.atMark z := by
  have hk := flowing_sq hγ
  obtain ⟨L, R, hl, hr⟩ := samples hk z
  have h : ∀ᵐ x ∂plaw (sd (γ ^ 2)), Once (ordinaryContour (γ ^ 2) x) z := by
    filter_upwards [(n32_3 _ _ z id L R hk (isProb_plaw (good hk)) hl hr).1, model_good hk] with x h1 h2
    exact (once_iff h2.1 z).1 h1.1
  filter_upwards [curveLaw_good hγ, to_law hγ (meas_once z) h] with c h1 h2
  exact (once_iff h1.1 z).2 h2

/-! ### (f) -/

theorem cut_of_common {c : Contour} (hc : c.atArea) {z : ℂ} {A B : Curve} (h : c.commonBoundary z A B) :
    cut c (c.through z) = A.finiteTrace ∪ B.finiteTrace := by
  have h3 := h.2.2
  rw [trace_side hc.1 hc.2.1 z .left, trace_side hc.1 hc.2.1 z .right] at h3
  have e1 : {t | 0 ≤ Side.left.sign * (t - c.through z)} = Iic (c.through z) := by
    ext t; simp [Side.sign]
  have e2 : {t | 0 ≤ Side.right.sign * (t - c.through z)} = Ici (c.through z) := by
    ext t; simp [Side.sign]
  rw [e1, e2] at h3
  ext w
  have := Set.ext_iff.1 h3 (pt w)
  have hinj : ∀ S : Set ℂ, pt w ∈ pt '' S ↔ w ∈ S := fun S => Function.Injective.mem_set_image OnePoint.coe_injective
  have hpole : pt w ≠ pole := OnePoint.coe_ne_infty w
  simp only [mem_inter_iff, mem_insert_iff, hpole, false_or, hinj, mem_union] at this
  exact this

/-- (f) at a prescribed mark, for the curve and the rays of one field. -/
theorem n17_1_mark {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → PlaneField) (L R : Ω → Ray) (z : ℂ)
    (hl : ordinarySample P (.plane (period (γ ^ 2))) (γ ^ 2) z (π / 2) h L)
    (hr : ordinarySample P (.plane (period (γ ^ 2))) (γ ^ 2) z (-π / 2) h R) :
    ∀ᵐ x ∂P, cut (ordinaryContour (γ ^ 2) (h x)) ((ordinaryContour (γ ^ 2) (h x)).through z) =
      (planeBranch z (L x)).finiteTrace ∪ (planeBranch z (R x)).finiteTrace := by
  have hk := flowing_sq hγ
  have hh : HasLawOn P h (plaw (sd (γ ^ 2))) := by
    have : ordinarySample P (.plane (sd (γ ^ 2)).r) (γ ^ 2) z (π / 2) h L := by rw [sd_r hk]; exact hl
    exact this.2.1
  filter_upwards [(n32_3 _ P z h L R hk inferInstance hl hr).1, ae_pull hh (model_good hk)] with x h1 h2
  exact cut_of_common h2.1 h1

/-- The two walks from the origin are one Borel function of the curve, the same for all probability spaces. -/
theorem exists_walkVersion {k : ℝ} (hk : flowing k) : ∃ F, WalkVersion k F := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, hLe⟩ := exists_sample (good hk) hF 0 (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := exists_sample (good hk) hF 0 (-π / 2)
  have hP := isProb_plaw (good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  have hl₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (π / 2) id L₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (π / 2) id L₀ := ⟨hb, id_law k, hL⟩
    rwa [sd_r hk] at this
  have hr₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (-π / 2) id R₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (-π / 2) id R₀ := ⟨hb, id_law k, hR⟩
    rwa [sd_r hk] at this
  obtain ⟨-, f, hf, hfe⟩ := (n32_3 k _ 0 id L₀ R₀ hk hP hl₀ hr₀).2.1
  refine ⟨f ∘ sd' 0 .left, hf.comp (meas_sd' 0 .left), ?_⟩
  intro Ω _ P h L R hP' hl hr
  have hl' : ordinarySample P (.plane (sd k).r) k 0 (π / 2) h L := by rw [sd_r hk]; exact hl
  have hr' : ordinarySample P (.plane (sd k).r) k 0 (-π / 2) h R := by rw [sd_r hk]; exact hr
  have hh : HasLawOn P h (plaw (sd k)) := hl'.2.1
  filter_upwards [sample_eq hF hLe hh hl'.2.2, sample_eq hF hRe hh hr'.2.2, ae_pull hh hfe,
    ae_pull hh (good_ctr hk hF 0)] with x h1 h2 h3 h4
  rw [h1, h2]
  refine Eq.trans ?_ h3
  show f (sd' 0 .left (ordinaryContour k (h x))) = f ((ordinaryContour k (h x)).side 0 .left)
  rw [side_eq (c := ordinaryContour k (h x)) ⟨h4.2.area.1, h4.2.area.2.1⟩]

def Hits (p : Curve × Curve) (U : Set ℂ) : Prop := (U ∩ (p.1.finiteTrace ∪ p.2.finiteTrace)).Nonempty

theorem meas_hits (U : Set ℂ) (hU : IsOpen U) : Measurable fun p : Curve × Curve => Hits p U := by
  have hO : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hU
  have h1 : Measurable fun c : Curve => ¬Disjoint c.trace (pt '' U) :=
    measurableSet_setOfPred.1 (IGBlueprint.Lib.N10_7.measurableSet_trace_meets hO)
  have e : ∀ c : Curve, ¬Disjoint c.trace (pt '' U) ↔ (U ∩ c.finiteTrace).Nonempty := fun c => by
    rw [not_disjoint_iff]
    constructor
    · rintro ⟨_, h, w, hw, rfl⟩
      exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨pt w, h, w, hw, rfl⟩
  have h2 : (fun p : Curve × Curve => Hits p U) =
      fun p => ¬Disjoint p.1.trace (pt '' U) ∨ ¬Disjoint p.2.trace (pt '' U) := by
    funext p
    rw [e, e]
    exact propext (by rw [Hits, inter_union_distrib_left, union_nonempty])
  rw [h2]
  exact (h1.comp measurable_fst).or (h1.comp measurable_snd)

/-- The cut at time `0` is the union of the traces of the pair `F c`, in countably many conditions. -/
def Cuts (F : Contour → Curve × Curve) (c : Contour) : Prop :=
  ∀ n m, (Hits (F c) (disk n m) → Meets c (Iic 0) (disk n m) ∧ Meets c (Ici 0) (disk n m)) ∧
    (¬Hits (F c) (disk n m) → Sub c (Iic 0) (disk n m) ∨ Sub c (Ici 0) (disk n m))

theorem meas_cuts {F : Contour → Curve × Curve} (hF : Measurable F) : Measurable (Cuts F) := by
  refine Measurable.forall fun n => Measurable.forall fun m => ?_
  have h : Measurable fun c => Hits (F c) (disk n m) := (meas_hits _ Metric.isOpen_ball).comp hF
  exact (h.imp ((meas_meets _ Metric.isOpen_ball).and (meas_meets _ Metric.isOpen_ball))).and
    (h.not.imp ((meas_sub _ _).or (meas_sub _ _)))

theorem cuts_iff {c : Contour} (hc : c.atArea) (hf : ContourFacts c) (F : Contour → Curve × Curve) :
    cut c 0 = (F c).1.finiteTrace ∪ (F c).2.finiteTrace ↔ Cuts F c := by
  have hcont := hc.1.1
  have cP : IsClosed (past c 0) := isClosed_image hc.1 isClosed_Iic
  have cF : IsClosed (future c 0) := isClosed_image hc.1 isClosed_Ici
  have mP : ∀ n m, Meets c (Iic 0) (disk n m) ↔ (past c 0 ∩ disk n m).Nonempty := fun n m =>
    meets_iff hcont (dense_Iic 0) Metric.isOpen_ball
  have mF : ∀ n m, Meets c (Ici 0) (disk n m) ↔ (future c 0 ∩ disk n m).Nonempty := fun n m =>
    meets_iff hcont (dense_Ici 0) Metric.isOpen_ball
  have sP : ∀ n m, Sub c (Iic 0) (disk n m) ↔ disk n m ⊆ past c 0 := fun n m =>
    sub_iff hcont (dense_Iic 0) cP Metric.isOpen_ball
  have sF : ∀ n m, Sub c (Ici 0) (disk n m) ↔ disk n m ⊆ future c 0 := fun n m =>
    sub_iff hcont (dense_Ici 0) cF Metric.isOpen_ball
  have cov := hf.cover 0
  set B := (F c).1.finiteTrace ∪ (F c).2.finiteTrace with hB
  have cB : IsClosed B := (IGBlueprint.Lib.N14_1.isClosed_finiteTrace _).union (IGBlueprint.Lib.N14_1.isClosed_finiteTrace _)
  constructor
  · intro h n m
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · obtain ⟨x, hx, hxB⟩ : (disk n m ∩ B).Nonempty := hh
      rw [← h] at hxB
      exact ⟨(mP n m).2 ⟨x, hxB.1, hx⟩, (mF n m).2 ⟨x, hxB.2, hx⟩⟩
    · rw [sP, sF]
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.1 hcon
      obtain ⟨x, hx, hxP⟩ := not_subset.1 h1
      obtain ⟨y, hy, hyF⟩ := not_subset.1 h2
      have hxF : x ∈ future c 0 := ((cov.symm ▸ mem_univ x) : x ∈ past c 0 ∪ future c 0).resolve_left hxP
      have hyP : y ∈ past c 0 := ((cov.symm ▸ mem_univ y) : y ∈ past c 0 ∪ future c 0).resolve_right hyF
      have hpre : IsPreconnected (disk n m) := (convex_ball _ _).isPreconnected
      obtain ⟨w, hw, hwc⟩ := isPreconnected_closed_iff.1 hpre _ _ cP cF (by rw [cov]; exact subset_univ _)
        ⟨y, hy, hyP⟩ ⟨x, hx, hxF⟩
      exact hh ⟨w, hw, show w ∈ B by rw [← h]; exact hwc⟩
  · intro h
    have into : ∀ (S : Set ℂ), IsClosed S → (∀ n m, (disk n m ∩ B).Nonempty → (S ∩ disk n m).Nonempty) → B ⊆ S := by
      intro S hS hm x hx
      by_contra hxS
      obtain ⟨n, m, hxd, hsub⟩ := exists_disk hS.isOpen_compl hxS
      obtain ⟨y, hyS, hyd⟩ := hm n m ⟨x, hxd, hx⟩
      exact hsub hyd hyS
    have h1 : B ⊆ past c 0 := into _ cP fun n m hn => (mP n m).1 ((h n m).1 hn).1
    have h2 : B ⊆ future c 0 := into _ cF fun n m hn => (mF n m).1 ((h n m).1 hn).2
    refine Subset.antisymm (fun x hx => ?_) (subset_inter h1 h2)
    by_contra hxB
    obtain ⟨n, m, hxd, hsub⟩ := exists_disk cB.isOpen_compl hxB
    have hn : ¬Hits (F c) (disk n m) := fun ⟨y, hyd, hy⟩ => hsub hyd hy
    have hopen : IsOpen (disk n m) := Metric.isOpen_ball
    rcases (h n m).2 hn with hs | hs
    · have hxF : x ∈ closure (interior (future c 0)) := hf.future_regular 0 ▸ hx.2
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hxF _ hopen hxd
      exact (hf.disjoint 0).ne_of_mem (interior_maximal ((sP n m).1 hs) hopen hy) hy' rfl
    · have hxP : x ∈ closure (interior (past c 0)) := hf.past_regular 0 ▸ hx.1
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hxP _ hopen hxd
      exact (hf.disjoint 0).ne_of_mem hy' (interior_maximal ((sF n m).1 hs) hopen hy) rfl

theorem translate_zero (c : Curve) : c.map (IGBlueprint.translate 0) = c := by
  have : IGBlueprint.translate 0 = id := by
    ext z; induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
  rw [this]
  exact IGBlueprint.Lib.N1_1.map_id c

/-- (f) at the origin: the cut at time `0` is the union of the two walks. -/
theorem n17_1_walk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, cut c 0 = (walk (γ ^ 2) c 0 .left).finiteTrace ∪ (walk (γ ^ 2) c 0 .right).finiteTrace := by
  have hk := flowing_sq hγ
  have hF : WalkVersion (γ ^ 2) (rootWalks (γ ^ 2)) := Classical.epsilon_spec (exists_walkVersion hk)
  obtain ⟨L, R, hl, hr⟩ := samples hk 0
  have hP := isProb_plaw (good hk)
  have h : ∀ᵐ x ∂plaw (sd (γ ^ 2)), Cuts (rootWalks (γ ^ 2)) (ordinaryContour (γ ^ 2) x) := by
    filter_upwards [(n32_3 _ _ 0 id L R hk hP hl hr).1, hF.2 _ id L R hP hl hr, model_good hk, model_reg hk]
      with x h1 h2 h3 h4
    have hc := cut_of_common h3.1 h1
    have h2' : rootWalks (γ ^ 2) (ordinaryContour (γ ^ 2) x) = (planeBranch 0 (L x), planeBranch 0 (R x)) := h2
    rw [h3.2] at hc
    refine (cuts_iff h3.1 (facts h3.1 (regular_of h3.1.1.1 h4)) _).1 ?_
    rw [h2']
    exact hc
  filter_upwards [n17_1 γ hγ, n17_1_once γ hγ 0, to_law hγ (meas_cuts hF.1) h] with c h1 h2 h3
  have h0 : c.η 0 = 0 := by
    have : (0 : ℝ) ∈ c.η ⁻¹' {0} := by rw [h2, h1.2.1]; exact mem_singleton _
    exact this
  have hw : ∀ i : Side, walk (γ ^ 2) c 0 i = i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2 := by
    intro i
    unfold walk
    rw [reroot_zero h0, clocked_self ((measureTime_volume c).2 h1.1.2.2), h0, translate_zero]
  rw [hw, hw]
  exact (cuts_iff h1.1 h1.2.2 _).2 h3

end MoT.Pf.S17_N1
