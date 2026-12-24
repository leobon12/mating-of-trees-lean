/-
Node 19.N19.4b, step (e), first part: the two lifts of the curve of a chart and the index of their translate.

The two lifts, on the two sides of the visit of the tip, are read in a Borel way from the curve and the time. The
index of the translate of the second lift which meets the first one in arcs is read by a condition on chains of common
points.
-/
import MoT.Pf.S19_N19_4bA
import MoT.Pf.S19_N19_4bC
import MoT.Pf.S19_N19_4bD
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurvePartClock
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace MoT.Pf.S19_N19_4bE

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin
open MoT.Pf.S19_N19_4bA MoT.Pf.S19_N19_4bC MoT.Pf.S19_N19_4bD

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology

/-! ## A single-valued analytic relation is a measurable function -/

theorem exists_measurable_of_analytic {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {R : Set (X × Y)} (hR : AnalyticSet R) (single : ∀ x y y', (x, y) ∈ R → (x, y') ∈ R → y = y') :
    ∃ f : X → Y, Measurable f ∧ ∀ x y, (x, y) ∈ R → f x = y := by
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_real Y
  have an : ∀ s : Set ℝ, MeasurableSet s → AnalyticSet (Prod.fst '' (R ∩ (fun p : X × Y => g p.2) ⁻¹' s)) := by
    intro s hs
    have h2 : AnalyticSet ((fun p : X × Y => g p.2) ⁻¹' s) :=
      (hs.preimage (hg.measurable.comp measurable_snd)).analyticSet
    have h3 : AnalyticSet (⋂ b : Bool, cond b R ((fun p : X × Y => g p.2) ⁻¹' s)) :=
      AnalyticSet.iInter fun b => by cases b <;> assumption
    rw [← inter_eq_iInter] at h3
    exact h3.image_of_continuous continuous_fst
  have sep : ∀ q : ℚ, ∃ B : Set X, MeasurableSet B ∧ (∀ x y, (x, y) ∈ R → g y < q → x ∈ B) ∧
      (∀ x y, (x, y) ∈ R → (q : ℝ) ≤ g y → x ∉ B) := by
    intro q
    have dj : Disjoint (Prod.fst '' (R ∩ (fun p : X × Y => g p.2) ⁻¹' Iio (q : ℝ)))
        (Prod.fst '' (R ∩ (fun p : X × Y => g p.2) ⁻¹' Ici (q : ℝ))) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨x1, y1⟩, ⟨h1, l1⟩, rfl⟩ ⟨⟨x2, y2⟩, ⟨h2, l2⟩, e⟩
      simp only at e
      subst e
      rw [single _ _ _ h2 h1] at l2
      exact absurd (show g y1 < q from l1) (not_lt.2 l2)
    obtain ⟨B, h1, h2, h3⟩ :=
      (an _ measurableSet_Iio).measurablySeparable (an _ measurableSet_Ici) dj
    exact ⟨B, h3, fun x y h l => h1 ⟨(x, y), ⟨h, l⟩, rfl⟩,
      fun x y h l => Set.disjoint_left.1 h2 ⟨(x, y), ⟨h, l⟩, rfl⟩⟩
  choose B Bm Bin Bout using sep
  classical
  set k : X → EReal := fun x => ⨅ q : ℚ, if x ∈ B q then ((q : ℝ) : EReal) else ⊤ with hk
  have km : Measurable k := Measurable.iInf fun q => Measurable.ite (Bm q) measurable_const measurable_const
  have val : ∀ x y, (x, y) ∈ R → k x = (g y : EReal) := by
    intro x y h
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hc
      refine (iInf_le _ q).trans ?_
      rw [if_pos (Bin q x y h (EReal.coe_lt_coe_iff.1 h1))]
      exact h2.le
    · split_ifs with hq
      · exact EReal.coe_le_coe_iff.2 (le_of_lt (lt_of_not_ge fun hle => Bout q x y h hle hq))
      · exact le_top
  refine ⟨fun x => Function.extend g id (fun _ => Classical.arbitrary Y) (k x).toReal,
    (hg.measurable_extend measurable_id measurable_const).comp (measurable_ereal_toReal.comp km), fun x y h => ?_⟩
  simp only [val x y h, EReal.toReal_coe]
  exact hg.injective.extend_apply _ _ _

/-! ## The spaces of lifts and of arcs -/

instance : LocallyCompactSpace (Ico (0 : ℝ) 1) :=
  IsLocallyClosed.locallyCompactSpace ⟨Iio 1, Ici 0, isOpen_Iio, isClosed_Ici, by rw [inter_comm, Ici_inter_Iio]⟩

instance : LocallyCompactSpace (Ioc (0 : ℝ) 1) :=
  IsLocallyClosed.locallyCompactSpace ⟨Ioi 0, Iic 1, isOpen_Ioi, isClosed_Iic, by rw [Ioi_inter_Iic]⟩

/-- A lift on one side of the tip, in the time which runs from the end of the curve (`0`) to the tip (`1`). -/
abbrev YS := C(Ico (0 : ℝ) 1, ℂ)

/-- An arc from the tip. -/
abbrev AS := C(Ioc (0 : ℝ) 1, ℂ)

/-- The two lifts, the first and the last time at the tip, and the tip. -/
abbrev Dat := YS × YS × ℝ × ℝ × ℂ

def zeroY : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩

/-- The compact part `[0, 1 - 1/(m+2)]` of the times of a lift. -/
def Qt (m : ℕ) : Set ℝ := Icc 0 (1 - 1 / ((m : ℝ) + 2))

/-- The compact part `[1/(k+1), 1]` of the times of an arc. -/
def Jt (k : ℕ) : Set ℝ := Icc (1 / ((k : ℝ) + 1)) 1

instance (m : ℕ) : CompactSpace (Qt m) := isCompact_iff_compactSpace.1 isCompact_Icc

instance (k : ℕ) : CompactSpace (Jt k) := isCompact_iff_compactSpace.1 isCompact_Icc

def inc (m : ℕ) (t : Qt m) : Ico (0 : ℝ) 1 :=
  ⟨t.1, t.2.1, lt_of_le_of_lt t.2.2 (sub_lt_self _ (by positivity))⟩

def incJ (k : ℕ) (t : Jt k) : Ioc (0 : ℝ) 1 := ⟨t.1, lt_of_lt_of_le (by positivity) t.2.1, t.2.2⟩

def toI (s : Ioc (0 : ℝ) 1) : unitInterval := ⟨s.1, s.2.1.le, s.2.2⟩

@[fun_prop] lemma continuous_inc (m : ℕ) : Continuous (inc m) :=
  Continuous.subtype_mk continuous_subtype_val _

@[fun_prop] lemma continuous_incJ (k : ℕ) : Continuous (incJ k) :=
  Continuous.subtype_mk continuous_subtype_val _

@[fun_prop] lemma continuous_toI : Continuous toI := Continuous.subtype_mk continuous_subtype_val _

lemma mem_Qt_of_lt {t : Ico (0 : ℝ) 1} {m k : ℕ} (hm : k ≤ m) (h : t.1 < 1 - 1 / ((k : ℝ) + 1)) : t.1 ∈ Qt m := by
  refine ⟨t.2.1, h.le.trans (sub_le_sub_left ?_ 1)⟩
  have : (k : ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ## Closed and measurable sets given by quantifiers over compact sets -/

lemma isClosed_exists {Z K : Type*} [TopologicalSpace Z] [TopologicalSpace K] [CompactSpace K] {C : Set (Z × K)}
    (h : IsClosed C) : IsClosed {z | ∃ k, (z, k) ∈ C} := by
  have : {z | ∃ k, (z, k) ∈ C} = Prod.fst '' C := by
    ext z
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(z, k), hk, rfl⟩
    · rintro ⟨⟨a, k⟩, hk, rfl⟩
      exact ⟨k, hk⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace C h

lemma measurableSet_forall_imp {Z Q W : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace W] [CompactSpace W] {C : Z × Q → Prop}
    (hC : IsClosed {p | C p}) {g : (Z × Q) × W → ℝ} (hg : Continuous g) (g0 : ∀ p, 0 ≤ g p) :
    MeasurableSet {z | ∀ q, C (z, q) → ∃ w, g ((z, q), w) = 0} := by
  have e : {z | ∀ q, C (z, q) → ∃ w, g ((z, q), w) = 0}
      = (⋃ n : ℕ, {z | ∃ q, C (z, q) ∧ ∀ w, 1 / ((n : ℝ) + 1) ≤ g ((z, q), w)})ᶜ := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_and, not_forall, not_le]
    constructor
    · intro h n q hq
      obtain ⟨w, hw⟩ := h q hq
      exact ⟨w, by rw [hw]; positivity⟩
    · intro h q hq
      obtain ⟨w₀, -⟩ := h 0 q hq
      have : Nonempty W := ⟨w₀⟩
      obtain ⟨w, -, hmin⟩ := isCompact_univ.exists_isMinOn (f := fun w => g ((z, q), w)) univ_nonempty
        (by fun_prop : Continuous fun w => g ((z, q), w)).continuousOn
      refine ⟨w, le_antisymm (le_of_not_gt fun hpos => ?_) (g0 _)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      obtain ⟨w', hw'⟩ := h n q hq
      exact absurd (hw'.trans hn) (not_lt.2 (hmin (mem_univ w')))
  rw [e]
  refine (MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_).compl
  have cl : IsClosed {p : Z × Q | ∀ w, 1 / ((n : ℝ) + 1) ≤ g (p, w)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le continuous_const (by fun_prop)
  exact isClosed_exists (C := {p : Z × Q | C p} ∩ {p : Z × Q | ∀ w, 1 / ((n : ℝ) + 1) ≤ g (p, w)}) (hC.inter cl)

/-! ## The data of a curve at a time -/

lemma continuous_run (b : Curve) : Continuous b.run := by
  have : b.run = fun s => b.rep (projIcc (0 : ℝ) 1 zero_le_one s) := by
    funext s
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem _ h]
    · rw [projIcc_of_le_left _ h0.le]
      rfl
    · have h1 : (1 : ℝ) ≤ s := by
        rw [unitInterval, mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact absurd h h0
        · exact h.le
      rw [projIcc_of_right_le _ h1]
      rfl
  rw [this]
  exact b.rep.continuous.comp continuous_projIcc

lemma measurable_run {α : Type*} [MeasurableSpace α] {b : α → Curve} {s : α → ℝ} (hb : Measurable b)
    (hs : Measurable s) : Measurable fun x => (b x).run (s x) := by
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc (0 : ℝ) 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      continuous_snd))
  have e : (fun x => (b x).run (s x))
      = fun x => (b x).rep (projIcc (0 : ℝ) 1 zero_le_one (s x)) := by
    funext x
    have : (b x).run = fun s => (b x).rep (projIcc (0 : ℝ) 1 zero_le_one s) := by
      funext t
      unfold Curve.run
      split_ifs with h h0
      · rw [projIcc_of_mem _ h]
      · rw [projIcc_of_le_left _ h0.le]
        rfl
      · have h1 : (1 : ℝ) ≤ t := by
          rw [unitInterval, mem_Icc, not_and_or, not_le, not_le] at h
          rcases h with h | h
          · exact absurd h h0
          · exact h.le
        rw [projIcc_of_right_le _ h1]
        rfl
    rw [this]
  rw [e]
  exact h.measurable.comp ((IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hb).prodMk hs)

lemma measurableSet_eqSph {α : Type*} [MeasurableSpace α] {f g : α → Sph} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := sph_secondCountable
  exact (hf.prodMk hg) (isClosed_diagonal (X := Sph)).measurableSet

lemma measurable_unDisc {α : Type*} [MeasurableSpace α] {z w : α → ℂ} (hz : Measurable z) (hw : Measurable w) :
    Measurable fun x => unDisc (z x) (w x) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have cpt : Continuous pt := OnePoint.continuous_coe
  unfold unDisc
  refine Measurable.ite (measurableSet_eq_fun hw measurable_const) measurable_const (cpt.measurable.comp ?_)
  exact (hz.sub (hw.mul (Complex.continuous_conj.measurable.comp hz))).div (measurable_const.sub hw)

/-- `y` is a lift about `z` of the curve `b` at the times `a + c t`, which runs into the tip as `t → 1`, with the
argument at `t = 0` in `[0, 2π)`. -/
def IsLift (b : Curve) (z : ℂ) (a c : ℝ) (y : YS) : Prop :=
  (∀ t : Ico (0 : ℝ) 1, unDisc z (Complex.exp (y t)) = b.run (a + c * t)) ∧ (∀ t, (y t).re ≤ 0) ∧
    (∀ M : ℕ, ∃ k : ℕ, ∀ t : Ico (0 : ℝ) 1, 1 - 1 / ((k : ℝ) + 1) ≤ t.1 → (y t).re ≤ -(M : ℝ)) ∧
    0 ≤ (y zeroY).im ∧ (y zeroY).im < 2 * π

/-- The data of the curve `x.1` at the time `x.2`. -/
def Data (x : Curve × ℝ) (d : Dat) : Prop :=
  x.1.run x.2 = pt d.2.2.2.2 ∧ 0 < d.2.2.2.2.im ∧ 0 < d.2.2.1 ∧ d.2.2.1 ≤ x.2 ∧ x.2 ≤ d.2.2.2.1 ∧ d.2.2.2.1 < 1 ∧
    (∀ s ∈ Icc d.2.2.1 d.2.2.2.1, x.1.run s = pt d.2.2.2.2) ∧ IsLift x.1 d.2.2.2.2 0 d.2.2.1 d.1 ∧
    IsLift x.1 d.2.2.2.2 1 (d.2.2.2.1 - 1) d.2.1

lemma measurableSet_isLift {α : Type*} [MeasurableSpace α] {b : α → Curve} {z : α → ℂ} {a c : α → ℝ} {y : α → YS}
    (hb : Measurable b) (hz : Measurable z) (ha : Measurable a) (hc : Measurable c) (hy : Measurable y) :
    MeasurableSet {x | 0 < (z x).im ∧ IsLift (b x) (z x) (a x) (c x) (y x)} := by
  have ev : ∀ t : Ico (0 : ℝ) 1, Measurable fun x => y x t := fun t =>
    (continuous_eval_const (F := YS) t).measurable.comp hy
  have zim : MeasurableSet {x | 0 < (z x).im} :=
    measurableSet_lt measurable_const (Complex.continuous_im.measurable.comp hz)
  have eqn : MeasurableSet {x | ∀ n : ℕ, unDisc (z x) (Complex.exp (y x (TopologicalSpace.denseSeq (Ico (0 : ℝ) 1) n)))
      = (b x).run (a x + c x * (TopologicalSpace.denseSeq (Ico (0 : ℝ) 1) n).1)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eqSph
      (measurable_unDisc hz (Complex.continuous_exp.measurable.comp (ev _)))
      (measurable_run hb (ha.add (hc.mul measurable_const)))
  have re : MeasurableSet {x | ∀ t : Ico (0 : ℝ) 1, (y x t).re ≤ 0} := by
    have cl : IsClosed {f : YS | ∀ t : Ico (0 : ℝ) 1, (f t).re ≤ 0} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun t =>
        isClosed_le (Complex.continuous_re.comp (continuous_eval_const t)) continuous_const
    exact hy cl.measurableSet
  have tip : MeasurableSet {x | ∀ M : ℕ, ∃ k : ℕ, ∀ t : Ico (0 : ℝ) 1, 1 - 1 / ((k : ℝ) + 1) ≤ t.1 →
      (y x t).re ≤ -(M : ℝ)} := by
    have cl : ∀ M k : ℕ, IsClosed {f : YS | ∀ t : Ico (0 : ℝ) 1, 1 - 1 / ((k : ℝ) + 1) ≤ t.1 →
        (f t).re ≤ -(M : ℝ)} := fun M k => by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le (Complex.continuous_re.comp (continuous_eval_const t)) continuous_const
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun k => ?_
    have := hy (cl M k).measurableSet
    simp only [ofPred_forall, preimage_iInter] at this
    exact this
  have im : MeasurableSet {x | 0 ≤ (y x zeroY).im ∧ (y x zeroY).im < 2 * π} :=
    (measurableSet_le measurable_const (Complex.continuous_im.measurable.comp (ev _))).inter
      (measurableSet_lt (Complex.continuous_im.measurable.comp (ev _)) measurable_const)
  have e : {x | 0 < (z x).im ∧ IsLift (b x) (z x) (a x) (c x) (y x)}
      = {x | 0 < (z x).im} ∩ ({x | ∀ n : ℕ,
          unDisc (z x) (Complex.exp (y x (TopologicalSpace.denseSeq (Ico (0 : ℝ) 1) n)))
            = (b x).run (a x + c x * (TopologicalSpace.denseSeq (Ico (0 : ℝ) 1) n).1)}
        ∩ ({x | ∀ t : Ico (0 : ℝ) 1, (y x t).re ≤ 0} ∩ ({x | ∀ M : ℕ, ∃ k : ℕ, ∀ t : Ico (0 : ℝ) 1,
          1 - 1 / ((k : ℝ) + 1) ≤ t.1 → (y x t).re ≤ -(M : ℝ)}
          ∩ {x | 0 ≤ (y x zeroY).im ∧ (y x zeroY).im < 2 * π}))) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, IsLift]
    refine and_congr_right fun hzx => and_congr_left fun _ => ⟨fun h n => h _, fun h t => ?_⟩
    have c1 : Continuous fun t : Ico (0 : ℝ) 1 => unDisc (z x) (Complex.exp (y x t)) :=
      (continuous_unDisc hzx).comp (Complex.continuous_exp.comp (y x).continuous)
    have c2 : Continuous fun t : Ico (0 : ℝ) 1 => (b x).run (a x + c x * t.1) :=
      (continuous_run (b x)).comp (by fun_prop)
    exact congrFun ((TopologicalSpace.denseRange_denseSeq (Ico (0 : ℝ) 1)).equalizer c1 c2 (funext h)) t
  rw [e]
  exact zim.inter (eqn.inter (re.inter (tip.inter im)))

lemma measurableSet_data : MeasurableSet {p : (Curve × ℝ) × Dat | Data p.1 p.2} := by
  have : BorelSpace Sph := ⟨rfl⟩
  have cpt : Continuous pt := OnePoint.continuous_coe
  have mb : Measurable fun p : (Curve × ℝ) × Dat => p.1.1 := by fun_prop
  have mu : Measurable fun p : (Curve × ℝ) × Dat => p.1.2 := by fun_prop
  have my1 : Measurable fun p : (Curve × ℝ) × Dat => p.2.1 := by fun_prop
  have my2 : Measurable fun p : (Curve × ℝ) × Dat => p.2.2.1 := by fun_prop
  have m1 : Measurable fun p : (Curve × ℝ) × Dat => p.2.2.2.1 := by fun_prop
  have m2 : Measurable fun p : (Curve × ℝ) × Dat => p.2.2.2.2.1 := by fun_prop
  have mz : Measurable fun p : (Curve × ℝ) × Dat => p.2.2.2.2.2 := by fun_prop
  have mpz : Measurable fun p : (Curve × ℝ) × Dat => pt p.2.2.2.2.2 := cpt.measurable.comp mz
  set e : ℕ → unitInterval := TopologicalSpace.denseSeq unitInterval with he
  have stay : MeasurableSet {p : (Curve × ℝ) × Dat | ∀ n : ℕ,
      p.1.1.run (p.2.2.2.1 + (p.2.2.2.2.1 - p.2.2.2.1) * (e n).1) = pt p.2.2.2.2.2} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_eqSph
      (measurable_run mb (m1.add ((m2.sub m1).mul measurable_const))) mpz
  have eq : {p : (Curve × ℝ) × Dat | Data p.1 p.2} =
      {p | p.1.1.run p.1.2 = pt p.2.2.2.2.2} ∩ ({p | 0 < p.2.2.2.1} ∩ ({p | p.2.2.2.1 ≤ p.1.2} ∩
      ({p | p.1.2 ≤ p.2.2.2.2.1} ∩ ({p | p.2.2.2.2.1 < 1} ∩ ({p | ∀ n : ℕ,
        p.1.1.run (p.2.2.2.1 + (p.2.2.2.2.1 - p.2.2.2.1) * (e n).1) = pt p.2.2.2.2.2} ∩
      ({p | 0 < p.2.2.2.2.2.im ∧ IsLift p.1.1 p.2.2.2.2.2 0 p.2.2.2.1 p.2.1} ∩
       {p | 0 < p.2.2.2.2.2.im ∧ IsLift p.1.1 p.2.2.2.2.2 1 (p.2.2.2.2.1 - 1) p.2.2.1})))))) := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, Data]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨h1, h3, h4, h5, h6, fun n => h7 _ ?_, ⟨h2, h8⟩, ⟨h2, h9⟩⟩
      have a0 := (e n).2.1
      have a1 := (e n).2.2
      have h45 := h4.trans h5
      constructor <;> nlinarith
    · rintro ⟨h1, h3, h4, h5, h6, h7, ⟨h2, h8⟩, ⟨-, h9⟩⟩
      refine ⟨h1, h2, h3, h4, h5, h6, fun s hs => ?_, h8, h9⟩
      have h45 := h4.trans h5
      have c : Continuous fun v : unitInterval =>
          p.1.1.run (p.2.2.2.1 + (p.2.2.2.2.1 - p.2.2.2.1) * v.1) :=
        (continuous_run p.1.1).comp (by fun_prop)
      have all : ∀ v : unitInterval,
          p.1.1.run (p.2.2.2.1 + (p.2.2.2.2.1 - p.2.2.2.1) * v.1) = pt p.2.2.2.2.2 := fun v =>
        congrFun ((TopologicalSpace.denseRange_denseSeq unitInterval).equalizer c
          (continuous_const (y := pt p.2.2.2.2.2)) (funext h7)) v
      rcases eq_or_lt_of_le h45 with h | h
      · have : s = p.2.2.2.1 := le_antisymm (hs.2.trans h.ge) hs.1
        have z := all 0
        simp only [Set.Icc.coe_zero, mul_zero, add_zero] at z
        rw [this]
        exact z
      · have d0 : (0 : ℝ) < p.2.2.2.2.1 - p.2.2.2.1 := sub_pos.2 h
        have z := all ⟨(s - p.2.2.2.1) / (p.2.2.2.2.1 - p.2.2.2.1),
          div_nonneg (sub_nonneg.2 hs.1) d0.le, (div_le_one d0).2 (by linarith [hs.2])⟩
        simp only at z
        rwa [mul_div_cancel₀ _ d0.ne', add_sub_cancel] at z
  rw [eq]
  refine (measurableSet_eqSph (measurable_run mb mu) mpz).inter ?_
  refine (measurableSet_lt measurable_const m1).inter ((measurableSet_le m1 mu).inter
    ((measurableSet_le mu m2).inter ((measurableSet_lt m2 measurable_const).inter (stay.inter ?_))))
  exact (measurableSet_isLift mb mz measurable_const m1 my1).inter
    (measurableSet_isLift mb mz measurable_const (m2.sub_const 1) my2)

lemma lift_unique {b : Curve} {z : ℂ} {a c : ℝ} {y y' : YS} (hz : 0 < z.im) (h : IsLift b z a c y)
    (h' : IsLift b z a c y') : y = y' := by
  have eq : ∀ t, Complex.exp (y t) = Complex.exp (y' t) := fun t =>
    unDisc_injective hz ((h.1 t).trans (h'.1 t).symm)
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
  have far : ∀ t, y t ≠ y' t → 2 * π ≤ ‖y t - y' t‖ := fun t ht => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (eq t)
    have n0 : n ≠ 0 := fun e => ht (by rw [hn, e]; simp)
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
    have e : ‖y t - y' t‖ = |(n : ℝ)| * (2 * π) := by
      rw [hn, add_sub_cancel_left]
      simp [abs_of_pos Real.pi_pos]
    rw [e]
    exact le_mul_of_one_le_left (by positivity) h1
  have cl : IsClopen {t | y t = y' t} := by
    refine ⟨isClosed_eq y.continuous y'.continuous, ?_⟩
    have : {t | y t = y' t} = {t | ‖y t - y' t‖ < 2 * π} := by
      ext t
      refine ⟨fun e => ?_, fun l => by_contra fun ne => (far t ne).not_gt l⟩
      rw [mem_ofPred_eq] at e ⊢
      rw [e, sub_self, norm_zero]
      positivity
    rw [this]
    exact isOpen_lt (by fun_prop) continuous_const
  have zero : y zeroY = y' zeroY := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (eq zeroY)
    have im : (y zeroY).im = (y' zeroY).im + n * (2 * π) := by
      rw [hn]
      simp
    have l1 := h.2.2.2.1
    have l2 := h.2.2.2.2
    have l3 := h'.2.2.2.1
    have l4 := h'.2.2.2.2
    have pp := Real.pi_pos
    have n1 : (n : ℝ) < 1 := by nlinarith
    have n2 : (-1 : ℝ) < n := by nlinarith
    have : n = 0 := by
      have a1 : n < 1 := by exact_mod_cast n1
      have a2 : -1 < n := by exact_mod_cast n2
      omega
    rw [hn, this]
    simp
  have : {t | y t = y' t} = univ := cl.eq_univ ⟨zeroY, zero⟩
  exact ContinuousMap.ext fun t => (Set.eq_univ_iff_forall.1 this) t

lemma data_unique {x : Curve × ℝ} {d d' : Dat} (h : Data x d) (h' : Data x d') : d = d' := by
  obtain ⟨y1, y2, u1, u2, z⟩ := d
  obtain ⟨y1', y2', u1', u2', z'⟩ := d'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h'
  dsimp only at *
  have ez : z = z' := OnePoint.coe_injective (h1.symm.trans g1)
  subst ez
  have nottip : ∀ (y : YS) (a c : ℝ), IsLift x.1 z a c y → ∀ t : Ico (0 : ℝ) 1, x.1.run (a + c * t) ≠ pt z := by
    intro y a c hy t e
    have := (hy.1 t).trans (e.trans (unDisc_zero z).symm)
    exact Complex.exp_ne_zero _ (unDisc_injective h2 this)
  have first : ∀ {v v' : ℝ} (y : YS), IsLift x.1 z 0 v' y → 0 < v → v < v' → x.1.run v = pt z → False := by
    intro v v' y hy v0 vv e
    have v'0 := v0.trans vv
    refine nottip y 0 v' hy ⟨v / v', div_nonneg v0.le v'0.le, (div_lt_one v'0).2 vv⟩ ?_
    change x.1.run (0 + v' * (v / v')) = pt z
    rwa [zero_add, mul_div_cancel₀ _ v'0.ne']
  have last : ∀ {v v' : ℝ} (y : YS), IsLift x.1 z 1 (v' - 1) y → v < 1 → v' < v → x.1.run v = pt z → False := by
    intro v v' y hy v1 vv e
    have v'1 : (0 : ℝ) < 1 - v' := by linarith
    refine nottip y 1 (v' - 1) hy
      ⟨(1 - v) / (1 - v'), div_nonneg (by linarith) v'1.le, (div_lt_one v'1).2 (by linarith)⟩ ?_
    change x.1.run (1 + (v' - 1) * ((1 - v) / (1 - v'))) = pt z
    have : 1 + (v' - 1) * ((1 - v) / (1 - v')) = v := by
      field_simp
      ring
    rwa [this]
  have e1 : u1 = u1' := by
    rcases lt_trichotomy u1 u1' with l | l | l
    · exact (first y1' g8 h3 l (h7 u1 ⟨le_rfl, h4.trans h5⟩)).elim
    · exact l
    · exact (first y1 h8 g3 l (g7 u1' ⟨le_rfl, g4.trans g5⟩)).elim
  have e2 : u2 = u2' := by
    rcases lt_trichotomy u2 u2' with l | l | l
    · exact (last y2 h9 g6 l (g7 u2' ⟨g4.trans g5, le_rfl⟩)).elim
    · exact l
    · exact (last y2' g9 h6 l (h7 u2 ⟨h4.trans h5, le_rfl⟩)).elim
  subst e1 e2
  rw [lift_unique h2 h8 g8, lift_unique h2 h9 g9]

/-! ## The index -/

/-- The part of the left half-plane covered by a lift. -/
def cov (y : YS) : Set ℂ := range y ∩ left

/-- Chains of common points of the first lift and of the translate of the second one, of any mesh, on a fixed compact
part and with ends a fixed distance apart. -/
def Run' (d : Dat) (j : ℤ) : Prop :=
  ∃ m k n : ℕ, ∀ N : ℕ, ∃ L : ℕ, ∃ t t' : Fin (L + 1) → Qt m,
    (∀ i, d.1 (inc m (t i)) = d.2.1 (inc m (t' i)) + turn j) ∧
    (∀ i, (d.1 (inc m (t i))).re ≤ -(1 / ((k : ℝ) + 1))) ∧
    (∀ i : Fin L, dist (d.1 (inc m (t i.castSucc))) (d.1 (inc m (t i.succ))) ≤ 1 / ((N : ℝ) + 1)) ∧
    1 / ((n : ℝ) + 1) ≤ dist (d.1 (inc m (t 0))) (d.1 (inc m (t (Fin.last L))))

lemma measurableSet_run' (j : ℤ) : MeasurableSet {d : Dat | Run' d j} := by
  have : ∀ m k n N L : ℕ, IsClosed {d : Dat | ∃ q : (Fin (L + 1) → Qt m) × (Fin (L + 1) → Qt m),
      (∀ i, d.1 (inc m (q.1 i)) = d.2.1 (inc m (q.2 i)) + turn j) ∧
      (∀ i, (d.1 (inc m (q.1 i))).re ≤ -(1 / ((k : ℝ) + 1))) ∧
      (∀ i : Fin L, dist (d.1 (inc m (q.1 i.castSucc))) (d.1 (inc m (q.1 i.succ))) ≤ 1 / ((N : ℝ) + 1)) ∧
      1 / ((n : ℝ) + 1) ≤ dist (d.1 (inc m (q.1 0))) (d.1 (inc m (q.1 (Fin.last L))))} := by
    intro m k n N L
    have e1 : ∀ i : Fin (L + 1), Continuous fun p : Dat × ((Fin (L + 1) → Qt m) × (Fin (L + 1) → Qt m)) =>
        p.1.1 (inc m (p.2.1 i)) := fun i =>
      continuous_eval.comp ((by fun_prop : Continuous _).prodMk (by fun_prop))
    have e2 : ∀ i : Fin (L + 1), Continuous fun p : Dat × ((Fin (L + 1) → Qt m) × (Fin (L + 1) → Qt m)) =>
        p.1.2.1 (inc m (p.2.2 i)) := fun i =>
      continuous_eval.comp ((by fun_prop : Continuous _).prodMk (by fun_prop))
    refine isClosed_exists (C := {p : Dat × ((Fin (L + 1) → Qt m) × (Fin (L + 1) → Qt m)) |
      (∀ i, p.1.1 (inc m (p.2.1 i)) = p.1.2.1 (inc m (p.2.2 i)) + turn j) ∧
      (∀ i, (p.1.1 (inc m (p.2.1 i))).re ≤ -(1 / ((k : ℝ) + 1))) ∧
      (∀ i : Fin L, dist (p.1.1 (inc m (p.2.1 i.castSucc))) (p.1.1 (inc m (p.2.1 i.succ))) ≤ 1 / ((N : ℝ) + 1)) ∧
      1 / ((n : ℝ) + 1) ≤ dist (p.1.1 (inc m (p.2.1 0))) (p.1.1 (inc m (p.2.1 (Fin.last L))))}) ?_
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_eq (e1 i) ((e2 i).add continuous_const)).inter
      ((isClosed_iInter fun i => isClosed_le (Complex.continuous_re.comp (e1 i)) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_le ((e1 _).dist (e1 _)) continuous_const).inter
      (isClosed_le continuous_const ((e1 _).dist (e1 _)))))
  have e : {d : Dat | Run' d j} = ⋃ m : ℕ, ⋃ k : ℕ, ⋃ n : ℕ, ⋂ N : ℕ, ⋃ L : ℕ,
      {d : Dat | ∃ q : (Fin (L + 1) → Qt m) × (Fin (L + 1) → Qt m),
      (∀ i, d.1 (inc m (q.1 i)) = d.2.1 (inc m (q.2 i)) + turn j) ∧
      (∀ i, (d.1 (inc m (q.1 i))).re ≤ -(1 / ((k : ℝ) + 1))) ∧
      (∀ i : Fin L, dist (d.1 (inc m (q.1 i.castSucc))) (d.1 (inc m (q.1 i.succ))) ≤ 1 / ((N : ℝ) + 1)) ∧
      1 / ((n : ℝ) + 1) ≤ dist (d.1 (inc m (q.1 0))) (d.1 (inc m (q.1 (Fin.last L))))} := by
    ext d
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, Run', Prod.exists]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun L => (this m k n N L).measurableSet

/-- An arc in the common part gives the chains. -/
theorem run'_of_run {b : Curve} {z : ℂ} {a c a' c' : ℝ} {d : Dat} {j : ℤ} (h1 : IsLift b z a c d.1)
    (h2 : IsLift b z a' c' d.2.1) (h : Run (cov d.1) (cov d.2.1) j) : Run' d j := by
  obtain ⟨σ, σc, σne, hσ⟩ := h
  have K : IsCompact (σ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn σc
  have Kne : (σ '' Icc 0 1).Nonempty := (nonempty_Icc.2 zero_le_one).image σ
  have neg : ∀ q ∈ σ '' Icc 0 1, q.re < 0 := by
    rintro q ⟨s, hs, rfl⟩
    exact (hσ s hs).1.2
  obtain ⟨p, hp, pmax⟩ := K.exists_isMaxOn Kne Complex.continuous_re.continuousOn
  obtain ⟨p', hp', pmin⟩ := K.exists_isMinOn Kne Complex.continuous_re.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 (neg p hp))
  obtain ⟨M, hM⟩ := exists_nat_gt (-p'.re)
  obtain ⟨k1, hk1⟩ := h1.2.2.1 M
  obtain ⟨k2, hk2⟩ := h2.2.2.1 M
  set m := max k1 k2 with hm
  have far : ∀ (y : YS) (k₀ : ℕ), k₀ ≤ m →
      (∀ t : Ico (0 : ℝ) 1, 1 - 1 / ((k₀ : ℝ) + 1) ≤ t.1 → (y t).re ≤ -(M : ℝ)) →
      ∀ t : Ico (0 : ℝ) 1, -(M : ℝ) < (y t).re → t.1 ∈ Qt m := by
    intro y k₀ le hy t ht
    exact mem_Qt_of_lt le (lt_of_not_ge fun c => ht.not_ge (hy t c))
  have pick : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t t' : Qt m, d.1 (inc m t) = σ s ∧ d.2.1 (inc m t') + turn j = σ s := by
    intro s hs
    obtain ⟨⟨⟨t, ht⟩, -⟩, ⟨t', ht'⟩, -⟩ := hσ s hs
    have big : -(M : ℝ) < (σ s).re := by
      have : p'.re ≤ (σ s).re := pmin ⟨s, hs, rfl⟩
      linarith
    have q1 := far d.1 k1 (le_max_left _ _) hk1 t (ht ▸ big)
    have q2 := far d.2.1 k2 (le_max_right _ _) hk2 t' (by
      rw [ht', Complex.sub_re, turn_re, sub_zero]
      exact big)
    refine ⟨⟨t.1, q1⟩, ⟨t'.1, q2⟩, ht, ?_⟩
    change d.2.1 t' + turn j = σ s
    rw [ht', sub_add_cancel]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 σne)
  refine ⟨m, k, n, fun N => ?_⟩
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous σc
  rw [Metric.uniformContinuousOn_iff_le] at uc
  obtain ⟨δ, δ0, hδ⟩ := uc (1 / ((N : ℝ) + 1)) (by positivity)
  obtain ⟨L, hL⟩ := exists_nat_one_div_lt δ0
  have Lp : (0 : ℝ) < (L + 1 : ℕ) := by positivity
  have mem : ∀ i : Fin (L + 1 + 1), ((i : ℕ) : ℝ) / (L + 1 : ℕ) ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨by positivity, (div_le_one Lp).2 (by exact_mod_cast Nat.lt_succ_iff.1 i.2)⟩
  choose t t' e1 e2 using fun i : Fin (L + 1 + 1) => pick _ (mem i)
  refine ⟨L + 1, t, t', fun i => (e1 i).trans (e2 i).symm, fun i => ?_, fun i => ?_, ?_⟩
  · rw [e1]
    have : (σ (((i : ℕ) : ℝ) / (L + 1 : ℕ))).re ≤ p.re := pmax ⟨_, mem i, rfl⟩
    linarith
  · rw [e1, e1]
    refine hδ _ (mem _) _ (mem _) ?_
    have e : ((i : ℕ) : ℝ) / (L + 1 : ℕ) - (((i : ℕ) + 1 : ℕ) : ℝ) / (L + 1 : ℕ) = -(1 / (L + 1 : ℕ)) := by
      push_cast
      ring
    rw [Real.dist_eq, Fin.val_castSucc, Fin.val_succ, e, abs_neg, abs_of_pos (one_div_pos.2 Lp)]
    exact_mod_cast hL.le
  · rw [e1, e1]
    have a0 : ((0 : Fin (L + 1 + 1)) : ℕ) = 0 := rfl
    rw [a0, Fin.val_last, Nat.cast_zero, zero_div, div_self Lp.ne']
    exact hn.le

/-- The chains give a piece of a line. -/
theorem line_of_run' {d : Dat} {j : ℤ} (h : Run' d j) {F : ℂ → ℂ} (Fc : ContinuousOn F left) (Fi : InjOn F left)
    {l : ℝ → ℂ} (hl : IsClosedEmbedding l) {T : Set ℂ}
    (on : ∀ q ∈ shiftSet (cov d.1) (cov d.2.1) j, F q ∈ range l ∧ F q ∈ T) :
    ∃ p r : ℝ, p < r ∧ ∀ s ∈ Icc p r, l s ∈ T := by
  obtain ⟨m, k, n, h⟩ := h
  set K : Set ℂ := {q | ∃ t : Qt m, d.1 (inc m t) = q ∧ (∃ t' : Qt m, d.2.1 (inc m t') + turn j = q) ∧
    q.re ≤ -(1 / ((k : ℝ) + 1))} with hK
  have neg : ∀ q ∈ K, q ∈ left := by
    rintro q ⟨-, -, -, hq⟩
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    change q.re < 0
    linarith
  have Kc : IsCompact K := by
    have e : K = range (fun t => d.1 (inc m t)) ∩ (range (fun t => d.2.1 (inc m t) + turn j)
        ∩ {q | q.re ≤ -(1 / ((k : ℝ) + 1))}) := by
      ext q
      constructor
      · rintro ⟨t, ht, ⟨t', ht'⟩, hq⟩
        exact ⟨⟨t, ht⟩, ⟨t', ht'⟩, hq⟩
      · rintro ⟨⟨t, ht⟩, ⟨t', ht'⟩, hq⟩
        exact ⟨t, ht, ⟨t', ht'⟩, hq⟩
    rw [e]
    exact (isCompact_range (d.1.continuous.comp (continuous_inc m))).inter_right
      ((isCompact_range ((d.2.1.continuous.comp (continuous_inc m)).add continuous_const)).isClosed.inter
        (isClosed_le Complex.continuous_re continuous_const))
  have sub : K ⊆ shiftSet (cov d.1) (cov d.2.1) j := by
    rintro q ⟨t, ht, ⟨t', ht'⟩, hq⟩
    have ql := neg q ⟨t, ht, ⟨t', ht'⟩, hq⟩
    refine ⟨⟨⟨_, ht⟩, ql⟩, ⟨_, eq_sub_of_add_eq ht'⟩, sub_turn_mem_left j ql⟩
  set g : ℂ → ℝ := fun q => Function.invFun l (F q) with hg
  have lg : ∀ q ∈ K, l (g q) = F q := fun q hq => Function.invFun_eq (on q (sub hq)).1
  have FcK : ContinuousOn F K := Fc.mono neg
  have gc : ContinuousOn g K := by
    have : ContinuousOn (l ∘ g) K := FcK.congr fun q hq => lg q hq
    exact hl.isEmbedding.continuousOn_iff.2 this
  set K' : Set ℝ := g '' K with hK'
  have K'c : IsCompact K' := Kc.image_of_continuousOn gc
  have inT : ∀ s ∈ K', l s ∈ T := by
    rintro s ⟨q, hq, rfl⟩
    rw [lg q hq]
    exact (on q (sub hq)).2
  -- the ends of the chains stay a fixed distance apart on the line
  have apart : ∃ δ > 0, ∀ q ∈ K, ∀ q' ∈ K, 1 / ((n : ℝ) + 1) ≤ dist q q' → δ ≤ dist (g q) (g q') := by
    set S : Set (ℂ × ℂ) := K ×ˢ K ∩ {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2} with hS
    have Sc : IsCompact S := (Kc.prod Kc).inter_right (isClosed_le continuous_const (by fun_prop))
    rcases S.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun q hq q' hq' far => by
        have : (q, q') ∈ S := ⟨⟨hq, hq'⟩, far⟩
        rw [e] at this
        exact this.elim⟩
    have m1 : MapsTo Prod.fst S K := fun p hp => hp.1.1
    have m2 : MapsTo Prod.snd S K := fun p hp => hp.1.2
    have cont : ContinuousOn (fun p : ℂ × ℂ => dist (g p.1) (g p.2)) S :=
      continuous_dist.comp_continuousOn
        ((gc.comp continuousOn_fst m1).prodMk (gc.comp continuousOn_snd m2))
    obtain ⟨p, hp, pmin⟩ := Sc.exists_isMinOn ne cont
    refine ⟨_, dist_pos.2 fun e => ?_, fun q hq q' hq' far => pmin (a := (q, q')) ⟨⟨hq, hq'⟩, far⟩⟩
    have e' : F p.1 = F p.2 := by rw [← lg _ hp.1.1, ← lg _ hp.1.2, e]
    have := Fi (neg _ hp.1.1) (neg _ hp.1.2) e'
    have far : 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 := hp.2
    rw [this, dist_self] at far
    exact absurd far (not_le.2 (by positivity))
  obtain ⟨δ, δ0, hδ⟩ := apart
  -- chains on the line
  have guc := Kc.uniformContinuousOn_of_continuous gc
  have chain : ∀ N : ℕ, ∃ L : ℕ, ∃ x : ℕ → ℝ, (∀ i ≤ L, x i ∈ K') ∧ (∀ i < L, dist (x i) (x (i + 1)) < 1 / ((N : ℝ) + 1))
      ∧ δ ≤ dist (x 0) (x L) := by
    intro N
    rw [Metric.uniformContinuousOn_iff_le] at guc
    obtain ⟨η, η0, hη⟩ := guc (1 / ((N : ℝ) + 1) / 2) (by positivity)
    obtain ⟨N', hN'⟩ := exists_nat_one_div_lt η0
    obtain ⟨L, t, t', e, re, step, ends⟩ := h N'
    have mem : ∀ i, d.1 (inc m (t i)) ∈ K := fun i => ⟨t i, rfl, ⟨t' i, (e i).symm⟩, re i⟩
    set q : ℕ → ℂ := fun i => d.1 (inc m (t (Fin.ofNat (L + 1) i))) with hq
    have at_ : ∀ i (hi : i < L + 1), q i = d.1 (inc m (t ⟨i, hi⟩)) := fun i hi => by
      have : Fin.ofNat (L + 1) i = ⟨i, hi⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hi])
      simp only [hq, this]
    refine ⟨L, fun i => g (q i), fun i _ => ⟨q i, mem _, rfl⟩, fun i hi => ?_, ?_⟩
    · have s := step ⟨i, hi⟩
      have a1 : q i = d.1 (inc m (t (Fin.castSucc ⟨i, hi⟩))) := at_ i (by omega)
      have a2 : q (i + 1) = d.1 (inc m (t (Fin.succ ⟨i, hi⟩))) := at_ (i + 1) (by omega)
      have le := hη (q i) (mem _) (q (i + 1)) (mem _) (by rw [a1, a2]; exact s.trans hN'.le)
      exact lt_of_le_of_lt le (half_lt_self (by positivity))
    · have a1 : q 0 = d.1 (inc m (t 0)) := at_ 0 (by omega)
      have a2 : q L = d.1 (inc m (t (Fin.last L))) := at_ L (by omega)
      exact hδ (q 0) (mem _) (q L) (mem _) (by rw [a1, a2]; exact ends)
  choose L x xK xstep xends using chain
  have ends : ∀ N, (x N 0, x N (L N)) ∈ K' ×ˢ K' := fun N => ⟨xK N 0 (Nat.zero_le _), xK N _ le_rfl⟩
  obtain ⟨⟨P, R⟩, PR, φ, φm, lim⟩ := (K'c.prod K'c).tendsto_subseq ends
  have limP : Tendsto (fun N => x (φ N) 0) atTop (𝓝 P) := (continuous_fst.tendsto _).comp lim
  have limR : Tendsto (fun N => x (φ N) (L (φ N))) atTop (𝓝 R) := (continuous_snd.tendsto _).comp lim
  have PRne : P ≠ R := by
    have : δ ≤ dist P R := ge_of_tendsto (limP.dist limR) (Eventually.of_forall fun N => xends (φ N))
    exact dist_pos.1 (lt_of_lt_of_le δ0 this)
  have between : Ioo (min P R) (max P R) ⊆ K' := by
    intro c hc
    by_contra nc
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 K'c.isClosed.isOpen_compl c nc
    have far : ∀ s ∈ K', ρ ≤ dist s c := fun s hs => le_of_not_gt fun l => hρ l hs
    -- the two ends of a late chain lie on the two sides of `c`
    have sides : ∀ᶠ N in atTop, (x (φ N) 0 < c ∧ c < x (φ N) (L (φ N))) ∨
        (c < x (φ N) 0 ∧ x (φ N) (L (φ N)) < c) := by
      rcases lt_or_gt_of_ne PRne with l | l
      · rw [min_eq_left l.le, max_eq_right l.le] at hc
        filter_upwards [limP.eventually_lt_const hc.1, limR.eventually_const_lt hc.2] with N a1 a2
        exact Or.inl ⟨a1, a2⟩
      · rw [min_eq_right l.le, max_eq_left l.le] at hc
        filter_upwards [limP.eventually_const_lt hc.2, limR.eventually_lt_const hc.1] with N a1 a2
        exact Or.inr ⟨a1, a2⟩
    have fine : ∀ᶠ N in atTop, 1 / ((φ N : ℝ) + 1) < ρ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp φm.tendsto_atTop).eventually_lt_const ρ0
    obtain ⟨N, side, small⟩ := (sides.and fine).exists
    have jump : ∃ i < L (φ N), (x (φ N) i < c ∧ c ≤ x (φ N) (i + 1)) ∨ (c < x (φ N) i ∧ x (φ N) (i + 1) ≤ c) := by
      by_contra no
      push Not at no
      have keep : ∀ i ≤ L (φ N), (x (φ N) 0 < c → x (φ N) i < c) ∧ (c < x (φ N) 0 → c < x (φ N) i) := by
        intro i
        induction i with
        | zero => exact fun _ => ⟨id, id⟩
        | succ i ih =>
          intro hi
          obtain ⟨a1, a2⟩ := ih (by omega)
          have b := no i (by omega)
          exact ⟨fun h0 => b.1 (a1 h0), fun h0 => b.2 (a2 h0)⟩
      obtain ⟨a1, a2⟩ := keep _ le_rfl
      rcases side with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · exact absurd (a1 s1) (not_lt.2 s2.le)
      · exact absurd (a2 s1) (not_lt.2 s2.le)
    obtain ⟨i, hi, jmp⟩ := jump
    have f1 := far _ (xK (φ N) i hi.le)
    have f2 := far _ (xK (φ N) (i + 1) hi)
    have st := (xstep (φ N) i hi).trans small
    rw [Real.dist_eq] at f1 f2 st
    rcases jmp with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · rw [abs_of_neg (by linarith)] at f1
      rw [abs_of_nonneg (by linarith)] at f2
      rw [abs_of_nonpos (by linarith)] at st
      linarith
    · rw [abs_of_pos (by linarith)] at f1
      rw [abs_of_nonpos (by linarith)] at f2
      rw [abs_of_nonneg (by linarith)] at st
      linarith
  have lt : min P R < max P R := min_lt_max.2 PRne
  refine ⟨_, _, lt, fun s hs => inT s ?_⟩
  have := closure_minimal between K'c.isClosed
  rw [closure_Ioo lt.ne] at this
  exact this hs

end MoT.Pf.S19_N19_4bE
