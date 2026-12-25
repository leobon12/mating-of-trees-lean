import MoT.Num.N23_RootDef
import MoT.Num.N23_5_chaos
import MoT.Num.N23_5_constantPos
import MoT.Num.N23_5_constantWall
import MoT.Pf.S18_N7md
import MoT.Pf.S18_N7t
import MoT.S12NC
import MoT.S12G
import MoT.S13FA
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N11_2FinStaTube
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_1LiftMeas

/-! # 23.5: the content of the chord is a constant times its quantum length

The factor of proportionality `C(h, A)` does not change when a smooth function is added to the field, so it is a function of
the chord alone; and it is read from any short initial piece of the chord, so that function is constant. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Constant

open MoT.S03A1A MoT.S03A1B MoT.S03F1 MoT.S03A5 MoT.Sfc MoT.N23.Chaos MoT.N23.ConstantPos
open MoT.S03A12 (potL)

/-! ## Measurable families of measures -/

lemma sfinite_of_lt_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : α → Measure β)
    (hμ : Measurable μ) (hf : ∀ a, μ a univ < ⊤) : IsSFiniteKernel (⟨μ, hμ⟩ : Kernel α β) := by
  set κ : Kernel α β := ⟨μ, hμ⟩ with hκ
  have hm : Measurable fun a => ⌊(μ a univ).toReal⌋₊ :=
    Nat.measurable_floor.comp ((Measure.measurable_coe MeasurableSet.univ).comp hμ).ennreal_toReal
  have hE : ∀ n : ℕ, MeasurableSet {a | ⌊(μ a univ).toReal⌋₊ = n} := fun n => hm (measurableSet_singleton n)
  set η : ℕ → Kernel α β := fun n => Kernel.piecewise (hE n) κ 0 with hη
  have hfin : ∀ n, IsFiniteKernel (η n) := by
    intro n
    refine ⟨⟨((n + 1 : ℕ) : ℝ≥0∞), ENNReal.natCast_lt_top _, fun a => ?_⟩⟩
    rw [hη]
    simp only [Kernel.piecewise_apply']
    split_ifs with ha
    · have ha' : ⌊(μ a univ).toReal⌋₊ = n := ha
      show μ a univ ≤ _
      rw [← ENNReal.ofReal_toReal (hf a).ne, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (Nat.lt_floor_add_one (μ a univ).toReal).le
      rw [ha'] at this
      exact_mod_cast this
    · simp
  have e : κ = Kernel.sum η := by
    refine Kernel.ext fun a => Measure.ext fun s hs => ?_
    rw [Kernel.sum_apply' η a hs, tsum_eq_single ⌊(μ a univ).toReal⌋₊]
    · rw [hη]
      simp only [Kernel.piecewise_apply']
      rw [ite_eq_left (show a ∈ {b | ⌊(μ b univ).toReal⌋₊ = ⌊(μ a univ).toReal⌋₊} from rfl)]
    · intro n hn
      rw [hη]
      simp only [Kernel.piecewise_apply']
      rw [ite_eq_right (show a ∉ {b | ⌊(μ b univ).toReal⌋₊ = n} from fun h => hn h.symm)]
      simp
  rw [e]
  have : ∀ n, IsSFiniteKernel (η n) := fun n => by haveI := hfin n; infer_instance
  exact Kernel.isSFiniteKernel_sum (hκs := this)

lemma measurable_restrict' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : α → Measure β} (hμ : Measurable μ)
    {K : Set β} (hK : MeasurableSet K) : Measurable fun a => (μ a).restrict K :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter hK)).comp hμ

lemma sfinite_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : α → Measure β) (hμ : Measurable μ)
    (S : ℕ → Set β) (hS : ∀ n, MeasurableSet (S n)) (hf : ∀ a n, μ a (S n) < ⊤)
    (hr : Measurable fun a => (μ a).restrict (⋃ n, S n)) :
    IsSFiniteKernel (⟨fun a => (μ a).restrict (⋃ n, S n), hr⟩ : Kernel α β) := by
  have hD : ∀ n, MeasurableSet (disjointed S n) := fun n => MeasurableSet.disjointed hS n
  have hm : ∀ n, Measurable fun a => (μ a).restrict (disjointed S n) := fun n => measurable_restrict' hμ (hD n)
  have hk : ∀ n, IsSFiniteKernel (⟨_, hm n⟩ : Kernel α β) := fun n => sfinite_of_lt_top _ (hm n) fun a => by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (disjointed_subset S n)).trans_lt (hf a n)
  have e : (⟨fun a => (μ a).restrict (⋃ n, S n), hr⟩ : Kernel α β) = Kernel.sum fun n => (⟨_, hm n⟩ : Kernel α β) := by
    refine Kernel.ext fun a => ?_
    rw [Kernel.sum_apply]
    show (μ a).restrict (⋃ n, S n) = Measure.sum fun n => (μ a).restrict (disjointed S n)
    rw [← iUnion_disjointed, Measure.restrict_iUnion (disjoint_disjointed S) hD]
  rw [e]
  exact Kernel.isSFiniteKernel_sum (hκs := hk)

lemma map_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {p : α → β}
    (hp : Measurable p) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity fun x => g (p x)).map p = (μ.map p).withDensity g := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hp hs, withDensity_apply _ (hp hs), withDensity_apply _ hs, setLIntegral_map hs hg hp]

/-! ## Exhaustion of an open interval -/

def seg (b : ℝ) (n : ℕ) : Set ℝ := Icc (b / ((n : ℝ) + 2)) (b - b / ((n : ℝ) + 2))

lemma seg_sub {b : ℝ} (hb : 0 < b) (n : ℕ) : seg b n ⊆ Ioo 0 b := by
  intro x hx
  have hp : 0 < b / ((n : ℝ) + 2) := div_pos hb (by positivity)
  exact ⟨hp.trans_le hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

lemma iUnion_seg {b : ℝ} (hb : 0 < b) : ⋃ n, seg b n = Ioo 0 b := by
  refine subset_antisymm (iUnion_subset fun n => seg_sub hb n) fun x hx => ?_
  have hm : 0 < min x (b - x) / b := div_pos (lt_min hx.1 (sub_pos.2 hx.2)) hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  have h1 : b / ((n : ℝ) + 2) < min x (b - x) := by
    rw [lt_div_iff₀ hb, one_div_mul_eq_div] at hn
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)) hn
  have := lt_min_iff.1 h1
  exact mem_iUnion.2 ⟨n, this.1.le, by linarith [this.2]⟩

lemma eq_of_Icc {μ ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (hμ : μ (Ioo 0 b)ᶜ = 0) (hν : ν (Ioo 0 b)ᶜ = 0)
    (hfin : ∀ s t, 0 < s → s ≤ t → t < b → μ (Icc s t) ≠ ⊤)
    (h : ∀ s t, 0 < s → s ≤ t → t < b → μ (Icc s t) = ν (Icc s t)) : μ = ν := by
  have hr : ∀ n, μ.restrict (seg b n) = ν.restrict (seg b n) := fun n => by
    have hp : 0 < b / ((n : ℝ) + 2) := div_pos hb (by positivity)
    have h1 : b - b / ((n : ℝ) + 2) < b := by linarith
    have hf : IsFiniteMeasure (μ.restrict (seg b n)) := ⟨by
      rw [Measure.restrict_apply_univ, seg]
      rcases le_or_gt (b / ((n : ℝ) + 2)) (b - b / ((n : ℝ) + 2)) with hle | hlt
      · exact lt_top_iff_ne_top.2 (hfin _ _ hp hle h1)
      · rw [Icc_eq_empty (not_le.2 hlt)]; simp⟩
    refine Measure.ext_of_Icc _ _ fun x y _ => ?_
    rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, seg]
    simp only [Icc_inter_Icc]
    rcases le_or_gt (x ⊔ b / ((n : ℝ) + 2)) (y ⊓ (b - b / ((n : ℝ) + 2))) with hle | hlt
    · exact h _ _ (hp.trans_le le_sup_right) hle (lt_of_le_of_lt inf_le_right h1)
    · rw [Icc_eq_empty (not_le.2 hlt)]; simp
  have hu : μ.restrict (⋃ n, seg b n) = ν.restrict (⋃ n, seg b n) := Measure.restrict_iUnion_congr.2 hr
  rw [iUnion_seg hb] at hu
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ), Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν)] at hu

/-- A curve has at most one content measure. -/
lemma content_unique {d : ℝ} {A : Curve} {m m' : Measure ℝ} (h : IsContentMeasure d A m)
    (h' : IsContentMeasure d A m') : m = m' :=
  eq_of_Icc one_pos h.supp h'.supp (fun s t hs _ ht => h.finite s t hs ht)
    fun s t hs hst ht => tendsto_nhds_unique (h.content s t hs hst ht) (h'.content s t hs hst ht)

lemma lintegral_initial (w : Measure ℝ) {τ : ℝ} (hτ : τ ≤ 1) (F : ℝ → ℝ≥0∞) (hF : ∀ t ∈ Ioo (0 : ℝ) 1, τ ≤ t → F t = 0) :
    ∫⁻ t, F t ∂w.restrict (Ioo 0 1) = ∫⁻ t, F t ∂w.restrict (Ioo 0 τ) := by
  calc ∫⁻ t in Ioo 0 1, F t ∂w = ∫⁻ t in Ioo 0 1, (Ioo 0 τ).indicator F t ∂w :=
        setLIntegral_congr_fun measurableSet_Ioo (fun t ht => by
          by_cases h : t ∈ Ioo 0 τ
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]
            exact hF t ht (not_lt.1 fun hlt => h ⟨ht.1, hlt⟩))
    _ = ∫⁻ t in Ioo 0 τ, F t ∂w := by
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo_right hτ)]

/-! ## Test bumps: countably many discs with rational data -/

def cen (k : ℚ × ℚ × ℕ) : ℂ := ((k.1 : ℝ) : ℂ) + ((k.2.1 : ℝ) : ℂ) * Complex.I
def radi (k : ℚ × ℚ × ℕ) : ℝ := ((k.2.2 : ℝ) + 1)⁻¹
def bump (k : ℚ × ℚ × ℕ) (w : ℂ) : ℝ := max 0 (radi k - ‖w - cen k‖)
def disc (k : ℚ × ℚ × ℕ) : Set ℂ := Metric.closedBall (cen k) (radi k)
abbrev Idx := {k : ℚ × ℚ × ℕ // disc k ⊆ IGBlueprint.H}

lemma radi_pos (k : ℚ × ℚ × ℕ) : 0 < radi k := by unfold radi; positivity

lemma radi_le (k : ℚ × ℚ × ℕ) : radi k ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k.2.2])

lemma bump_cont (k : ℚ × ℚ × ℕ) : Continuous (bump k) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)

lemma bump_nonneg (k : ℚ × ℚ × ℕ) (w : ℂ) : 0 ≤ bump k w := le_max_left _ _

lemma bump_le (k : ℚ × ℚ × ℕ) (w : ℂ) : bump k w ≤ 1 :=
  max_le zero_le_one (by linarith [radi_le k, norm_nonneg (w - cen k)])

lemma bump_zero (k : ℚ × ℚ × ℕ) (w : ℂ) (hw : w ∉ disc k) : bump k w = 0 := by
  rw [disc, Metric.mem_closedBall, dist_eq_norm, not_le] at hw
  exact max_eq_left (by linarith)

lemma bump_support (k : ℚ × ℚ × ℕ) : Function.support (bump k) = Metric.ball (cen k) (radi k) := by
  ext w
  rw [Function.mem_support, Metric.mem_ball, dist_eq_norm, bump]
  constructor
  · intro h
    by_contra h'
    exact h (max_eq_left (by linarith [not_lt.1 h']))
  · intro h
    exact (lt_max_of_lt_right (sub_pos.2 h)).ne'

lemma bump_integrable {μ : Measure ℂ} (k : ℚ × ℚ × ℕ) (h : μ (disc k) < ⊤) : Integrable (bump k) μ := by
  have : IntegrableOn (bump k) (disc k) μ :=
    Measure.integrableOn_of_bounded (M := 1) h.ne (bump_cont k).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (bump_nonneg k w)]; exact bump_le k w)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
  intro w hw
  by_contra h'
  exact hw (bump_zero k w h')

lemma bump_lintegral {μ : Measure ℂ} (k : ℚ × ℚ × ℕ) (h : μ (disc k) < ⊤) :
    ENNReal.ofReal (∫ w, bump k w ∂μ) = ∫⁻ w, ENNReal.ofReal (bump k w) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (bump_integrable k h) (Eventually.of_forall (bump_nonneg k))

lemma bump_le_measure (μ : Measure ℂ) (k : ℚ × ℚ × ℕ) : ∫⁻ w, ENNReal.ofReal (bump k w) ∂μ ≤ μ (disc k) := by
  have hm : MeasurableSet (disc k) := Metric.isClosed_closedBall.measurableSet
  refine le_of_le_of_eq ?_ (lintegral_indicator_one (μ := μ) hm)
  refine lintegral_mono fun w => ?_
  by_cases h : w ∈ disc k
  · rw [indicator_of_mem h]; exact ENNReal.ofReal_le_one.2 (bump_le k w)
  · rw [bump_zero k w h]; simp

lemma bump_res (μ : Measure ℂ) (k : ℚ × ℚ × ℕ) :
    ∫⁻ w, ENNReal.ofReal (bump k w) ∂μ.restrict (disc k) = ∫⁻ w, ENNReal.ofReal (bump k w) ∂μ := by
  refine setLIntegral_eq_of_support_subset fun w hw => ?_
  by_contra h'
  exact hw (by simp [bump_zero k w h'])

lemma isOpen_H' : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im

lemma exists_bump {μ : Measure ℂ} {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ IGBlueprint.H) (hμ : μ O ≠ 0) :
    ∃ k : Idx, disc k.1 ⊆ O ∧ μ (Metric.ball (cen k.1) (radi k.1)) ≠ 0 := by
  have hcov : O ⊆ ⋃ k : {k : Idx // disc k.1 ⊆ O}, Metric.ball (cen k.1.1) (radi k.1.1) := by
    intro w hw
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO w hw
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
    set s : ℝ := ((r : ℝ) + 1)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hsε : s < ε / 4 := by rwa [hs, inv_eq_one_div]
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show w.re - s / 4 < w.re + s / 4 by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w.im - s / 4 < w.im + s / 4 by linarith)
    set k : ℚ × ℚ × ℕ := (p, q, r) with hk
    have hrad : radi k = s := rfl
    have hd : ‖w - cen k‖ < s := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |(w - cen k).re| < s / 2 := by
        have : (w - cen k).re = w.re - p := by simp [cen, hk]
        rw [this, abs_lt]; constructor <;> linarith
      have h2 : |(w - cen k).im| < s / 2 := by
        have : (w - cen k).im = w.im - q := by simp [cen, hk]
        rw [this, abs_lt]; constructor <;> linarith
      linarith
    have hsub : disc k ⊆ O := by
      intro y hy
      refine hball ?_
      rw [Metric.mem_ball]
      rw [disc, Metric.mem_closedBall, hrad] at hy
      have : dist (cen k) w < s := by rwa [dist_comm, dist_eq_norm]
      linarith [dist_triangle y (cen k) w]
    refine mem_iUnion.2 ⟨⟨⟨k, hsub.trans hOH⟩, hsub⟩, ?_⟩
    show w ∈ Metric.ball (cen k) (radi k)
    rw [Metric.mem_ball, dist_eq_norm, hrad]; exact hd
  by_contra h
  push Not at h
  exact hμ (measure_mono_null hcov (measure_iUnion_null fun k => h k.1 k.2))

lemma bump_pos {μ : Measure ℂ} (k : ℚ × ℚ × ℕ) (h : μ (disc k) < ⊤) (hb : μ (Metric.ball (cen k) (radi k)) ≠ 0) :
    0 < ∫ w, bump k w ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun w => bump_nonneg k w) (bump_integrable k h), bump_support]
  exact pos_iff_ne_zero.2 hb

/-! ## The chord -/

structure Chd (a : Curve) : Prop where
  simple : a.Simple
  start : a.start = pt 0
  finish : a.finish = pole
  inH : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ IGBlueprint.H, a.run t = pt z

lemma ae_chd (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, Chd A := by
  have hk := MoT.S13F.flowing_sq hγ
  filter_upwards [(MoT.S12G.chord_geometry hk (by norm_num : (-2 : ℝ) < 0) (by norm_num : (-2 : ℝ) < 0)).1] with c hc
  have hav : ∀ s : Side, avoid (γ ^ 2) ≤ s.select (0 : ℝ) 0 := by
    intro s
    have h4 : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
    have : avoid (γ ^ 2) ≤ 0 := by unfold avoid; linarith
    cases s <;> simpa [Side.select] using this
  have h0 : c.start = pt 0 := hc.chord.1
  have h1 : c.finish = pole := hc.chord.2.1
  refine ⟨hc.simple, h0, h1, fun t ht => ?_⟩
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hmem : c.run t ∈ c.trace := ⟨t, htI, rfl⟩
  have hne1 : c.run t ≠ pole := fun h => by
    have := hc.simple htI (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩) (h.trans h1.symm)
    exact ht.2.ne this
  have hne0 : c.run t ≠ pt 0 := fun h => by
    have := hc.simple htI (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) (h.trans h0.symm)
    exact ht.1.ne' this
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne1
  have hz' : c.run t = pt z := hz.symm
  have hcl : z ∈ closure IGBlueprint.H := by
    have h2 : pt z ∈ closure (pt '' IGBlueprint.H) := hz' ▸ hc.chord.2.2 hmem
    have e : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e.closure_eq_preimage_closure_image]
    exact h2
  have him : 0 ≤ z.im := by
    have hsub : closure IGBlueprint.H ⊆ {w : ℂ | 0 ≤ w.im} :=
      closure_minimal (fun w (hw : 0 < w.im) => show 0 ≤ w.im from hw.le) (isClosed_le continuous_const Complex.continuous_im)
    exact hsub hcl
  refine ⟨z, ?_, hz'⟩
  rcases him.lt_or_eq with h | h
  · exact h
  exfalso
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
  have hx : z.re ≠ 0 := fun hx => hne0 (by rw [hz', hzr, hx]; rfl)
  have key : ∀ s : Side, z.re ∈ s.ray → False := fun s hs =>
    Set.disjoint_left.1 (hc.one s (hav s)).1 hmem ⟨z.re, hs, by rw [hz']; exact congrArg pt hzr.symm⟩
  rcases hx.lt_or_gt with h' | h'
  · exact key .left (show 0 < Side.sign .left * z.re by simp [Side.sign, h'])
  · exact key .right (show 0 < Side.sign .right * z.re by simp [Side.sign, h'])

lemma Chd.pt_point {a : Curve} (h : Chd a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    a.run t = pt (point a t) ∧ point a t ∈ IGBlueprint.H := by
  obtain ⟨z, hz, e⟩ := h.inH t ht
  have : point a t = z := by
    show value (a.run t) = z
    rw [e]; rfl
  rw [this]; exact ⟨e, hz⟩

lemma continuous_run' (a : Curve) : Continuous a.run := IGBlueprint.Lib.N17_2Window.continuous_run a

lemma measurable_point (a : Curve) : Measurable (point a) :=
  have : BorelSpace Sph := ⟨rfl⟩
  IGBlueprint.Lib.N1_1.measurable_value.comp (continuous_run' a).measurable

lemma measurable_point₂ : Measurable fun p : Curve × ℝ => point p.1 p.2 :=
  have : BorelSpace Sph := ⟨rfl⟩
  IGBlueprint.Lib.N1_1.measurable_value.comp MoT.Pf.S18_N7t.measurable_run₂

lemma Chd.continuousOn_point {a : Curve} (h : Chd a) : ContinuousOn (point a) (Ioo 0 1) := by
  have e : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  exact e.isInducing.continuousOn_iff.2 ((continuous_run' a).continuousOn.congr fun t ht => (h.pt_point ht).1.symm)

/-! ## One realization -/

/-- What is used of one realization `(h, a)` with content measure `μ` and image `ρ`. -/
structure Gd (γ : ℝ) (h : PlaneField) (a : Curve) (μ : Measure ℝ) (ρ : Measure ℂ) : Prop where
  chd : Chd a
  content : IsContentMeasure (dim γ) a μ
  image : ρ = μ.map (point a)
  energy : HasFiniteEnergy ρ 1
  common : Sfc.IsCommonLength γ h a (wallLen γ h a)
  edge : MoT.Pf.S18_N4.Edge γ h a

/-- The chaos of `ρ` under every continuous addition, proportional to the quantum length. -/
def Dat (γ : ℝ) (h : PlaneField) (a : Curve) (ρ : Measure ℂ) : Prop :=
  ∃ M0 : Measure ℂ, ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
    (∀ φ : ℂ → ℝ, Continuous φ → QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (h + regular ⊤ φ) ρ)
      (M0.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z)))) ∧
    M0 = C • ((wallLen γ h a).restrict (Ioo 0 1)).map (point a) ∧
    (∀ ν : Measure ℝ, Sfc.IsCommonLength γ h a ν → ∀ φ : ℂ → ℝ, Continuous φ →
      Sfc.IsCommonLength γ (h + regular ⊤ φ) a
        (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point a t)))))

/-- Where the chaos is `C` times the image of the length `w`, the ratios over the bumps near `0` have supremum `C`. -/
lemma sup_ratio {γ : ℝ} {h : PlaneField} {a : Curve} {μ w : Measure ℝ} {ρ M : Measure ℂ} {C : ℝ≥0∞}
    {lam nn : Idx → ℝ≥0∞} (hchd : Chd a) (hμ : IsContentMeasure (dim γ) a μ) (hρ : ρ = μ.map (point a))
    (hρfin : ∀ k : Idx, ρ (disc k.1) < ⊤)
    (hlam : ∀ k : Idx, lam k = liminf (fun j => ENNReal.ofReal (∫ z, bump k.1 z ∂chaosSeq γ h ρ j)) atTop)
    (hnn : ∀ k : Idx, nn k = ∫⁻ t, ENNReal.ofReal (bump k.1 (point a t)) ∂w.restrict (Ioo 0 1))
    (hpos : ∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ → lam k ≠ 0)
    (hM : QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ h ρ) M) (hC0 : C ≠ 0)
    (e : M = C • (w.restrict (Ioo 0 1)).map (point a)) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    (⨆ k : {k : Idx // disc k.1 ⊆ U}, lam k.1 / nn k.1) = C := by
  have hmp := measurable_point a
  have hlim : ∀ k : Idx, Tendsto (fun j => ∫ z, bump k.1 z ∂chaosSeq γ h ρ j) atTop (𝓝 (∫ z, bump k.1 z ∂M)) := by
    intro k
    refine hM.2.2 (bump k.1) (bump_cont _) (HasCompactSupport.intro (isCompact_closedBall (cen k.1) (radi k.1))
      (fun z hz => bump_zero _ z hz)) ?_
    refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans k.2
    by_contra h'
    exact hz (bump_zero _ z h')
  have hMfin : ∀ k : Idx, M (disc k.1) < ⊤ := fun k => hM.2.1 _ (isCompact_closedBall _ _) k.2
  have hlamM : ∀ k : Idx, lam k = ∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂M := fun k => by
    rw [hlam, (ENNReal.tendsto_ofReal (hlim k)).liminf_eq, bump_lintegral k.1 (hMfin k)]
  have hlam' : ∀ k : Idx, lam k = C * nn k := fun k => by
    have hg : Measurable fun z => ENNReal.ofReal (bump k.1 z) := (bump_cont _).measurable.ennreal_ofReal
    rw [hlamM k, e, lintegral_smul_measure, lintegral_map hg hmp, hnn, smul_eq_mul]
  have hnnt : ∀ k : Idx, nn k ≠ ⊤ := fun k ht => by
    have h1 : lam k < ⊤ := (hlamM k ▸ bump_le_measure M k.1).trans_lt (hMfin k)
    rw [hlam' k, ht, ENNReal.mul_top hC0] at h1
    exact lt_irrefl _ h1
  refine le_antisymm (iSup_le fun k => ?_) ?_
  · rw [hlam']; exact ENNReal.div_le_of_le_mul le_rfl
  have hO : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hU
  have hrun0 : a.run 0 ∈ pt '' U := ⟨0, h0, hchd.start.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage (continuous_run' a)) 0 hrun0
  have hs : 0 < min ε 1 / 4 := by have := lt_min hε one_pos; positivity
  have hst : min ε 1 / 4 < min ε 1 / 2 := by have := lt_min hε one_pos; linarith
  have ht1 : min ε 1 / 2 < 1 := by have := min_le_right ε 1; linarith
  have hρO : ρ (IGBlueprint.H ∩ U) ≠ 0 := by
    rw [hρ, Measure.map_apply hmp (isOpen_H'.inter hU).measurableSet]
    refine (lt_of_lt_of_le (hμ.full _ _ hs hst ht1) (measure_mono fun v hv => ?_)).ne'
    have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans_le hv.1, lt_of_le_of_lt hv.2 ht1⟩
    have hvε : v ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hv01.1]
      have := min_le_left ε 1
      linarith [hv.2]
    obtain ⟨z, hz, ez⟩ := hball hvε
    have hp := hchd.pt_point hv01
    have : z = point a v := OnePoint.coe_injective (ez.trans hp.1)
    exact ⟨hp.2, this ▸ hz⟩
  obtain ⟨k, hkU, hk⟩ := exists_bump (isOpen_H'.inter hU) inter_subset_left hρO
  have hkU' : disc k.1 ⊆ U := hkU.trans inter_subset_right
  have hlam0 := hpos k (bump_pos k.1 (hρfin k) hk)
  have hnn0 : nn k ≠ 0 := fun h0' => hlam0 (by rw [hlam', h0', mul_zero])
  refine le_trans ?_ (le_iSup (fun k : {k : Idx // disc k.1 ⊆ U} => lam k.1 / nn k.1) ⟨k, hkU'⟩)
  show C ≤ lam k / nn k
  rw [hlam']; exact (ENNReal.mul_div_cancel_right hnn0 (hnnt k)).ge

/-- The quantum length is finite on compact intervals of interior times, where the chaos is a multiple of its image. -/
lemma wall_finite {a : Curve} {w : Measure ℝ} {M : Measure ℂ} {C : ℝ≥0∞} (hchd : Chd a) (hC0 : C ≠ 0)
    (hfin : ∀ K, IsCompact K → K ⊆ IGBlueprint.H → M K < ⊤)
    (e : M = C • (w.restrict (Ioo 0 1)).map (point a)) (n : ℕ) : w (seg 1 n) < ⊤ := by
  have hmp := measurable_point a
  have hK' : IsCompact (point a '' seg 1 n) :=
    (show IsCompact (seg 1 n) from isCompact_Icc).image_of_continuousOn (hchd.continuousOn_point.mono (seg_sub one_pos n))
  have hK'H : point a '' seg 1 n ⊆ IGBlueprint.H := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hchd.pt_point (seg_sub one_pos n ht)).2
  have h1 : w (seg 1 n) ≤ (w.restrict (Ioo 0 1)).map (point a) (point a '' seg 1 n) := by
    rw [Measure.map_apply hmp hK'.measurableSet, Measure.restrict_apply (hmp hK'.measurableSet)]
    exact measure_mono fun t ht => ⟨⟨t, ht, rfl⟩, seg_sub one_pos n ht⟩
  have h2 : C * (w.restrict (Ioo 0 1)).map (point a) (point a '' seg 1 n) < ⊤ := by
    have := hfin _ hK' hK'H
    rwa [e] at this
  refine h1.trans_lt (lt_top_iff_ne_top.2 fun ht => ?_)
  rw [ht, ENNReal.mul_top hC0] at h2
  exact lt_irrefl _ h2

/-- Two good curves with the same initial part have the same restrictions near the start. -/
lemma same_start {d : ℝ} {a a' : Curve} {μ μ' : Measure ℝ} (h : IsContentMeasure d a μ) (h' : IsContentMeasure d a' μ')
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκτ : κ * τ ≤ 1)
    (her : ∀ v ∈ Icc (0 : ℝ) τ, a.run v = a'.run (κ * v)) :
    (μ.restrict (Ioo 0 τ)).map (fun v => κ * v) = μ'.restrict (Ioo 0 (κ * τ)) := by
  have hmk : Measurable fun v : ℝ => κ * v := measurable_const_mul κ
  have hIcc : ∀ s t, 0 < s → s ≤ t → t < κ * τ →
      (μ.restrict (Ioo 0 τ)).map (fun v => κ * v) (Icc s t) = μ (Icc (s / κ) (t / κ)) ∧
        0 < s / κ ∧ s / κ ≤ t / κ ∧ t / κ < τ := by
    intro s t hs hst ht
    have h1 : 0 < s / κ := div_pos hs hκ
    have h2 : s / κ ≤ t / κ := div_le_div_of_nonneg_right hst hκ.le
    have h3 : t / κ < τ := by rw [div_lt_iff₀ hκ]; linarith
    refine ⟨?_, h1, h2, h3⟩
    have hpre : (fun v => κ * v) ⁻¹' Icc s t = Icc (s / κ) (t / κ) := by
      ext v
      simp only [mem_preimage, mem_Icc, div_le_iff₀ hκ, le_div_iff₀ hκ, mul_comm v κ]
    rw [Measure.map_apply hmk measurableSet_Icc, hpre, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 (show Icc (s / κ) (t / κ) ⊆ Ioo 0 τ from fun v hv => ⟨h1.trans_le hv.1, lt_of_le_of_lt hv.2 h3⟩)]
  refine eq_of_Icc (mul_pos hκ hτ) ?_ ?_ ?_ ?_
  · rw [Measure.map_apply hmk measurableSet_Ioo.compl, Measure.restrict_apply (hmk measurableSet_Ioo.compl)]
    have : (fun v => κ * v) ⁻¹' (Ioo 0 (κ * τ))ᶜ ∩ Ioo 0 τ = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => hv.1 ⟨mul_pos hκ hv.2.1, mul_lt_mul_of_pos_left hv.2.2 hκ⟩
    rw [this, measure_empty]
  · rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  · intro s t hs hst ht
    obtain ⟨e, h1, -, h3⟩ := hIcc s t hs hst ht
    rw [e]; exact h.finite _ _ h1 (h3.trans_le hτ1)
  · intro s t hs hst ht
    obtain ⟨e, h1, h2, h3⟩ := hIcc s t hs hst ht
    rw [e, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 (show Icc s t ⊆ Ioo 0 (κ * τ) from fun v hv => ⟨hs.trans_le hv.1, lt_of_le_of_lt hv.2 ht⟩)]
    have harc : arc a (s / κ) (t / κ) = arc a' s t := by
      unfold arc
      congr 1
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨κ * v, ⟨?_, ?_⟩, (her v ⟨h1.le.trans hv.1, hv.2.trans h3.le⟩).symm⟩
        · have := (div_le_iff₀ hκ).1 hv.1; linarith
        · have := (le_div_iff₀ hκ).1 hv.2; linarith
      · rintro ⟨u, hu, rfl⟩
        have hv : u / κ ∈ Icc (s / κ) (t / κ) :=
          ⟨div_le_div_of_nonneg_right hu.1 hκ.le, div_le_div_of_nonneg_right hu.2 hκ.le⟩
        refine ⟨u / κ, hv, ?_⟩
        rw [her _ ⟨h1.le.trans hv.1, hv.2.trans h3.le⟩, mul_div_cancel₀ u hκ.ne']
    have c1 := h.content _ _ h1 h2 (h3.trans_le hτ1)
    have c2 := h'.content _ _ hs hst (ht.trans_le hκτ)
    rw [harc] at c1
    exact tendsto_nhds_unique c1 c2

end MoT.N23.Constant

namespace MoT.N23.Piece

open MoT.S03A1A MoT.S03A1B MoT.S03F1 MoT.S03A5 MoT.Sfc MoT.N23.Chaos MoT.N23.ConstantPos MoT.N23.Constant
open MoT.S03A12 (potL)

/-- **23.5, the constant.** -/
theorem n23_5_constant (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hen : ∀ m : Curve → Measure ℝ, IsChordContent γ m →
      ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ p : ℝ, 0 < p → p < dim γ → HasFiniteEnergy ((m A).map (point A)) p)
    (hweyl : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ᵐ x ∂P, ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν → ∀ φ : ℂ → ℝ, Continuous φ →
        Sfc.IsCommonLength γ (g x + regular ⊤ φ) (A x)
          (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point (A x) t)))))
    (hlen : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ᵐ x ∂P, ∃ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν)
    (hprop : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ m : Curve → Measure ℝ, IsChordContent γ m → type_of% @content_change_of_chart →
      ∀ᵐ x ∂P, ∀ M : Measure ℂ,
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
        ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
          ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x)))
    (hmi : ∀ m : Curve → Measure ℝ, Measurable m → (∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) a (m a)) →
      ∃ ρ : Curve → Measure ℂ, Measurable ρ ∧ ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ρ a = (m a).map (point a))
    (hedge : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ᵐ x ∂P, MoT.Pf.S18_N4.Edge γ (g x) (A x)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ m : Curve → Measure ℝ, IsChordContent γ m → type_of% @content_change_of_chart →
      ∀ᵐ x ∂P, ∀ M : Measure ℂ,
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
        ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
        (∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x))) →
        M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  by_cases hex : type_of% @content_change_of_chart ∧ ∃ m₀ : Curve → Measure ℝ, IsChordContent γ m₀
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro Ω _ P _ g A _ _ _ m hm hch
    exact absurd ⟨hch, m, hm⟩ hex
  obtain ⟨hch, m₀, hm₀⟩ := hex
  haveI hμc : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) :=
    MoT.S12N.prob_adj (MoT.S13F.flowing_sq hγ) (by norm_num) (by norm_num)
  have hg : HasLawOn (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) Prod.fst planeGFF :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hA : HasLawOn (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) Prod.snd (adjLaw (γ ^ 2) 0 0) :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hi : IndepFun Prod.fst Prod.snd (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2 (by
      rw [hg.2, hA.2]; exact Measure.map_id)
  have hsnd : ∀ {Q : Curve → Prop}, (∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, Q a) →
      ∀ᵐ x ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), Q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  have hdim : (1 : ℝ) < dim γ := by
    unfold dim
    have := mul_pos hγ.1 hγ.1
    nlinarith
  have hsmall : γ ^ 2 / 4 < 1 := by nlinarith [hγ.1, hγ.2]
  have hchd := ae_chd γ hγ
  have henergy : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, HasFiniteEnergy ((m₀ a).map (point a)) 1 := by
    filter_upwards [hen m₀ hm₀] with a ha
    exact ha 1 one_pos hdim
  obtain ⟨ρ', hρ'm, hρ'⟩ := hmi m₀ hm₀.1 hm₀.2.1
  have henergy' : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, HasFiniteEnergy (ρ' a) 1 := by
    filter_upwards [henergy, hρ'] with a h1 h2
    rw [h2]; exact h1
  -- the representation of the chaos over each disc
  have hR : ∀ k : Idx, ∃ Y m s₀ C, Rep γ (disc k.1) Y m s₀ C := fun k => rep γ hγ _ (isCompact_closedBall _ _)
  choose Y mm s₀ CC hR using hR
  have hdm : ∀ k : Idx, MeasurableSet (disc k.1) := fun k => Metric.isClosed_closedBall.measurableSet
  have hρkm : ∀ k : Idx, Measurable fun a => if ρ' a (disc k.1) < ⊤ then (ρ' a).restrict (disc k.1) else 0 := fun k =>
    Measurable.ite (measurableSet_lt ((Measure.measurable_coe (hdm k)).comp hρ'm) measurable_const)
      (measurable_restrict' hρ'm (hdm k)) measurable_const
  set κ : Idx → Kernel Curve ℂ := fun k => ⟨_, hρkm k⟩ with hκdef
  have hκs : ∀ k, IsSFiniteKernel (κ k) := fun k => sfinite_of_lt_top _ (hρkm k) fun a => by
    split_ifs with h
    · rw [Measure.restrict_apply_univ]; exact h
    · simp
  have hκeq : ∀ (k : Idx) (a : Curve), ρ' a (disc k.1) < ⊤ → κ k a = (ρ' a).restrict (disc k.1) := fun k a h => by
    show (if ρ' a (disc k.1) < ⊤ then (ρ' a).restrict (disc k.1) else 0) = _
    rw [ite_eq_left h]
  set lam : Idx → PlaneField × Curve → ℝ≥0∞ := fun k x => liminf (fun j => ENNReal.ofReal
    (∫⁻ z, ENNReal.ofReal (bump k.1 z) * Chaos.al (Y k) (mm k) j x.1 z ∂κ k x.2).toReal) atTop with hlamdef
  have hlamm : ∀ k, Measurable (lam k) := by
    intro k
    have : ∀ j, Measurable fun x : PlaneField × Curve =>
        ∫⁻ z, ENNReal.ofReal (bump k.1 z) * Chaos.al (Y k) (mm k) j x.1 z ∂κ k x.2 := by
      intro j
      haveI := hκs k
      have hu : Measurable (Function.uncurry fun (x : PlaneField × Curve) (z : ℂ) =>
          ENNReal.ofReal (bump k.1 z) * Chaos.al (Y k) (mm k) j x.1 z) :=
        (((bump_cont k.1).measurable.comp measurable_snd).ennreal_ofReal).mul
          ((meas_al (hR k) j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact Measurable.lintegral_kernel_prod_right (κ := (κ k).comap Prod.snd measurable_snd) hu
    exact Measurable.liminf fun j => (this j).ennreal_toReal.ennreal_ofReal
  have hlameq : ∀ (k : Idx) (h : PlaneField) (a : Curve), ρ' a (disc k.1) < ⊤ →
      lam k (h, a) = liminf (fun j => ENNReal.ofReal (∫ z, bump k.1 z ∂chaosSeq γ h (ρ' a) j)) atTop := by
    intro k h a hfin
    refine liminf_congr ?_
    filter_upwards [chaos_integral (hR k) (ρ' a) (isCompact_closedBall _ _) k.2 (bump k.1) (bump_cont k.1).measurable
      (bump_nonneg k.1) (fun z => bump_zero k.1 z)] with j hj
    rw [hj h, hκeq k a hfin]
  -- the quantum length as a measurable function
  have hW : AEMeasurable (fun x : PlaneField × Curve => wallLen γ x.1 x.2) (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) := by
    refine MoT.Pf.S18_N7m.aemeasurable_wallLen _ hγ (H := fun x : PlaneField × Curve => x.1) measurable_fst
      (A := fun x : PlaneField × Curve => x.2) measurable_snd ?_
    filter_upwards [hlen _ _ Prod.fst Prod.snd hg hA hi, hsnd hchd] with x h1 h2
    exact ⟨h2.finish, h1⟩
  set W := hW.mk _ with hWdef
  have hWm : Measurable W := hW.measurable_mk
  set GW : Set (PlaneField × Curve) := {x | ∀ n, W x (seg 1 n) < ⊤} with hGW
  have hGWm : MeasurableSet GW := by
    rw [hGW, setOf_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt ((Measure.measurable_coe (show MeasurableSet (seg 1 n) from measurableSet_Icc)).comp hWm)
        measurable_const
  set μW : PlaneField × Curve → Measure ℝ := fun x => if x ∈ GW then W x else 0 with hμWdef
  have hμW : Measurable μW := Measurable.ite hGWm hWm measurable_const
  have hμWfin : ∀ x n, μW x (seg 1 n) < ⊤ := by
    intro x n
    simp only [hμWdef]
    split_ifs with h
    · exact h n
    · simp
  have hr : Measurable fun x => (μW x).restrict (⋃ n, seg 1 n) :=
    measurable_restrict' hμW (MeasurableSet.iUnion fun n => show MeasurableSet (seg 1 n) from measurableSet_Icc)
  set κW : Kernel (PlaneField × Curve) ℝ := ⟨_, hr⟩ with hκW
  haveI : IsSFiniteKernel κW :=
    sfinite_restrict μW hμW (seg 1) (fun n => show MeasurableSet (seg 1 n) from measurableSet_Icc) hμWfin hr
  set nn : Idx → PlaneField × Curve → ℝ≥0∞ := fun k x => ∫⁻ t, ENNReal.ofReal (bump k.1 (point x.2 t)) ∂κW x with hnndef
  have hnnm : ∀ k, Measurable (nn k) := by
    intro k
    have hu : Measurable (Function.uncurry fun (x : PlaneField × Curve) (t : ℝ) =>
        ENNReal.ofReal (bump k.1 (point x.2 t))) :=
      ((bump_cont k.1).measurable.comp
        (measurable_point₂.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
    exact Measurable.lintegral_kernel_prod_right (κ := κW) hu
  set R : Set ℂ → PlaneField × Curve → ℝ≥0∞ := fun U x => ⨆ k : {k : Idx // disc k.1 ⊆ U}, lam k.1 x / nn k.1 x
    with hRdef
  have hRm : ∀ U, Measurable (R U) := fun U => Measurable.iSup fun k => (hlamm k.1).div (hnnm k.1)
  -- the value of the ratio at one realization
  have hcore : ∀ (h : PlaneField) (a : Curve), Gd γ h a (m₀ a) (ρ' a) → W (h, a) = wallLen γ h a →
      (∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ' a → lam k (h, a) ≠ 0) → ∀ (M : Measure ℂ) (C : ℝ≥0∞),
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ h (ρ' a)) M → C ≠ 0 →
      M = C • ((wallLen γ h a).restrict (Ioo 0 1)).map (point a) → ∀ U : Set ℂ, IsOpen U → (0 : ℂ) ∈ U →
      R U (h, a) = C := by
    intro h a hgd hWa hpos M C hM hC0 e U hU h0
    have hmem : (h, a) ∈ GW := fun n => by
      rw [hWa]; exact wall_finite hgd.chd hC0 hM.2.1 e n
    have hκW' : κW (h, a) = (wallLen γ h a).restrict (Ioo 0 1) := by
      show (if (h, a) ∈ GW then W (h, a) else 0).restrict (⋃ n, seg 1 n) = _
      rw [ite_eq_left hmem, hWa, iUnion_seg one_pos]
    have hfin : ∀ k : Idx, ρ' a (disc k.1) < ⊤ := fun k =>
      fin_of_energy (ρ' a) 1 one_pos hgd.energy (disc k.1) (isCompact_closedBall _ _) k.2
    exact sup_ratio (lam := fun k => lam k (h, a)) (nn := fun k => nn k (h, a)) hgd.chd hgd.content hgd.image hfin
      (fun k => hlameq k h a (hfin k)) (fun k => by simp only [hnndef, hκW']) hpos hM hC0 e hU h0
  -- almost every realization is good
  have hpos : ∀ᵐ x ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∀ k : Idx,
      (∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k x.2) ≠ 0 → lam k x ≠ 0 := by
    rw [ae_all_iff]
    intro k
    haveI := hκs k
    have hms : MeasurableSet {x : PlaneField × Curve |
        (∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k x.2) ≠ 0 → lam k x ≠ 0} := by
      have h1 : Measurable fun x : PlaneField × Curve => ∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k x.2 :=
        ((bump_cont k.1).measurable.ennreal_ofReal.lintegral_kernel (κ := κ k)).comp measurable_snd
      have e : {x : PlaneField × Curve | (∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k x.2) ≠ 0 → lam k x ≠ 0}
          = {x | (∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k x.2) = 0} ∪ {x | lam k x = 0}ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or, not_not]
      rw [e]
      exact (h1 (measurableSet_singleton 0)).union ((hlamm k) (measurableSet_singleton 0)).compl
    rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
    filter_upwards [henergy'] with a hE
    by_cases h0 : (∫⁻ z, ENNReal.ofReal (bump k.1 z) ∂κ k a) = 0
    · exact Eventually.of_forall fun h h' => absurd h0 h'
    have hfin : ρ' a (disc k.1) < ⊤ := fin_of_energy (ρ' a) 1 one_pos hE (disc k.1) (isCompact_closedBall _ _) k.2
    have hb : 0 < ∫ z, bump k.1 z ∂ρ' a := by
      rw [hκeq k a hfin, bump_res, ← bump_lintegral k.1 hfin] at h0
      exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0)
    filter_upwards [pos_chaos γ hγ (ρ' a) 1 hsmall hE (disc k.1) (isCompact_closedBall _ _) k.2 (bump k.1)
      (bump_cont _) (bump_nonneg _) (fun z => bump_zero _ z) 1 (fun z => by simpa using bump_le k.1 z) hb] with h hl
    intro _
    obtain ⟨l, hl0, ht⟩ := hl
    rw [hlameq k h a hfin, (ENNReal.tendsto_ofReal ht).liminf_eq]
    exact (ENNReal.ofReal_pos.2 hl0).ne'
  have hall : ∀ᵐ x ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), Gd γ x.1 x.2 (m₀ x.2) (ρ' x.2) ∧ W x = wallLen γ x.1 x.2 ∧
      (∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ' x.2 → lam k x ≠ 0) ∧ Dat γ x.1 x.2 (ρ' x.2) := by
    have he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ' a) p := by
      filter_upwards [henergy'] with a ha
      exact ⟨1, hsmall, ha⟩
    filter_upwards [hsnd hchd, hsnd hm₀.2.1, hsnd hρ', hsnd henergy', hlen _ _ Prod.fst Prod.snd hg hA hi,
      hedge _ _ Prod.fst Prod.snd hg hA hi, hW.ae_eq_mk, hpos,
      MoT.N23.Piece.n23_5_chaos γ hγ _ _ Prod.fst Prod.snd ρ' hρ'm hg hA hi he,
      hprop _ _ Prod.fst Prod.snd hg hA hi m₀ hm₀ hch, hweyl _ _ Prod.fst Prod.snd hg hA hi]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    obtain ⟨ν, hν⟩ := h5
    have hcom : Sfc.IsCommonLength γ x.1 x.2 (wallLen γ x.1 x.2) := by rw [wallLen_eq hν]; exact hν
    refine ⟨⟨h1, h2, h3, h4, hcom, h6⟩, h7.symm, ?_, ?_⟩
    · intro k hk
      refine h8 k ?_
      have hfin : ρ' x.2 (disc k.1) < ⊤ :=
        fin_of_energy (ρ' x.2) 1 one_pos h4 (disc k.1) (isCompact_closedBall _ _) k.2
      rw [hκeq k x.2 hfin, bump_res, ← bump_lintegral k.1 hfin]
      exact (ENNReal.ofReal_pos.2 hk).ne'
    obtain ⟨M0, hM0⟩ := h9
    have h00 := hM0 (fun _ => 0) continuous_const
    have hz : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
      have h : ∃ h : Fld ⊤, ∀ φ : Test ⊤, h φ = ∫ z, (fun _ : ℂ => (0 : ℝ)) z * φ z := ⟨0, fun φ => by simp⟩
      refine DFunLike.ext _ _ fun φ => ?_
      have := Classical.epsilon_spec h φ
      simpa [regular] using this
    have hone : (M0.withDensity fun _ => ENNReal.ofReal (Real.exp (γ / 2 * 0))) = M0 := by
      rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [hz, add_zero, hone, h3] at h00
    obtain ⟨C, hC0, hCt, hC⟩ := h10 M0 h00 _ hcom
    exact ⟨M0, C, hC0, hCt, hM0, hC, h11⟩
  have hall' : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ h ∂planeGFF, Gd γ h a (m₀ a) (ρ' a) ∧ W (h, a) = wallLen γ h a ∧
      (∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ' a → lam k (h, a) ≠ 0) ∧ Dat γ h a (ρ' a) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := adjLaw (γ ^ 2) 0 0) (ν := planeGFF)).quasiMeasurePreserving.ae hall)
  -- the ratio does not depend on the field
  set ct : Curve → ℝ≥0∞ := fun a => ∫⁻ h, R univ (h, a) ∂planeGFF with hct
  have hctm : Measurable ct := Measurable.lintegral_prod_left' (hRm univ)
  have hconst : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ h ∂planeGFF, R univ (h, a) = ct a := by
    filter_upwards [hall'] with a ha
    have hinv : ∀ (φ : Test (⊤ : Window)) (t : ℝ), ∀ᵐ h ∂planeGFF, R univ (h + vf φ t, a) = R univ (h, a) := by
      intro φ t
      filter_upwards [ha, (quasi φ t).ae ha] with h hh hh'
      obtain ⟨hgd, hWa, hp, M0, C, hC0, hCt, hvag, hM0, hwl⟩ := hh
      obtain ⟨hgd', hWa', hp', -⟩ := hh'
      set ψ : ℂ → ℝ := fun z => t * potL (lk 0 (sg gg)) φ z with hψ
      have hψc : Continuous ψ := continuous_const.mul (continuousOn_univ.1 (cont_pot φ))
      have hv : vf φ t = regular ⊤ ψ := rfl
      have h00 := hvag (fun _ => 0) continuous_const
      have hz : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
        have h : ∃ h : Fld ⊤, ∀ φ : Test ⊤, h φ = ∫ z, (fun _ : ℂ => (0 : ℝ)) z * φ z := ⟨0, fun φ => by simp⟩
        refine DFunLike.ext _ _ fun φ => ?_
        have := Classical.epsilon_spec h φ
        simpa [regular] using this
      have hone : (M0.withDensity fun _ => ENNReal.ofReal (Real.exp (γ / 2 * 0))) = M0 := by
        rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
        exact withDensity_one
      rw [hz, add_zero, hone] at h00
      have e1 : R univ (h, a) = C := hcore h a hgd hWa hp M0 C h00 hC0 hM0 univ isOpen_univ (mem_univ _)
      set e : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (γ / 2 * ψ z)) with he
      have hem : Measurable e := (Real.continuous_exp.comp (continuous_const.mul hψc)).measurable.ennreal_ofReal
      have hfac : M0.withDensity e = C • ((wallLen γ (h + vf φ t) a).restrict (Ioo 0 1)).map (point a) := by
        have hν : wallLen γ (h + regular ⊤ ψ) a = (wallLen γ h a).withDensity fun s => e (point a s) :=
          wallLen_eq (hwl _ hgd.common ψ hψc)
        rw [hv, hν, restrict_withDensity measurableSet_Ioo, map_density _ (measurable_point a) hem, hM0,
          withDensity_smul_measure]
      have e2 : R univ (h + vf φ t, a) = C :=
        hcore _ a hgd' hWa' hp' (M0.withDensity e) C (hvag ψ hψc) hC0 hfac univ isOpen_univ (mem_univ _)
      rw [e1, e2]
    have key : ∀ B : Set ℝ≥0∞, MeasurableSet B →
        (∀ᵐ h ∂planeGFF, R univ (h, a) ∈ B) ∨ (∀ᵐ h ∂planeGFF, R univ (h, a) ∉ B) := by
      intro B hB
      have hS : MeasurableSet {h : PlaneField | R univ (h, a) ∈ B} := ((hRm univ).comp measurable_prodMk_right) hB
      rcases zero_one cts_gg gauss_gg cont_pot hS (fun φ t => by
          filter_upwards [hinv φ t] with h hh
          show R univ (h + vf φ t, a) ∈ B ↔ R univ (h, a) ∈ B
          rw [hh]) with h0 | h1
      · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
      · refine Or.inl ?_
        show {h : PlaneField | R univ (h, a) ∈ B} ∈ ae planeGFF
        rw [mem_ae_iff]
        exact (prob_compl_eq_zero_iff hS).2 h1
    obtain ⟨b, hb⟩ := Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet key
    have : ct a = b := by
      show ∫⁻ h, R univ (h, a) ∂planeGFF = b
      rw [lintegral_congr_ae hb]
      simp
    filter_upwards [hb] with h hh
    rw [this]; exact hh
  -- the set of good chords
  have hgood : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ h ∂planeGFF, (Gd γ h a (m₀ a) (ρ' a) ∧ W (h, a) = wallLen γ h a ∧
      (∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ' a → lam k (h, a) ≠ 0) ∧ Dat γ h a (ρ' a)) ∧ R univ (h, a) = ct a := by
    filter_upwards [hall', hconst] with a h1 h2
    exact h1.and h2
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  set G : Set Curve := Nᶜ with hG
  have hGm : MeasurableSet G := hNm.compl
  have hGgood : ∀ a ∈ G, ∀ᵐ h ∂planeGFF, (Gd γ h a (m₀ a) (ρ' a) ∧ W (h, a) = wallLen γ h a ∧
      (∀ k : Idx, 0 < ∫ z, bump k.1 z ∂ρ' a → lam k (h, a) ≠ 0) ∧ Dat γ h a (ρ' a)) ∧ R univ (h, a) = ct a := by
    intro a ha
    by_contra h
    exact ha (hNsub h)
  have hGae : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, a ∈ G := measure_eq_zero_iff_ae_notMem.1 hN0
  -- the constant is read from any initial piece
  have hsame : ∀ n : ℕ, ∀ a ∈ G, ∀ a' ∈ G, IGBlueprint.Lib.N6_3.stubSeq n a = IGBlueprint.Lib.N6_3.stubSeq n a' →
      ct a = ct a' := by
    intro n a haG a' haG' hstub
    haveI : IsProbabilityMeasure planeGFF := inferInstanceAs (IsProbabilityMeasure MoT.N23.planeGFF)
    obtain ⟨h, ⟨⟨hgd, hWa, hp, M0, C, hC0, hCt, hvag, hM0, -⟩, hRa⟩,
      ⟨⟨hgd', hWa', hp', M0', C', hC0', hCt', hvag', hM0', -⟩, hRa'⟩⟩ := ((hGgood a haG).and (hGgood a' haG')).exists
    have hz : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
      have h : ∃ h : Fld ⊤, ∀ φ : Test ⊤, h φ = ∫ z, (fun _ : ℂ => (0 : ℝ)) z * φ z := ⟨0, fun φ => by simp⟩
      refine DFunLike.ext _ _ fun φ => ?_
      have := Classical.epsilon_spec h φ
      simpa [regular] using this
    have hone : ∀ M : Measure ℂ, (M.withDensity fun _ => ENNReal.ofReal (Real.exp (γ / 2 * 0))) = M := fun M => by
      rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    have h00 := hvag (fun _ => 0) continuous_const
    rw [hz, add_zero, hone] at h00
    have h00' := hvag' (fun _ => 0) continuous_const
    rw [hz, add_zero, hone] at h00'
    have hchda := hgd.chd
    have hchda' := hgd'.chd
    set τ := a.firstTime (IGBlueprint.Lib.N6_3.outside a.start (IGBlueprint.Lib.N6_3.rad n)) with hτ
    set τ' := a'.firstTime (IGBlueprint.Lib.N6_3.outside a'.start (IGBlueprint.Lib.N6_3.rad n)) with hτ'
    have hτ0 : 0 < τ := IGBlueprint.Lib.N6_3.firstTime_outside_pos a (IGBlueprint.Lib.N6_3.rad_pos n)
    have hτ0' : 0 < τ' := IGBlueprint.Lib.N6_3.firstTime_outside_pos a' (IGBlueprint.Lib.N6_3.rad_pos n)
    have hτ1 : τ ≤ 1 := IGBlueprint.Lib.N2_9.firstTime_le_one a _
    have hτ1' : τ' ≤ 1 := IGBlueprint.Lib.N2_9.firstTime_le_one a' _
    have hpart : a.part 0 τ = a'.part 0 τ' := hstub
    set k := τ' / τ with hk
    have hk0 : 0 < k := div_pos hτ0' hτ0
    have hkτ : k * τ = τ' := div_mul_cancel₀ τ' hτ0.ne'
    have her : ∀ v ∈ Icc (0 : ℝ) τ, a.run v = a'.run (k * v) := by
      intro v hv
      have hs : v / τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hτ0.le, (div_le_one hτ0).2 hv.2⟩
      have e1 := IGBlueprint.Lib.N11_2FinSta.run_part (a := a) ⟨hτ0.le, hτ1⟩ hs
      have e2 := IGBlueprint.Lib.N11_2FinSta.run_part (a := a') ⟨hτ0'.le, hτ1'⟩ hs
      rw [hpart] at e1
      have h3 : τ * (v / τ) = v := mul_div_cancel₀ v hτ0.ne'
      have h4 : τ' * (v / τ) = k * v := by rw [hk]; ring
      rw [h3] at e1
      rw [h4] at e2
      rw [← e1, e2]
    -- an open set near the start which misses both curves after the initial piece
    set O : Set Sph := (a.run '' Icc τ 1 ∪ a'.run '' Icc τ' 1)ᶜ with hO
    have hOo : IsOpen O :=
      ((isCompact_Icc.image (continuous_run' a)).union (isCompact_Icc.image (continuous_run' a'))).isClosed.isOpen_compl
    set U : Set ℂ := pt ⁻¹' O with hUdef
    have hUo : IsOpen U := hOo.preimage OnePoint.continuous_coe
    have h0U : (0 : ℂ) ∈ U := by
      show pt 0 ∈ (a.run '' Icc τ 1 ∪ a'.run '' Icc τ' 1)ᶜ
      have key : ∀ (b : Curve), Chd b → ∀ σ : ℝ, 0 < σ → pt 0 ∉ b.run '' Icc σ 1 := by
        rintro b hb σ hσ ⟨v, hv, e⟩
        have := hb.simple (show v ∈ unitInterval from ⟨hσ.le.trans hv.1, hv.2⟩)
          (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) (e.trans hb.start.symm)
        exact (hσ.trans_le hv.1).ne' this
      rintro (h | h)
      · exact key a hchda τ hτ0 h
      · exact key a' hchda' τ' hτ0' h
    have e1 : R U (h, a) = C := hcore h a hgd hWa hp M0 C h00 hC0 hM0 U hUo h0U
    have e2 : R U (h, a') = C' := hcore h a' hgd' hWa' hp' M0' C' h00' hC0' hM0' U hUo h0U
    have e3 : R univ (h, a) = C := hcore h a hgd hWa hp M0 C h00 hC0 hM0 univ isOpen_univ (mem_univ _)
    have e4 : R univ (h, a') = C' := hcore h a' hgd' hWa' hp' M0' C' h00' hC0' hM0' univ isOpen_univ (mem_univ _)
    have hμk := same_start hgd.content hgd'.content hk0 hτ0 hτ1 (hkτ.le.trans hτ1') her
    rw [hkτ] at hμk
    have hwk := MoT.N23.ConstantWall.wall_eq (γ := γ) (h := h) (A := a) (B := a')
      ⟨hchda.finish, hchda.simple, hgd.common, hgd.edge⟩ ⟨hchda'.finish, hchda'.simple, hgd'.common, hgd'.edge⟩
      hk0 hτ1 (hkτ.le.trans hτ1') her
    rw [hkτ] at hwk
    have hpt : ∀ t ∈ Ioo (0 : ℝ) τ, point a t = point a' (k * t) := fun t ht => by
      show value (a.run t) = value (a'.run (k * t))
      rw [her t ⟨ht.1.le, ht.2.le⟩]
    have hcut : ∀ (b : Curve), Chd b → ∀ σ : ℝ, b.run '' Icc σ 1 ⊆ Oᶜ → ∀ t ∈ Ioo (0 : ℝ) 1, point b t ∈ U → t < σ := by
      intro b hb σ hsub t ht htU
      refine lt_of_not_ge fun hle => ?_
      have hm : b.run t ∈ Oᶜ := hsub ⟨t, ⟨hle, ht.2.le⟩, rfl⟩
      exact hm ((hb.pt_point ht).1 ▸ htU)
    have hca : a.run '' Icc τ 1 ⊆ Oᶜ := by rw [hO, compl_compl]; exact subset_union_left
    have hca' : a'.run '' Icc τ' 1 ⊆ Oᶜ := by rw [hO, compl_compl]; exact subset_union_right
    have hρeq : ∀ j : Idx, disc j.1 ⊆ U → (ρ' a).restrict (disc j.1) = (ρ' a').restrict (disc j.1) := by
      intro j hj
      refine Measure.ext fun S hS => ?_
      have hSK : MeasurableSet (S ∩ disc j.1) := hS.inter (hdm j)
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS, hgd.image, hgd'.image,
        Measure.map_apply (measurable_point a) hSK, Measure.map_apply (measurable_point a') hSK]
      have key : ∀ (b : Curve) (μ : Measure ℝ) (σ : ℝ), Chd b → IsContentMeasure (dim γ) b μ → σ ≤ 1 →
          b.run '' Icc σ 1 ⊆ Oᶜ →
          μ (point b ⁻¹' (S ∩ disc j.1)) = μ.restrict (Ioo 0 σ) (point b ⁻¹' (S ∩ disc j.1)) := by
        intro b μ σ hb hμ hσ hsub
        rw [Measure.restrict_apply (measurable_point b hSK), ← measure_inter_conull hμ.supp]
        congr 1
        ext t
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2.1, hcut b hb σ hsub t h2 (hj h1.2)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2.1, h2.2.trans_le hσ⟩
      rw [key a (m₀ a) τ hchda hgd.content hτ1 hca, key a' (m₀ a') τ' hchda' hgd'.content hτ1' hca', ← hμk,
        Measure.map_apply (measurable_const_mul k) (measurable_point a' hSK),
        Measure.restrict_apply (measurable_point a hSK),
        Measure.restrict_apply (measurable_const_mul k (measurable_point a' hSK))]
      congr 1
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨show point a' (k * t) ∈ S ∩ disc j.1 from hpt t h2 ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨show point a t ∈ S ∩ disc j.1 from (hpt t h2).symm ▸ h1, h2⟩
    have hlamU : ∀ j : Idx, disc j.1 ⊆ U → lam j (h, a) = lam j (h, a') := by
      intro j hj
      have hr := hρeq j hj
      have hm : ρ' a (disc j.1) = ρ' a' (disc j.1) := by
        have := congrArg (fun μ : Measure ℂ => μ univ) hr
        simpa using this
      have hκa : κ j a = κ j a' := by
        show (if ρ' a (disc j.1) < ⊤ then (ρ' a).restrict (disc j.1) else 0)
          = (if ρ' a' (disc j.1) < ⊤ then (ρ' a').restrict (disc j.1) else 0)
        rw [hm, hr]
      simp only [hlamdef, hκa]
    have hnnU : ∀ j : Idx, disc j.1 ⊆ U → nn j (h, a) = nn j (h, a') := by
      intro j hj
      have hκW' : ∀ (b : Curve) (M : Measure ℂ) (Cb : ℝ≥0∞), Chd b → W (h, b) = wallLen γ h b → Cb ≠ 0 →
          (∀ K, IsCompact K → K ⊆ IGBlueprint.H → M K < ⊤) →
          M = Cb • ((wallLen γ h b).restrict (Ioo 0 1)).map (point b) →
          κW (h, b) = (wallLen γ h b).restrict (Ioo 0 1) := by
        intro b M Cb hb hWb hC hfin e
        have hmem : (h, b) ∈ GW := fun m => by rw [hWb]; exact wall_finite hb hC hfin e m
        show (if (h, b) ∈ GW then W (h, b) else 0).restrict (⋃ n, seg 1 n) = _
        rw [ite_eq_left hmem, hWb, iUnion_seg one_pos]
      have hg' : Measurable fun z => ENNReal.ofReal (bump j.1 z) := (bump_cont _).measurable.ennreal_ofReal
      have hvan : ∀ (b : Curve), Chd b → ∀ σ : ℝ, b.run '' Icc σ 1 ⊆ Oᶜ →
          ∀ t ∈ Ioo (0 : ℝ) 1, σ ≤ t → ENNReal.ofReal (bump j.1 (point b t)) = 0 := by
        intro b hb σ hsub t ht hle
        have : point b t ∉ disc j.1 := fun hm => (not_lt.2 hle) (hcut b hb σ hsub t ht (hj hm))
        rw [bump_zero _ _ this, ENNReal.ofReal_zero]
      simp only [hnndef]
      rw [hκW' a M0 C hchda hWa hC0 h00.2.1 hM0, hκW' a' M0' C' hchda' hWa' hC0' h00'.2.1 hM0',
        lintegral_initial _ hτ1 _ (hvan a hchda τ hca), lintegral_initial _ hτ1' _ (hvan a' hchda' τ' hca'), ← hwk,
        lintegral_map (show Measurable fun t => ENNReal.ofReal (bump j.1 (point a' t)) from hg'.comp (measurable_point a'))
          (measurable_const_mul k)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      show ENNReal.ofReal (bump j.1 (point a t)) = ENNReal.ofReal (bump j.1 (point a' (k * t)))
      rw [hpt t ht]
    have hRU : R U (h, a) = R U (h, a') := by
      simp only [hRdef]
      exact iSup_congr fun j => by rw [hlamU j.1 j.2, hnnU j.1 j.2]
    rw [← hRa, ← hRa', e3, e4, ← e1, ← e2, hRU]
  -- a germ function of the chord is constant
  have hcc : ∃ c0 : ℝ≥0∞, ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ct a = c0 := by
    have key : ∀ B : Set ℝ≥0∞, MeasurableSet B →
        (∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ct a ∈ B) ∨ (∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ct a ∉ B) := by
      intro B hB
      have htw := IGBlueprint.Lib.N6_3.tower
      -- the topology of the metric on curves
      letI : TopologicalSpace Curve := (inferInstance : MetricSpace Curve).toUniformSpace.toTopologicalSpace
      have hsep : ∀ n : ℕ, ∃ s : Set Curve, MeasurableSet s ∧
          (∀ a ∈ G, ct a ∈ B → IGBlueprint.Lib.N6_3.stubSeq n a ∈ s) ∧
          (∀ a ∈ G, ct a ∉ B → IGBlueprint.Lib.N6_3.stubSeq n a ∉ s) := by
        intro n
        have h1 : AnalyticSet (IGBlueprint.Lib.N6_3.stubSeq n '' (G ∩ ct ⁻¹' B)) :=
          (hGm.inter (hctm hB)).analyticSet_image (htw.meas n)
        have h2 : AnalyticSet (IGBlueprint.Lib.N6_3.stubSeq n '' (G ∩ ct ⁻¹' Bᶜ)) :=
          (hGm.inter (hctm hB.compl)).analyticSet_image (htw.meas n)
        have hd : Disjoint (IGBlueprint.Lib.N6_3.stubSeq n '' (G ∩ ct ⁻¹' B))
            (IGBlueprint.Lib.N6_3.stubSeq n '' (G ∩ ct ⁻¹' Bᶜ)) := by
          rw [Set.disjoint_left]
          rintro _ ⟨a, ⟨ha, hB'⟩, rfl⟩ ⟨a', ⟨ha', hB''⟩, e⟩
          refine hB'' (show ct a' ∈ B from ?_)
          rw [hsame n a' ha' a ha e]; exact hB'
        obtain ⟨s, hs1, hs2, hsm⟩ := h1.measurablySeparable h2 hd
        exact ⟨s, hsm, fun a ha hb => hs1 ⟨a, ⟨ha, hb⟩, rfl⟩,
          fun a ha hb h => Set.disjoint_left.1 hs2 ⟨a, ⟨ha, hb⟩, rfl⟩ h⟩
      choose s hsm hs1 hs2 using hsep
      set T : Set Curve := {a | ∀ N : ℕ, ∃ n ≥ N, IGBlueprint.Lib.N6_3.stubSeq n a ∈ s n} with hT
      have hgerm : IGBlueprint.Lib.N6_3.Germ IGBlueprint.Lib.N6_3.stubSeq T := by
        intro M
        refine ⟨⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : max N M ≤ n), IGBlueprint.Lib.N6_3.stubF n M ⁻¹' s n, ?_, ?_⟩
        · exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
            (htw.fmeas n M) (hsm n)
        · ext a
          simp only [mem_preimage, mem_iInter, mem_iUnion, exists_prop, hT, mem_ofPred_eq]
          constructor
          · intro h N
            obtain ⟨n, hn, hm⟩ := h N
            rw [← htw.comp n M ((le_max_right _ _).trans hn)] at hm
            exact ⟨n, (le_max_left _ _).trans hn, hm⟩
          · intro h N
            obtain ⟨n, hn, hm⟩ := h (max N M)
            rw [htw.comp n M ((le_max_right _ _).trans hn)] at hm
            exact ⟨n, hn, hm⟩
      have hTm : MeasurableSet T := by
        obtain ⟨t, ht, e⟩ := hgerm 0
        rw [← e]
        exact htw.meas 0 ht
      have hz := IGBlueprint.Lib.N6_3.adj_germ_zeroOne (γ ^ 2) 0 0 (by have := hγ.1; positivity) (by norm_num)
        (by norm_num) T hgerm
      have hTG : ∀ a ∈ G, (a ∈ T ↔ ct a ∈ B) := by
        intro a ha
        constructor
        · intro h
          by_contra hb
          obtain ⟨n, -, hn⟩ := h 0
          exact hs2 n a ha hb hn
        · intro hb N
          exact ⟨N, le_rfl, hs1 N a ha hb⟩
      rcases hz with h0 | h1
      · refine Or.inr ?_
        filter_upwards [hGae, measure_eq_zero_iff_ae_notMem.1 h0] with a ha hT' hb
        exact hT' ((hTG a ha).2 hb)
      · refine Or.inl ?_
        have : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, a ∈ T := by
          show T ∈ ae (adjLaw (γ ^ 2) 0 0)
          rw [mem_ae_iff]
          exact (prob_compl_eq_zero_iff hTm).2 h1
        filter_upwards [hGae, this] with a ha hT'
        exact (hTG a ha).1 hT'
    exact Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet key
  obtain ⟨c0, hc0⟩ := hcc
  have hc : c0 ≠ 0 ∧ c0 ≠ ⊤ := by
    haveI : IsProbabilityMeasure planeGFF := inferInstanceAs (IsProbabilityMeasure MoT.N23.planeGFF)
    obtain ⟨a, haG, hac⟩ := (hGae.and hc0).exists
    obtain ⟨h, ⟨hgd, hWa, hp, M0, C, hC0, hCt, hvag, hM0, -⟩, hRa⟩ := (hGgood a haG).exists
    have h00 := hvag (fun _ => 0) continuous_const
    have hz : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
      have h : ∃ h : Fld ⊤, ∀ φ : Test ⊤, h φ = ∫ z, (fun _ : ℂ => (0 : ℝ)) z * φ z := ⟨0, fun φ => by simp⟩
      refine DFunLike.ext _ _ fun φ => ?_
      have := Classical.epsilon_spec h φ
      simpa [regular] using this
    have hone : (M0.withDensity fun _ => ENNReal.ofReal (Real.exp (γ / 2 * 0))) = M0 := by
      rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [hz, add_zero, hone] at h00
    have e := hcore h a hgd hWa hp M0 C h00 hC0 hM0 univ isOpen_univ (mem_univ _)
    have : C = c0 := e.symm.trans (hRa.trans hac)
    exact this ▸ ⟨hC0, hCt⟩
  refine ⟨c0.toNNReal, ENNReal.toNNReal_pos hc.1 hc.2, ?_⟩
  intro Ω _ P _ g A hgP hAP hiP m hm _
  have huniq : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, m a = m₀ a := by
    filter_upwards [hm.2.1, hm₀.2.1] with a h h'
    exact content_unique h h'
  have hRc : ∀ᵐ x ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), R univ x = ct x.2 := by
    have hms : MeasurableSet {x : PlaneField × Curve | R univ x = ct x.2} :=
      measurableSet_eq_fun (hRm univ) (hctm.comp measurable_snd)
    rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
    exact hconst
  have hfinal : ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ y.1 ((m₀ y.2).map (point y.2))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ y.1 y.2 ν →
      (∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point y.2)) →
      M = (c0.toNNReal : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point y.2) := by
    filter_upwards [hall, hRc, hsnd hc0] with y hP hRy hcy
    intro M hM ν hν hC
    obtain ⟨C, hC0, hCt, e⟩ := hC
    obtain ⟨hgd, hWa, hp, -⟩ := hP
    rw [← wallLen_eq hν] at e ⊢
    have hM' : QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ y.1 (ρ' y.2)) M := by
      rw [hgd.image]; exact hM
    have h1 := hcore y.1 y.2 hgd hWa hp M C hM' hC0 e univ isOpen_univ (mem_univ _)
    have h2 : C = c0 := h1.symm.trans (hRy.trans hcy)
    rw [e, h2, ENNReal.coe_toNNReal hc.2]
  have hlaw : P.map (fun x => (g x, A x)) = planeGFF.prod (adjLaw (γ ^ 2) 0 0) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hgP.1 hAP.1).1 hiP, hgP.2, hAP.2]
  have h' := ae_of_ae_map (hgP.1.prodMk hAP.1) (hlaw.symm ▸ hfinal)
  have hu' : ∀ᵐ x ∂P, m (A x) = m₀ (A x) := ae_of_ae_map hAP.1 (hAP.2.symm ▸ huniq)
  filter_upwards [h', hu'] with x hx hx'
  rw [hx']; exact hx

end MoT.N23.Piece
