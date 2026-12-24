import MoT.Pf.S19_N19_4bA
import MoT.Pf.S19_N19_4d

/-!
# Node 19.N19.4, the walk in the chart: sheet and colour

The logarithmic chart of a block maps the lifts of the two halves of the curve of the chart onto the part, over the block,
of one closed past band and of one closed future band.  The two translates of the future lift which meet the past lift in
an arc are read from the two lifts alone, without the chart, and their common parts with the past lift are mapped onto the
two walls of the past band.  Hence the wall of a given colour is read from the curve of the chart and the point of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace MoT.Pf.S19_N19_4bC

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open MoT.Pf.S19_N19_4bA MoT.Pf.S19_N19_4d

/-! ## The sets read from the two lifts -/

/-- The part of the first set which lies on the translate of the second by `j` turns. -/
def shiftSet (A B : Set ℂ) (j : ℤ) : Set ℂ := A ∩ (fun a => a - turn j) ⁻¹' B

/-- The two sets share an arc at the translation by `j` turns. -/
def Run (A B : Set ℂ) (j : ℤ) : Prop :=
  ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ σ 0 ≠ σ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ shiftSet A B j

/-- The arc shared with the lower translate (`false`) or with the upper one (`true`). -/
def wall (A B : Set ℂ) (i : Bool) : Set ℂ := shiftSet A B (cond i (sSup {j | Run A B j}) (sInf {j | Run A B j}))

lemma turn_re (j : ℤ) : (turn j).re = 0 := by
  simp [turn]

lemma sub_turn_mem_left {a : ℂ} (j : ℤ) (h : a ∈ left) : a - turn j ∈ left := by
  change (a - turn j).re < 0
  rw [Complex.sub_re, turn_re, sub_zero]
  exact h

lemma add_turn_mem_left {a : ℂ} (j : ℤ) (h : a ∈ left) : a + turn j ∈ left := by
  change (a + turn j).re < 0
  rw [Complex.add_re, turn_re, add_zero]
  exact h

lemma turn_neg' (j : ℤ) : turn (-j) = -turn j := by
  simp [turn]

lemma exp_add_turn (a : ℂ) (j : ℤ) : Complex.exp (a + turn j) = Complex.exp a := exp_turn _ _

lemma shiftSet_swap (A B : Set ℂ) (j : ℤ) : shiftSet B A j = (fun a => a + turn j) '' shiftSet A B (-j) := by
  ext b
  constructor
  · rintro ⟨hb, ha⟩
    refine ⟨b - turn j, ⟨ha, ?_⟩, sub_add_cancel _ _⟩
    change b - turn j - turn (-j) ∈ B
    rwa [turn_neg', sub_neg_eq_add, sub_add_cancel]
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    change a - turn (-j) ∈ B at hb
    rw [turn_neg', sub_neg_eq_add] at hb
    refine ⟨hb, ?_⟩
    change a + turn j - turn j ∈ A
    rwa [add_sub_cancel_right]

lemma exp_shiftSet_swap (A B : Set ℂ) (j : ℤ) :
    Complex.exp '' shiftSet B A j = Complex.exp '' shiftSet A B (-j) := by
  rw [shiftSet_swap, image_image]
  exact image_congr fun a _ => exp_add_turn a j

lemma run_swap {A B : Set ℂ} {j : ℤ} (h : Run A B (-j)) : Run B A j := by
  obtain ⟨σ, hc, hne, hm⟩ := h
  refine ⟨fun s => σ s + turn j, hc.add continuousOn_const, fun e => hne (add_right_cancel e), fun s hs => ?_⟩
  rw [shiftSet_swap]
  exact ⟨_, hm s hs, rfl⟩

/-! ## Lines -/

/-- A point in the closures of both sides of a line is on it. -/
lemma on_line {f : ℝ → ℂ} (hf : ProperLine f) {p : ℂ} (hu : p ∈ closure (upSet f)) (hd : p ∈ closure (downSet f)) :
    p ∈ range f := by
  obtain ⟨oU, oD, hdis, hun, -⟩ := hf.sides
  by_contra h
  have h1 : p ∈ upSet f ∪ downSet f := by
    rw [hun]
    exact h
  rcases h1 with h1 | h1
  · exact disjoint_left.1 (hdis.closure_right oU) h1 hd
  · exact disjoint_left.1 (hdis.symm.closure_right oD) h1 hu

lemma isClosedEmbedding_line {f : ℝ → ℂ} (hf : ProperLine f) : IsClosedEmbedding f := by
  have h : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    have key : ∀ l : Filter ℝ, Tendsto (fun t => ‖f t‖) l atTop → Tendsto f l (cocompact ℂ) := fun l hl => by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact hl
    rw [cocompact_eq_atBot_atTop (α := ℝ), tendsto_sup]
    refine ⟨key _ ?_, key _ ?_⟩
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_neg_atBot_atTop.comp hf.lo)
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    · refine tendsto_atTop_mono (fun t => ?_) hf.hi
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  exact .of_continuous_injective_isClosedMap hf.cont hf.inj
    (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, h⟩).isClosedMap

/-! ## The bands of a world -/

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d n m : ℤ}

/-- A path which is not constant lies on no line of the one angle and line of the other at once. -/
lemma no_common_path (W : World k e e' S) (hv : v ∈ S) (a b : ℤ) {σ : ℝ → ℂ} (hc : ContinuousOn σ (Icc 0 1))
    (hne : σ 0 ≠ σ 1) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ range (line (e' v) a))
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ range (line (e v) b)) : False := by
  have nR := W.nR v hv
  set l := line (e' v) a with hl
  have hp := properLine nR a
  set τ : ℝ → ℝ := fun s => Function.invFun l (σ s) with hτ
  have lτ : ∀ s ∈ Icc (0 : ℝ) 1, l (τ s) = σ s := fun s hs => Function.invFun_eq (h1 s hs)
  have τc : ContinuousOn τ (Icc 0 1) := by
    rw [(isClosedEmbedding_line hp).isEmbedding.isInducing.continuousOn_iff]
    exact hc.congr lτ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have τne : τ 0 ≠ τ 1 := fun h => hne (by rw [← lτ 0 h0, ← lτ 1 h01, h])
  have ivt : uIcc (τ 0) (τ 1) ⊆ τ '' Icc 0 1 := by
    have := intermediate_value_uIcc (f := τ) (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le (zero_le_one' ℝ)] at this
  refine W.noRun hv hv l hp.cont (prj_line nR a v) b _ _ (min_lt_max.2 τne) ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨s, hs, rfl⟩ := ivt ht
  rw [lτ s hs]
  exact h2 s hs

lemma down_mono (hd : Alt (e v) (e' v) d) :
    Monotone fun c : ℤ => downSet (line (e v) c) :=
  monotone_int_of_le_succ fun c => (sand hd c).1.trans (sand hd c).2

/-- A closed past band meets a closed future band which is not next to it only on two lines, one of each angle. -/
lemma far_contact (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) {p : ℤ} (h1 : p ≠ n - d)
    (h2 : p ≠ n + 1 - d) : ∃ a b : ℤ, ∀ q ∈ closure (Bnd e e' d n v), q ∈ closure (Bnd e' e (1 - d) p v) →
      q ∈ range (line (e' v) a) ∧ q ∈ range (line (e v) b) := by
  have nL := W.nL v hv
  have nR := W.nR v hv
  have mono := down_mono hd
  have mono' : Monotone fun c : ℤ => downSet (line (e' v) c) := down_mono (alt_symm hd)
  have fut : Bnd e' e (1 - d) p v = upSet (line (e' v) p) ∩ downSet (line (e v) (p + d)) := by
    rw [Bnd, show p + 1 - (1 - d) = p + d by ring]
  have up : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → downSet f ⊆ downSet g →
      closure (upSet g) ⊆ closure (upSet f) := fun hf hg h => closure_mono (up_sub hf hg h)
  rcases (show n + 2 - d ≤ p ∨ p ≤ n - d - 1 by omega) with hp | hp
  · refine ⟨p, n + 1, fun q hq hq' => ?_⟩
    have a1 : q ∈ closure (downSet (line (e' v) (n + 1 - d))) := closure_mono inter_subset_right hq
    have a2 : q ∈ closure (upSet (line (e' v) p)) := closure_mono inter_subset_left (fut ▸ hq')
    have s1 : downSet (line (e v) (n + 1)) ⊆ downSet (line (e' v) p) := by
      have := (sand hd (n + 1)).1
      rw [show n + 1 + 1 - d = n + 2 - d by ring] at this
      exact this.trans (mono' hp)
    refine ⟨on_line (properLine nR p) a2 (closure_mono (mono' (show n + 1 - d ≤ p by omega)) a1), ?_⟩
    exact on_line (properLine nL (n + 1)) (up (properLine nL _) (properLine nR p) s1 a2)
      (closure_mono (sand hd n).2 a1)
  · refine ⟨n - d, n, fun q hq hq' => ?_⟩
    have a1 : q ∈ closure (upSet (line (e v) n)) := closure_mono inter_subset_left hq
    have a2 : q ∈ closure (downSet (line (e v) (p + d))) := closure_mono inter_subset_right (fut ▸ hq')
    have s0 := sand hd (n - 1)
    rw [show n - 1 + 1 - d = n - d by ring, show n - 1 + 1 = n by ring] at s0
    have s1 : downSet (line (e v) (p + d)) ⊆ downSet (line (e' v) (n - d)) :=
      (mono (show p + d ≤ n - 1 by omega)).trans s0.1
    refine ⟨on_line (properLine nR (n - d)) (up (properLine nR _) (properLine nL n) s0.2 a1) (closure_mono s1 a2), ?_⟩
    exact on_line (properLine nL n) a1 (closure_mono (s1.trans s0.2) a2)

lemma past_fut_lower (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    closure (Bnd e e' d n v) ∩ closure (Bnd e' e (1 - d) (n - d) v) = range (line (e v) n) := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · refine on_line (properLine (W.nL v hv) n) (closure_mono inter_subset_left hq.1) ?_
    have : Bnd e' e (1 - d) (n - d) v ⊆ downSet (line (e v) n) := by
      rw [Bnd, show n - d + 1 - (1 - d) = n by ring]
      exact inter_subset_right
    exact closure_mono this hq.2
  · rintro _ ⟨r, rfl⟩
    refine ⟨lower_wall W hv hd r, ?_⟩
    have := upper_wall (c := n - d) W.sw hv (alt_symm hd) r
    rwa [show n - d + 1 - (1 - d) = n by ring] at this

lemma past_fut_upper (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    closure (Bnd e e' d n v) ∩ closure (Bnd e' e (1 - d) (n + 1 - d) v) = range (line (e' v) (n + 1 - d)) := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · exact on_line (properLine (W.nR v hv) _) (closure_mono inter_subset_left hq.2)
      (closure_mono inter_subset_right hq.1)
  · rintro _ ⟨r, rfl⟩
    exact ⟨upper_wall W hv hd r, lower_wall W.sw hv (alt_symm hd) r⟩

/-! ## The chart of the block -/

variable {f : SphereMap} {V : Region} {z : ℂ} {F : ℂ → ℂ} {A B : Set ℂ}

lemma left_sub_dom (hz : pt z ∈ half) (maps : MapsTo f half V) (hV : pole ∉ V) : left ⊆ dom f z := fun x hx => by
  have hm : unDisc z (Complex.exp x) ∈ half := unDisc_mem_half (im_pos_of_half hz) (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 hx)
  exact ⟨le_of_lt hx, fun h => hV (h ▸ maps hm)⟩

lemma chart_turn (hF : LogChart f V z v F) (sub : left ⊆ dom f z) {a : ℂ} (ha : a ∈ left) (j : ℤ) :
    F (a + turn j) = F a + turn j := by
  have one : ∀ i : ℤ, turn (i + 1) = turn i + 2 * π * Complex.I := fun i => by
    simp only [turn, IGBlueprint.fullTurn]
    push_cast
    ring
  have step : ∀ i : ℤ, F (a + turn (i + 1)) = F (a + turn i) + 2 * π * Complex.I := fun i => by
    rw [one, ← add_assoc]
    exact hF.per _ (sub (add_turn_mem_left i ha))
  induction j with
  | zero => simp [turn]
  | succ i ih => rw [step, ih, one, add_assoc]
  | pred i ih =>
    have h := step (-(i : ℤ) - 1)
    have h' := one (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h h'
    rw [ih, h', ← add_assoc] at h
    exact (add_right_cancel h).symm

lemma logSet_turn {ω : ℂ} (h : ω ∈ logSet V v) (j : ℤ) : ω + turn j ∈ logSet V v := by
  change pt (Complex.exp (ω + turn j) + v) ∈ V
  rwa [exp_add_turn]

lemma continuousOn_inv (hF : LogChart f V z v F) :
    ContinuousOn (Function.invFunOn F left) (logSet V v) := by
  rw [continuousOn_iff']
  intro t ht
  have lo : IsOpen left := isOpen_lt Complex.continuous_re continuous_const
  refine ⟨F '' (left ∩ t), hF.isOpen _ inter_subset_left (lo.inter ht), ?_⟩
  ext ω
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hF.bij.surjOn h2
    exact ⟨⟨_, ⟨Function.invFunOn_mem h3, h1⟩, Function.invFunOn_eq h3⟩, h2⟩
  · rintro ⟨⟨a, ⟨ha, hat⟩, rfl⟩, h2⟩
    refine ⟨?_, h2⟩
    rw [mem_preimage, hF.bij.injOn.leftInvOn_invFunOn ha]
    exact hat

variable (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d)

include W hv in
/-- The image of the common part of the two lifts is the common part of the two closed bands. -/
lemma image_shift (hF : LogChart f V z v F) (sub : left ⊆ dom f z) (hA : A ⊆ left) (hB : B ⊆ left)
    (PA : F '' A = closure (Bnd e e' d n v) ∩ logSet V v)
    (PB : F '' B = closure (Bnd e' e (1 - d) m v) ∩ logSet V v) (j : ℤ) :
    F '' shiftSet A B j =
      closure (Bnd e e' d n v) ∩ closure (Bnd e' e (1 - d) (m + j) v) ∩ logSet V v := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ⟨ha, hb⟩, rfl⟩
    have h1 : F a ∈ closure (Bnd e e' d n v) ∩ logSet V v := PA ▸ mem_image_of_mem F ha
    have h2 : F (a - turn j) ∈ closure (Bnd e' e (1 - d) m v) ∩ logSet V v := PB ▸ mem_image_of_mem F hb
    refine ⟨⟨h1.1, ?_⟩, h1.2⟩
    have h3 := chart_turn hF sub (hB hb) j
    rw [sub_add_cancel] at h3
    rw [h3]
    exact closure_bnd_turn W.sw hv m j h2.1
  · rintro ω ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨a, ha, rfl⟩ : ω ∈ F '' A := PA ▸ ⟨h1, h3⟩
    have h4 := closure_bnd_turn W.sw hv (m + j) (-j) h2
    rw [add_neg_cancel_right] at h4
    obtain ⟨b, hb, hbe⟩ : F a + turn (-j) ∈ F '' B := PB ▸ ⟨h4, logSet_turn h3 _⟩
    have h5 : F (b + turn j) = F a := by
      rw [chart_turn hF sub (hB hb), hbe, turn_neg', neg_add_cancel_right]
    have h6 := hF.bij.injOn (add_turn_mem_left j (hB hb)) (hA ha) h5
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    change a - turn j ∈ B
    rwa [← h6, add_sub_cancel_right]

include W hv hd in
/-- **Sheet and colour.**  The translates of the future lift which share an arc with the past lift are two
neighbouring ones, and the arcs are mapped onto the two walls of the past band. -/
theorem sheet (hF : LogChart f V z v F) (sub : left ⊆ dom f z) (hA : A ⊆ left) (hB : B ⊆ left)
    (PA : F '' A = closure (Bnd e e' d n v) ∩ logSet V v)
    (PB : F '' B = closure (Bnd e' e (1 - d) m v) ∩ logSet V v)
    (hVo : IsOpen V) (hvV : pt v ∈ V) :
    {j | Run A B j} = {n - d - m, n + 1 - d - m} ∧
      F '' wall A B false = range (line (e v) n) ∩ logSet V v ∧
      F '' wall A B true = range (line (e' v) (n + 1 - d)) ∩ logSet V v := by
  have img := image_shift W hv hF sub hA hB PA PB
  have lower : F '' shiftSet A B (n - d - m) = range (line (e v) n) ∩ logSet V v := by
    rw [img, show m + (n - d - m) = n - d by ring, past_fut_lower W hv hd]
  have upper : F '' shiftSet A B (n + 1 - d - m) = range (line (e' v) (n + 1 - d)) ∩ logSet V v := by
    rw [img, show m + (n + 1 - d - m) = n + 1 - d by ring, past_fut_upper W hv hd]
  have Fc : ContinuousOn F left := hF.cont.mono sub
  -- a line from the tip with its points over the block in the image is a shared arc
  have back : ∀ (j : ℤ) (l : ℝ → ℂ), ProperLine l → F '' shiftSet A B j = range l ∩ logSet V v → Run A B j := by
    intro j l hl hj
    have tip : ∀ᶠ r in atBot, l r ∈ logSet V v := by
      have h1 : Tendsto (fun r => Complex.exp (l r) + v) atBot (𝓝 (0 + v)) :=
        (Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 hl.lo)).add_const v
      rw [zero_add] at h1
      exact h1.eventually ((hVo.preimage OnePoint.continuous_coe).mem_nhds hvV)
    obtain ⟨r₀, hr⟩ := eventually_atBot.1 tip
    have hw : ∀ s ∈ Icc (0 : ℝ) 1, l (r₀ - 1 + s) ∈ logSet V v := fun s hs => hr _ (by linarith [hs.2])
    have key : ∀ s ∈ Icc (0 : ℝ) 1, Function.invFunOn F left (l (r₀ - 1 + s)) ∈ shiftSet A B j ∧
        F (Function.invFunOn F left (l (r₀ - 1 + s))) = l (r₀ - 1 + s) := fun s hs => by
      obtain ⟨a, ha, hae⟩ : l (r₀ - 1 + s) ∈ F '' shiftSet A B j := hj ▸ ⟨mem_range_self _, hw s hs⟩
      rw [← hae, hF.bij.injOn.leftInvOn_invFunOn (hA ha.1)]
      exact ⟨ha, rfl⟩
    refine ⟨fun s => Function.invFunOn F left (l (r₀ - 1 + s)), ?_, fun h => ?_, fun s hs => (key s hs).1⟩
    · exact (continuousOn_inv hF).comp (hl.cont.comp (by fun_prop)).continuousOn hw
    · have h0 := (key 0 (left_mem_Icc.2 zero_le_one)).2
      have h1 := (key 1 (right_mem_Icc.2 zero_le_one)).2
      have h' : Function.invFunOn F left (l (r₀ - 1 + 0)) = Function.invFunOn F left (l (r₀ - 1 + 1)) := h
      rw [h', h1] at h0
      have := hl.inj h0
      linarith
  have runs : {j | Run A B j} = {n - d - m, n + 1 - d - m} := by
    ext j
    constructor
    · rintro ⟨σ, hc, hne, hm⟩
      by_contra hj
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hj
      obtain ⟨a, b, hab⟩ := far_contact (n := n) W hv hd (p := m + j) (by omega) (by omega)
      have h1 : ∀ s ∈ Icc (0 : ℝ) 1, F (σ s) ∈ range (line (e' v) a) ∧ F (σ s) ∈ range (line (e v) b) :=
        fun s hs => by
          have := (img j) ▸ mem_image_of_mem F (hm s hs)
          exact hab _ this.1.1 this.1.2
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      exact no_common_path W hv a b (σ := fun s => F (σ s)) (Fc.comp hc fun s hs => hA (hm s hs).1)
        (fun h => hne (hF.bij.injOn (hA (hm 0 h0).1) (hA (hm 1 h01).1) h)) (fun s hs => (h1 s hs).1)
        (fun s hs => (h1 s hs).2)
    · rintro (rfl | rfl)
      · exact back _ _ (properLine (W.nL v hv) n) lower
      · exact back _ _ (properLine (W.nR v hv) _) upper
  have i0 : sInf {j | Run A B j} = n - d - m := by
    rw [runs, csInf_pair]
    exact min_eq_left (by omega)
  have i1 : sSup {j | Run A B j} = n + 1 - d - m := by
    rw [runs, csSup_pair]
    exact max_eq_right (by omega)
  refine ⟨runs, ?_, ?_⟩
  · rw [wall, Bool.cond_false, i0, lower]
  · rw [wall, Bool.cond_true, i1, upper]

/-- Exchanging the two lifts exchanges the two colours. -/
theorem exp_wall_swap {j₀ : ℤ} (h : {j | Run A B j} = {j₀, j₀ + 1}) (i : Bool) :
    Complex.exp '' wall B A i = Complex.exp '' wall A B (!i) := by
  have h' : {j | Run B A j} = {-j₀ - 1, -j₀} := by
    ext j
    have key : Run B A j ↔ Run A B (-j) :=
      ⟨fun hj => run_swap (by rwa [neg_neg]), run_swap⟩
    have hm : Run A B (-j) ↔ -j = j₀ ∨ -j = j₀ + 1 := Set.ext_iff.1 h (-j)
    rw [mem_ofPred_eq, key, hm, mem_insert_iff, mem_singleton_iff]
    omega
  have a0 : sInf {j | Run A B j} = j₀ := by
    rw [h, csInf_pair]
    exact min_eq_left (by omega)
  have a1 : sSup {j | Run A B j} = j₀ + 1 := by
    rw [h, csSup_pair]
    exact max_eq_right (by omega)
  have b0 : sInf {j | Run B A j} = -j₀ - 1 := by
    rw [h', csInf_pair]
    exact min_eq_left (by omega)
  have b1 : sSup {j | Run B A j} = -j₀ := by
    rw [h', csSup_pair]
    exact max_eq_right (by omega)
  cases i
  · rw [wall, wall, Bool.not_false, Bool.cond_false, Bool.cond_true, b0, a1, exp_shiftSet_swap,
      show -(-j₀ - 1) = j₀ + 1 by ring]
  · rw [wall, wall, Bool.not_true, Bool.cond_true, Bool.cond_false, b1, a0, exp_shiftSet_swap, neg_neg]

/-! ## The lifts of the curve of the chart fill the bands -/

variable {c : Contour} {T : ℂ → ℝ} {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} {τ : ℝ → ℝ}

include hv hd in
/-- The part of the curve of the chart before the visit of the tip, lifted, is mapped onto the part of one closed past
band which lies over the block. -/
theorem past_side (W : World k e e' S) (hS : Dense S) (FF : Full e e' S c T) (hF : LogChart f V z v F)
    (hV : pole ∉ V) (hVo : IsOpen V) (hz : pt z ∈ half) (maps : MapsTo f half V) (hβ : Lift b z J β)
    (hJ : J ⊆ unitInterval) (hJc : IsPreconnected J) (hJne : J.Nonempty) (fin : ∀ s ∈ J, f (b.run s) ≠ pole)
    (ends : ∀ s ∈ closure J, b.run s ∈ half → b.run s ≠ pt z → s ∈ J) (hτ : ContinuousOn τ J)
    (hlt : ∀ s ∈ J, τ s < T v) (hc : ∀ s ∈ J, f (b.run s) = pt (c.η (τ s)))
    (cover : ∀ t < T v, pt (c.η t) ∈ V → ∃ s ∈ J, f (b.run s) = pt (c.η t)) :
    ∃ n : ℤ, F '' (β '' J ∩ left) = closure (Bnd e e' d n v) ∩ logSet V v := by
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 hJc
  have : Nonempty J := hJne.to_subtype
  have eq : ∀ s ∈ J, ∀ t, f (b.run s) = pt (c.η t) → Complex.exp (F (β s)) + v = c.η t := fun s hs t h =>
    OnePoint.coe_injective ((exp_lift hF hβ fin s hs).symm.trans h)
  have rg : range (J.domRestrict fun s => F (β s)) = (fun s => F (β s)) '' J := (image_eq_range (fun s => F (β s)) J).symm
  obtain ⟨n, h1, h2⟩ := past_fills (X := J) (U := pt ⁻¹' V) W hS FF hv hd
    (continuousOn_lift hF hβ fin).domRestrict (τ := fun x => τ x) hτ.domRestrict (fun x => hlt x x.2)
    (fun x => eq x x.2 _ (hc x x.2)) (hVo.preimage OnePoint.continuous_coe)
    (fun t ht htU => by
      obtain ⟨s, hs, h⟩ := cover t ht htU
      exact ⟨⟨s, hs⟩, eq s hs t h⟩)
    (fun a ha haU => by
      rw [rg] at ha ⊢
      exact closed_lift hF hV hz maps hβ hJ fin ends a ha haU)
  rw [rg] at h1 h2
  refine ⟨n, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨⟨s, hs, rfl⟩, hl⟩, rfl⟩
    exact ⟨h1 ⟨s, hs, rfl⟩, hF.bij.mapsTo hl⟩
  · rintro ω ⟨hω, hL⟩
    obtain ⟨s, hs, rfl⟩ := h2 ⟨hω, hL⟩
    refine ⟨β s, ⟨mem_image_of_mem _ hs, lift_mem_left hF hV hβ hs ?_⟩, rfl⟩
    rw [exp_lift hF hβ fin s hs]
    exact hL

include hv hd in
/-- The same for the part after the visit of the tip, with the two ray families exchanged. -/
theorem future_side (W : World k e e' S) (hS : Dense S) (FF : Full e e' S c T) (hF : LogChart f V z v F)
    (hV : pole ∉ V) (hVo : IsOpen V) (hz : pt z ∈ half) (maps : MapsTo f half V) (hβ : Lift b z J β)
    (hJ : J ⊆ unitInterval) (hJc : IsPreconnected J) (hJne : J.Nonempty) (fin : ∀ s ∈ J, f (b.run s) ≠ pole)
    (ends : ∀ s ∈ closure J, b.run s ∈ half → b.run s ≠ pt z → s ∈ J) (hτ : ContinuousOn τ J)
    (hlt : ∀ s ∈ J, T v < τ s) (hc : ∀ s ∈ J, f (b.run s) = pt (c.η (τ s)))
    (cover : ∀ t, T v < t → pt (c.η t) ∈ V → ∃ s ∈ J, f (b.run s) = pt (c.η t)) :
    ∃ m : ℤ, F '' (β '' J ∩ left) = closure (Bnd e' e (1 - d) m v) ∩ logSet V v := by
  refine past_side (c := rcontour c) (T := fun u => -T u) (τ := fun s => -τ s) hv (alt_symm hd) W.sw hS
    (full_reverse W FF) hF hV hVo hz maps hβ hJ hJc hJne fin ends hτ.neg (fun s hs => neg_lt_neg (hlt s hs))
    (fun s hs => ?_) (fun t ht htV => ?_)
  · show _ = pt (c.η (- -τ s))
    rw [neg_neg]
    exact hc s hs
  · exact cover (-t) (lt_neg.1 ht) htV

end MoT.Pf.S19_N19_4bC
