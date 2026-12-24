/-
The quantum length of a curve which reaches `∞`, as a function of the sample.

If a field and a curve are measurable functions of the sample, and almost surely the curve ends at `∞` and has a common
length, then `wallLen` of them is almost everywhere measurable. The length is put together from the lengths in the shore
charts of the Borel set of parameters; no chart has to be chosen measurably.
-/
import MoT.Pf.S18_N7ma
import MoT.Pf.S18_N7mc
import MoT.Anc_3_1
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N1_1LiftMeas

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N7m

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable
local instance : MeasurableSpace C(Sph, Sph) := borel _
local instance : BorelSpace C(Sph, Sph) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- The maps which may serve as charts. -/
abbrev GoodMap := {G : C(Sph, Sph) // Good G}

theorem pt_localCoord {G : C(Sph, Sph)} (hG : PoleFree G) {z : ℂ} (hz : z ∈ H) : pt (localCoord G z) = G (pt z) := by
  have := hG z hz
  change pt (value (G (pt z))) = G (pt z)
  induction h : G (pt z) using OnePoint.rec with
  | infty => exact absurd h this
  | coe w => rfl

theorem measurable_localCoord {z : ℂ} : Measurable fun G : GoodMap => localCoord G.1 z := by
  have h : Measurable fun G : GoodMap => G.1 (pt z) :=
    ((continuous_eval_const (pt z)).comp continuous_subtype_val).measurable
  exact IGBlueprint.Lib.N1_1.measurable_value.comp h

theorem measurable_corr (γ : ℝ) {z : ℂ} (hz : z ∈ H) :
    Measurable fun G : GoodMap => corr γ (localCoord G.1) z := by
  have hd : Measurable fun G : GoodMap => deriv (localCoord G.1) z := by
    set u : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
    have hu0 : ∀ n, u n ≠ 0 := fun n => by
      rw [hu]
      exact Complex.ofReal_ne_zero.2 Nat.one_div_pos_of_nat.ne'
    have hut : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hu0⟩
      have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact this
    have hmem : ∀ n, z + u n ∈ H := fun n => by
      show (0 : ℝ) < (z + u n).im
      rw [hu, Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz
    refine measurable_of_tendsto_metrizable
      (f := fun n (G : GoodMap) => (u n)⁻¹ • (localCoord G.1 (z + u n) - localCoord G.1 z))
      (fun n => ((measurable_localCoord (z := z + u n)).sub (measurable_localCoord (z := z))).const_smul (u n)⁻¹)
      (tendsto_pi_nhds.2 fun G => ?_)
    have h := (G.2.2.1.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope_zero.1 h).comp hut
  exact (Real.measurable_log.comp hd.norm).const_mul _

theorem measurable_chgG (γ : ℝ) :
    Measurable fun p : PlaneField × GoodMap => chg γ hWin (localCoord p.2.1) p.1 := by
  refine IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (fun G : GoodMap => localCoord G.1)
    (fun G : GoodMap => corr γ (localCoord G.1)) (fun G => ?_) (fun G => ?_) (fun G => ?_) (fun z _ => ?_)
    (fun G => ?_) (fun z hz => ?_)
  · exact G.2.2.1
  · intro z hz w hw he
    refine G.2.2.2 hz hw ?_
    change G.1 (pt z) = G.1 (pt w)
    rw [← pt_localCoord G.2.1 hz, ← pt_localCoord G.2.1 hw, he]
  · exact fun _ _ => mem_univ _
  · exact measurable_localCoord
  · have hd : ContinuousOn (deriv (localCoord G.1)) H := (G.2.2.1.deriv isOpen_H).continuousOn
    have hne : ∀ z ∈ H, ‖deriv (localCoord G.1) z‖ ≠ 0 := by
      intro z hz
      refine norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H G.2.2.1 ?_ hz)
      intro x hx w hw he
      refine G.2.2.2 hx hw ?_
      change G.1 (pt x) = G.1 (pt w)
      rw [← pt_localCoord G.2.1 hx, ← pt_localCoord G.2.1 hw, he]
    exact (hd.norm.log hne).const_smul (Q γ)
  · exact measurable_corr γ hz

theorem flat_Ioo (a b : ℝ) : FlatEdge hWin (Ioo a b) := by
  refine ⟨isOpen_Ioo, fun x _ => ⟨1, one_pos, ?_⟩⟩
  rw [inter_comm]
  rfl

/-- The length on `(a, b)` of the field read in a chart. -/
def lam (γ : ℝ) (a b : ℚ) (p : PlaneField × C(Sph, Sph)) : Measure ℝ :=
  if Good p.2 then qLenOn γ (Ioo (a : ℝ) b) (chg γ hWin (localCoord p.2) p.1) else 0

theorem measurable_lam {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a b : ℚ) : Measurable (lam γ a b) := by
  have hs : MeasurableSet {p : PlaneField × C(Sph, Sph) | Good p.2} := measurableSet_good.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · let e : {p : PlaneField × C(Sph, Sph) | Good p.2} → PlaneField × GoodMap := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
    have he : Measurable e :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    have h := ((anc_3_1 hγ).2.2.2.1 hWin _ (flat_Ioo a b)).comp ((measurable_chgG γ).comp he)
    have e2 : (fun q : {p : PlaneField × C(Sph, Sph) | Good p.2} => lam γ a b q.1) =
        (fun h => edgeLen γ (Ioo (a : ℝ) b) h) ∘ (fun p : PlaneField × GoodMap =>
          chg γ hWin (localCoord p.2.1) p.1) ∘ e := by
      funext q
      have hq : Good q.1.2 := q.2
      simp only [lam, if_pos hq, Function.comp_apply, edgeLen_half]
      rfl
    change Measurable fun q : {p : PlaneField × C(Sph, Sph) | Good p.2} => lam γ a b q.1
    rw [e2]
    exact h
  · have e2 : (fun q : ({p : PlaneField × C(Sph, Sph) | Good p.2}ᶜ : Set _) => lam γ a b q.1) = fun _ => 0 := by
      funext q
      have hq : ¬ Good q.1.2 := q.2
      simp only [lam, if_neg hq]
    change Measurable fun q : ({p : PlaneField × C(Sph, Sph) | Good p.2}ᶜ : Set _) => lam γ a b q.1
    rw [e2]
    exact measurable_const

theorem lam_compl (γ : ℝ) (a b : ℚ) (p : PlaneField × C(Sph, Sph)) : lam γ a b p (Ioo (a : ℝ) b)ᶜ = 0 := by
  unfold lam qLenOn
  split_ifs with h1 h2
  · exact h2.choose_spec.1
  · rfl
  · rfl

theorem lam_lt_top (γ : ℝ) (a b : ℚ) (p : PlaneField × C(Sph, Sph)) {K : Set ℝ} (hK : IsCompact K)
    (hKJ : K ⊆ Ioo (a : ℝ) b) : lam γ a b p K < ⊤ := by
  unfold lam qLenOn
  split_ifs with h1 h2
  · exact h2.choose_spec.2.1 K hK hKJ
  · simp
  · simp

instance : PolishSpace C(Sph, Sph) := by
  let _ := IGBlueprint.Lib.CurveBorel.sphMetric
  infer_instance

/-- The parameters of a chart: the map, the times and the edge. -/
abbrev Par := C(Sph, Sph) × C(ℝ, ℝ) × ℚ × ℚ

theorem exists_kernel {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {X : Type} [MeasurableSpace X] {H : X → PlaneField}
    (hH : Measurable H) : ∃ κ : Kernel (X × Par) ℝ, IsSFiniteKernel κ ∧
      ∀ x y, κ (x, y) = ((lam γ y.2.2.1 y.2.2.2 (H x, y.1)).restrict (Ioo (y.2.2.1 : ℝ) y.2.2.2)).map y.2.1 := by
  have key : ∀ c : ℚ × ℚ, ∃ κ : Kernel (X × Par) ℝ, IsSFiniteKernel κ ∧ ∀ p : X × Par,
      κ p = ((lam γ c.1 c.2 (H p.1, p.2.1)).restrict (Ioo (c.1 : ℝ) c.2)).map p.2.2.1 := by
    intro c
    set m : X × Par → Measure ℝ := fun p => (lam γ c.1 c.2 (H p.1, p.2.1)).restrict (Ioo (c.1 : ℝ) c.2) with hm
    have hmm : Measurable m := by
      have h0 : Measurable fun p : X × Par => lam γ c.1 c.2 (H p.1, p.2.1) :=
        (measurable_lam hγ c.1 c.2).comp ((hH.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
      simp only [hm, Measure.restrict_apply ht]
      exact (Measure.measurable_coe (ht.inter measurableSet_Ioo)).comp h0
    set K : ℕ → Set ℝ := fun n => Nat.casesOn n (Ioo (c.1 : ℝ) c.2)ᶜ
      fun k => Icc ((c.1 : ℝ) + 1 / (k + 1)) ((c.2 : ℝ) - 1 / (k + 1)) with hK
    have hKm : ∀ n, MeasurableSet (K n) := fun n => by
      cases n with
      | zero => exact measurableSet_Ioo.compl
      | succ k => exact measurableSet_Icc
    have hIcc : ∀ k : ℕ, Icc ((c.1 : ℝ) + 1 / (k + 1)) ((c.2 : ℝ) - 1 / (k + 1)) ⊆ Ioo (c.1 : ℝ) c.2 := by
      intro k s hs
      have : (0 : ℝ) < 1 / (k + 1) := Nat.one_div_pos_of_nat
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsf : IsSFiniteKernel (⟨m, hmm⟩ : Kernel (X × Par) ℝ) := by
      refine sfinite_of_cover m hmm K hKm (fun p n => ?_) (fun p => ?_)
      · cases n with
        | zero =>
          change m p (Ioo (c.1 : ℝ) c.2)ᶜ < ⊤
          rw [hm]
          dsimp only
          rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
          exact ENNReal.zero_lt_top
        | succ k => exact (Measure.restrict_apply_le _ _).trans_lt (lam_lt_top γ c.1 c.2 _ isCompact_Icc (hIcc k))
      · have hcov : ⋃ n, K n = univ := by
          refine eq_univ_of_forall fun s => mem_iUnion.2 ?_
          by_cases hs : s ∈ Ioo (c.1 : ℝ) c.2
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2))
            refine ⟨k + 1, ?_, ?_⟩
            · have := hk.le.trans (min_le_left _ _)
              linarith
            · have := hk.le.trans (min_le_right _ _)
              linarith
          · exact ⟨0, hs⟩
        rw [hcov, compl_univ, measure_empty]
    have hu : Measurable fun q : (X × Par) × ℝ => q.1.2.2.1 q.2 := by
      have h : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := continuous_eval
      exact h.measurable.comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        measurable_snd)
    obtain ⟨κ, hκ, he⟩ := exists_kernel_map (⟨m, hmm⟩ : Kernel (X × Par) ℝ) (fun p s => p.2.2.1 s) hu
    exact ⟨κ, hκ, he⟩
  choose κ hκ he using key
  have hset : ∀ c : ℚ × ℚ, MeasurableSet {p : X × Par | p.2.2.2 = c} := fun c =>
    (measurableSet_singleton c).preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let η : ℚ × ℚ → Kernel (X × Par) ℝ := fun c => Kernel.piecewise (hset c) (κ c) 0
  have hη : ∀ c, IsSFiniteKernel (η c) := fun c => by
    have := hκ c
    exact inferInstanceAs (IsSFiniteKernel (Kernel.piecewise (hset c) (κ c) 0))
  have : ∀ c, IsSFiniteKernel (η c) := hη
  refine ⟨Kernel.sum η, inferInstance, fun x y => ?_⟩
  have h0 : ∀ c, c ≠ y.2.2 → η c (x, y) = 0 := fun c hc => by
    rw [Kernel.piecewise_apply, if_neg (show (x, y) ∉ {p : X × Par | p.2.2.2 = c} from Ne.symm hc)]
    rfl
  have h1 : η y.2.2 (x, y) = κ y.2.2 (x, y) := by
    rw [Kernel.piecewise_apply, if_pos (show (x, y) ∈ {p : X × Par | p.2.2.2 = y.2.2} from rfl)]
  rw [Kernel.sum_apply]
  have hs : Measure.sum (fun c => η c (x, y)) = η y.2.2 (x, y) := by
    ext s hsm
    rw [Measure.sum_apply _ hsm]
    exact tsum_eq_single y.2.2 fun c hc => by rw [h0 c hc]; rfl
  rw [hs, h1]
  exact he y.2.2 (x, y)

/-- **The length is measurable.** -/
theorem aemeasurable_wallLen {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {H : X → PlaneField} (hH : Measurable H) {A : X → Curve} (hA : Measurable A)
    (h : ∀ᵐ x ∂μ, (A x).finish = pole ∧ ∃ ν, IsCommonLength γ (H x) (A x) ν) :
    AEMeasurable (fun x => wallLen γ (H x) (A x)) μ := by
  obtain ⟨κ, hκs, hκ⟩ := exists_kernel hγ hH
  have hrep : Measurable fun x => (A x).rep := IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
  set E : Set (X × Par) := {p | Chart (A p.1).rep p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} with hE
  have hEm : MeasurableSet E := by
    have e : E = ⋃ c : ℚ × ℚ, {p : X × Par | p.2.2.2 = c} ∩
        (fun p : X × Par => ((A p.1).rep, p.2.1, p.2.2.1)) ⁻¹'
          {q : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | Chart q.1 q.2.1 q.2.2 c.1 c.2} := by
      ext p
      simp only [hE, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h => ⟨p.2.2.2, rfl, h⟩, fun ⟨c, hc, h⟩ => by subst hc; exact h⟩
    rw [e]
    refine MeasurableSet.iUnion fun c => MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton c).preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
    · exact (measurableSet_chart_at c.1 c.2).preimage ((hrep.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hcoe : Measurable fun q : ℚ => (q : ℝ) := measurable_of_countable _
  have hev : ∀ e : Par → ℚ, Measurable e → Measurable fun y : Par => y.2.1 (e y : ℝ) := fun e he => by
    have h : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := continuous_eval
    exact h.measurable.comp ((measurable_fst.comp measurable_snd).prodMk (hcoe.comp he))
  -- the common length, read in a chart
  have hchart : ∀ x, (∃ ν, IsCommonLength γ (H x) (A x) ν) → ∀ y : Par, (x, y) ∈ E →
      (wallLen γ (H x) (A x)).restrict (y.2.1 '' Ioo (y.2.2.1 : ℝ) y.2.2.2) = κ (x, y) ∧
        y.2.1 '' Ioo (y.2.2.1 : ℝ) y.2.2.2 = Ioo (y.2.1 y.2.2.1) (y.2.1 y.2.2.2) := by
    rintro x ⟨ν, hν⟩ y hy
    have hy' : Chart (A x).rep y.1 y.2.1 y.2.2.1 y.2.2.2 := hy
    have hs := sound hy'
    obtain ⟨hab, hg, -, -, -, hmono, -, -, -⟩ := hy'
    constructor
    · rw [wallLen_eq hν, (hν .left).2 _ _ _ hs, hκ]
      simp only [lam, if_pos hg]
    · refine Subset.antisymm ?_ (intermediate_value_Ioo hab.le y.2.1.continuous.continuousOn)
      rintro _ ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      exact ⟨hmono (left_mem_Icc.2 hab.le) hs' hs.1, hmono hs' (right_mem_Icc.2 hab.le) hs.2⟩
  refine aemeasurable_of_cover E (fun y => y.2.1 (y.2.2.1 : ℝ)) (fun y => y.2.1 (y.2.2.2 : ℝ)) μ hEm
    (hev _ (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (hev _ (measurable_snd.comp (measurable_snd.comp measurable_snd))) κ
    (fun x => wallLen γ (H x) (A x)) ?_ ?_ ?_
  · filter_upwards [h] with x hx
    obtain ⟨hfin, ν, hν⟩ := hx
    have hsub : seen (A x) .left ⊆ covered E (fun y => y.2.1 (y.2.2.1 : ℝ)) (fun y => y.2.1 (y.2.2.2 : ℝ)) x := by
      rintro t ⟨F, J, v, hs, ht⟩
      obtain ⟨G, u, a, b, hc, htm⟩ := complete hfin hs ht
      exact mem_iUnion₂.2 ⟨(G, u, a, b), hc, htm⟩
    refine measure_mono_null (compl_subset_compl.2 hsub) ?_
    rw [wallLen_eq hν]
    exact (hν .left).1
  · filter_upwards [h] with x hx y hy
    obtain ⟨h1, h2⟩ := hchart x hx.2 y hy
    rw [← h2, h1]
  · filter_upwards [h] with x hx y hy K hKsub hKc
    obtain ⟨h1, h2⟩ := hchart x hx.2 y hy
    have hy' : Chart (A x).rep y.1 y.2.1 y.2.2.1 y.2.2.2 := hy
    obtain ⟨hab, -, -, -, -, hmono, -, -, -⟩ := hy'
    rw [← Measure.restrict_eq_self (wallLen γ (H x) (A x)) (h2.symm ▸ hKsub), h1, hκ,
      Measure.map_apply y.2.1.continuous.measurable hKc.measurableSet,
      Measure.restrict_apply (hKc.measurableSet.preimage y.2.1.continuous.measurable)]
    set T : Set ℝ := y.2.1 ⁻¹' K ∩ Icc (y.2.2.1 : ℝ) y.2.2.2 with hT
    have hTc : IsCompact T := isCompact_Icc.inter_left (hKc.isClosed.preimage y.2.1.continuous)
    have hTJ : T ⊆ Ioo (y.2.2.1 : ℝ) y.2.2.2 := by
      rintro s ⟨hsK, hs⟩
      have h3 := hKsub hsK
      refine ⟨lt_of_le_of_ne hs.1 fun e => ?_, lt_of_le_of_ne hs.2 fun e => ?_⟩
      · rw [← e] at h3
        exact lt_irrefl _ h3.1
      · rw [e] at h3
        exact lt_irrefl _ h3.2
    refine lt_of_le_of_lt (measure_mono ?_) (lam_lt_top γ y.2.2.1 y.2.2.2 (H x, y.1) hTc hTJ)
    exact fun s hs => ⟨hs.1, Ioo_subset_Icc_self hs.2⟩

end MoT.Pf.S18_N7m
