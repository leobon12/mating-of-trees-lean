/- The records of an interval, the exterior records and the normalization are Borel functions of the
curve. Each value is read off a Borel set of pairs (curve, conformal map) with one map over each
curve; the projection of such a set is Borel. The maps are of the unit disk for the records and of
`{|w| > 1}` for the normalization. -/
import MoT.Sec23Words
import MoT.Pf.S23_T1a
import MoT.Pf.S23_T1b

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open MoT.Sec23
open MoT.Pf.S23_C1 (out exterior_exists)

namespace MoT.Pf.S23_T1

local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩

/-! ### Passing to `C(ℝ, ℂ)` -/

/-- A family of continuous paths with measurable values is a measurable family in `C(ℝ, ℂ)`. -/
theorem measurable_path {Ω : Type*} [MeasurableSpace Ω] (η : Ω → ℝ → ℂ)
    (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable fun ω => (⟨η ω, hc ω⟩ : C(ℝ, ℂ)) := by
  let ev : C(ℝ, ℂ) → ℚ → ℂ := fun f q => f q
  have hev : Continuous ev := continuous_pi fun q => continuous_eval_const (q : ℝ)
  have hinj : Function.Injective ev := fun f g h =>
    DFunLike.coe_injective (Rat.denseRange_cast.equalizer f.continuous g.continuous h)
  refine (hev.measurableEmbedding hinj).measurable_comp_iff.1 ?_
  exact measurable_pi_iff.2 fun q => hm q

/-! ### Closed conditions on a curve -/

theorem isClosed_subset_image (L : Set ℂ) {a b : ℝ} :
    IsClosed {f : C(ℝ, ℂ) | L ⊆ f '' Icc a b} := by
  have : {f : C(ℝ, ℂ) | L ⊆ f '' Icc a b} = ⋂ z ∈ L, {f | ∃ t ∈ Icc a b, f t = z} := by
    ext f; simp only [mem_iInter]; rfl
  rw [this]
  exact isClosed_biInter fun z _ => isClosed_exists_mem (S := {p : ℝ × C(ℝ, ℂ) | p.2 p.1 = z})
    isCompact_Icc (isClosed_eq (continuous_eval.comp (continuous_snd.prodMk continuous_fst))
      continuous_const)

theorem isClosed_mem_image {X : Type*} [TopologicalSpace X] {g : X → ℂ} (hg : Continuous g)
    {f : X → C(ℝ, ℂ)} (hf : Continuous f) (a b : ℝ) :
    IsClosed {x : X | g x ∈ f x '' Icc a b} :=
  isClosed_exists_mem (S := {p : ℝ × X | f p.2 p.1 = g p.2}) isCompact_Icc
    (isClosed_eq (continuous_eval.comp ((hf.comp continuous_snd).prodMk continuous_fst))
      (hg.comp continuous_snd))

/-! ### The record of an interval -/

/-- The value of the record for the three times `s`, `t`, `u`. -/
def val (a b s t u : ℝ) (f : C(ℝ, ℂ)) : OnePoint ℂ :=
  recValue (connectedComponentIn (interior (f '' Icc a b)) (f s)) (f s) (f t) (f u)

theorem _root_.MoT.Sec23.IsChart.congr {U : Set ℂ} {x y : ℂ} {φ ψ : ℂ → ℂ}
    (h : IsChart U x y φ) (he : EqOn ψ φ (ball 0 1)) : IsChart U x y ψ := by
  obtain ⟨hd, hi, him, h0, s, hs0, hs1, hs⟩ := h
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  exact ⟨hd.congr he, hi.congr he.symm, he.image_eq.trans him,
    (he (mem_ball_self one_pos)).trans h0, s, hs0, hs1, (he hmem).trans hs⟩

theorem measurable_val (a b s t u : ℝ) : Measurable (val a b s t u) := by
  set D : Set ℂ := ball 0 1 with hD
  have hDo : IsOpen D := isOpen_ball
  have := hDo.locallyCompactSpace
  have : PolishSpace D := hDo.polishSpace
  let : MeasurableSpace C(D, ℂ) := borel _
  have : BorelSpace C(D, ℂ) := ⟨rfl⟩
  let o : D := ⟨0, mem_ball_self one_pos⟩
  have h1 : MeasurableSet {p : C(ℝ, ℂ) × C(D, ℂ) | range p.2 ⊆ p.1 '' Icc a b} := by
    have : {p : C(ℝ, ℂ) × C(D, ℂ) | range p.2 ⊆ p.1 '' Icc a b}
        = ⋂ w : D, {p | p.2 w ∈ p.1 '' Icc a b} := by
      ext p; simp only [mem_iInter]; exact range_subset_iff
    rw [this]
    exact (isClosed_iInter fun w => isClosed_mem_image
      ((continuous_eval_const w).comp continuous_snd) continuous_fst a b).measurableSet
  have hM := measurableSet_component (Y := C(ℝ, ℂ)) hDo (convex_ball _ _).isPreconnected o
    (fun f => f '' Icc a b) h1 (fun c r => (isClosed_subset_image _).measurableSet)
  -- curve, map, and the places of the two further points
  let S : Set (C(ℝ, ℂ) × C(D, ℂ) × D × D) :=
    {p | (DifferentiableOn ℂ (ext p.2.1) D ∧ Function.Injective p.2.1 ∧
        range p.2.1 = connectedComponentIn (interior (p.1 '' Icc a b)) (p.2.1 o)) ∧
      p.2.1 o = p.1 s ∧ ((p.2.2.1 : ℂ).im = 0 ∧ 0 < (p.2.2.1 : ℂ).re) ∧
      p.2.1 p.2.2.1 = p.1 t ∧ p.2.1 p.2.2.2 = p.1 u}
  have hev : ∀ q : ℝ, Measurable fun p : C(ℝ, ℂ) × C(D, ℂ) × D × D => p.1 q := fun q =>
    ((continuous_eval_const q).comp continuous_fst).measurable
  have hΦ : ∀ g : C(ℝ, ℂ) × C(D, ℂ) × D × D → D, Continuous g →
      Measurable fun p : C(ℝ, ℂ) × C(D, ℂ) × D × D => p.2.1 (g p) := fun g hg =>
    (continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk hg)).measurable
  have hv : Continuous fun p : C(ℝ, ℂ) × C(D, ℂ) × D × D => (p.2.2.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hS : MeasurableSet S := by
    have hA : MeasurableSet {p : C(ℝ, ℂ) × C(D, ℂ) × D × D |
        DifferentiableOn ℂ (ext p.2.1) D ∧ Function.Injective p.2.1 ∧
          range p.2.1 = connectedComponentIn (interior (p.1 '' Icc a b)) (p.2.1 o)} :=
      hM.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    refine hA.inter ((measurableSet_eq_fun (hΦ _ continuous_const) (hev s)).inter
      (((measurableSet_eq_fun (Complex.measurable_im.comp hv.measurable) measurable_const).inter
        (measurableSet_lt measurable_const (Complex.measurable_re.comp hv.measurable))).inter
      ((measurableSet_eq_fun (hΦ _ ?_) (hev t)).inter
        (measurableSet_eq_fun (hΦ _ ?_) (hev u)))))
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  -- a chart and its points are a point of `S`
  have hchart : ∀ (f : C(ℝ, ℂ)) (Φ : C(D, ℂ)) (v w : D), (f, Φ, v, w) ∈ S →
      IsChart (connectedComponentIn (interior (f '' Icc a b)) (f s)) (f s) (f t) (ext Φ) ∧
        f u ∈ connectedComponentIn (interior (f '' Icc a b)) (f s) ∧ Φ w = f u := by
    rintro f Φ v w ⟨⟨hd, hi, hr⟩, h0, ⟨him, hre⟩, hvt, hwu⟩
    dsimp only at hd hi hr h0 him hre hvt hwu
    rw [h0] at hr
    have hvn : ‖(v : ℂ)‖ < 1 := mem_ball_zero_iff.1 v.2
    have hvr : (((v : ℂ).re : ℝ) : ℂ) = v := Complex.ext (by simp) (by simp [him])
    refine ⟨⟨hd, (injOn_ext_iff Φ).2 hi, (image_ext Φ).trans hr, ?_, (v : ℂ).re, hre, ?_, ?_⟩,
      hr ▸ ⟨w, hwu⟩, hwu⟩
    · rw [← h0]; exact ext_coe Φ o
    · exact lt_of_le_of_lt (Complex.re_le_norm _) hvn
    · rw [hvr, ext_coe, hvt]
  have hex : ∀ (f : C(ℝ, ℂ)) (φ : ℂ → ℂ) (z : ℂ),
      IsChart (connectedComponentIn (interior (f '' Icc a b)) (f s)) (f s) (f t) φ →
      z ∈ connectedComponentIn (interior (f '' Icc a b)) (f s) → f u = z →
      ∃ (Φ : C(D, ℂ)) (v w : D), (f, Φ, v, w) ∈ S ∧ φ w = f u := by
    intro f φ z hφ hz hzu
    subst hzu
    have hφc : ContinuousOn φ D := hφ.1.continuousOn
    have he := eqOn_ext_res (Ω := D) hφc
    obtain ⟨hd, hi, himg, h0, r, hr0, hr1, hr⟩ := hφ.congr he
    have hrm : (r : ℂ) ∈ D := by
      rwa [hD, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hz' := hz
    rw [← hφ.2.2.1] at hz'
    obtain ⟨w, hw, hwu⟩ := hz'
    have hrange : range (res φ hφc) = connectedComponentIn (interior (f '' Icc a b)) (f s) :=
      (image_ext _).symm.trans himg
    have hΦ0 : res φ hφc o = f s := (ext_coe (res φ hφc) o).symm.trans h0
    refine ⟨res φ hφc, ⟨r, hrm⟩, ⟨w, hw⟩, ⟨⟨hd, (injOn_ext_iff _).1 hi, ?_⟩, hΦ0, ?_, ?_, hwu⟩,
      hwu⟩
    · dsimp only; rw [hΦ0]; exact hrange
    · exact ⟨Complex.ofReal_im r, by simpa only [Complex.ofReal_re] using hr0⟩
    · exact (ext_coe (res φ hφc) ⟨r, hrm⟩).symm.trans hr
  have hinj : ∀ (B : Set ℂ), InjOn Prod.fst (S ∩ {p | (p.2.2.2 : ℂ) ∈ B}) := by
    rintro B ⟨f, Φ, v, w⟩ ⟨h, -⟩ ⟨f', Φ', v', w'⟩ ⟨h', -⟩ (rfl : f = f')
    obtain ⟨hc, -, hwu⟩ := hchart _ _ _ _ h
    obtain ⟨hc', -, hwu'⟩ := hchart _ _ _ _ h'
    have hΦ' : Φ = Φ' := ContinuousMap.ext fun x => by
      rw [← ext_coe Φ x, ← ext_coe Φ' x]; exact hc.eqOn hc' x.2
    subst hΦ'
    have hvt : Φ v = f t := h.2.2.2.1
    have hvt' : Φ v' = f t := h'.2.2.2.1
    have hi : Function.Injective Φ := h.1.2.1
    rw [hi (hvt.trans hvt'.symm), hi (hwu.trans hwu'.symm)]
  have himage : ∀ B : Set ℂ, val a b s t u ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)
      = Prod.fst '' (S ∩ {p | (p.2.2.2 : ℂ) ∈ B}) := by
    intro B
    ext f
    constructor
    · rintro ⟨x, hxB, hx⟩
      unfold val recValue at hx
      split_ifs at hx with h
      · have hφ := h.2.choose_spec
        have hz' := h.1
        rw [← hφ.2.2.1] at hz'
        obtain ⟨Φ, v, w, hmem, hw⟩ := hex f _ _ hφ h.1 rfl
        have hwx : (w : ℂ) = x := by
          rw [OnePoint.coe_eq_coe.1 hx]
          exact hφ.2.1 w.2 (Function.invFunOn_mem hz') (hw.trans (Function.invFunOn_eq hz').symm)
        exact ⟨(f, Φ, v, w), ⟨hmem, show (w : ℂ) ∈ B from hwx ▸ hxB⟩, rfl⟩
      · exact absurd hx (OnePoint.coe_ne_infty x)
    · rintro ⟨⟨f', Φ, v, w⟩, ⟨h, hB⟩, rfl⟩
      obtain ⟨hc, hz, hwu⟩ := hchart _ _ _ _ h
      refine ⟨w, hB, ?_⟩
      have hwe : ext Φ w = f' u := (ext_coe Φ w).trans hwu
      have hex' : ∃ x ∈ ball (0 : ℂ) 1, ext Φ x = f' u := ⟨w, w.2, hwe⟩
      show _ = val a b s t u f'
      rw [val, recValue_of_chart hc hz]
      congr 1
      exact hc.2.1 w.2 (Function.invFunOn_mem hex') (hwe.trans (Function.invFunOn_eq hex').symm)
  have hpre : ∀ B : Set ℂ, MeasurableSet B →
      MeasurableSet (val a b s t u ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)) := by
    intro B hB
    rw [himage B]
    refine (hS.inter (hB.preimage ?_)).image_of_measurable_injOn measurable_fst (hinj B)
    exact (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  intro T hT
  have hsplit : val a b s t u ⁻¹' T
      = val a b s t u ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' T)) ∪
        {f | OnePoint.infty ∈ T ∧ f ∈ (val a b s t u ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' univ))ᶜ} := by
    ext f
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_compl_iff, image_univ]
    induction h : val a b s t u f using OnePoint.rec with
    | infty =>
      have h1 : (OnePoint.infty : OnePoint ℂ) ∉ range ((↑) : ℂ → OnePoint ℂ) :=
        OnePoint.infty_notMem_range_coe
      have h2 : (OnePoint.infty : OnePoint ℂ) ∉
          ((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) :=
        fun h' => h1 (image_subset_range _ _ h')
      tauto
    | coe x =>
      have h1 : (x : OnePoint ℂ) ∈ range ((↑) : ℂ → OnePoint ℂ) := mem_range_self x
      have h2 : (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' T)
          ↔ (x : OnePoint ℂ) ∈ T := by
        rw [image_preimage_eq_inter_range, mem_inter_iff, and_iff_left h1]
      tauto
  rw [hsplit]
  refine (hpre _ (hT.preimage OnePoint.continuous_coe.measurable)).union ?_
  exact (MeasurableSet.const _).inter (hpre _ MeasurableSet.univ).compl

theorem measurable_intervalRec {Ω ι : Type*} [MeasurableSpace Ω] (q : ι → ℝ) (a b : ℝ)
    (η : Ω → ℝ → ℂ) (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable fun ω => intervalRec q a b (η ω) := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold intervalRec
  split_ifs
  · exact (measurable_val a b (q k.1) (q k.2.1) (q k.2.2)).comp (measurable_path η hm hc)
  · exact measurable_const

theorem t23_1_rec {Ω ι : Type*} [MeasurableSpace Ω] (q : ι → ℝ) (a b : ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable fun ω => intervalRec q a b (η ω) :=
  measurable_intervalRec q a b η hm hc

theorem t23_1_exterior {Ω ι : Type*} [MeasurableSpace Ω] (q : ι → ℝ) (a : ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable (fun ω => pastRec q a (η ω)) ∧ Measurable (fun ω => futureRec q a (η ω)) :=
  ⟨measurable_pi_iff.2 fun _ => measurable_intervalRec q _ _ η hm hc,
    measurable_pi_iff.2 fun _ => measurable_intervalRec q _ _ η hm hc⟩

/-! ### The normalization -/

/-- The outside of the closed unit disk. -/
def Out : Set ℂ := {w : ℂ | 1 < ‖w‖}

theorem isOpen_Out : IsOpen Out := isOpen_lt continuous_const continuous_norm

/-- The condition `F w - a w → b` at infinity is Borel in the map of `Out` and `(a, b)`. -/
theorem measurableSet_expansion [MeasurableSpace C(Out, ℂ)] [BorelSpace C(Out, ℂ)] :
    MeasurableSet {p : C(Out, ℂ) × ℂ × ℂ |
      Tendsto (fun w => ext p.1 w - p.2.1 * w) (Bornology.cobounded ℂ) (𝓝 p.2.2)} := by
  have := isOpen_Out.locallyCompactSpace
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Out
  have hbasis : (Bornology.cobounded ℂ).HasBasis (fun _ : ℕ => True)
      (fun m => {w : ℂ | (m : ℝ) + 1 < ‖w‖}) := by
    refine ⟨fun S => ?_⟩
    rw [← comap_norm_atTop, mem_comap]
    constructor
    · rintro ⟨T, hT, hsub⟩
      obtain ⟨M, hM⟩ := mem_atTop_sets.1 hT
      obtain ⟨m, hm⟩ := exists_nat_ge M
      exact ⟨m, trivial, fun w hw => hsub (hM _ (hm.trans ((lt_add_one _).le.trans (le_of_lt hw))))⟩
    · rintro ⟨m, -, hsub⟩
      exact ⟨Ioi ((m : ℝ) + 1), Ioi_mem_atTop _, hsub⟩
  have key : {p : C(Out, ℂ) × ℂ × ℂ |
      Tendsto (fun w => ext p.1 w - p.2.1 * w) (Bornology.cobounded ℂ) (𝓝 p.2.2)} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ w ∈ D, {p | (m : ℝ) + 1 < ‖(w : ℂ)‖ →
        ‖p.1 w - p.2.1 * (w : ℂ) - p.2.2‖ ≤ 1 / ((k : ℝ) + 1)} := by
    ext ⟨Φ, a, b⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨m, -, hm⟩ := hbasis.eventually_iff.1 (Metric.tendsto_nhds.1 h _ hk)
      refine ⟨m, fun w _ hw => ?_⟩
      have := hm hw
      rw [dist_eq_norm, ext_coe] at this
      exact this.le
    · intro h
      refine Metric.tendsto_nhds.2 fun ε hε => hbasis.eventually_iff.2 ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      refine ⟨m, trivial, fun z hz => ?_⟩
      have hzO : z ∈ Out := by
        have : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
        exact lt_of_le_of_lt this hz
      set W : Set Out := {w | (m : ℝ) + 1 < ‖(w : ℂ)‖} with hW
      have hWo : IsOpen W :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
      set C : Set Out := {w | ‖Φ w - a * (w : ℂ) - b‖ ≤ 1 / ((k : ℝ) + 1)} with hC
      have hCc : IsClosed C := isClosed_le (continuous_norm.comp
        ((Φ.continuous.sub (continuous_const.mul continuous_subtype_val)).sub continuous_const))
        continuous_const
      have hWC : W ⊆ C := (hDd.open_subset_closure_inter hWo).trans
        (closure_minimal (fun w hw => hm w hw.2 hw.1) hCc)
      have := hWC (show (⟨z, hzO⟩ : Out) ∈ W from hz)
      rw [dist_eq_norm, ext_coe Φ ⟨z, hzO⟩]
      exact lt_of_le_of_lt this hk
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.biInter hDc fun w _ => ?_
  by_cases hw : (m : ℝ) + 1 < ‖(w : ℂ)‖
  · simp only [hw, true_implies]
    refine (isClosed_le (continuous_norm.comp ?_) continuous_const).measurableSet
    exact (((continuous_eval_const w).comp continuous_fst).sub
      ((continuous_fst.comp continuous_snd).mul continuous_const)).sub
        (continuous_snd.comp continuous_snd)
  · simp only [hw, false_implies, ofPred_true]; exact MeasurableSet.univ

theorem measurable_normPair (e : ℕ → ℝ) (T : ℝ) :
    Measurable fun f : C(ℝ, ℂ) => normPair e T f := by
  have := isOpen_Out.locallyCompactSpace
  have : PolishSpace Out := isOpen_Out.polishSpace
  let : MeasurableSpace C(Out, ℂ) := borel _
  have : BorelSpace C(Out, ℂ) := ⟨rfl⟩
  have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  let o : Out := ⟨2, h2⟩
  set I : Set ℝ := Icc (-T) T with hI
  have hout : IsOpen {p : C(ℝ, ℂ) × ℂ | p.2 ∈ out (p.1 '' I)} := isOpen_mem_out _ _
  -- the point which fixes the rotation
  let N : C(ℝ, ℂ) → ℕ := fun f => firstOutside e (f '' I) f
  have hP : ∀ n : ℕ, MeasurableSet {f : C(ℝ, ℂ) | f (e n) ∈ out (f '' I)} := fun n =>
    (hout.preimage (continuous_id.prodMk (continuous_eval_const (e n)))).measurableSet
  have hN : Measurable N := by
    refine measurable_to_countable' fun k => ?_
    have : N ⁻¹' {k} = ({f : C(ℝ, ℂ) | f (e k) ∈ out (f '' I)} ∩
        ⋂ j < k, {f : C(ℝ, ℂ) | f (e j) ∈ out (f '' I)}ᶜ) ∪
        {f : C(ℝ, ℂ) | k = 0 ∧ f ∈ ⋂ j, {f : C(ℝ, ℂ) | f (e j) ∈ out (f '' I)}ᶜ} := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_compl_iff, mem_ofPred_eq]
      show sInf {n | f (e n) ∈ out (f '' I)} = k ↔ _
      by_cases h : {n | f (e n) ∈ out (f '' I)}.Nonempty
      · constructor
        · rintro rfl
          exact Or.inl ⟨Nat.sInf_mem h, fun j hj => Nat.notMem_of_lt_sInf hj⟩
        · rintro (⟨hk, hlt⟩ | ⟨-, hall⟩)
          · refine le_antisymm (Nat.sInf_le hk) (le_csInf h fun j hj => ?_)
            exact not_lt.1 fun hjk => hlt j hjk hj
          · obtain ⟨n, hn⟩ := h; exact absurd hn (hall n)
      · have h0 : sInf {n | f (e n) ∈ out (f '' I)} = 0 := by
          rw [not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]
        have hall : ∀ n, f (e n) ∉ out (f '' I) := fun n hn => h ⟨n, hn⟩
        rw [h0]
        constructor
        · rintro rfl; exact Or.inr ⟨rfl, hall⟩
        · rintro (⟨hk, -⟩ | ⟨rfl, -⟩)
          · exact absurd hk (hall k)
          · rfl
    rw [this]
    refine ((hP k).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hP j).compl)).union ((MeasurableSet.const _).inter
        (MeasurableSet.iInter fun j => (hP j).compl))
  let Z : C(ℝ, ℂ) → ℂ := fun f => f (e (N f))
  have hZ : Measurable Z := by
    have h : Measurable fun p : C(ℝ, ℂ) × ℕ => p.1 (e p.2) :=
      measurable_from_prod_countable_left fun n => (continuous_eval_const (e n)).measurable
    exact h.comp (measurable_id.prodMk hN)
  -- the maps
  have h1 : MeasurableSet {p : C(ℝ, ℂ) × C(Out, ℂ) | range p.2 ⊆ (p.1 '' I)ᶜ} := by
    have := isOpen_Out.locallyCompactSpace
    let E : CompactExhaustion Out := CompactExhaustion.choice Out
    have : {p : C(ℝ, ℂ) × C(Out, ℂ) | range p.2 ⊆ (p.1 '' I)ᶜ}
        = ⋂ m, {p | ∃ q ∈ E m ×ˢ I, p.2 q.1 = p.1 q.2}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, range_subset_iff]
      constructor
      · rintro h m ⟨⟨w, t⟩, ⟨-, ht⟩, hwt⟩
        exact h w ⟨t, ht, hwt.symm⟩
      · rintro h w ⟨t, ht, hwt⟩
        obtain ⟨m, hm⟩ := E.exists_mem w
        exact h m ⟨(w, t), ⟨hm, ht⟩, hwt.symm⟩
    rw [this]
    refine MeasurableSet.iInter fun m => (IsClosed.measurableSet ?_).compl
    refine isClosed_exists_mem (S := {q : (Out × ℝ) × (C(ℝ, ℂ) × C(Out, ℂ)) |
      q.2.2 q.1.1 = q.2.1 q.1.2}) ((E.isCompact m).prod isCompact_Icc) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst))
    · exact continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
  have hdisk : ∀ (c : ℂ) (r : ℝ), MeasurableSet {f : C(ℝ, ℂ) | closedBall c r ⊆ (f '' I)ᶜ} := by
    intro c r
    have : {f : C(ℝ, ℂ) | closedBall c r ⊆ (f '' I)ᶜ}
        = {f | ∃ t ∈ I, f t ∈ closedBall c r}ᶜ := by
      ext f
      simp only [mem_compl_iff, mem_ofPred_eq]
      constructor
      · rintro h ⟨t, ht, htc⟩; exact h htc (mem_image_of_mem _ ht)
      · rintro h z hz ⟨t, ht, rfl⟩; exact h ⟨t, ht, hz⟩
    rw [this]
    refine (IsClosed.measurableSet ?_).compl
    exact isClosed_exists_mem (S := {p : ℝ × C(ℝ, ℂ) | p.2 p.1 ∈ closedBall c r}) isCompact_Icc
      (isClosed_closedBall.preimage
        (continuous_eval.comp (continuous_snd.prodMk continuous_fst)))
  have hM := measurableSet_component (Y := C(ℝ, ℂ)) isOpen_Out
    (isPreconnected_norm_gt zero_le_one) o (fun f => (f '' I)ᶜ) h1 hdisk
  have hnt : IsOpen {f : C(ℝ, ℂ) | (f '' I).Nontrivial} := by
    have : {f : C(ℝ, ℂ) | (f '' I).Nontrivial} = ⋃ s ∈ I, ⋃ t ∈ I, {f | f s ≠ f t} := by
      ext f
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, h⟩; exact ⟨s, hs, t, ht, h⟩
      · rintro ⟨s, hs, t, ht, h⟩
        exact ⟨_, mem_image_of_mem _ hs, _, mem_image_of_mem _ ht, h⟩
    rw [this]
    exact isOpen_biUnion fun s _ => isOpen_biUnion fun t _ =>
      isOpen_ne_fun (continuous_eval_const s) (continuous_eval_const t)
  -- curve, map, the point of `(1, ∞)`, and `(a, b)`
  let S : Set (C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ) :=
    {p | (p.1 '' I).Nontrivial ∧ (DifferentiableOn ℂ (ext p.2.1) Out ∧ Function.Injective p.2.1 ∧
        range p.2.1 = connectedComponentIn (interior (p.1 '' I)ᶜ) (p.2.1 o)) ∧
      p.2.1 o ∈ out (p.1 '' I) ∧ p.2.2.2.1 ≠ 0 ∧
      Tendsto (fun w => ext p.2.1 w - p.2.2.2.1 * w) (Bornology.cobounded ℂ) (𝓝 p.2.2.2.2) ∧
      ((p.2.2.1 : ℂ).im = 0 ∧ 0 < (p.2.2.1 : ℂ).re) ∧ p.2.1 p.2.2.1 = Z p.1}
  have hΦ : Measurable fun p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ => p.2.1 o :=
    ((continuous_eval_const o).comp (continuous_fst.comp continuous_snd)).measurable
  have hs : Continuous fun p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ => (p.2.2.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hab : Measurable fun p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ => p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hS : MeasurableSet S := by
    have hA : MeasurableSet {p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ |
        DifferentiableOn ℂ (ext p.2.1) Out ∧ Function.Injective p.2.1 ∧
          range p.2.1 = connectedComponentIn (interior (p.1 '' I)ᶜ) (p.2.1 o)} :=
      hM.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hEv : Measurable fun p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ => p.2.1 p.2.2.1 :=
      (continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).measurable
    have hO : IsOpen {p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ | p.2.1 o ∈ out (p.1 '' I)} :=
      hout.preimage (continuous_fst.prodMk
        ((continuous_eval_const o).comp (continuous_fst.comp continuous_snd)))
    have hE : MeasurableSet {p : C(ℝ, ℂ) × C(Out, ℂ) × Out × ℂ × ℂ |
        Tendsto (fun w => ext p.2.1 w - p.2.2.2.1 * w) (Bornology.cobounded ℂ) (𝓝 p.2.2.2.2)} :=
      measurableSet_expansion.preimage ((measurable_fst.comp measurable_snd).prodMk hab)
    refine (hnt.preimage continuous_fst).measurableSet.inter (hA.inter (hO.measurableSet.inter
      (((measurableSet_eq_fun (measurable_fst.comp hab) measurable_const).compl).inter
        (hE.inter (((measurableSet_eq_fun (Complex.measurable_im.comp hs.measurable)
          measurable_const).inter (measurableSet_lt measurable_const
            (Complex.measurable_re.comp hs.measurable))).inter
              (measurableSet_eq_fun hEv (hZ.comp measurable_fst)))))))
  -- the outside of a connected set is a component of its complement
  have hcomp : ∀ f : C(ℝ, ℂ), (f '' I).Nontrivial → ∀ z ∈ out (f '' I),
      out (f '' I) = connectedComponentIn (interior (f '' I)ᶜ) z := by
    intro f hn z hz
    have hAc : IsCompact (f '' I) := isCompact_Icc.image f.continuous
    have hne : I.Nonempty := hn.nonempty.of_image
    have hAconn : IsConnected (f '' I) :=
      (isConnected_Icc (nonempty_Icc.1 hne)).image _ f.continuous.continuousOn
    rw [hAc.isClosed.isOpen_compl.interior_eq]
    obtain ⟨F, a, b, -, hd, -, him, -⟩ := exterior_exists hAc hAconn hn
    change F '' Out = out (f '' I) at him
    refine Subset.antisymm ?_ fun v hv => ⟨connectedComponentIn_subset _ _ hv, ?_⟩
    · have hpc : IsPreconnected (out (f '' I)) :=
        him ▸ (isPreconnected_norm_gt zero_le_one).image _ hd.continuousOn
      exact hpc.subset_connectedComponentIn hz fun v hv => hv.1
    · rw [← connectedComponentIn_eq hv]; exact hz.2
  -- a point of `S` is a turned exterior map
  have hsound : ∀ (f : C(ℝ, ℂ)) (Φ : C(Out, ℂ)) (s : Out) (a b : ℂ), (f, Φ, s, a, b) ∈ S →
      (IsExtMap (f '' I) (ext Φ) a b ∧ ∃ r : ℝ, 1 < r ∧ (s : ℂ) = r ∧ ext Φ r = Z f) := by
    rintro f Φ s a b ⟨hn, ⟨hd, hi, hr⟩, ho, ha, hb, ⟨him, hre⟩, hz⟩
    dsimp only at hn hd hi hr ho ha hb him hre hz
    rw [← hcomp f hn _ ho] at hr
    have hsr : (s : ℂ) = ((s : ℂ).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hs1 : 1 < (s : ℂ).re := by
      have h : 1 < ‖(s : ℂ)‖ := s.2
      rwa [hsr, Complex.norm_real, Real.norm_of_nonneg hre.le] at h
    refine ⟨⟨ha, hd, (injOn_ext_iff Φ).2 hi, (image_ext Φ).trans hr, hb⟩, (s : ℂ).re, hs1, hsr, ?_⟩
    rw [← hsr, ext_coe, hz]
  have hinj : ∀ B : Set (ℂ × ℂ), InjOn Prod.fst (S ∩ {p | p.2.2.2 ∈ B}) := by
    rintro B ⟨f, Φ, s, a, b⟩ ⟨h, -⟩ ⟨f', Φ', s', a', b'⟩ ⟨h', -⟩ (rfl : f = f')
    obtain ⟨hF, r, hr, hsr, hz⟩ := hsound _ _ _ _ _ h
    obtain ⟨hF', r', hr', hsr', hz'⟩ := hsound _ _ _ _ _ h'
    have hn : (f '' I).Nontrivial := h.1
    have hAc : IsCompact (f '' I) := isCompact_Icc.image f.continuous
    have hAconn : IsConnected (f '' I) :=
      (isConnected_Icc (nonempty_Icc.1 hn.nonempty.of_image)).image _ f.continuous.continuousOn
    obtain ⟨rfl, rfl⟩ := IsNormalizer.unique hAc hAconn hn
      ⟨ext Φ, hF, r, hr, hz⟩ ⟨ext Φ', hF', r', hr', hz'⟩
    obtain ⟨-, hd, hi, him, hb⟩ := hF
    obtain ⟨-, hd', hi', him', hb'⟩ := hF'
    have ha : a ≠ 0 := h.2.2.2.1
    obtain ⟨u, hu, heq⟩ :=
      MoT.Pf.S23_C1.exterior_unique hAc hAconn hn ha ha hd hd' hi hi' him him' hb hb'
    have hm : ∀ t : ℝ, 1 < t → (t : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := fun t ht => by
      show 1 < ‖(t : ℂ)‖
      rwa [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.le)]
    have hus : u * r' ∈ {w : ℂ | 1 < ‖w‖} := by
      show 1 < ‖u * r'‖
      rw [norm_mul, hu, one_mul]; exact hm r' hr'
    have h12 : (r : ℂ) = u * r' :=
      hi (hm r hr) hus (by rw [hz, ← hz']; exact heq (hm r' hr'))
    have hrr : r = r' := by
      have := congrArg norm h12
      rwa [norm_mul, hu, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hr.le),
        Real.norm_of_nonneg (zero_le_one.trans hr'.le)] at this
    have hu1 : u = 1 := by
      rw [hrr] at h12
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (zero_lt_one.trans hr').ne')
        (h12.symm.trans (one_mul _).symm)
    have hΦe : Φ = Φ' := ContinuousMap.ext fun w => by
      have := heq w.2
      simp only [hu1, one_mul] at this
      rw [← ext_coe Φ w, ← ext_coe Φ' w, this]
    have hse : s = s' := Subtype.ext (by rw [hsr, hsr', hrr])
    rw [hΦe, hse]
  -- a turned exterior map is a point of `S`
  have hcompl : ∀ (f : C(ℝ, ℂ)) (a b : ℂ), IsNormalizer (f '' I) (Z f) a b →
      ∃ (Φ : C(Out, ℂ)) (s : Out), (f, Φ, s, a, b) ∈ S := by
    rintro f a b ⟨F, hF, r, hr, hz⟩
    have hn : (f '' I).Nontrivial :=
      not_subsingleton_iff.1 fun h => not_isExtMap_of_subsingleton h F a b hF
    obtain ⟨ha, hd, hi, him, hb⟩ := hF
    have hFc : ContinuousOn F Out := hd.continuousOn
    have he := eqOn_ext_res (Ω := Out) hFc
    have hrO : (r : ℂ) ∈ Out := by
      show 1 < ‖(r : ℂ)‖
      rwa [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.le)]
    have hrange : range (res F hFc) = out (f '' I) :=
      (image_ext _).symm.trans (he.image_eq.trans him)
    have ho : res F hFc o ∈ out (f '' I) := hrange ▸ mem_range_self o
    have hiO : InjOn F Out := hi
    refine ⟨res F hFc, ⟨r, hrO⟩, hn, ⟨(show DifferentiableOn ℂ F Out from hd).congr he,
      (injOn_ext_iff _).1 (hiO.congr he.symm), hrange.trans (hcomp f hn _ ho)⟩, ho, ha, ?_,
      ⟨Complex.ofReal_im r, ?_⟩, ?_⟩
    · refine hb.congr' ?_
      have : ∀ᶠ w in Bornology.cobounded ℂ, 1 < ‖w‖ :=
        (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_gt_atTop 1)
      filter_upwards [this] with w hw
      rw [he hw]
    · simpa only [Complex.ofReal_re] using zero_lt_one.trans hr
    · exact (ext_coe (res F hFc) ⟨r, hrO⟩).symm.trans ((he hrO).trans hz)
  have hvalue : ∀ f Φ s a b, (f, Φ, s, a, b) ∈ S → normPair e T f = (a, b) := by
    intro f Φ s a b h
    obtain ⟨hF, r, hr, -, hz⟩ := hsound _ _ _ _ _ h
    have hn : (f '' I).Nontrivial := h.1
    have hAc : IsCompact (f '' I) := isCompact_Icc.image f.continuous
    have hAconn : IsConnected (f '' I) :=
      (isConnected_Icc (nonempty_Icc.1 hn.nonempty.of_image)).image _ f.continuous.continuousOn
    have hN' : IsNormalizer (f '' I) (Z f) a b := ⟨ext Φ, hF, r, hr, hz⟩
    have hex : ∃ p : ℂ × ℂ, IsNormalizer (f '' I) (Z f) p.1 p.2 := ⟨(a, b), hN'⟩
    have hn' : normPair e T f = hex.choose := by
      rw [normPair]; exact dite_eq_left hex
    obtain ⟨h1, h2⟩ := IsNormalizer.unique hAc hAconn hn hex.choose_spec hN'
    rw [hn']; exact Prod.ext h1 h2
  have hnone : ∀ f : C(ℝ, ℂ), f ∉ Prod.fst '' S → normPair e T f = (1, 0) := by
    intro f hf
    rw [normPair]
    refine dite_eq_right fun ⟨p, hp⟩ => hf ?_
    obtain ⟨Φ, s, h⟩ := hcompl f p.1 p.2 hp
    exact ⟨_, h, rfl⟩
  have himage : ∀ B : Set (ℂ × ℂ), MeasurableSet B →
      MeasurableSet (Prod.fst '' (S ∩ {p | p.2.2.2 ∈ B})) := fun B hB =>
    (hS.inter (hB.preimage hab)).image_of_measurable_injOn measurable_fst (hinj B)
  intro B hB
  have : (fun f : C(ℝ, ℂ) => normPair e T f) ⁻¹' B
      = Prod.fst '' (S ∩ {p | p.2.2.2 ∈ B}) ∪
        {f | (1, 0) ∈ B ∧ f ∈ (Prod.fst '' (S ∩ {p | p.2.2.2 ∈ univ}))ᶜ} := by
    have huniv : S ∩ {p | p.2.2.2 ∈ univ} = S := by
      simp only [mem_univ, ofPred_true, inter_univ]
    rw [huniv]
    ext f
    by_cases hf : f ∈ Prod.fst '' S
    · obtain ⟨⟨f', Φ, s, a, b⟩, h, rfl⟩ := hf
      have hv := hvalue _ _ _ _ _ h
      constructor
      · intro hB'
        refine Or.inl ⟨_, ⟨h, ?_⟩, rfl⟩
        show (a, b) ∈ B
        rw [← hv]; exact hB'
      · rintro (⟨⟨f'', Φ', s', a', b'⟩, ⟨h', hB'⟩, hff⟩ | ⟨-, hf⟩)
        · dsimp only at hff
          subst hff
          rw [mem_preimage, hvalue _ _ _ _ _ h']; exact hB'
        · exact absurd ⟨_, h, rfl⟩ hf
    · rw [mem_preimage, hnone f hf]
      constructor
      · exact fun h => Or.inr ⟨h, hf⟩
      · rintro (⟨x, hx, hxf⟩ | ⟨h, -⟩)
        · exact absurd ⟨x, hx.1, hxf⟩ hf
        · exact h
  rw [this]
  exact (himage B hB).union ((MeasurableSet.const _).inter (himage _ MeasurableSet.univ).compl)

theorem t23_1_norm {Ω : Type*} [MeasurableSpace Ω] (e : ℕ → ℝ) (T : ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ t, Measurable fun ω => η ω t) (hc : ∀ ω, Continuous (η ω)) :
    Measurable (fun ω => normPair e T (η ω)) ∧ Measurable (fun ω => capacity e T (η ω)) ∧
      ∀ t, Measurable fun ω => normCurve e T (η ω) t := by
  have h : Measurable fun ω => normPair e T (η ω) :=
    (measurable_normPair e T).comp (measurable_path η hm hc)
  exact ⟨h, h.fst.norm, fun t => ((hm t).sub h.snd).div h.fst⟩

end MoT.Pf.S23_T1
