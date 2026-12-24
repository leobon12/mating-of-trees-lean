/- The record of a path at three points is a Borel function of the path and the points together, and
it does not change under conformal maps (23.I1, the reading of the record in the chart of a bead). -/
import MoT.Pf.S23_T1

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open MoT.Sec23 MoT.Pf.S23_T1

namespace MoT.Sec23

/-- The record at `y, z` in the component of the interior of `f [0, 1]` which contains `x`. -/
private def recOf (p : C(ℝ, ℂ) × ℂ × ℂ × ℂ) : OnePoint ℂ :=
  recValue (connectedComponentIn (interior (p.1 '' Icc 0 1)) p.2.1) p.2.1 p.2.2.1 p.2.2.2

private theorem measurable_recOf :
    Measurable fun p : C(ℝ, ℂ) × ℂ × ℂ × ℂ => recOf p := by
  set D : Set ℂ := ball 0 1 with hD
  have hDo : IsOpen D := isOpen_ball
  have := hDo.locallyCompactSpace
  have : PolishSpace D := hDo.polishSpace
  let : MeasurableSpace C(D, ℂ) := borel _
  have : BorelSpace C(D, ℂ) := ⟨rfl⟩
  let o : D := ⟨0, mem_ball_self one_pos⟩
  have h1 : MeasurableSet {p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) |
      range p.2 ⊆ p.1.1 '' Icc (0 : ℝ) 1} := by
    have : {p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) | range p.2 ⊆ p.1.1 '' Icc (0 : ℝ) 1}
        = ⋂ w : D, {p | p.2 w ∈ p.1.1 '' Icc (0 : ℝ) 1} := by
      ext p; simp only [mem_iInter]; exact range_subset_iff
    rw [this]
    exact (isClosed_iInter fun w => isClosed_mem_image
      ((continuous_eval_const w).comp continuous_snd) (continuous_fst.comp continuous_fst)
      0 1).measurableSet
  have hM := measurableSet_component (Y := C(ℝ, ℂ) × ℂ × ℂ × ℂ) hDo
    (convex_ball _ _).isPreconnected o (fun y => y.1 '' Icc (0 : ℝ) 1) h1
    (fun c r => (isClosed_subset_image (a := (0 : ℝ)) (b := 1) _).measurableSet.preimage
      measurable_fst)
  -- curve, map, and the places of the two further points
  let S : Set ((C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D) :=
    {p | (DifferentiableOn ℂ (ext p.2.1) D ∧ Function.Injective p.2.1 ∧
        range p.2.1 = connectedComponentIn (interior (p.1.1 '' Icc (0 : ℝ) 1)) (p.2.1 o)) ∧
      p.2.1 o = p.1.2.1 ∧ ((p.2.2.1 : ℂ).im = 0 ∧ 0 < (p.2.2.1 : ℂ).re) ∧
      p.2.1 p.2.2.1 = p.1.2.2.1 ∧ p.2.1 p.2.2.2 = p.1.2.2.2}
  have hx : Measurable fun p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D => p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hy : Measurable fun p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hz₀ : Measurable fun p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hΦ : ∀ g : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D → D, Continuous g →
      Measurable fun p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D => p.2.1 (g p) := fun g hg =>
    (continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk hg)).measurable
  have hv : Continuous fun p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D => (p.2.2.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hS : MeasurableSet S := by
    have hA : MeasurableSet {p : (C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D |
        DifferentiableOn ℂ (ext p.2.1) D ∧ Function.Injective p.2.1 ∧
          range p.2.1 = connectedComponentIn (interior (p.1.1 '' Icc (0 : ℝ) 1)) (p.2.1 o)} :=
      hM.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    refine hA.inter ((measurableSet_eq_fun (hΦ _ continuous_const) hx).inter
      (((measurableSet_eq_fun (Complex.measurable_im.comp hv.measurable) measurable_const).inter
        (measurableSet_lt measurable_const (Complex.measurable_re.comp hv.measurable))).inter
      ((measurableSet_eq_fun (hΦ _ ?_) hy).inter
        (measurableSet_eq_fun (hΦ _ ?_) hz₀))))
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)
  -- a chart and its points are a point of `S`
  have hchart : ∀ (y : C(ℝ, ℂ) × ℂ × ℂ × ℂ) (Φ : C(D, ℂ)) (v w : D), (y, Φ, v, w) ∈ S →
      IsChart (connectedComponentIn (interior (y.1 '' Icc (0 : ℝ) 1)) y.2.1) y.2.1 y.2.2.1
          (ext Φ) ∧
        y.2.2.2 ∈ connectedComponentIn (interior (y.1 '' Icc (0 : ℝ) 1)) y.2.1 ∧
        Φ w = y.2.2.2 := by
    rintro y Φ v w ⟨⟨hd, hi, hr⟩, h0, ⟨him, hre⟩, hvt, hwu⟩
    dsimp only at hd hi hr h0 him hre hvt hwu
    rw [h0] at hr
    have hvn : ‖(v : ℂ)‖ < 1 := mem_ball_zero_iff.1 v.2
    have hvr : (((v : ℂ).re : ℝ) : ℂ) = v := Complex.ext (by simp) (by simp [him])
    refine ⟨⟨hd, (injOn_ext_iff Φ).2 hi, (image_ext Φ).trans hr, ?_, (v : ℂ).re, hre, ?_, ?_⟩,
      hr ▸ ⟨w, hwu⟩, hwu⟩
    · rw [← h0]; exact ext_coe Φ o
    · exact lt_of_le_of_lt (Complex.re_le_norm _) hvn
    · rw [hvr, ext_coe, hvt]
  have hex : ∀ (y : C(ℝ, ℂ) × ℂ × ℂ × ℂ) (φ : ℂ → ℂ),
      IsChart (connectedComponentIn (interior (y.1 '' Icc (0 : ℝ) 1)) y.2.1) y.2.1 y.2.2.1 φ →
      y.2.2.2 ∈ connectedComponentIn (interior (y.1 '' Icc (0 : ℝ) 1)) y.2.1 →
      ∃ (Φ : C(D, ℂ)) (v w : D), (y, Φ, v, w) ∈ S ∧ φ w = y.2.2.2 := by
    intro y φ hφ hz
    have hφc : ContinuousOn φ D := hφ.1.continuousOn
    have he := eqOn_ext_res (Ω := D) hφc
    obtain ⟨hd, hi, himg, h0, r, hr0, hr1, hr⟩ := hφ.congr he
    have hrm : (r : ℂ) ∈ D := by
      rwa [hD, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hz' := hz
    rw [← hφ.2.2.1] at hz'
    obtain ⟨w, hw, hwu⟩ := hz'
    have hrange : range (res φ hφc)
        = connectedComponentIn (interior (y.1 '' Icc (0 : ℝ) 1)) y.2.1 :=
      (image_ext _).symm.trans himg
    have hΦ0 : res φ hφc o = y.2.1 := (ext_coe (res φ hφc) o).symm.trans h0
    refine ⟨res φ hφc, ⟨r, hrm⟩, ⟨w, hw⟩, ⟨⟨hd, (injOn_ext_iff _).1 hi, ?_⟩, hΦ0, ?_, ?_, ?_⟩,
      hwu⟩
    · dsimp only; rw [hΦ0]; exact hrange
    · exact ⟨Complex.ofReal_im r, by simpa only [Complex.ofReal_re] using hr0⟩
    · exact (ext_coe (res φ hφc) ⟨r, hrm⟩).symm.trans hr
    · exact (ext_coe (res φ hφc) ⟨w, hw⟩).symm.trans ((he hw).trans hwu)
  have hinj : ∀ (B : Set ℂ), InjOn Prod.fst (S ∩ {p | (p.2.2.2 : ℂ) ∈ B}) := by
    rintro B ⟨y, Φ, v, w⟩ ⟨h, -⟩ ⟨y', Φ', v', w'⟩ ⟨h', -⟩ (rfl : y = y')
    obtain ⟨hc, -, hwu⟩ := hchart _ _ _ _ h
    obtain ⟨hc', -, hwu'⟩ := hchart _ _ _ _ h'
    have hΦ' : Φ = Φ' := ContinuousMap.ext fun x => by
      rw [← ext_coe Φ x, ← ext_coe Φ' x]; exact hc.eqOn hc' x.2
    subst hΦ'
    have hvt : Φ v = y.2.2.1 := h.2.2.2.1
    have hvt' : Φ v' = y.2.2.1 := h'.2.2.2.1
    have hi : Function.Injective Φ := h.1.2.1
    rw [hi (hvt.trans hvt'.symm), hi (hwu.trans hwu'.symm)]
  have himage : ∀ B : Set ℂ, recOf ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)
      = Prod.fst '' (S ∩ {p | (p.2.2.2 : ℂ) ∈ B}) := by
    intro B
    ext y
    constructor
    · rintro ⟨x, hxB, hx⟩
      unfold recOf recValue at hx
      split_ifs at hx with h
      · have hφ := h.2.choose_spec
        have hz' := h.1
        rw [← hφ.2.2.1] at hz'
        obtain ⟨Φ, v, w, hmem, hw⟩ := hex y _ hφ h.1
        have hwx : (w : ℂ) = x := by
          rw [OnePoint.coe_eq_coe.1 hx]
          exact hφ.2.1 w.2 (Function.invFunOn_mem hz') (hw.trans (Function.invFunOn_eq hz').symm)
        exact ⟨(y, Φ, v, w), ⟨hmem, show (w : ℂ) ∈ B from hwx ▸ hxB⟩, rfl⟩
      · exact absurd hx (OnePoint.coe_ne_infty x)
    · rintro ⟨⟨y', Φ, v, w⟩, ⟨h, hB⟩, rfl⟩
      obtain ⟨hc, hz, hwu⟩ := hchart _ _ _ _ h
      refine ⟨w, hB, ?_⟩
      have hwe : ext Φ w = y'.2.2.2 := (ext_coe Φ w).trans hwu
      have hex' : ∃ x ∈ ball (0 : ℂ) 1, ext Φ x = y'.2.2.2 := ⟨w, w.2, hwe⟩
      show _ = recOf y'
      rw [recOf, recValue_of_chart hc hz]
      congr 1
      exact hc.2.1 w.2 (Function.invFunOn_mem hex') (hwe.trans (Function.invFunOn_eq hex').symm)
  have : StandardBorelSpace (C(ℝ, ℂ)) := inferInstance
  have : StandardBorelSpace (C(ℝ, ℂ) × ℂ × ℂ × ℂ) := inferInstance
  have : StandardBorelSpace C(D, ℂ) := inferInstance
  have : StandardBorelSpace D := inferInstance
  have : StandardBorelSpace (C(D, ℂ) × D × D) := inferInstance
  have : StandardBorelSpace ((C(ℝ, ℂ) × ℂ × ℂ × ℂ) × C(D, ℂ) × D × D) := inferInstance
  have hpre : ∀ B : Set ℂ, MeasurableSet B →
      MeasurableSet (recOf ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B)) := by
    intro B hB
    rw [himage B]
    refine (hS.inter (hB.preimage ?_)).image_of_measurable_injOn measurable_fst (hinj B)
    exact (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))).measurable
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  intro T hT
  have hsplit : recOf ⁻¹' T
      = recOf ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' T)) ∪
        {f | OnePoint.infty ∈ T ∧ f ∈ (recOf ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' univ))ᶜ} := by
    ext f
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_compl_iff, image_univ]
    induction h : recOf f using OnePoint.rec with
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

end MoT.Sec23

open MoT.Sec23

attribute [local irreducible] recValue connectedComponentIn interior in
theorem i23_1_rec_meas :
    Measurable fun p : C(ℝ, ℂ) × ℝ × ℝ × ℝ =>
      recValue (connectedComponentIn (interior (p.1 '' Icc 0 1)) (p.1 p.2.1))
        (p.1 p.2.1) (p.1 p.2.2.1) (p.1 p.2.2.2) := by
  have hev : ∀ g : C(ℝ, ℂ) × ℝ × ℝ × ℝ → ℝ, Continuous g →
      Measurable fun p : C(ℝ, ℂ) × ℝ × ℝ × ℝ => p.1 (g p) := fun g hg =>
    (continuous_eval.comp (continuous_fst.prodMk hg)).measurable
  have hm : Measurable fun p : C(ℝ, ℂ) × ℝ × ℝ × ℝ =>
      (p.1, p.1 p.2.1, p.1 p.2.2.1, p.1 p.2.2.2) :=
    measurable_fst.prodMk
      ((hev _ (continuous_fst.comp continuous_snd)).prodMk
        ((hev _ (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (hev _ (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  exact Measurable.comp (g := MoT.Sec23.recOf) MoT.Sec23.measurable_recOf hm

theorem i23_1_rec_conf {f : ℂ → ℂ} {W U : Set ℂ} (hW : IsOpen W) (hf : DifferentiableOn ℂ f W)
    (hi : InjOn f W) (_hU : IsOpen U) (hUW : U ⊆ W) {x y z : ℂ} (hx : x ∈ W) (hy : y ∈ W)
    (hz : z ∈ W) :
    recValue (f '' U) (f x) (f y) (f z) = recValue U x y z := by
  have hmemz : f z ∈ f '' U ↔ z ∈ U := hi.mem_image_iff hUW hz
  -- a chart of `U` gives a chart of `f '' U`
  have push : ∀ φ, IsChart U x y φ → IsChart (f '' U) (f x) (f y) (f ∘ φ) := by
    rintro φ ⟨hd, hinj, him, h0, s, hs0, hs1, hs⟩
    have hmaps : MapsTo φ (ball 0 1) U := fun w hw => him ▸ mem_image_of_mem φ hw
    refine ⟨hf.comp hd (hmaps.mono_right hUW), hi.comp hinj (hmaps.mono_right hUW), ?_, ?_,
      s, hs0, hs1, ?_⟩
    · rw [image_comp, him]
    · rw [Function.comp_apply, h0]
    · rw [Function.comp_apply, hs]
  -- and back
  have pull : ∀ ψ, IsChart (f '' U) (f x) (f y) ψ → ∃ φ, IsChart U x y φ := by
    rintro ψ ⟨hd, hinj, him, h0, s, hs0, hs1, hs⟩
    set e := QuantumZipper.CA.univalentOPH hW hf hi with he
    have hed : DifferentiableOn ℂ e.symm (f '' W) :=
      QuantumZipper.CA.differentiableOn_univalentOPH_symm hW hf hi
    have hleft : ∀ w ∈ W, e.symm (f w) = w := fun w hw =>
      QuantumZipper.CA.univalentOPH_symm_apply_apply hW hf hi hw
    have hsub : f '' U ⊆ f '' W := image_mono hUW
    have hmaps : MapsTo ψ (ball 0 1) (f '' U) := fun w hw => him ▸ mem_image_of_mem ψ hw
    have himg : e.symm '' (f '' U) = U := by
      rw [image_image]
      exact (image_congr fun w hw => hleft w (hUW hw)).trans (image_id' U)
    have hinj' : InjOn e.symm (f '' U) := by
      rintro a ⟨a', ha, rfl⟩ b ⟨b', hb, rfl⟩ h
      rw [hleft a' (hUW ha), hleft b' (hUW hb)] at h
      rw [h]
    refine ⟨e.symm ∘ ψ, hed.comp hd (hmaps.mono_right hsub), hinj'.comp hinj hmaps, ?_, ?_,
      s, hs0, hs1, ?_⟩
    · rw [image_comp, him, himg]
    · rw [Function.comp_apply, h0, hleft x hx]
    · rw [Function.comp_apply, hs, hleft y hy]
  by_cases h : z ∈ U ∧ ∃ φ, IsChart U x y φ
  · obtain ⟨hzU, φ, hφ⟩ := h
    rw [recValue_of_chart hφ hzU, recValue_of_chart (push φ hφ) (mem_image_of_mem f hzU)]
    congr 1
    have h1 : ∃ w ∈ ball (0 : ℂ) 1, φ w = z := by rw [← hφ.2.2.1] at hzU; exact hzU
    have h2 : ∃ w ∈ ball (0 : ℂ) 1, (f ∘ φ) w = f z := by
      obtain ⟨w, hw, hwz⟩ := h1
      exact ⟨w, hw, congrArg f hwz⟩
    refine (push φ hφ).2.1 (Function.invFunOn_mem h2) (Function.invFunOn_mem h1) ?_
    rw [Function.invFunOn_eq h2, Function.comp_apply, Function.invFunOn_eq h1]
  · have h' : ¬(f z ∈ f '' U ∧ ∃ ψ, IsChart (f '' U) (f x) (f y) ψ) := by
      rintro ⟨hzU, ψ, hψ⟩
      exact h ⟨hmemz.1 hzU, pull ψ hψ⟩
    rw [recValue, recValue, dite_eq_right h, dite_eq_right h']
