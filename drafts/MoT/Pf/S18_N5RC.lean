import MoT.Pf.S18_N5RCa
import MoT.SfcCone
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N14_3StrictBdryExt
import QuantumZipper.Proofs.Loewner.CaraR3
import QuantumZipper.Proofs.Loewner.ArcDeterminesDriver

/-!
# The chart half of the zero length of the line

The driving function is a Borel function of the trace (`k < 4`), and at all rational times before
the line meets the real line the unzip map is the chart of a simple slit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.N5_2
open scoped NNReal ENNReal
namespace MoT.Pf.S18_N5

/-- The unzip map at time `q` extends to a chart of the closed half plane onto the slit half plane. -/
def SlitAt (X : Stage) (q : ℝ≥0) : Prop :=
  ∃ F : ℂ → ℂ, EqOn F (X.unzip q) IGBlueprint.H ∧ DifferentiableOn ℂ F IGBlueprint.H ∧ InjOn F IGBlueprint.H ∧
    F '' IGBlueprint.H = IGBlueprint.H \ X.η '' Ioc 0 q ∧ ContinuousOn F {z | 0 ≤ z.im} ∧
    Tendsto F (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cocompact ℂ) ∧ ∀ v, {y : ℝ | F y = v}.Finite

/-- **The driving function is read off the trace**, by one function for all words. -/
theorem drive_of_trace {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) :
    ∃ g : Curve → ℝ≥0 → ℝ, (∀ t, Measurable fun l => g l t) ∧ (∀ l, Continuous (g l)) ∧
      ∀ w : Word, w.ready → ∀ᵐ X ∂stageLaw k w, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ X.life → g X.path t = X.W t :=
  RC.drive_of_trace hk

namespace RC

open QuantumZipper (revMap revHull fwdHull)

/-- The boundary extension of the reverse map which grows a simple slit. -/
theorem rev_ext {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0)
    (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ QuantumZipper.H) (hK : revHull V T = γ '' Ioc 0 1) :
    ∃ F : ℂ → ℂ, EqOn F (revMap V T) QuantumZipper.H ∧ ContinuousOn F QuantumZipper.Hbar ∧
      Tendsto F (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (cocompact ℂ) ∧
      ∀ v, {y : ℝ | F y = v}.Finite := by
  have hγ0 : (γ 0).im = 0 := by rw [h0]; rfl
  obtain ⟨F, hF⟩ := QuantumZipper.CaraR.extExists V hV hV0 T hT γ hc hi hγ0 hH hK
  have htip := QuantumZipper.CaraR.revExt_zero_eq_tip QuantumZipper.CaraR.extExists hV hV0 hT hc hi
    hγ0 hH hK hF
  obtain ⟨a, b, -, -, hS⟩ := QuantumZipper.CaraR.swallowedSet_eq_Icc hV hV0 hT.le
  obtain ⟨ha0, hb0, ha, hb⟩ := QuantumZipper.CaraR.revExt_ends QuantumZipper.CaraR.extExists hV hV0
    hT hc hi hγ0 hH hK hF htip hS
  obtain ⟨hleft, hright, htop, hbot⟩ := QuantumZipper.CaraR.revExt_real_outside hV hV0 hT hF hS
  obtain ⟨-, hinjL, hinjR, -⟩ := QuantumZipper.CaraR.revExt_structure_S hc hi hH hF h0 htip ha0 hb0
    ha hb hleft hright htop hbot
  refine ⟨F, hF.eqOn, hF.cont, ?_, fun v => ?_⟩
  · rw [← Metric.cobounded_eq_cocompact]
    have h1 := QuantumZipper.CaraR.tendsto_revMap_cobounded hV hT
    rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop] at h1 ⊢
    intro M
    have h2 := h1 M
    rw [eventually_inf_principal] at h2 ⊢
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ QuantumZipper.H → M ≤ ‖revMap V T z‖ := by
      obtain ⟨S, hS1, hS2⟩ := Filter.eventually_iff_exists_mem.1 h2
      have h3 : Bornology.IsBounded Sᶜ := Bornology.isBounded_def.2 (by rwa [compl_compl])
      obtain ⟨R, hR⟩ := h3.subset_closedBall 0
      refine ⟨R, fun z hz hzH => hS2 z ?_ hzH⟩
      by_contra hn
      have := hR hn
      rw [mem_closedBall_zero_iff] at this
      linarith
    have h4 : {z : ℂ | R < ‖z‖} ∈ Bornology.cobounded ℂ :=
      (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_gt_atTop R)
    filter_upwards [h4] with z hz hzH
    have h5 : z ∈ closure QuantumZipper.H := by
      rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
      exact hzH
    have : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h5
    have h6 : Tendsto (fun w => ‖F w‖) (𝓝[QuantumZipper.H] z) (𝓝 ‖F z‖) :=
      ((hF.cont z hzH).mono fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw)).tendsto.norm
    refine ge_of_tendsto h6 ?_
    have h7 : ∀ᶠ w in 𝓝[QuantumZipper.H] z, R < ‖w‖ :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds hz))
    filter_upwards [h7, self_mem_nhdsWithin] with w hw hwH
    rw [hF.eqOn hwH]
    exact hR w hw hwH
  · have hout : ∀ s : Set ℝ, (∀ x ∈ s, (F x).im = 0 ∧ (F x).re ≠ 0) → {y : ℝ | y ∈ s ∧ F y = v}.Finite := by
      intro s hs
      refine Set.Subsingleton.finite fun x hx y hy => ?_
      have h1 := hs x hx.1
      rw [hx.2] at h1
      refine hF.inj_real v h1.1 (fun e => h1.2 ?_) x y hx.2 hy.2
      rw [e, h0, Complex.zero_re]
    have hin : ∀ s : Set ℝ, InjOn (fun x : ℝ => F x) s → {y : ℝ | y ∈ s ∧ F y = v}.Finite := by
      intro s hs
      exact Set.Subsingleton.finite fun x hx y hy => hs hx.1 hy.1 (hx.2.trans hy.2.symm)
    refine (((hout (Iio a) fun x hx => ⟨(hleft x hx).1, (hleft x hx).2.ne⟩).union
      (hin _ hinjL)).union ((hin _ hinjR).union
      (hout (Ioi b) fun x hx => ⟨(hright x hx).1, (hright x hx).2.ne'⟩))).subset fun y hy => ?_
    rcases lt_or_ge y a with h1 | h1
    · exact Or.inl (Or.inl ⟨h1, hy⟩)
    rcases le_total y 0 with h2 | h2
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hy⟩)
    rcases le_or_gt y b with h3 | h3
    · exact Or.inr (Or.inl ⟨⟨h2, h3⟩, hy⟩)
    · exact Or.inr (Or.inr ⟨h3, hy⟩)

open scoped Classical in
/-- A stage of `G8` is a slit chart at a positive time before its lifetime at which the line has
not met the real line. -/
theorem slit_of_mem {a : Stage} (ha : a ∈ IGBlueprint.Lib.N2_8Transfer.G8) {q : ℝ≥0} (hq : 0 < q)
    (hql : (q : ℝ≥0∞) < a.life) (hHm : MapsTo a.η (Ioc 0 q) IGBlueprint.H) : SlitAt a q := by
  have htr := IGBlueprint.Lib.N2_8Transfer.isGeneratingTrace_of_mem ha
  have hW : Continuous a.W := (of_decide_eq_true ha.1).1
  have hW0 : a.W 0 = 0 := ha.2.1
  have hcη : Continuous a.η := of_decide_eq_true ha.2.2.1
  have hinj := IGBlueprint.Lib.N2_8Transfer.injOn_of_injCond hcη ha.2.2.2.2.2.2
  have hη0 : a.η 0 = 0 := ha.2.2.2.2.2.1
  set U : ℝ → ℝ := a.toDrive.realDriver with hU
  have hUc : Continuous U := hW.comp continuous_real_toNNReal
  have hU0 : U 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  have hqr : (0 : ℝ) < q := hq
  -- the trace on real times
  set e : ℝ → ℂ := fun t => a.η t.toNNReal with he
  have hmem : ∀ t ∈ Icc (0 : ℝ) q, t.toNNReal ∈ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ a.life} := by
    intro t ht
    have : t.toNNReal ≤ q := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2
    exact (ENNReal.coe_le_coe.2 this).trans hql.le
  have hec : Continuous e := hcη.comp continuous_real_toNNReal
  have hei : InjOn e (Icc 0 q) := by
    intro x hx y hy h
    have := congrArg ((↑) : ℝ≥0 → ℝ) (hinj (hmem x hx) (hmem y hy) h)
    rwa [Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1] at this
  have he0 : e 0 = 0 := by simp [he, hη0]
  have heH : MapsTo e (Ioc (0 : ℝ) q) IGBlueprint.H := by
    intro t ht
    refine hHm ⟨Real.toNNReal_pos.2 ht.1, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.le]; exact ht.2
  have himg : e '' Icc (0 : ℝ) q = a.η '' Icc 0 q := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.toNNReal, ⟨zero_le, ?_⟩, rfl⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, ⟨s.2, NNReal.coe_le_coe.2 hs.2⟩, ?_⟩
      simp [he]
  have himg' : e '' Ioc (0 : ℝ) q = a.η '' Ioc 0 q := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t.toNNReal, ⟨Real.toNNReal_pos.2 ht.1, ?_⟩, rfl⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.le]; exact ht.2
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, ⟨hs.1, NNReal.coe_le_coe.2 hs.2⟩, ?_⟩
      simp [he]
  have hhull : fwdHull U q = a.η '' Ioc 0 q := by
    rw [show fwdHull U q = InteractingSLE.fillH (a.η '' Icc 0 q) from
      InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace htr hql, ← himg, ← himg']
    exact IGBlueprint.Lib.N14_3Strict.fillH_image_Icc_eq_image_Ioc hqr hec.continuousOn hei he0 heH
  -- the trace on the unit interval
  set γ : ℝ → ℂ := fun u => e (u * q) with hγ
  have hmaps : MapsTo (fun u : ℝ => u * q) (Icc 0 1) (Icc 0 q) := fun u hu =>
    ⟨mul_nonneg hu.1 hqr.le, mul_le_of_le_one_left hqr.le hu.2⟩
  have hγc : ContinuousOn γ (Icc 0 1) := (hec.comp (continuous_id.mul continuous_const)).continuousOn
  have hγi : InjOn γ (Icc 0 1) := fun x hx y hy h =>
    mul_right_cancel₀ hqr.ne' (hei (hmaps hx) (hmaps hy) h)
  have hγ0 : γ 0 = 0 := by simp only [hγ, zero_mul, he0]
  have hγH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ QuantumZipper.H := fun u hu =>
    heH ⟨mul_pos hu.1 hqr, mul_le_of_le_one_left hqr.le hu.2⟩
  have hγimg : γ '' Ioc 0 1 = a.η '' Ioc 0 q := by
    rw [← himg', show γ = e ∘ fun u => u * (q : ℝ) from rfl, image_comp]
    congr 1
    rw [image_mul_right_Ioc _ _ hqr]
    simp
  set V := QuantumZipper.ArcDriver.trev U q with hV
  have hVc : Continuous V := QuantumZipper.ArcDriver.continuous_trev hUc _
  have hV0 : V 0 = 0 := QuantumZipper.ArcDriver.trev_zero U _
  have hK : revHull V q = γ '' Ioc 0 1 := by
    rw [hV, QuantumZipper.ArcDriver.revHull_trev hUc hU0 hqr, hhull, hγimg]
  obtain ⟨F, hFeq, hFc, hFinf, hFfin⟩ := rev_ext hVc hV0 hqr hγc hγi hγ0 hγH hK
  have hbij := QuantumZipper.CaraR.bijOn_revMap_revHull hVc hqr.le
  rw [hK, hγimg] at hbij
  have hbij' := hbij.congr hFeq.symm
  refine ⟨F, fun z hz => ?_, (QuantumZipper.differentiableOn_revMap V hVc hqr.le).congr hFeq,
    hbij'.injOn, hbij'.image_eq, hFc, hFinf, hFfin⟩
  rw [hFeq hz]
  exact (QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev U hUc hU0 hqr.le hz).symm

end RC

/-- **The unzip maps are slit charts**, at all rational times before the line meets the real line. -/
theorem slit_at {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) (w : Word) (hw : w.ready) :
    ∀ᵐ X ∂stageLaw k w, ∀ q : ℚ, 0 < q → (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < X.life →
      MapsTo X.η (Ioc 0 (q : ℝ).toNNReal) IGBlueprint.H → SlitAt X (q : ℝ).toNNReal := by
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, hRun, -, hmap⟩ := hμ
  have hXm : Measurable X := hRun.1
  have hrun : ∀ᵐ ω ∂e.law, X ω ∈ IGBlueprint.Lib.N2_8Transfer.G8 := by
    have hinj := IGBlueprint.Lib.N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
    obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hRun
    filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
    exact IGBlueprint.Lib.N2_8Transfer.mem_G8 hω.1 hω.2 hp.1 hi
  have hae : ∀ᵐ a ∂stageLaw k w, a ∈ IGBlueprint.Lib.N2_8Transfer.G8 := by
    rw [← hmap]
    exact (ae_map_iff hXm.aemeasurable IGBlueprint.Lib.N2_8Transfer.measurableSet_G8).2 hrun
  filter_upwards [hae] with a ha q hq hql hHm
  exact RC.slit_of_mem ha (Real.toNNReal_pos.2 (Rat.cast_pos.2 hq)) hql hHm

end MoT.Pf.S18_N5
