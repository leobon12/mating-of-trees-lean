import MoT.Num.N23_5_lengthDef
import MoT.S03F2E
import MoT.S03S2A
import MoT.S04L4F
import MoT.S04L4G
import MoT.S06P3B
import MoT.S24N15AA
import IGBlueprint.Lib.N25_1PlaneMarkov

/-! # 23.5, d, step (c): the whole-plane field and the wedge field on `ℍ` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

namespace LenC

open MoT.S03F1 IGBlueprint.Lib
open InteractingSLE.GFF (restrictDist restrictDist_apply)

theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The pin of a field on `ℍ` by its average over the unit test. -/
def pin (k : HField) : HField := Gauge.constants.pin k

theorem measurable_pin : Measurable pin :=
  N25_2.measurable_shiftMap.comp (measurable_id.prodMk (S03F1.measurable_eval (unitTest hWin)).neg)

theorem hWin_ne : (points hWin).Nonempty := ⟨Complex.I, by show 0 < Complex.I.im; simp⟩

theorem mass_u : mass (unitTest hWin) = 1 := Classical.epsilon_spec (N25_2Pin.exists_mass_one hWin_ne)

/-- The part of mass zero of a test. -/
def zpart (φ : Test hWin) : Test hWin := φ - mass φ • unitTest hWin

theorem zpart_mass (φ : Test hWin) : ∫ z, zpart φ z = 0 := by
  have e : (fun z => zpart φ z) = fun z => φ z - mass φ * unitTest hWin z := rfl
  have hu : ∫ z, unitTest hWin z = 1 := mass_u
  rw [e, integral_sub (integrable_test φ) ((integrable_test _).const_mul _), integral_const_mul, hu, mul_one]
  exact sub_self _

theorem pin_apply (k : HField) (φ : Test hWin) : pin k φ = k (zpart φ) := by
  have e : pin k φ = k φ + -k (unitTest hWin) * mass φ := N25_2Pin.shift_apply _ _ _
  rw [e, zpart, map_sub, map_smul, smul_eq_mul]
  ring

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem asTest_mass (φ : Test hWin) : mass (asTest ⊤ φ) = ∫ z, φ z := by
  unfold mass
  exact integral_congr_ae (Eventually.of_forall fun z => S03F1.asTest_apply le_top φ z)

instance : IsProbabilityMeasure planeGFF := by unfold planeGFF; infer_instance

theorem plane_char (φ : Test hWin) (h0 : ∫ z, φ z = 0) :
    ∫ g, cis (g (asTest ⊤ φ)) ∂planeGFF = charGaussian 0 (pair kerC φ φ) := by
  have hg : IsGauss ⊤ (pinKer kerC circ) planeGFF id :=
    S03F3.gauss_self ⟨_, isGaussField_pin Flat.plane circ_pin.1⟩
  refine (hg.char (asTest ⊤ φ)).trans (congrArg _ ?_)
  have e : ⇑(asTest ⊤ φ) = ⇑φ := funext fun z => S03F1.asTest_apply le_top φ z
  have hi : Integrable fun z => φ z * pot kerC circ z := integrable_mul_cont φ circ_pin.1.cont
  have h := pair_pin (ker_kerC hWin) φ (∫ u, pot kerC circ u ∂circ) hi
  rw [e]
  exact h.trans (by rw [h0]; ring)

/-- The whole-plane field is split into a zero-boundary field of `ℍ` and a part which is harmonic in `ℍ`. -/
theorem split : ∃ G : PlaneField → PlaneField, Measurable G ∧
    (∀ᵐ g ∂planeGFF, ∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧ restrictField hWin (g - G g) = regular hWin u) ∧
    ∀ φ : Test hWin, ∫ z, φ z = 0 →
      ∫ g, cis (G g (asTest ⊤ φ)) ∂planeGFF = charGaussian 0 (QuantumZipper.zeroGFFTestCov hWin φ φ) ∧
      ∫ g, cis ((g - G g) (asTest ⊤ φ)) ∂planeGFF =
        charGaussian 0 (pair kerC φ φ - QuantumZipper.zeroGFFTestCov hWin φ φ) := by
  obtain ⟨G, hGm, hGs, hG⟩ := N25_1.exists_plane_markovMap hWin
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
  have hg : IsGauss ⊤ (pinKer kerC circ) planeGFF id :=
    S03F3.gauss_self ⟨_, isGaussField_pin Flat.plane circ_pin.1⟩
  have hwp : LQGMetric.IsWholePlaneGFF id planeGFF := S03F2.gauss_wp circ_pin.1 measurable_id hg
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  set h : PlaneField × ℝ → PlaneField := fun p => (Gauge.turns 1).pin (IGBlueprint.shift p.1 p.2) with hh
  have hm : Measurable h := (N25_2Pin.measurable_pin_turns htop one_pos).comp N25_2.measurable_shiftMap
  have hlaw : HasLawOn (planeGFF.prod μ) h ((Gauge.turns 1).planeLaw ⊤) := by
    refine ⟨hm.aemeasurable, ?_⟩
    rw [N25_2.planeLaw_eq htop (g := .turns 1) one_pos hwp]
    have e : (fun g : PlaneField => restrictDist ⊤ (id g)) = id := by
      funext g
      refine N25_2Pin.fld_ext fun φ => ?_
      rw [restrictDist_apply]
      show g _ = g φ
      congr 1
      exact TestFunction.ext fun z => congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
    rw [e, Measure.map_id, ← hμ]
    congr 1
    funext p
    show _ = (Gauge.turns 1).pin (IGBlueprint.shift p.1 (1 * p.2))
    rw [one_mul]
  have H := hG (P := planeGFF.prod μ) one_pos hlaw
  obtain ⟨hX, -, hind, hharm⟩ := H
  set h' := hlaw.1.mk h with hh'
  have hae : ∀ᵐ p ∂planeGFF.prod μ, h' p = h p := hlaw.1.ae_eq_mk.symm
  -- the pin is an integer shift of the field
  have hn : ∀ p : PlaneField × ℝ, ∃ n : ℤ, h p = IGBlueprint.shift (IGBlueprint.shift p.1 p.2) ((n : ℝ) * 1) := by
    intro p
    refine ⟨-⌊(IGBlueprint.shift p.1 p.2) (unitTest ⊤) / 1⌋, ?_⟩
    exact N25_2Pin.pin_turns htop one_pos _
  have hXG : ∀ᵐ p ∂planeGFF.prod μ, G (h' p) = G p.1 := by
    filter_upwards [hae] with p hp
    obtain ⟨n, hn⟩ := hn p
    rw [hp, hn, hGs, hGs]
  have hval : ∀ (p : PlaneField × ℝ) (ψ : Test (⊤ : Window)), mass ψ = 0 → h p ψ = p.1 ψ := by
    intro p ψ hψ
    obtain ⟨n, hn⟩ := hn p
    rw [hn, N25_2Pin.shift_apply, N25_2Pin.shift_apply, hψ]
    ring
  have hfst : ∀ F : PlaneField → ℂ, ∫ p, F p.1 ∂planeGFF.prod μ = ∫ g, F g ∂planeGFF := by
    intro F
    rw [integral_fun_fst, probReal_univ, one_smul]
  refine ⟨G, hGm, ?_, fun φ h0 => ?_⟩
  · have key : ∀ᵐ p ∂planeGFF.prod μ, ∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧
        restrictField hWin (p.1 - G p.1) = regular hWin u := by
      filter_upwards [hharm, hae, hXG] with p ⟨u, hu, hr⟩ hp hx
      obtain ⟨n, hn⟩ := hn p
      set c : ℝ := p.2 + (n : ℝ) * 1 with hc
      have huc : ContinuousOn u (points hWin) := fun z hz =>
        ((hu z hz).1.continuousAt).continuousWithinAt
      refine ⟨fun z => u z - c, huc.sub continuousOn_const, S03S2.fext fun φ => ?_⟩
      rw [S03F1.restrict_eval le_top, S03S2.reg_apply (S03S2.loc_cont (huc.fun_sub continuousOn_const))]
      have hs : tsupport (asTest ⊤ φ) ⊆ points hWin := by
        have e : ⇑(asTest ⊤ φ) = ⇑φ := funext fun z => S03F1.asTest_apply le_top φ z
        rw [e]; exact φ.tsupport_subset
      have h1 := hr (asTest ⊤ φ) hs
      have h2 : (h' p - G (h' p)) (asTest ⊤ φ) = (p.1 - G p.1) (asTest ⊤ φ) + c * ∫ z, φ z := by
        rw [hx, hp, hn]
        show IGBlueprint.shift (IGBlueprint.shift p.1 p.2) ((n : ℝ) * 1) (asTest ⊤ φ) - G p.1 (asTest ⊤ φ)
          = p.1 (asTest ⊤ φ) - G p.1 (asTest ⊤ φ) + c * ∫ z, φ z
        rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, asTest_mass, hc]
        ring
      have h3 : ∫ z, u z * asTest ⊤ φ z = ∫ z, u z * φ z :=
        integral_congr_ae (Eventually.of_forall fun z => by
          show u z * asTest ⊤ φ z = u z * φ z
          rw [S03F1.asTest_apply le_top])
      have h4 : ∫ z, (u z - c) * φ z = (∫ z, u z * φ z) - c * ∫ z, φ z := by
        simp only [sub_mul]
        rw [integral_sub (S03S2.int_test (S03S2.loc_cont huc) φ) ((integrable_test φ).const_mul c), integral_const_mul]
      rw [h4]
      linarith [h1, h2, h3]
    rw [ae_iff] at key ⊢
    have hset : {p : PlaneField × ℝ | ¬∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧
          restrictField hWin (p.1 - G p.1) = regular hWin u} =
        {g : PlaneField | ¬∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧
          restrictField hWin (g - G g) = regular hWin u} ×ˢ univ := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one] at key
    exact key
  · set ψ := asTest ⊤ φ with hψ
    have hψ0 : mass ψ = 0 := by rw [hψ, asTest_mass, h0]
    have hZ := hX.isZeroBoundaryGFF_restrictDist (le_top : hWin ≤ ⊤)
    have hXchar := S06P3.zb_char hZ φ
    have hXe : ∀ᵐ p ∂planeGFF.prod μ, restrictDist hWin (G (h' p)) φ = G p.1 ψ := by
      filter_upwards [hXG] with p hp
      rw [restrictDist_apply, hp]
      congr 1
      exact TestFunction.ext fun z =>
        (congrFun (InteractingSLE.GFF.coe_testIncl le_top φ) z).trans (S03F1.asTest_apply le_top φ z).symm
    have A : ∫ g, cis (G g ψ) ∂planeGFF = charGaussian 0 (QuantumZipper.zeroGFFTestCov hWin φ φ) := by
      rw [← hfst (fun g => cis (G g ψ)), ← hXchar]
      refine integral_congr_ae ?_
      filter_upwards [hXe] with p hp
      exact (congrArg cis hp).symm
    refine ⟨A, ?_⟩
    have hI : IndepFun (fun p => G p.1 ψ) (fun p => (p.1 - G p.1) ψ) (planeGFF.prod μ) := by
      refine (hind.comp (S03F1.measurable_eval ψ) (S03F1.measurable_eval ψ)).congr ?_ ?_
      · filter_upwards [hXG] with p hp
        exact congrArg (fun k : PlaneField => k ψ) hp
      · filter_upwards [hae, hXG] with p hp hx
        show (Gauge.turns 1).pin (h' p - G (h' p)) ψ = (p.1 - G p.1) ψ
        rw [N25_2Pin.pin_turns htop one_pos, N25_2Pin.canon, N25_2Pin.shift_apply, hψ0, mul_zero, add_zero]
        show h' p ψ - G (h' p) ψ = p.1 ψ - G p.1 ψ
        rw [hx, hp, hval p ψ hψ0]
    have mA : Measurable fun p : PlaneField × ℝ => G p.1 ψ :=
      (S03F1.measurable_eval ψ).comp (hGm.comp measurable_fst)
    have mB : Measurable fun p : PlaneField × ℝ => (p.1 - G p.1) ψ :=
      ((S03F1.measurable_eval ψ).comp measurable_fst).sub mA
    have hprod := hI.integral_fun_comp_mul_comp (f := cis) (g := cis) mA.aemeasurable mB.aemeasurable
      continuous_cis.aestronglyMeasurable continuous_cis.aestronglyMeasurable
    have hsum : (fun p : PlaneField × ℝ => cis (G p.1 ψ) * cis ((p.1 - G p.1) ψ)) = fun p => cis (p.1 ψ) := by
      funext p
      rw [← cis_add]
      congr 1
      show G p.1 ψ + (p.1 ψ - G p.1 ψ) = p.1 ψ
      ring
    rw [hsum, hfst (fun g => cis (g ψ)), hfst (fun g => cis (G g ψ)), hfst (fun g => cis ((g - G g) ψ)), A,
      plane_char φ h0] at hprod
    have hz : charGaussian 0 (QuantumZipper.zeroGFFTestCov hWin φ φ) ≠ 0 := by
      rw [charGaussian_zero]; exact Complex.exp_ne_zero _
    refine mul_left_cancel₀ hz (hprod.symm.trans ?_)
    simp only [charGaussian_zero]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem cov_eq (φ : Test hWin) :
    QuantumZipper.zeroGFFTestCov hWin φ φ = 2 * pair kerC φ φ - pair kerH φ φ := by
  rw [LQGMetric.zeroGFFTestCov_eq_green (V := hWin) (m := id) subset_rfl InteractingSLE.GFF.isConformalOnto_id_H,
    pair_prod (ker_kerC hWin), pair_prod (ker_kerH hWin), ← integral_const_mul,
    ← integral_sub (((ker_kerC hWin).int φ φ).const_mul 2) ((ker_kerH hWin).int φ φ)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show φ p.1 * φ p.2 * QuantumZipper.greenH p.1 p.2 =
    2 * (kerC p.1 p.2 * φ p.1 * φ p.2) - kerH p.1 p.2 * φ p.1 * φ p.2
  have e : QuantumZipper.greenH p.1 p.2 = 2 * kerC p.1 p.2 - kerH p.1 p.2 := by
    unfold QuantumZipper.greenH kerC kerH
    rw [show (starRingEnd ℂ) p.2 = star p.2 from rfl]
    ring
  rw [e]
  ring

theorem pair_smul (K : ℂ → ℂ → ℝ) (c : ℝ) (φ : Test hWin) : pair K (c • φ) (c • φ) = c ^ 2 * pair K φ φ := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ∫ w, K z w * (c • φ) z * (c • φ) w = c ^ 2 * ∫ w, K z w * φ z * φ w
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show K z w * (c * φ z) * (c * φ w) = c ^ 2 * (K z w * φ z * φ w)
  ring

theorem freeH_char (φ : Test hWin) (h0 : ∫ z, φ z = 0) :
    ∫ k, cis (k φ) ∂gaussField hWin (pinKer kerH semi) = charGaussian 0 (pair kerH φ φ) := by
  have hg : IsGauss hWin (pinKer kerH semi) (gaussField hWin (pinKer kerH semi)) id :=
    S03F3.gauss_self ⟨_, isGaussField_pin Flat.half semi_pin.1⟩
  refine (hg.char φ).trans (congrArg _ ?_)
  have e : pinKer kerH semi = fun z w => kerH z w - -(2 * Real.posLog ‖z‖) - -(2 * Real.posLog ‖w‖) + 0 := by
    funext z w
    rw [pinKer_semi]
    ring
  have hc : Continuous fun z : ℂ => -(2 * Real.posLog ‖z‖) :=
    (continuous_const.mul (Real.continuous_posLog.comp continuous_norm)).neg
  have h := pair_pin (ker_kerH hWin) φ (p := fun z => -(2 * Real.posLog ‖z‖)) 0 (integrable_mul_cont φ hc)
  rw [e]
  exact h.trans (by rw [h0]; ring)

/-- The pinned field built from two copies of the whole-plane field. -/
def Y (G : PlaneField → PlaneField) (x : PlaneField × PlaneField) : HField :=
  pin (restrictField hWin (G x.1 + √2 • (x.2 - G x.2)))

theorem measurable_Y {G : PlaneField → PlaneField} (hG : Measurable G) : Measurable (Y G) := by
  refine measurable_pin.comp ((Lib.N2_3R.measurable_restrictField le_top).comp
    (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_))
  have m1 : Measurable fun x : PlaneField × PlaneField => G x.1 φ :=
    (S03F1.measurable_eval φ).comp (hG.comp measurable_fst)
  have m2 : Measurable fun x : PlaneField × PlaneField => x.2 φ - G x.2 φ :=
    ((S03F1.measurable_eval φ).comp measurable_snd).sub ((S03F1.measurable_eval φ).comp (hG.comp measurable_snd))
  exact m1.add (m2.const_mul √2)

theorem law_Y {G : PlaneField → PlaneField} (hG : Measurable G)
    (hc : ∀ φ : Test hWin, ∫ z, φ z = 0 →
      ∫ g, cis (G g (asTest ⊤ φ)) ∂planeGFF = charGaussian 0 (QuantumZipper.zeroGFFTestCov hWin φ φ) ∧
      ∫ g, cis ((g - G g) (asTest ⊤ φ)) ∂planeGFF =
        charGaussian 0 (pair kerC φ φ - QuantumZipper.zeroGFFTestCov hWin φ φ)) :
    (planeGFF.prod planeGFF).map (Y G) = (gaussField hWin (pinKer kerH semi)).map pin := by
  have : IsProbabilityMeasure ((planeGFF.prod planeGFF).map (Y G)) := isProb_map (measurable_Y hG)
  have : IsProbabilityMeasure ((gaussField hWin (pinKer kerH semi)).map pin) := isProb_map measurable_pin
  refine fld_law_ext fun φ => ?_
  have mc : AEStronglyMeasurable (fun k : HField => cis (k φ)) ((planeGFF.prod planeGFF).map (Y G)) :=
    (continuous_cis.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable
  have mc' : AEStronglyMeasurable (fun k : HField => cis (k φ))
      ((gaussField hWin (pinKer kerH semi)).map pin) :=
    (continuous_cis.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable
  rw [integral_map (measurable_Y hG).aemeasurable mc, integral_map measurable_pin.aemeasurable mc']
  have h0 := zpart_mass φ
  set χ := zpart φ with hχ
  obtain ⟨χ2, hχ2⟩ : ∃ χ2 : Test hWin, χ2 = √2 • χ := ⟨_, rfl⟩
  have h2 : ∫ z, χ2 z = 0 := by
    rw [hχ2]
    show ∫ z, √2 * χ z = 0
    rw [integral_const_mul, h0, mul_zero]
  have e2 : asTest ⊤ χ2 = √2 • asTest ⊤ χ := by
    refine TestFunction.ext fun z => ?_
    show asTest ⊤ χ2 z = √2 * asTest ⊤ χ z
    rw [S03F1.asTest_apply le_top χ2 z, S03F1.asTest_apply le_top χ z, hχ2]
    rfl
  have el : (fun x => cis (Y G x φ)) = fun x : PlaneField × PlaneField =>
      cis (G x.1 (asTest ⊤ χ)) * cis ((x.2 - G x.2) (asTest ⊤ χ2)) := by
    funext x
    rw [← cis_add]
    congr 1
    rw [Y, pin_apply, ← hχ, S03F1.restrict_eval le_top, e2, map_smul]
    rfl
  have er : (fun k => cis (pin k φ)) = fun k : HField => cis (k χ) := by
    funext k
    rw [pin_apply]
  rw [el, er, integral_prod_mul (fun g => cis (G g (asTest ⊤ χ))) (fun g => cis ((g - G g) (asTest ⊤ χ2))),
    (hc χ h0).1, (hc χ2 h2).2, freeH_char χ h0, cov_eq, cov_eq, hχ2,
    show (⇑(√2 • χ) : ℂ → ℝ) = √2 • ⇑χ from rfl, pair_smul, pair_smul]
  have hs : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  simp only [charGaussian_zero, hs]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end LenC

open LenC MoT.S03F1 IGBlueprint.Lib

/-- With independent extra randomness `ρ`, a wedge field of weight `4` can be read from the whole-plane field so that the two
differ on `ℍ` by a continuous function. -/
theorem n23_5_lenC (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ρ : Measure Z) (_ : IsProbabilityMeasure ρ) (W : PlaneField × Z → HField),
      HasLawOn (planeGFF.prod ρ) W (thickField γ 4) ∧
        ∀ᵐ p ∂planeGFF.prod ρ, ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin p.1 = W p + regular hWin φ := by
  obtain ⟨G, hGm, hharm, hchar⟩ := split
  set d := wedgeDrift γ 4 with hd
  obtain ⟨r, hrm, hr⟩ := S03F3.exists_rad (v := 2) zero_le_two hWin
  set R : Measure (C(ℝ, ℝ) × HField) := (S03F3.radLaw 2).prod (gaussField hWin latH) with hR
  set L : C(ℝ, ℝ) × HField → HField := fun q => pin (q.2 + r q.1) with hLd
  have hsum : Measurable fun q : C(ℝ, ℝ) × HField => q.2 + r q.1 :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ => ((S03F1.measurable_eval φ).comp measurable_snd).add
      ((S03F1.measurable_eval φ).comp (hrm.comp measurable_fst))
  have hLm : Measurable L := measurable_pin.comp hsum
  have hrR : ∀ᵐ q ∂ R, r q.1 = S03F3.radFld hWin q.1 := by
    have h1 : ∀ᵐ X ∂S03F3.radLaw 2, r X = S03F3.radFld hWin X := hr.mono fun X h => h.2.1
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hRL : R.map L = (planeGFF.prod planeGFF).map (Y G) := by
    rw [law_Y hGm hchar]
    have hp := S04L4.pinned_law Anc.Lat.strip (K := kerH) (σ := semi) (Or.inr ⟨rfl, rfl, rfl⟩)
    have e : L =ᵐ[R] fun q => pin (q.2 + S03F3.radFld hWin q.1) := by
      filter_upwards [hrR] with q hq
      rw [hLd]; simp only [hq]
    rw [Measure.map_congr e, ← hp.2,
      AEMeasurable.map_map_of_aemeasurable measurable_pin.aemeasurable hp.1]
    rfl
  have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have : IsProbabilityMeasure R := by rw [hR]; infer_instance
  obtain ⟨f, hfm, hf⟩ := S24N15A.redraw (R := R) hLm.aemeasurable
  rw [hRL] at hf
  set lam := (planeGFF.prod planeGFF).map (Y G) with hlam
  have : IsProbabilityMeasure lam := isProb_map (measurable_Y hGm)
  -- the law of the chosen pair and the equation between the two pins
  have mpf : MeasurePreserving f (lam.prod (volume : Measure unitInterval)) R := by
    refine ⟨hfm, ?_⟩
    have h := congrArg (Measure.map Prod.snd) hf
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hfm),
      Measure.map_map measurable_snd
        (show Measurable (fun y => (L y, y)) from hLm.prodMk measurable_id)] at h
    exact h.trans Measure.map_id
  have heq : ∀ᵐ q ∂lam.prod (volume : Measure unitInterval), q.1 = L (f q) := by
    have hS : MeasurableSet {z : HField × (C(ℝ, ℝ) × HField) | z.1 = L z.2} := by
      have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
      exact measurableSet_eq_fun measurable_fst (hLm.comp measurable_snd)
    have h1 : ∀ᵐ z ∂ R.map (fun y => (L y, y)), z.1 = L z.2 :=
      (ae_map_iff (hLm.prodMk measurable_id).aemeasurable hS).2 (Eventually.of_forall fun _ => rfl)
    rw [← hf] at h1
    exact (ae_map_iff (measurable_fst.prodMk hfm).aemeasurable hS).1 h1
  set ρ : Measure (PlaneField × (unitInterval × C(ℝ, ℝ))) :=
    planeGFF.prod ((volume : Measure unitInterval).prod (S04L4.radF 2 d)) with hρ
  set M : PlaneField × (PlaneField × (unitInterval × C(ℝ, ℝ))) → HField × unitInterval :=
    fun p => (Y G (p.1, p.2.1), p.2.2.1) with hM
  have mpY : MeasurePreserving (Y G) (planeGFF.prod planeGFF) lam := ⟨measurable_Y hGm, rfl⟩
  have mpE : MeasurePreserving (fun p => (M p, p.2.2.2)) (planeGFF.prod ρ)
      ((lam.prod (volume : Measure unitInterval)).prod (S04L4.radF 2 d)) := by
    have e1 := (measurePreserving_prodAssoc planeGFF planeGFF
      ((volume : Measure unitInterval).prod (S04L4.radF 2 d))).symm
    have e2 := mpY.prod (MeasurePreserving.id ((volume : Measure unitInterval).prod (S04L4.radF 2 d)))
    have e3 := (measurePreserving_prodAssoc lam (volume : Measure unitInterval) (S04L4.radF 2 d)).symm
    exact (e3.comp (e2.comp e1) :)
  have mpM : MeasurePreserving M (planeGFF.prod ρ) (lam.prod (volume : Measure unitInterval)) :=
    (measurePreserving_fst.comp mpE :)
  have mpfM : MeasurePreserving (fun p => f (M p)) (planeGFF.prod ρ) R := mpf.comp mpM
  have mpT : MeasurePreserving (fun p => (p.2.2.2, (f (M p)).2)) (planeGFF.prod ρ)
      ((S04L4.radF 2 d).prod (gaussField hWin latH)) := by
    have e1 := mpf.prod (MeasurePreserving.id (S04L4.radF 2 d))
    have e2 := (measurePreserving_snd (μ := S03F3.radLaw 2) (ν := gaussField hWin latH)).prod
      (MeasurePreserving.id (S04L4.radF 2 d))
    have e3 := Measure.measurePreserving_swap (μ := gaussField hWin latH) (ν := S04L4.radF 2 d)
    exact (e3.comp (e2.comp (e1.comp mpE)) :)
  set W : PlaneField × (PlaneField × (unitInterval × C(ℝ, ℝ))) → HField :=
    fun p => S04L4.fieldOf γ (p.2.2.2, (f (M p)).2) with hW
  refine ⟨_, inferInstance, ρ, inferInstance, W, ?_, ?_⟩
  · have hthick : thickField γ 4 = ((S04L4.radF 2 d).prod (gaussField hWin latH)).map (S04L4.fieldOf γ) :=
      (S04L4.firstHit_law γ Anc.Lat.strip d).2
    have mp : MeasurePreserving W (planeGFF.prod ρ) (thickField γ 4) := by
      rw [hthick]
      exact (MeasurePreserving.mk (S04L4.measurable_fieldOf (U := hWin) γ) rfl).comp mpT
    exact ⟨mp.measurable.aemeasurable, mp.map_eq⟩
  · have h1 : ∀ᵐ p ∂planeGFF.prod ρ, ∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧
        restrictField hWin (p.1 - G p.1) = regular hWin u :=
      (measurePreserving_fst (μ := planeGFF) (ν := ρ)).quasiMeasurePreserving.ae hharm
    have h2 : ∀ᵐ p ∂planeGFF.prod ρ, ∃ u : ℂ → ℝ, ContinuousOn u (points hWin) ∧
        restrictField hWin (p.2.1 - G p.2.1) = regular hWin u :=
      ((measurePreserving_fst (μ := planeGFF)
        (ν := (volume : Measure unitInterval).prod (S04L4.radF 2 d))).comp
        (measurePreserving_snd (μ := planeGFF) (ν := ρ))).quasiMeasurePreserving.ae hharm
    have h3 : ∀ᵐ p ∂planeGFF.prod ρ, (M p).1 = L (f (M p)) := mpM.quasiMeasurePreserving.ae heq
    have h4 : ∀ᵐ p ∂planeGFF.prod ρ, r (f (M p)).1 = S03F3.radFld hWin (f (M p)).1 :=
      mpfM.quasiMeasurePreserving.ae hrR
    have h5 : ∀ᵐ p ∂planeGFF.prod ρ, ∀ R' : ℕ,
        IntegrableOn (fun z : ℂ => (f (M p)).1 (Real.log ‖z‖)) (Metric.ball 0 R') := by
      have h : ∀ᵐ q ∂ R, ∀ R' : ℕ, IntegrableOn (fun z : ℂ => q.1 (Real.log ‖z‖)) (Metric.ball 0 R') :=
        Measure.quasiMeasurePreserving_fst.ae (hr.mono fun X h => h.1)
      exact mpfM.quasiMeasurePreserving.ae h
    filter_upwards [h1, h2, h3, h4, h5] with p ⟨u1, hu1, e1⟩ ⟨u2, hu2, e2⟩ e3 e4 _
    set X : C(ℝ, ℝ) := (f (M p)).1 with hX
    set w : HField := (f (M p)).2 with hw
    set c : C(ℝ, ℝ) := p.2.2.2 with hc
    have hnz : ∀ z ∈ points hWin, z ≠ 0 := fun z hz h => by
      have : 0 < z.im := hz
      rw [h] at this
      simp at this
    have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
      continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hnz z hz)
    have hXc : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := X.continuous.comp_continuousOn hlog
    set κ : ℂ → ℝ := fun z => if S04L4.Tme c then c (Real.log ‖z‖) - Q γ * Real.log ‖z‖ else 0 with hκ
    have hκc : ContinuousOn κ (points hWin) := by
      by_cases ht : S04L4.Tme c
      · simp only [hκ, ite_eq_left ht]
        exact (c.continuous.comp_continuousOn hlog).sub (continuousOn_const.mul hlog)
      · simp only [hκ, ite_eq_right ht]
        exact continuousOn_const
    set a : ℝ := -(restrictField hWin (G p.1 + √2 • (p.2.1 - G p.2.1))) (unitTest hWin) with ha
    set b : ℝ := -(w + r X) (unitTest hWin) with hb
    set Φ : ℂ → ℝ := fun z => u1 z - √2 * u2 z + X (Real.log ‖z‖) + (b - a) - κ z with hΦ
    have hΦc : ContinuousOn Φ (points hWin) :=
      (((hu1.sub (continuousOn_const.mul hu2)).add hXc).add continuousOn_const).sub hκc
    refine ⟨Φ, hΦc, S03S2.fext fun φ => ?_⟩
    have i1 := S03S2.int_test (S03S2.loc_cont hu1) φ
    have i2 := (S03S2.int_test (S03S2.loc_cont hu2) φ).const_mul √2
    have i3 := S03S2.int_test (S03S2.loc_cont hXc) φ
    have i4 := (integrable_test φ).const_mul (b - a)
    have i5 := S03S2.int_test (S03S2.loc_cont hκc) φ
    -- the value of the wedge field
    have hWφ : W p φ = w φ + ∫ z, κ z * φ z := by
      show S04L4.fieldOf γ (c, w) φ = _
      unfold S04L4.fieldOf
      dsimp only
      split_ifs with ht
      · have eκ : κ = fun z => c (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := by
          funext z; simp only [hκ, ite_eq_left ht]
        unfold radField
        rw [← eκ, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hκc)]
      · have eκ : ∀ z, κ z = 0 := fun z => by simp only [hκ, ite_eq_right ht]
        simp [eκ]
    -- the equation of the pins, on `φ`
    have hrX : (r X) φ = ∫ z, X (Real.log ‖z‖) * φ z := by
      rw [e4]
      exact S03S2.reg_apply (S03S2.loc_cont hXc) φ
    have hpin : restrictField hWin (G p.1 + √2 • (p.2.1 - G p.2.1)) φ + a * mass φ
        = w φ + (r X) φ + b * mass φ := by
      have h : pin (restrictField hWin (G p.1 + √2 • (p.2.1 - G p.2.1))) = pin (w + r X) := e3
      have h := congrArg (fun k : HField => k φ) h
      have s1 : ∀ k : HField, pin k φ = k φ + -k (unitTest hWin) * mass φ := fun k => N25_2Pin.shift_apply _ _ _
      simp only [s1] at h
      rw [ha, hb]
      exact h
    set ψ := asTest ⊤ φ with hψ
    have v1 : p.1 ψ - G p.1 ψ = ∫ z, u1 z * φ z := by
      have h := congrArg (fun k : HField => k φ) e1
      simp only [S03F1.restrict_eval (le_top : hWin ≤ ⊤), S03S2.reg_apply (S03S2.loc_cont hu1)] at h
      exact h
    have v2 : p.2.1 ψ - G p.2.1 ψ = ∫ z, u2 z * φ z := by
      have h := congrArg (fun k : HField => k φ) e2
      simp only [S03F1.restrict_eval (le_top : hWin ≤ ⊤), S03S2.reg_apply (S03S2.loc_cont hu2)] at h
      exact h
    have v3 : restrictField hWin (G p.1 + √2 • (p.2.1 - G p.2.1)) φ = G p.1 ψ + √2 * ∫ z, u2 z * φ z := by
      rw [S03F1.restrict_eval le_top, ← v2]
      rfl
    have hΦi : ∫ z, Φ z * φ z = (∫ z, u1 z * φ z) - √2 * (∫ z, u2 z * φ z) + (∫ z, X (Real.log ‖z‖) * φ z)
        + (b - a) * mass φ - ∫ z, κ z * φ z := by
      have e : (fun z => Φ z * φ z) = fun z => u1 z * φ z - √2 * (u2 z * φ z) + X (Real.log ‖z‖) * φ z
          + (b - a) * φ z - κ z * φ z := by
        funext z; simp only [hΦ]; ring
      have j1 : Integrable (fun z => u1 z * φ z - √2 * (u2 z * φ z)) := Integrable.sub i1 i2
      have j2 := Integrable.fun_add j1 i3
      have j3 := Integrable.fun_add j2 i4
      rw [e, integral_sub j3 i5, integral_add j2 i4, integral_add j1 i3, integral_sub i1 i2, integral_const_mul,
        integral_const_mul]
      rfl
    rw [S03F1.restrict_eval le_top, ← hψ, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hΦc), hWφ, hΦi]
    rw [v3, hrX] at hpin
    linear_combination v1 + hpin

end MoT.N23.Piece
