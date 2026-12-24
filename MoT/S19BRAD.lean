import IGBlueprint.Lib.N79_1StubAfter
import MoT.S09FC
import MoT.S17BR

/-!
# S19BRA, part D: the area in a chart of a half is the time of the curve

At a fixed `a`, almost surely, for every chart `F` of the half-plane onto a region `V` which does not contain `η a`: the area of the field in the chart is the
time which the curve spends (`clock_ae`). The logarithmic point of the field may lie inside `V`; so the rule of the area is used for the field re-rooted at
`a` (17.N17.6), whose logarithmic point is `η a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRA

open MoT.Sfc MoT.Anc

theorem conf_affine {s : ℂ} (hs : s ≠ 0) (b : ℂ) : Conf (fun z => s * z + b) ⊤ ⊤ :=
  ⟨((differentiable_id.const_mul s).add_const b).differentiableOn, fun _ _ _ _ h => mul_left_cancel₀ hs (add_right_cancel h), fun _ _ => mem_univ _⟩

/-- The rule of the area for a chart which avoids the logarithmic point. -/
theorem area_chart {γ : ℝ} {k : PlaneField} (hr : AreaRule γ deletedPlane (restrictField deletedPlane k)) {ψ : ℂ → ℂ} (hψ : Conf ψ hWin ⊤)
    (h0 : ∀ z ∈ points hWin, ψ z ≠ 0) {B : Set ℂ} (hB : B ⊆ points hWin) (hBm : MeasurableSet B) :
    qArea γ (chg γ hWin ψ k) B = planeArea γ k (ψ '' B) := by
  have hle : deletedPlane ≤ (⊤ : Window) := le_top
  have hψ' : Conf ψ hWin deletedPlane := ⟨hψ.diff, hψ.inj, fun z hz => by
    rw [MoT.Pf.S17_N17_3b.points_D]; exact h0 z hz⟩
  have hi : Conf (id : ℂ → ℂ) deletedPlane ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ _ => mem_univ _⟩
  have e : chg γ hWin ψ (restrictField deletedPlane k) = chg γ hWin ψ k := by
    rw [← S03S2.chg_incl γ hle, chg_comp γ hi hψ']; rfl
  obtain ⟨-, -, h3⟩ := hr (fun _ => 0) continuousOn_const hWin ψ hψ'
  have h4 := h3 B hB hBm
  rw [Lib.N25_2.regular_zero, add_zero, e] at h4
  rw [h4]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_const, one_mul]
  rfl

/-- **The clock in the charts.** -/
theorem clock_ae {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (F : SphereMap) (V : Region), Extended F half V → pole ∉ V → pt (η.η a) ∉ V → ∀ B ⊆ points hWin, MeasurableSet B →
        qArea γ (chg γ hWin (localCoord F) (h x)) B = volume {t : ℝ | η.η (a + t) ∈ localCoord F '' B} := by
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC (fun _ => a) aemeasurable_const (indepFun_const_left _ _)
  have hrule : ∀ᵐ x ∂P, AreaRule γ deletedPlane (restrictField deletedPlane (h' x)) := by
    have h1 := MoT.GEN.area_rule hγ (MoT.S09F.loc_cone γ (4 - γ ^ 2))
    have hm := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := deletedPlane) le_top
    have h2 : ∀ᵐ k ∂(P.map h'), AreaRule γ deletedPlane (restrictField deletedPlane k) := by
      rw [hC'.field.2]
      exact ae_of_ae_map hm.aemeasurable h1
    exact ae_of_ae_map hC'.field.1 h2
  filter_upwards [H, hrule, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h' ξ' hC', MoT.Pf.S17_N17_3.quantum_clock γ hγ P h' ξ' hC'] with x h1 h2 h3 h5
  intro η F V hF hpole hηV B hB hBm
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  have hs0 : ((s x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs x).ne'
  have hfield : rerootField γ (h x) η a = chg γ ⊤ (fun z => ((s x : ℝ) : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h1
  have hcurve : ∀ t, η.η (a + t) - η.η a = (s x : ℂ) * η'.η t := fun t => congrFun (congrArg Contour.η (congrArg Prod.snd h1)) t
  -- the chart
  have hconf := N13_1Fin.cc_conformal hpole (show ChordChart F V (F (pt 0)) (F pole) from ⟨hF, rfl, rfl⟩)
  set ψ := localCoord F with hψ
  have hpts : points hWin = QuantumZipper.H := rfl
  have hψc : Conf ψ hWin ⊤ := ⟨by rw [hpts]; exact hconf.1, by rw [hpts]; exact hconf.2.2.1, fun _ _ => mem_univ _⟩
  have hψV : ∀ z ∈ points hWin, pt (ψ z) ∈ V := fun z hz => hconf.2.1 (hpts ▸ hz)
  -- the field of the plane through the re-rooted one
  set g : ℂ → ℂ := fun z => ((s x : ℝ) : ℂ)⁻¹ * z + -(((s x : ℝ) : ℂ)⁻¹ * η.η a) with hg
  have hback : h x = chg γ ⊤ g (h' x) := by
    have c1 : Conf (fun z : ℂ => z + η.η a) ⊤ ⊤ := by simpa using conf_affine one_ne_zero (η.η a)
    have c2 : Conf (fun z : ℂ => z + -η.η a) ⊤ ⊤ := by simpa using conf_affine one_ne_zero (-η.η a)
    have c3 : Conf (fun z : ℂ => ((s x : ℝ) : ℂ)⁻¹ * z) ⊤ ⊤ := by simpa using conf_affine (inv_ne_zero hs0) 0
    have h6 : chg γ ⊤ (fun z => z + -η.η a) (rerootField γ (h x) η a) = h x := by
      unfold rerootField
      rw [chg_comp γ c1 c2]
      have : (fun z : ℂ => z + η.η a) ∘ (fun z => z + -η.η a) = id := by funext z; simp
      rw [this, chg_id]
    rw [← h6, hfield, chg_comp γ c3 c2]
    congr 1
    funext z
    simp only [Function.comp, hg]; ring
  have cg : Conf g ⊤ ⊤ := conf_affine (inv_ne_zero hs0) _
  have hgη : ∀ t, g (η.η (a + t)) = η'.η t := fun t => by
    have := hcurve t
    show ((s x : ℝ) : ℂ)⁻¹ * _ + -(((s x : ℝ) : ℂ)⁻¹ * η.η a) = _
    rw [← sub_eq_add_neg, ← mul_sub, this, inv_mul_cancel_left₀ hs0]
  have hginj : Function.Injective g := fun u v huv => cg.inj (mem_univ u) (mem_univ v) huv
  have h0 : ∀ z ∈ points hWin, (g ∘ ψ) z ≠ 0 := fun z hz he => by
    have h7 : η'.η 0 = 0 := h5.2.2.2.2.1
    have h8 := hgη 0
    rw [add_zero, h7] at h8
    have h9 : ψ z = η.η a := hginj (he.trans h8.symm)
    exact hηV (h9 ▸ hψV z hz)
  rw [hback, chg_comp γ cg hψc, area_chart h2 (cg.comp hψc) h0 hB hBm, h3.1]
  have hc' : Continuous η'.η := h5.2.1.1
  have himg : MeasurableSet ((g ∘ ψ) '' B) :=
    hBm.image_of_continuousOn_injOn ((cg.comp hψc).diff.continuousOn.mono hB) ((cg.comp hψc).inj.mono hB)
  rw [Measure.map_apply hc'.measurable himg]
  congr 1
  ext t
  show η'.η t ∈ (g ∘ ψ) '' B ↔ η.η (a + t) ∈ ψ '' B
  rw [image_comp, ← hgη, hginj.mem_set_image]

end MoT.S19BRA
