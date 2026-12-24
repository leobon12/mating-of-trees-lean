import MoT.S28C5H
import MoT.S28C5I

/-!
# Piece 28.K2, part J: the two cuts along the walls of the counterflow line, for `W > w`

`walls_cut`: the cone cut along the right wall and crossed by the left wall, and the other way round (`cut_law` for both).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16 MoT.S16C3A
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1

variable {γ W : ℝ}

theorem prob_curve (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : IsProbabilityMeasure (curveLaw γ W) := by
  obtain ⟨p, H⟩ := exists_param hγ hW
  have := Lib.N40_4Fin.prob_wp H.sec
  rw [← (eta_law H).2]
  exact (Measure.isProbabilityMeasure_map_iff (eta_law H).1).2 inferInstance

theorem std_curve : Lib.N22_1Fin.StdAe (curveLaw γ W) := by
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  exact ⟨Curve, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- A conditional law is one of the joint law. -/
theorem conditional_push {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {R : X → Measure Y → Prop} (h : Conditional P F G R) : Conditional (P.map fun ω => (F ω, G ω)) Prod.fst Prod.snd R := by
  obtain ⟨K, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hT : AEMeasurable (fun ω => (F ω, G ω)) P := h1.prodMk h2
  have e : (P.map fun ω => (F ω, G ω)).map Prod.fst = P.map F := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hT
  refine ⟨K, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, e ▸ h3, e ▸ h4, fun A B hA hB => ?_⟩, e ▸ h6⟩
  have hK : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable h3
  have hS : MeasurableSet {x : X × Y | x.1 ∈ A ∧ x.2 ∈ B} := hA.prod hB
  rw [Measure.map_apply_of_aemeasurable hT hS]
  refine (h5 A B hA hB).trans ?_
  have hK' : AEMeasurable (fun x : X × Y => K x.1 B) (P.map fun ω => (F ω, G ω)) :=
    AEMeasurable.comp_measurable (f := Prod.fst) (g := fun x => K x B) (by rw [e]; exact hK) measurable_fst
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (X × Y)) := measurable_fst hA
  rw [← lintegral_indicator hA', lintegral_map' (hK'.indicator hA') hT, ← lintegral_indicator₀ (h1.nullMeasurableSet_preimage hA)]
  rfl

/-- The two walls, the wall on the side `s` first. -/
def pairOf (s : Side) (c : Curve) : Curve × Curve := (coneWall c s, coneWall c s.opp)

theorem AB_pair (s t : Side) (c : Curve) : AB t (pairOf s c).1 (pairOf s c).2 = if t = s then coneWall c else fun u => coneWall c u.opp := by
  funext u
  cases s <;> cases t <;> cases u <;> simp [AB, pairOf, Side.opp]

/-- The law of the two walls has the properties `WallLaw`. -/
theorem wallLaw_of (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ < W) {x y : ℝ} (hxy : x + y = W) (s : Side)
    (hc : Conditional (curveLaw γ W) (fun c => coneWall c s) (fun c => coneWall c s.opp)
      fun a ν => ChordsIn (fun _ => a) (adjLaw (γ ^ 2) (x - 2) (y - 2)) ν) : WallLaw γ x y ((curveLaw γ W).map (pairOf s)) := by
  have := prob_curve hγ hW.le
  have hb := (banks_and_middle γ W hγ hW.le).2.1
  have hm : AEMeasurable (pairOf s) (curveLaw γ W) := (hb s).1.prodMk (hb s.opp).1
  have hg := ae_runShape hγ hW.le
  have hpush : ∀ {q : Curve × Curve → Prop}, (∀ᵐ c ∂curveLaw γ W, q (pairOf s c)) → ∀ᵐ x ∂(curveLaw γ W).map (pairOf s), q x := fun h => by
    have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
    exact Lib.N26_1Fin.ae_push std_curve hm h
  refine ⟨?_, conditional_push hc, hpush ?_, hpush ?_, hpush ?_⟩
  · refine (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm).trans ?_
    rw [hxy]; exact (hb s).2
  · filter_upwards [hg] with c k
    have k2 := (k.2 hW).two
    clear k hc
    cases s
    · exact k2.symm
    · exact k2
  · filter_upwards [hg] with c hc t
    rw [AB_pair]; split_ifs <;> exact hc.1.2 _
  · filter_upwards [hg] with c hc t p p' hp hp' hl
    have key : p.a .left < p'.a .left ↔ p.a .right < p'.a .right := by
      rw [AB_pair] at hp hp'
      split_ifs at hp hp'
      · exact (hc.1.1.cut.order p p' hp hp').1
      · exact (hc.2 hW).order p p' hp hp'
    cases t
    · exact hl
    · exact key.2 hl

/-- **The cone cut along the wall `s`, crossed by the other wall**, for the law of field and curve. -/
theorem walls_cut (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ < W) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = W) (s : Side)
    (hc : Conditional (curveLaw γ W) (fun c => coneWall c s) (fun c => coneWall c s.opp)
      fun a ν => ChordsIn (fun _ => a) (adjLaw (γ ^ 2) (x - 2) (y - 2)) ν) :
    HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun q => (chain γ q.1 (AB .left (coneWall q.2 s) (coneWall q.2 s.opp)),
      chain γ q.1 (AB .right (coneWall q.2 s) (coneWall q.2 s.opp)))) ((wedge γ x).prod (wedge γ y)) ∧
    ∃ Φ : Chain (Bead γ) × Chain (Bead γ) → Chain (DBead γ 1), ∀ᵐ q ∂(coneField γ W).prod (curveLaw γ W), ∃ d b e,
      CutBy γ q.1 (coneWall q.2 s) (coneWall q.2 s.opp) d b e ∧ Cfg γ q.1 (coneWall q.2 s) (coneWall q.2 s.opp) d (fun m => b m 0) ∧
      Φ (chain γ q.1 (AB .left (coneWall q.2 s) (coneWall q.2 s.opp)), chain γ q.1 (AB .right (coneWall q.2 s) (coneWall q.2 s.opp))) =
        beads γ (attach (d.out, b)) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have := prob_curve hγ hW.le
  have hb := (banks_and_middle γ W hγ hW.le).2.1
  have hm : AEMeasurable (pairOf s) (curveLaw γ W) := (hb s).1.prodMk (hb s.opp).1
  have : IsProbabilityMeasure ((curveLaw γ W).map (pairOf s)) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have H := cut_law hγ' hx hy (wallLaw_of hγ hW hxy s hc)
  rw [hxy] at H
  have hT : AEMeasurable (fun q : PlaneField × Curve => (q.1, pairOf s q.2)) ((coneField γ W).prod (curveLaw γ W)) :=
    measurable_fst.aemeasurable.prodMk (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have e : ((coneField γ W).prod (curveLaw γ W)).map (fun q => (q.1, pairOf s q.2)) = (coneField γ W).prod ((curveLaw γ W).map (pairOf s)) := by
    have h1 := Measure.map_prod_map (coneField γ W) (curveLaw γ W) measurable_id hm.measurable_mk
    rw [Measure.map_id, ← Measure.map_congr hm.ae_eq_mk] at h1
    rw [h1]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hm.ae_eq_mk] with q hq
    exact Prod.ext rfl hq
  obtain ⟨⟨k1, k2⟩, Φ, k3⟩ := H
  rw [← e] at k1 k2 k3
  exact ⟨⟨k1.comp_aemeasurable hT, (AEMeasurable.map_map_of_aemeasurable k1 hT).symm.trans k2⟩, Φ, ae_of_ae_map hT k3⟩

end MoT.S28C5
