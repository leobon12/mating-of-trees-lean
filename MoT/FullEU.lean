import MoT.FullET
import MoT.FullE
import MoT.FullEC
import MoT.FullEK
import MoT.S16RA

/-!
# Every embedding, part U: item 1.17 for every embedding of the cone, the theorem

`wpTrace_mv`: the whole-plane curve keeps its law under `z ↦ a z`, for every `κ > 0`. `cone_coupling`: a cone in any embedding with an independent curve is, with
one uniform variable, a sample in another chart. `item1_17_any`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S28K1

local notation "I" => unitInterval

variable {γ W q ρ μ : ℝ}

/-! ## The law of the curve -/

theorem aemeas_path (hq : 0 < q) (hρ : -2 < ρ) : AEMeasurable PlaneRay.path (wpLaw q ρ μ) :=
  Lib.N24_5.measurable_pathM.aemeasurable.congr
    ((Lib.N38_6Fin.wp_reg μ hq hρ).mono fun _ h => (Lib.N24_5.path_eq_pathM (Lib.N24_5.mem_regSet h.1 h.2.1)).symm)

/-- A measure preserving map of the rays which moves the paths by `M` keeps the law of the path. -/
theorem wpTrace_of {M : SphereMap} (hM : Continuous M) (hq : 0 < q) (hρ : -2 < ρ) {T : PlaneRay → PlaneRay} (hT : Measurable T)
    (hl : (wpLaw q ρ μ).map T = wpLaw q ρ μ)
    (hp : ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → (T e).path = e.path.map M) :
    (wpTrace q ρ μ).map (fun c => c.map M) = wpTrace q ρ μ := by
  have h1 := aemeas_path (μ := μ) hq hρ
  have h2 : AEMeasurable PlaneRay.path ((wpLaw q ρ μ).map T) := by rw [hl]; exact h1
  unfold wpTrace
  rw [AEMeasurable.map_map_of_aemeasurable (Lib.N61_1.measurable_cmap hM).aemeasurable h1]
  conv_rhs => rw [← hl, AEMeasurable.map_map_of_aemeasurable h2 hT.aemeasurable]
  exact Measure.map_congr ((Lib.N38_6Fin.wp_reg μ hq hρ).mono fun e h => (hp e h.1 h.2.1).symm)

theorem wpTrace_turn (hq : 0 < q) (hρ : -2 < ρ) (α : ℝ) : (wpTrace q ρ μ).map (fun c => c.map (mul (cis α))) = wpTrace q ρ μ := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  let p : Seed := ⟨q, ρ, -μ * Real.sqrt q⟩
  have hμ : p.μ = μ := by
    show -(-μ * Real.sqrt q) / Real.sqrt q = μ
    field_simp
  have hr : (wpLaw q ρ μ).map (Lib.N50_2Fin.LowY.rot α) = wpLaw q ρ μ := by
    have h := Lib.N50_2Fin.LowY.rot_law (p := p) ⟨hq, hρ⟩ α
    rw [show p.rayLaw = wpLaw q ρ μ by rw [← hμ]; rfl] at h
    exact h
  exact wpTrace_of (continuous_mulSph (Lib.N50_2Fin.LowY.cis_ne α)) hq hρ (Lib.N50_2Fin.LowY.measurable_rot α) hr fun e h1 h2 => S16RA.rot_path h1 h2 α

theorem wpTrace_scale (hq : 0 < q) (hρ : -2 < ρ) {r : ℝ} (hr : 0 < r) : (wpTrace q ρ μ).map (fun c => c.map (mul (r : ℂ))) = wpTrace q ρ μ := by
  have hv : (wpLaw q ρ μ).map (fun e => e.viewedAt (-Real.log r)) = wpLaw q ρ μ := ((Lib.N73_1Fin.wp_law μ hq hρ).2.2 _).1
  refine wpTrace_of (continuous_mulSph (Complex.ofReal_ne_zero.2 hr.ne')) hq hρ (Lib.N24_5.measurable_viewedAt _) hv fun e h1 h2 => ?_
  have h3 : (e.viewedAt (-Real.log r)).path = Lib.N73_1Fin.sc (- -Real.log r) e.path := Lib.N24_5Scale.viewedAt_path h1 h2 _
  rw [h3, neg_neg]
  unfold Lib.N73_1Fin.sc; rw [Real.exp_log hr]; rfl

/-- **The whole-plane curve keeps its law under `z ↦ a z`.** -/
theorem wpTrace_mv (hq : 0 < q) (hρ : -2 < ρ) {a : ℂ} (ha : a ≠ 0) : (wpTrace q ρ μ).map (fun c => c.map (mul a)) = wpTrace q ρ μ := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := continuous_mulSph (Lib.N50_2Fin.LowY.cis_ne a.arg)
  have h2 := continuous_mulSph (Complex.ofReal_ne_zero.2 hn.ne')
  have e : (fun c : Curve => c.map (mul a)) = (fun c => c.map (mul (cis a.arg))) ∘ fun c => c.map (mul (‖a‖ : ℂ)) := by
    funext c
    rw [Function.comp_apply, Lib.N73_1Fin.map_map_univ _ h2 h1, mulSph_comp]
    congr 3
    have := Complex.norm_mul_exp_arg_mul_I a
    rw [mul_comm] at this
    exact this.symm
  rw [e, ← Measure.map_map (Lib.N61_1.measurable_cmap h1) (Lib.N61_1.measurable_cmap h2), wpTrace_scale hq hρ hn, wpTrace_turn hq hρ]

theorem spiral_mv (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {a : ℂ} (ha : a ≠ 0) :
    MeasurePreserving (fun (c : Fin 1 → Curve) i => (c i).map (mul a)) (spiral γ W) (spiral γ W) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hρ : -2 < 4 * W / γ ^ 2 - 2 := by
    have : 0 < 4 * W / γ ^ 2 := by positivity
    linarith
  have hq : 0 < dual (γ ^ 2) := by have := S28C1.four_lt hγ; linarith
  have hm : Measurable fun c : Curve => c.map (mul a) := Lib.N61_1.measurable_cmap (continuous_mulSph ha)
  have h1 : Measurable fun (c : Fin 1 → Curve) i => (c i).map (mul a) := measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have h2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  refine ⟨h1, ?_⟩
  unfold spiral oneCurve
  conv_rhs => rw [← wpTrace_mv (μ := 0) hq hρ ha]
  rw [Measure.map_map h1 h2, Measure.map_map h2 hm]; rfl

/-! ## The coupling -/

/-- **A cone in any embedding with an independent curve is a sample in another chart**, on the space with one more uniform variable. -/
theorem cone_coupling (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField}
    {c : Ω → Fin 1 → Curve} (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (spiral γ W))) :
    ∃ f : Ω × I → Dec ⊤ 1, Measurable f ∧ (P.prod volume).map f = counterCone γ W ∧
      ∀ᵐ q ∂P.prod (volume : Measure I), ∃ a : ℂ, a ≠ 0 ∧ (h q.1, c q.1) = mulDec γ a (f q) := by
  have := S16RA.std_plane 1
  have := spiral_prob hγ hW
  have hm : AEMeasurable h P := measurable_fst.comp_aemeasurable hc.1
  have hmass : IsProbabilityMeasure (coneField γ W) := by
    have h1 : IsProbabilityMeasure (cone γ W) := hh.2 ▸ (Measure.isProbabilityMeasure_map_iff hh.1).2 inferInstance
    unfold cone at h1
    exact (Measure.isProbabilityMeasure_map_iff (measurable_surf γ).aemeasurable).1 h1
  have : IsProbabilityMeasure (counterCone γ W) := inferInstanceAs (IsProbabilityMeasure ((coneField γ W).prod (spiral γ W)))
  have hrad : ∀ᵐ p ∂counterCone γ W, ∀ s : ℂ, s ≠ 0 → S16RA.rad γ (S16RA.act γ s p).1 = S16RA.rad γ p.1 / ‖s‖ := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := coneField γ W) (ν := spiral γ W) |>.ae (S16RA.ae_rad hγ hW)
    exact h1.mono fun p hp s hs => by rw [S16RA.act_eq γ hs]; exact hp s hs
  obtain ⟨f, h1, h2, h3⟩ := exists_sample (μ := counterCone γ W) (act := S16RA.act γ) (r := fun p => S16RA.rad γ p.1) (S16RA.measurable_act γ 1)
    (fun a b ha hb p => S16RA.act_act γ ha hb p) (fun p => by rw [S16RA.act_eq γ one_ne_zero, mulDec_one]) (S16RA.measurable_rad.comp measurable_fst)
    (fun p => S16RA.rad_pos _) hrad (S := fun ω => (h ω, c ω)) hc.1 fun D hD hi =>
      law_inv hm hh hc.2 (mv := fun s c i => (c i).map (mul s⁻¹)) (fun s hs => spiral_mv hγ hW (inv_ne_zero hs)) hD fun s hs g y => by
        have := hi s hs (g, y)
        rwa [S16RA.act_eq γ hs] at this
  refine ⟨f, h1, h2, h3.mono fun q ⟨a, ha, e⟩ => ⟨a, ha, ?_⟩⟩
  rw [e, S16RA.act_eq γ ha]

/-! ## The item -/

/-- **Almost every sample is fine.** -/
theorem ae_coneFine (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : ∃ g, Measurable g ∧ ∀ᵐ q ∂counterCone γ W, ConeFine γ W g q := by
  obtain ⟨c1, c2, c3, c4, -, -, -, g, hg, c5⟩ := item1_17 γ W hγ hW
  refine ⟨g, hg, ?_⟩
  filter_upwards [c1, c2, c3, c4, c5, Sk28.ae_cone_curve hγ hW (S28C5.ae_banks hγ hW), (MoT.S28C5.cone_cut γ W hγ hW).2.1] with q a1 a2 a3 a4 a5 a6 a7
  exact ⟨⟨a1.1, a6.1.zero, a6.1.one⟩, a2, fun h => (a6.2.2 h).1, a1.2.1, a7.2, a3, a4, a5⟩

/-- **Item 1.17 for every embedding** of the cone with an independent curve, on any probability space, with one Borel map chosen before the space. -/
theorem item1_17_any (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : CounterConeAny γ W := by
  have h0 := Sk28.gt_of_range hγ
  have hW0 : 0 < W := (S28C4.midW_pos h0).trans_le hW
  obtain ⟨g, hg, hF⟩ := ae_coneFine hγ hW
  refine ⟨g, hg, fun {Ω} _ P _ h c hh hc => ?_⟩
  obtain ⟨f, f1, f2, f3⟩ := cone_coupling h0 hW0 hh hc
  have h1 : ∀ᵐ q ∂P.prod (volume : Measure I), ConeFine γ W g (f q) := ae_of_ae_map f1.aemeasurable (by rw [f2]; exact hF)
  have h2 : ∀ᵐ q ∂P.prod (volume : Measure I), ConeFine γ W g (h q.1, c q.1) ∧ coneRec γ (h q.1, c q.1) = coneRec γ (f q) := by
    filter_upwards [h1, f3] with q F ⟨a, ha, e⟩
    rw [e]; exact F.mv ha
  have h3 : ∀ᵐ ω ∂P, ConeFine γ W g (h ω, c ω) := ae_strip (h2.mono fun _ h => h.1)
  have hl := (item1_17 γ W hγ hW).2.2.2.2.1
  have hl' : AEMeasurable (coneRec γ) ((P.prod (volume : Measure I)).map f) := by rw [f2]; exact hl.1
  obtain ⟨m1, m2⟩ := map_strip (F := fun ω => coneRec γ (h ω, c ω)) (hl'.comp_aemeasurable f1.aemeasurable) (h2.mono fun _ h => h.2)
  refine ⟨h3.mono fun _ F => ⟨F.run.walls, F.mid, F.rest.1⟩, h3.mono fun _ F => F.all, h3.mono fun _ F => F.welded, h3.mono fun _ F => F.matched, ⟨m1, ?_⟩,
    h3.mono fun _ F => F.back⟩
  refine m2.trans ?_
  have := AEMeasurable.map_map_of_aemeasurable hl' f1.aemeasurable
  rw [f2] at this
  exact this.symm.trans hl.2

end MoT.Full
