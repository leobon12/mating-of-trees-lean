import MoT.S22G6AC
import MoT.Pf.S19_main

/-!
# 22.G6c, part A: the field of the future at time one

By 19.1 at the time one the past and the future half are independent. The first-hit field `h₁` of the future half is a Borel function of its bead (22.G6a, part B),
and the lengths on `[0, 1]` are a Borel function of the past half (last clause of 19.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal
open MoT.S22G6A

namespace MoT.S22G6C

variable {γ : ℝ}

/-- **The first-hit field of a thick half is a Borel function of its beads**, and the half has a list with this field, for `k ≤ 2` and at any time. -/
theorem exists_field (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) :
    ∃ (Ψ : Chain (DBead γ 1) → HField) (G : Set (Chain (DBead γ 1))), Measurable Ψ ∧ MeasurableSet G ∧
      (Sfc.halfLaw γ).map Ψ = thickField γ (2 - γ ^ 2 / 2) ∧ (∀ᵐ C ∂Sfc.halfLaw γ, C ∈ G) ∧
      ∀ (h : PlaneField) (c : Contour) (t : ℝ) (e : Side) (r : RawChain (Dec hWin 1)), Sfc.IsHalf γ h c t e r → beads γ r ∈ G →
        ∃ l p, p.1 = Ψ (beads γ r) ∧ Sfc.IsHalf γ h c t e fun n => if n = 0 then some (l, p) else none := by
  obtain ⟨D, R, hD, hR, hDR, hae⟩ := exists_slice (W := 2 - γ ^ 2 / 2) hγ (by linarith)
  obtain ⟨f, hf, hf1⟩ := exists_only (X := DBead γ 1)
  set μ := thickField γ (2 - γ ^ 2 / 2) with hμ
  set ν := Sfc.chordFill γ with hν
  have hΨ : Measurable fun C => (R (f C)).1 := measurable_fst.comp (hR.comp hf)
  have hlaw : Sfc.halfLaw γ = (μ.prod ν).map (oneBead γ) := halfLaw_eq hk
  have g1 : ∀ᵐ q ∂μ.prod ν, DBead.mk γ (q.1, fun _ : Fin 1 => q.2) ∈ D ∧ R (DBead.mk γ (q.1, fun _ => q.2)) = (q.1, fun _ => q.2) :=
    (Measure.quasiMeasurePreserving_fst.ae hae).mono fun q hq => hq _
  refine ⟨fun C => (R (f C)).1, {C | ∃ b ∈ D, C = Chain.mk (RawChain.single b)}, hΨ, measurable_only hD, ?_, ?_, ?_⟩
  · rw [hlaw, Measure.map_map hΨ (measurable_oneBead γ)]
    have h1 : (fun C => (R (f C)).1) ∘ oneBead γ =ᵐ[μ.prod ν] Prod.fst := by
      filter_upwards [g1] with q hq
      show (R (f (oneBead γ q))).1 = q.1
      rw [show f (oneBead γ q) = _ from hf1 _, hq.2]
    rw [Measure.map_congr h1, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [hlaw]
    refine (ae_map_iff (measurable_oneBead γ).aemeasurable (measurable_only hD)).2 ?_
    filter_upwards [g1] with q a1 using ⟨_, a1.1, rfl⟩
  · rintro h c t e r hx ⟨b, hb, hbx⟩
    have hfb : f (beads γ r) = b := by rw [hbx, hf1]
    obtain ⟨n, l, h1, h2⟩ := single_iff.1 (show Chain.mk (r.map (DBead.mk γ)) = _ from hbx)
    have h1' : (r n).map (fun q => (q.1, DBead.mk γ q.2)) = some (l, b) := h1
    obtain ⟨⟨l', p⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h1'
    obtain ⟨rfl, hpb⟩ := Prod.mk.inj h4
    have h5 : ∀ m, m ≠ n → r m = none := fun m hm => Option.map_eq_none_iff.1 (show (r m).map (fun q => (q.1, DBead.mk γ q.2)) = none from h2 m hm)
    obtain ⟨a, ha, he⟩ := (DBead.mk_eq_iff γ p (R b)).1 (hpb.trans (hDR b hb).symm)
    have h6 := half_mul hx h3 h5 ha
    rw [← he] at h6
    exact ⟨l', R b, by show _ = (R (f (beads γ r))).1; rw [hfb], h6⟩

/-- **The field of the future at time one**: the law, the independence of the lengths on `[0, 1]`, and the list of the half. -/
theorem future_field (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Sfc.Coupled γ P h ξ) :
    ∃ h₁ : Ω → HField, HasLawOn P h₁ (thickField γ (2 - γ ^ 2 / 2)) ∧
      IndepFun h₁ (fun x (u : Icc (0 : ℝ) 1) => Sfc.lengthPair γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) u) P ∧
      ∀ᵐ x ∂P, ∃ l p, p.1 = h₁ x ∧
        Sfc.IsHalf γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) 1 .right fun n => if n = 0 then some (l, p) else none := by
  have hp := hC.prob
  obtain ⟨Ψ, G, hΨ, hG, h1, h2, h3⟩ := exists_field hγ hk
  obtain ⟨r, hr, hH, hl⟩ := MoT.Pf.S19_main.prop19_1 γ hγ P h ξ hC 1
  obtain ⟨σ, ρ, -, -, HZ⟩ := MoT.Sfc.thm19_3 γ hγ
  obtain ⟨hB, -, -, hg⟩ := HZ P h ξ hC
  obtain ⟨g, hgm, hgZ⟩ := hg 1 .left
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hprob : IsProbabilityMeasure (Sfc.halfLaw γ) := by
    unfold Sfc.halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  have hleft : P.map (fun x => beads γ (r .left x)) = Sfc.halfLaw γ := by
    have h1 := congrArg (Measure.map Prod.fst) hl
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hm _).prodMk (hm _)), Measure.map_fst_prod, measure_univ, one_smul] at h1
  have hright : P.map (fun x => beads γ (r .right x)) = Sfc.halfLaw γ := by
    have h1 := congrArg (Measure.map Prod.snd) hl
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _)), Measure.map_snd_prod, measure_univ, one_smul] at h1
  have hind : IndepFun (fun x => beads γ (r .left x)) (fun x => beads γ (r .right x)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hm _) (hm _), hleft, hright]; exact hl
  refine ⟨fun x => Ψ (beads γ (r .right x)), ⟨hΨ.comp_aemeasurable (hm _), ?_⟩, ?_, ?_⟩
  · rw [← h1, ← hright, AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable (hm _)]; rfl
  · let g' : Chain (DBead γ 1) → Icc (0 : ℝ) 1 → ℝ × ℝ := fun C u => g C (1 - u) - g C 1
    have hg' : Measurable g' := measurable_pi_iff.2 fun u => ((measurable_pi_apply _).comp hgm).sub ((measurable_pi_apply _).comp hgm)
    refine (hind.symm.comp hΨ hg').congr (ae_eq_refl _) ?_
    filter_upwards [hH, hgZ, hB.zero] with x a1 a2 a3
    funext u
    have b1 := a2 _ (a1 .left) (1 - u) (by linarith [u.2.2])
    have b2 := a2 _ (a1 .left) 1 zero_le_one
    show g _ _ - g _ _ = _
    rw [b1, b2]
    have e1 : (1 : ℝ) + Side.left.sign * (1 - (u : ℝ)) = u := by simp [Side.sign]
    have e2 : (1 : ℝ) + Side.left.sign * 1 = 0 := by simp [Side.sign]
    rw [e1, e2, a3]; simp
  · filter_upwards [hH, ae_of_ae_map (hm .right) (hright ▸ h2)] with x a1 a2 using h3 _ _ _ _ _ (a1 .right) a2

end MoT.S22G6C
