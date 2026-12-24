import MoT.JNHG
import MoT.Pf.S19_N1f
import MoT.Pf.S17_N17_3

/-!
# Joining, part H: the cone cut along the two root walks, `coneBeads`

`cut_sample'`: the proof of `S28C5.cut_sample`, which also gives the law of the list with its chords. `half_of`: the two sides of the chords are
the two halves of the cut along the walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16 MoT.S16C3A
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc MoT.S19 MoT.S28K1 MoT.S28C5

/-- `S28C5.cut_sample` with the laws of the list of beads and of the chords. -/
theorem cut_sample' {γ w₁ w₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < w₁) (h₂ : 0 < w₂) {M : Measure (Curve × Curve)} [IsProbabilityMeasure M]
    (H : WallLaw γ w₁ w₂ M) : ∃ (d : PlaneField × (Curve × Curve) → CutData) (c : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → ℕ → Fin 1 → Curve),
      HasLawOn (((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂)) (fun ω => plainBeads γ (d ω.1).out) (wedge γ (w₁ + w₂)) ∧
      HasLawOn (((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂)) (fun ω => ((d ω.1).out, c ω))
        (((((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂)).map fun ω => (d ω.1).out).prod
          (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2))))) ∧
      ∀ᵐ ω ∂((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂), (∃ e, IsCut γ (attach ((d ω.1).out, c ω)) e) ∧
        Cfg γ ω.1.1 ω.1.2.1 ω.1.2.2 (d ω.1) (fun m => c ω m 0) := by
  have hW : 0 < w₁ + w₂ := add_pos h₁ h₂
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have := prob_adj hγ h₁ h₂
  have := outLaw_prob hγ hW
  obtain ⟨d, c, h3, h4⟩ := crossings hγ hW H.fst H.snd
  set P := ((coneField γ (w₁ + w₂)).prod M).prod (Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2)) with hP
  have h2 : HasLawOn P Prod.fst ((coneField γ (w₁ + w₂)).prod M) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hs := slit_map (γ := γ) (W := w₁ + w₂) measurable_fst H.fst
  have hq : HasLawOn P (fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) (coneSlit γ (w₁ + w₂)) := by
    refine ⟨hs.1.comp_aemeasurable h2.1, ?_⟩
    have e1 : (P.map fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) = (P.map Prod.fst).map
        fun y => ((y.1, fun _ => y.2.1) : Dec ⊤ 1) := (AEMeasurable.map_map_of_aemeasurable hs.1.aemeasurable h2.1).symm
    rw [e1, h2.2]; exact hs.2
  have hw : HasLawOn P (fun ω => plainBeads γ (d ω.1).out) (wedge γ (w₁ + w₂)) := by
    have h5 := n16_C1 hγ hW
    have h6 : ∀ᵐ ω ∂P, coneCut γ (ω.1.1, fun _ => ω.1.2.1) = plainBeads γ (d ω.1).out := by
      have h7 := (S08S1.slit_pieces hγ hW).1
      rw [← hq.2] at h7
      filter_upwards [ae_of_ae_map hq.1 h7, h4] with ω a b using a.2 _ b.1
    have h8 : AEMeasurable (coneCut γ) (P.map fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) := by rw [hq.2]; exact h5.1
    have h9 : AEMeasurable (fun ω => coneCut γ (ω.1.1, fun _ => ω.1.2.1)) P := h8.comp_aemeasurable hq.1
    refine ⟨h9.congr h6, ?_⟩
    rw [← Measure.map_congr h6, ← h5.2, ← hq.2]
    exact (AEMeasurable.map_map_of_aemeasurable h8 hq.1).symm
  have hk := MoT.Sk15.join_15_text_kernel γ w₁ w₂ hγ h₁ h₂ P (fun ω => (d ω.1).out) c hw h3
  have g0 : ∀ᵐ x ∂adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2), IGBlueprint.Lib.N5_3Fin.Good x :=
    (S12G.chord_geometry ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩ (by linarith) (by linarith)).1.mono fun x hx => ⟨hx.simple, hx.chord⟩
  have hg := good_family g0 h3
  have hgeo : ∀ᵐ ω ∂P, SlitGeometry ω.1.2.1 (d ω.1) := by
    have h7 := S16C4.incidences hγ hW
    rw [← hq.2] at h7
    filter_upwards [ae_of_ae_map hq.1 h7, h4] with ω a b using a _ b.1
  have hM : ∀ {p : Curve × Curve → Prop}, (∀ᵐ x ∂M, p x) → ∀ᵐ ω ∂P, p ω.1.2 := fun {p} h =>
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h)
  refine ⟨d, c, hw, h3, ?_⟩
  filter_upwards [h4, hk.2, hg, hgeo, hM H.two] with ω a b g k t
  exact ⟨b.1, t, a.1, k, a.2, fun m _ => g m⟩

/-- One side of the chords is a half of the cut along the two walls. -/
theorem half_of {γ : ℝ} {h : PlaneField} {A B : Curve} {d : CutData} {b : ℕ → Fin 1 → Curve} (X : Cfg γ h A B d fun m => b m 0)
    (hex : ∃ e, IsCut γ (attach (d.out, b)) e) (s : Side)
    (ho : ∀ p p', IsPiece planeRegion (AB s A B) p → IsPiece planeRegion (AB s A B) p' → p.a s < p'.a s → p.a .left < p'.a .left)
    {v : Fin 2 → Curve} (hv : halfWalls s v = AB s A B) :
    ∃ d', IsHalfCut γ (h, v) s d' ∧ plainBeads γ d'.out = sector γ (sideOf s) (attach (d.out, b)) := by
  have hc := sector_chain X hex s ho
  obtain ⟨e, he⟩ := hex
  obtain ⟨κ, θ, K⟩ := exists_clocks X
  have h6 := glueList_of X he K (s := s) (q := ((h, fun _ => A) : Dec ⊤ 1)) rfl (W := fun _ => AB s A B) rfl ho
  have h7 := chain_of (q := ((h, fun _ => A) : Dec ⊤ 1)) (A := fun _ => AB s A B) (X.two.walls s) h6
  exact ⟨_, of_walls (n' := 2) (h := h) (v := fun _ => A) (v' := v) (A' := halfWalls s) hv.symm h6, h7.symm.trans hc⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- The walks of the curve in quantum time at the time zero are the root walks of the curve. -/
theorem walk_root (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ i : Side, walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 i = i.select (rootWalks (γ ^ 2) (ξ x)).1 (rootWalks (γ ^ 2) (ξ x)).2 := by
  have hk := flowing_sq hγ
  obtain ⟨g, hg, hglaw, hξg⟩ := Pf.S19_N1.exists_field hk (P := P) (ξ := ξ) hC.curve
  have h1 := Pf.S19_N1.walk_ctr hk
  have h2 := Pf.S19_N19_2.ctr_ae hk
  rw [← hglaw] at h1 h2
  filter_upwards [ae_of_ae_map hg h1, ae_of_ae_map hg h2, hξg, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x a1 a2 hx hcl i
  obtain ⟨-, -, -, -, -, τ, -, hτ0, hτ⟩ := hcl
  have hηξ : quantumCurve γ (h x) (ξ x) = retime (ξ x) τ.symm := by
    have h1 : ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := hτ
    conv_rhs => rw [h1]
    cases quantumCurve γ (h x) (ξ x) with | mk f =>
    exact congrArg Contour.mk (funext fun t => by simp [retime])
  have hsymm : τ.symm 0 = 0 := by rw [← hτ0, τ.symm_apply_apply, hτ0]
  rw [hηξ, MoT.Sfc.walk_retime (γ ^ 2) (hx ▸ a2.1.2.2) τ.symm 0 i, hsymm, hx]
  exact a1 i

/-- **The premise `ConeBeads` of 19.N19.1**: the cone cut along the right root walk, with the left one in its beads. -/
theorem coneBeads : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    MoT.Pf.S19_N1.ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  intro Ω _ γ hγ P h ξ hC
  have := hC.prob
  have hw : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  have hww : 2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2) = 4 - γ ^ 2 := by ring
  have : IsProbabilityMeasure (S16ON.rayPair γ (4 - γ ^ 2)) := (S16ON.pair_of_rays_on hγ (by linarith)).1
  have := prob_adj hγ hw hw
  have H := wallLaw_ray hγ
  obtain ⟨d, c, k1, k2, k3⟩ := cut_sample' hγ hw hw H
  -- the sample
  let y : Ω → PlaneField × (Curve × Curve) := fun x => (h x, (rootWalks (γ ^ 2) (ξ x)).2, (rootWalks (γ ^ 2) (ξ x)).1)
  have hy : HasLawOn P y ((coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))).prod (S16ON.rayPair γ (4 - γ ^ 2))) := by
    have r := root_law hγ
    have r1 : AEMeasurable (fun c => ((rootWalks (γ ^ 2) c).2, (rootWalks (γ ^ 2) c).1)) (P.map ξ) := by rw [hC.curve.2]; exact r.1
    have r2 : AEMeasurable (fun x => ((rootWalks (γ ^ 2) (ξ x)).2, (rootWalks (γ ^ 2) (ξ x)).1)) P := r1.comp_aemeasurable hC.curve.1
    refine ⟨hC.field.1.prodMk r2, ?_⟩
    have hm : Measurable fun c => ((rootWalks (γ ^ 2) c).2, (rootWalks (γ ^ 2) c).1) :=
      measurable_swap.comp (Pf.S19_N19_2.rootWalks_spec (flowing_sq hγ)).1
    have hi : IndepFun h (fun x => ((rootWalks (γ ^ 2) (ξ x)).2, (rootWalks (γ ^ 2) (ξ x)).1)) P := hC.indep.comp measurable_id hm
    refine ((indepFun_iff_map_prod_eq_prod_map_map hC.field.1 r2).1 hi).trans ?_
    rw [hC.field.2, hww, ← r.2, ← hC.curve.2, AEMeasurable.map_map_of_aemeasurable r1 hC.curve.1]
    rfl
  let T : Ω × (ℕ → Curve) → (PlaneField × (Curve × Curve)) × (ℕ → Curve) := fun p => (y p.1, p.2)
  let Q : Measure (ℕ → Curve) := spare γ (2 - γ ^ 2 / 2) (2 - γ ^ 2 / 2)
  have hT : HasLawOn (P.prod Q) T (((coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))).prod (S16ON.rayPair γ (4 - γ ^ 2))).prod Q) := by
    refine ⟨(hy.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable, ?_⟩
    obtain ⟨y', my, ey⟩ := hy.1
    have h1 := Measure.map_prod_map P Q my measurable_id
    rw [Measure.map_id, ← Measure.map_congr ey, hy.2] at h1
    rw [h1]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ey] with q hq
    exact Prod.ext hq rfl
  have pull : ∀ {Z : Type} [MeasurableSpace Z] {f : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → Z} {ν : Measure Z},
      HasLawOn (((coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))).prod (S16ON.rayPair γ (4 - γ ^ 2))).prod Q) f ν →
      HasLawOn (P.prod Q) (fun p => f (T p)) ν := fun {Z} _ {f ν} hf => by
    rw [← hT.2] at hf
    exact ⟨hf.1.comp_aemeasurable hT.1, (AEMeasurable.map_map_of_aemeasurable hf.1 hT.1).symm.trans hf.2⟩
  have o3 := Measure.quasiMeasurePreserving_fst (ν := Q) |>.ae (Measure.quasiMeasurePreserving_snd (μ := coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))) |>.ae H.order)
  have k4 := k3.and o3
  rw [← hT.2] at k4
  refine ⟨ℕ → Curve, inferInstance, Q, inferInstance, fun p => (d (y p.1)).out, fun p => c (T p), 1, pull k1, ?_, ?_⟩
  · have e : (P.prod Q).map (fun p => (d (y p.1)).out) =
        (((coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))).prod (S16ON.rayPair γ (4 - γ ^ 2))).prod Q).map fun ω => (d ω.1).out := by
      have hf : AEMeasurable (fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => (d ω.1).out)
          (((coneField γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))).prod (S16ON.rayPair γ (4 - γ ^ 2))).prod Q) := measurable_fst.comp_aemeasurable k2.1
      exact (pull ⟨hf, rfl⟩).2
    rw [e]; exact pull k2
  · filter_upwards [ae_of_ae_map hT.1 k4, Measure.quasiMeasurePreserving_fst.ae (walk_root γ hγ P h ξ hC)] with p ⟨⟨a1, a2⟩, a3⟩ a4
    have w1 : ∀ s, halfWalls s (rootWalls γ (h p.1) (quantumCurve γ (h p.1) (ξ p.1))).2 =
        AB s (rootWalks (γ ^ 2) (ξ p.1)).2 (rootWalks (γ ^ 2) (ξ p.1)).1 := fun s => by
      have l := a4 .left
      have r := a4 .right
      funext t
      cases s <;> cases t
      · exact r
      · exact l
      · exact l
      · exact r
    exact ⟨half_of a2 a1 .right (a3 .right) (w1 .right), half_of a2 a1 .left (a3 .left) (w1 .left)⟩

end MoT.JNH
