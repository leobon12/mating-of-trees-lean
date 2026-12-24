import MoT.S28C5F
import MoT.S28C5S
import MoT.S16C3AI
import MoT.S28K1V
import MoT.S28C5N
import MoT.Sk15JoinDef

/-!
# Piece 28.K2, part I: the cone cut along one wall and crossed by the other, for any two weights

`cut_law`: Theorem 15.4 (`anc_15_text_kernel`) in the beads of the cone cut along the first wall (16.C1). It gives the list of the second cut at almost
every sample, the law of the two chains of the pieces of the plane between the two walls, and the map which recovers the beads with their chords.
The first half of the proof is that of `S16C3A.cut_ae`, where the two weights are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16 MoT.S16C3A
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

/-- The chain of the pieces of the plane between the walls `W`. -/
def chain (γ : ℝ) (h : PlaneField) (W : Side → Curve) : Chain (Bead γ) :=
  cut γ planeRegion (fun _ : Fin 0 → Curve => W) (RawChain.single ((h, Fin.elim0) : Dec ⊤ 0))

theorem chain_of {γ : ℝ} {n : ℕ} {q : Dec ⊤ n} {A : (Fin n → Curve) → Side → Curve} (hA : S13C0.GoodWalls (A q.2)) {d : CutData}
    (hd : d.Of γ planeRegion A (RawChain.single q)) : chain γ q.1 (A q.2) = plainBeads γ d.out :=
  (S13C0.pieces_chain S28K1.open_plane Subset.rfl (S13C0.labelled_single _) fun _ _ _ _ _ => hA).2.2 d
    (of_walls (n' := 0) (h := q.1) (v := q.2) (v' := Fin.elim0) (A' := fun _ => A q.2) rfl hd)

/-- The law is seen without the spare variables. -/
theorem law_fst {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure X} [IsProbabilityMeasure P]
    {θ : Measure Y} [IsProbabilityMeasure θ] {f : X → Z} (hf : AEMeasurable f P) {ν : Measure Z} (h : HasLawOn (P.prod θ) (fun ω => f ω.1) ν) :
    HasLawOn P f ν := by
  have e : (P.prod θ).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨hf, ?_⟩
  rw [← h.2]
  conv_lhs => rw [← e]
  exact AEMeasurable.map_map_of_aemeasurable (by rw [e]; exact hf) measurable_fst.aemeasurable

/-- The chain between two walls is measurable for every law of field and walls for which the walls are good. -/
theorem chain_aem (γ : ℝ) {ζ : Measure PlaneField} [IsProbabilityMeasure ζ] {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {M : Measure X} [IsProbabilityMeasure M]
    {w : X → Side → Curve} (hw : AEMeasurable w M) (hg : ∀ᵐ x ∂M, S13C0.GoodWalls (w x) ∧ (w x .left).run 0 = pt 0) :
    AEMeasurable (fun y : PlaneField × X => chain γ y.1 (w y.2)) (ζ.prod M) := by
  obtain ⟨v, hv, e⟩ := hw
  have hg' : ∀ᵐ x ∂M, S13C0.GoodWalls (v x) ∧ (v x .left).run 0 = pt 0 := by filter_upwards [hg, e] with x a b using b ▸ a
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : Countable Side := S13C2.countable_side
  have pβ : IsProbabilityMeasure (M.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  obtain ⟨D, p, T, -, hD, h1⟩ := exists_wall_list γ (β := M.map v)
    ((S16C3B.ae_map_exists hv hg').mono fun A ⟨x, hx, e⟩ => e ▸ hx)
  refine ⟨fun y => plainBeads γ (D y.1 (v y.2)).out, (measurable_plainBeads γ).comp (hD.comp (measurable_fst.prodMk (hv.comp measurable_snd))), ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map hv.aemeasurable h1), Measure.quasiMeasurePreserving_snd.ae e,
    Measure.quasiMeasurePreserving_snd.ae hg] with y a b c
  show chain γ y.1 (w y.2) = _
  rw [b] at c ⊢
  exact chain_of (q := ((y.1, Fin.elim0) : Dec ⊤ 0)) (A := fun _ => v y.2) c.1 (a y.1).1

/-- **Where the sides determine the chain with its curves they do so for every chain with the same joint law.** -/
theorem recovers_law {γ w₁ w₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < w₁) (h₂ : 0 < w₂) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Ω → RawChain (Dec hWin 1)} (h : HasLawOn P (fun ω => (beads γ (r ω), sector γ 0 (r ω), sector γ 1 (r ω)))
      ((cutWedge γ w₁ w₂).map fun r => (beads γ r, sector γ 0 r, sector γ 1 r))) :
    HasLawOn P (fun ω => (sector γ 0 (r ω), sector γ 1 (r ω))) ((wedge γ w₁).prod (wedge γ w₂)) ∧
    ∃ Φ : Chain (Bead γ) × Chain (Bead γ) → Chain (DBead γ 1), ∀ᵐ ω ∂P, Φ (sector γ 0 (r ω), sector γ 1 (r ω)) = beads γ (r ω) := by
  obtain ⟨k1, -, ⟨-, Φ, hΦ, k2⟩, -⟩ := MoT.Sk15.join_15_4 γ w₁ w₂ hγ h₁ h₂
  have mF : AEMeasurable (fun r => (beads γ r, sector γ 0 r, sector γ 1 r)) (cutWedge γ w₁ w₂) := (measurable_beads γ 1).aemeasurable.prodMk k1.1
  refine ⟨⟨measurable_snd.comp_aemeasurable h.1, ?_⟩, Φ, ?_⟩
  · refine (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.1).symm.trans ?_
    rw [h.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable mF]
    exact k1.2
  · obtain ⟨Ψ, hΨ, k3⟩ := code_deco hγ (add_pos h₁ h₂) (oneCurve (adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2)))
    have : StandardBorelSpace (RawChain (Dec hWin 1)) := inferInstance
    let Q : Measure (Chain (DBead γ 1) × Chain (Bead γ) × Chain (Bead γ)) := (cutWedge γ w₁ w₂).map fun r => (beads γ r, sector γ 0 r, sector γ 1 r)
    have mΦ : Measurable fun x : Chain (DBead γ 1) × Chain (Bead γ) × Chain (Bead γ) => Φ x.2 := hΦ.comp measurable_snd
    -- the law of the first entry, and of the value of the map
    have l1 : Q.map Prod.fst = (cutWedge γ w₁ w₂).map (beads γ) := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable mF
    have l2 : Q.map (fun x => Φ x.2) = (cutWedge γ w₁ w₂).map (beads γ) :=
      (AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable mF).trans (Measure.map_congr k2)
    have a1 : ∀ᵐ x ∂Q, beads γ (Ψ x.1) = x.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [l1]; exact k3)
    have a2 : ∀ᵐ x ∂Q, beads γ (Ψ (Φ x.2)) = Φ x.2 := ae_of_ae_map mΦ.aemeasurable (by rw [l2]; exact k3)
    have a3 : ∀ᵐ x ∂Q, Ψ (Φ x.2) = Ψ x.1 := by
      refine (ae_map_iff mF (measurableSet_eq_fun (hΨ.comp mΦ) (hΨ.comp measurable_fst))).2 (k2.mono fun r hr => ?_)
      exact congrArg Ψ hr
    have a4 : ∀ᵐ x ∂Q, Φ x.2 = x.1 := by
      filter_upwards [a1, a2, a3] with x b1 b2 b3
      rw [← b1, ← b2, b3]
    exact ae_of_ae_map h.1 (by rw [h.2]; exact a4)

/-- What is used of the law `M` of the two walls: the first has the law of the slit, the second runs through the beads of its slit cone with independent
chords; the walls are apart, and the pieces have the same order along both. -/
structure WallLaw (γ w₁ w₂ : ℝ) (M : Measure (Curve × Curve)) : Prop where
  fst : M.map Prod.fst = outLaw γ (w₁ + w₂)
  snd : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2)) ν
  two : ∀ᵐ x ∂M, Two x.1 x.2
  zero : ∀ᵐ x ∂M, ∀ s, (AB s x.1 x.2 .left).run 0 = pt 0
  order : ∀ᵐ x ∂M, ∀ s p p', IsPiece planeRegion (AB s x.1 x.2) p → IsPiece planeRegion (AB s x.1 x.2) p' → p.a s < p'.a s → p.a .left < p'.a .left

/-- The chain between the walls is the sector of the beads, at a sample with the geometry `Cfg`. -/
theorem sector_chain {γ : ℝ} {h : PlaneField} {A B : Curve} {d : CutData} {b : ℕ → Fin 1 → Curve} (X : Cfg γ h A B d fun m => b m 0)
    (hex : ∃ e, IsCut γ (attach (d.out, b)) e) (s : Side)
    (ho : ∀ p p', IsPiece planeRegion (AB s A B) p → IsPiece planeRegion (AB s A B) p' → p.a s < p'.a s → p.a .left < p'.a .left) :
    chain γ h (AB s A B) = sector γ (sideOf s) (attach (d.out, b)) := by
  obtain ⟨e₀, he₀⟩ := hex
  have hx : ∀ s, ∃ d', CutData.Of d' γ half (walls (sideOf s)) (attach (d.out, b)) := fun s => ⟨_, he₀ s⟩
  have he : IsCut γ (attach (d.out, b)) fun s => (hx s).choose := fun s => (hx s).choose_spec
  obtain ⟨κ, θ, K⟩ := exists_clocks X
  have h6 := glueList_of X he K (s := s) (q := ((h, fun _ => A) : Dec ⊤ 1)) rfl (W := fun _ => AB s A B) rfl ho
  refine (chain_of (q := ((h, fun _ => A) : Dec ⊤ 1)) (A := fun _ => AB s A B) (X.two.walls s) h6).trans ?_
  show plainBeads γ (hx s).choose.out = cut γ half _ _
  unfold cut
  rw [dite_eq_left (hx s)]

/-- The chords of an independent family are good. -/
theorem good_family {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Curve} [IsProbabilityMeasure ν]
    {q : Curve → Prop} (g0 : ∀ᵐ x ∂ν, q x) {x : Ω → Y} {c : Ω → ℕ → Fin 1 → Curve}
    (h3 : HasLawOn P (fun ω => (x ω, c ω)) ((P.map x).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve ν)))) : ∀ᵐ ω ∂P, ∀ m, q (c ω m 0) := by
  have m2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have p1 : IsProbabilityMeasure (oneCurve ν) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  have a1 : asProb (oneCurve ν) = oneCurve ν := ite_eq_left p1
  refine ae_all_iff.2 fun m => ?_
  have m3 : Measurable fun x : Y × (ℕ → Fin 1 → Curve) => x.2 m := (measurable_pi_apply m).comp measurable_snd
  have e1 : (P.map fun ω => c ω m) = oneCurve ν := by
    have e2 : (P.map fun ω => c ω m) = (P.map fun ω => (x ω, c ω)).map fun x => x.2 m :=
      (AEMeasurable.map_map_of_aemeasurable m3.aemeasurable h3.1).symm
    have : IsProbabilityMeasure (P.map x) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp_aemeasurable h3.1)).2 inferInstance
    rw [e2, h3.2, show (fun x : Y × (ℕ → Fin 1 → Curve) => x.2 m) = (fun y => y m) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply m) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval, a1]
  have e3 : (P.map fun ω => c ω m 0) = ν := by
    have e4 : (P.map fun ω => c ω m 0) = (P.map fun ω => c ω m).map fun x => x 0 :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (m3.comp_aemeasurable h3.1)).symm
    rw [e4, e1, oneCurve, Measure.map_map (measurable_pi_apply 0) m2]
    exact Measure.map_id
  refine ae_of_ae_map (f := fun ω => c ω m 0) ((measurable_pi_apply 0).comp_aemeasurable (m3.comp_aemeasurable h3.1)) ?_
  rw [e3]; exact g0

/-- The spare chords. -/
abbrev spare (γ w₁ w₂ : ℝ) : Measure (ℕ → Curve) := Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2)

theorem prob_adj {γ w₁ w₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < w₁) (h₂ : 0 < w₂) : IsProbabilityMeasure (adjLaw (γ ^ 2) (w₁ - 2) (w₂ - 2)) :=
  Lib.StageLaw.isProbabilityMeasure_chordal (by have := hγ.1; positivity) (Lib.N7_1.legal_adj (by linarith) (by linarith)).1

/-- The cut on the space with the spare chords: the geometry, the law of the beads with their chords and its two sides. -/
theorem cut_sample {γ w₁ w₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < w₁) (h₂ : 0 < w₂) {M : Measure (Curve × Curve)} [IsProbabilityMeasure M]
    (H : WallLaw γ w₁ w₂ M) : ∃ (d : PlaneField × (Curve × Curve) → CutData) (c : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → ℕ → Fin 1 → Curve),
      HasLawOn (((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂)) (fun ω => (beads γ (attach ((d ω.1).out, c ω)),
        sector γ 0 (attach ((d ω.1).out, c ω)), sector γ 1 (attach ((d ω.1).out, c ω))))
        ((cutWedge γ w₁ w₂).map fun r => (beads γ r, sector γ 0 r, sector γ 1 r)) ∧
      ∀ᵐ ω ∂((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂), (∃ e, CutBy γ ω.1.1 ω.1.2.1 ω.1.2.2 (d ω.1) (c ω) e) ∧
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
  -- the geometry at one sample
  have hgeo : ∀ᵐ ω ∂P, SlitGeometry ω.1.2.1 (d ω.1) := by
    have h7 := S16C4.incidences hγ hW
    rw [← hq.2] at h7
    filter_upwards [ae_of_ae_map hq.1 h7, h4] with ω a b using a _ b.1
  have hM : ∀ {p : Curve × Curve → Prop}, (∀ᵐ x ∂M, p x) → ∀ᵐ ω ∂P, p ω.1.2 := fun {p} h =>
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h)
  refine ⟨d, c, hk.1, ?_⟩
  filter_upwards [h4, hk.2, hg, hgeo, hM H.two] with ω a b g k t
  obtain ⟨e, he⟩ := b.1
  exact ⟨⟨e, a.1, a.2, he, (b.2 e he).1, fun i l g b' h U hU => ((b.2 e he).2 i l g b' h U hU).exists, g⟩, t, a.1, k, a.2, fun m _ => g m⟩

theorem measurable_AB (s : Side) : Measurable fun x : Curve × Curve => AB s x.1 x.2 := measurable_pi_iff.2 fun t => by
  by_cases h : t = s
  · have e : (fun x : Curve × Curve => AB s x.1 x.2 t) = Prod.fst := funext fun x => ite_eq_left h
    rw [e]; exact measurable_fst
  · have e : (fun x : Curve × Curve => AB s x.1 x.2 t) = Prod.snd := funext fun x => ite_eq_right h
    rw [e]; exact measurable_snd

theorem chains_aem {γ w₁ w₂ : ℝ} {M : Measure (Curve × Curve)} [IsProbabilityMeasure M] (H : WallLaw γ w₁ w₂ M) (s : Side) :
    AEMeasurable (fun y : PlaneField × (Curve × Curve) => chain γ y.1 (AB s y.2.1 y.2.2)) ((coneField γ (w₁ + w₂)).prod M) := by
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have hz : ∀ᵐ x ∂M, S13C0.GoodWalls (AB s x.1 x.2) ∧ (AB s x.1 x.2 .left).run 0 = pt 0 := by
    filter_upwards [H.two, H.zero] with x a b using ⟨a.walls s, b s⟩
  exact chain_aem γ (w := fun x : Curve × Curve => AB s x.1 x.2) (measurable_AB s).aemeasurable hz

/-- **The cut along the first wall, crossed by the second**, at almost every sample, with the law of the two chains between the walls. -/
theorem cut_law {γ w₁ w₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < w₁) (h₂ : 0 < w₂) {M : Measure (Curve × Curve)} [IsProbabilityMeasure M]
    (H : WallLaw γ w₁ w₂ M) :
    HasLawOn ((coneField γ (w₁ + w₂)).prod M) (fun y => (chain γ y.1 (AB .left y.2.1 y.2.2), chain γ y.1 (AB .right y.2.1 y.2.2)))
      ((wedge γ w₁).prod (wedge γ w₂)) ∧
    ∃ Φ : Chain (Bead γ) × Chain (Bead γ) → Chain (DBead γ 1), ∀ᵐ y ∂(coneField γ (w₁ + w₂)).prod M, ∃ d b e, CutBy γ y.1 y.2.1 y.2.2 d b e ∧
      Cfg γ y.1 y.2.1 y.2.2 d (fun m => b m 0) ∧
      Φ (chain γ y.1 (AB .left y.2.1 y.2.2), chain γ y.1 (AB .right y.2.1 y.2.2)) = beads γ (attach (d.out, b)) := by
  have := prob_adj hγ h₁ h₂
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  obtain ⟨d, c, k1, k2⟩ := cut_sample hγ h₁ h₂ H
  obtain ⟨r1, Φ, r2⟩ := recovers_law hγ h₁ h₂ k1
  have ho : ∀ᵐ ω ∂((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂), ∀ s p p', IsPiece planeRegion (AB s ω.1.2.1 ω.1.2.2) p →
      IsPiece planeRegion (AB s ω.1.2.1 ω.1.2.2) p' → p.a s < p'.a s → p.a .left < p'.a .left :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae H.order)
  have h5 : ∀ᵐ ω ∂((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂), ∀ s,
      sector γ (sideOf s) (attach ((d ω.1).out, c ω)) = chain γ ω.1.1 (AB s ω.1.2.1 ω.1.2.2) := by
    filter_upwards [k2, ho] with ω ⟨⟨e, a⟩, X⟩ o s
    exact (sector_chain X ⟨e, a.cut⟩ s (o s)).symm
  constructor
  · refine law_fst (θ := spare γ w₁ w₂) ?_ ?_
    · exact (chains_aem H .left).prodMk (chains_aem H .right)
    · have e : (fun ω => (sector γ 0 (attach ((d ω.1).out, c ω)), sector γ 1 (attach ((d ω.1).out, c ω)))) =ᵐ[((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂)]
          fun ω => (chain γ ω.1.1 (AB .left ω.1.2.1 ω.1.2.2), chain γ ω.1.1 (AB .right ω.1.2.1 ω.1.2.2)) := by
        filter_upwards [h5] with ω a
        exact Prod.ext (a .left) (a .right)
      exact ⟨r1.1.congr e, by rw [← Measure.map_congr e]; exact r1.2⟩
  · have h6 : ∀ᵐ ω ∂((coneField γ (w₁ + w₂)).prod M).prod (spare γ w₁ w₂), ∃ d b e, CutBy γ ω.1.1 ω.1.2.1 ω.1.2.2 d b e ∧ Cfg γ ω.1.1 ω.1.2.1 ω.1.2.2 d (fun m => b m 0) ∧
        Φ (chain γ ω.1.1 (AB .left ω.1.2.1 ω.1.2.2), chain γ ω.1.1 (AB .right ω.1.2.1 ω.1.2.2)) = beads γ (attach (d.out, b)) := by
      filter_upwards [h5, k2, r2] with ω a ⟨⟨e, b⟩, X⟩ h7
      exact ⟨_, _, e, b, X, (congrArg Φ (Prod.ext (a .left).symm (a .right).symm)).trans h7⟩
    refine ⟨Φ, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod h6] with y hy
    exact hy.exists.choose_spec

end MoT.S28C5
