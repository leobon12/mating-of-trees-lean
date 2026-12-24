import MoT.S28C5J
import MoT.S28C5R
import MoT.Sk28Def

/-!
# Piece 28.K2, part L: the middle with its critical chords

`middle_eq`: the chain of `coneMiddle` is that of any list of the pieces with any charts. `mid_deco`: if the chain of the pieces between the walls is a
wedge of weight `w` independent of `E` (a function of field and walls), then the middle with its traversals is this wedge with independent critical chords,
independent of `E` (28.K1, clause 5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1 MoT.Sk28

variable {γ W : ℝ}

/-- The chain of the middle, from any list of the pieces. -/
theorem middle_eq {q : Dec ⊤ 1} (h : RunShape (q.2 0)) {d : CutData} (hd : d.Of γ planeRegion coneMid (RawChain.single q)) {x : ℕ → Fin 1 → Curve}
    (hx : ∀ m, (d.out m).isSome → IsCrossing (d.piece m) (q.2 0) (x m 0)) : beads γ (coneMiddle γ q) = beads γ (attach (d.out, x)) := by
  have hex := (h.cut.exists_cuts γ q rfl).2.1
  have hm : IsMiddle γ planeRegion coneMid (RawChain.single q) (coneMiddle γ q) := by
    show IsMiddle _ _ _ _ (middle _ _ _ _)
    unfold middle
    rw [dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨e, he, hf, hc⟩ := hm
  let y : ℕ → Fin 1 → Curve := fun n => ((coneMiddle γ q n).map fun p => p.2.2).getD fun _ => default
  have h1 : coneMiddle γ q = attach (e.out, y) := by
    funext n
    rw [← hf]
    show _ = Option.map _ (Option.map _ _)
    rw [Option.map_map]
    rcases hn : coneMiddle γ q n with _ | ⟨l, g, b⟩
    · rfl
    · simp only [y, hn, Option.map_some, Option.getD_some, Function.comp_apply]
  rw [h1]
  refine deco_unique (A := coneMid) (C := q.2 0) h.walls h.cut.cross he hd (fun m hm => ?_) hx
  have h2 : (coneMiddle γ q m).isSome := by
    rw [← hf] at hm
    simpa [forget, RawChain.map] using hm
  obtain ⟨⟨l, g, b⟩, hb⟩ := Option.isSome_iff_exists.1 h2
  have h3 := hc m l g b 0 q.1 q.2 hb (by rw [(entry he hm).1]; rfl)
  have h4 : y m = b := by simp only [y, hb, Option.map_some, Option.getD_some]
  rw [h4]; exact h3

/-- **The middle with its traversals**, jointly with a function `E` of field and walls. -/
theorem mid_deco (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) {Y : Type} [MeasurableSpace Y] {E : PlaneField → (Side → Curve) → Y} {α : Measure Y}
    [IsProbabilityMeasure α] (hE : ∀ v : Curve → Side → Curve, Measurable v → v =ᵐ[curveLaw γ W] coneWall →
      AEMeasurable (fun r : PlaneField × (Side → Curve) => E r.1 r.2) ((coneField γ W).prod ((curveLaw γ W).map v)))
    (h : HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => (E y.1 (coneWall y.2), chain γ y.1 (coneWall y.2))) (α.prod (wedge γ (midW γ)))) :
    HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => (E y.1 (coneWall y.2), beads γ (coneMiddle γ (y.1, fun _ => y.2))))
      (α.prod ((critOut γ).map (beads γ))) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hw0 : 0 < midW γ := by unfold midW; nlinarith [hγ.2, hγ'.1]
  have := prob_curve hγ hW
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : Countable Side := S13C2.countable_side
  have hb := (banks_and_middle γ W hγ hW).2
  have hwm : AEMeasurable coneWall (curveLaw γ W) := aemeasurable_pi_iff.2 fun s => (hb.1 s).1
  obtain ⟨v, hv, hve⟩ := hwm
  have hR := ae_runShape hγ hW
  have pβ : IsProbabilityMeasure ((curveLaw γ W).map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  obtain ⟨D, p, T, H, hD, hDo⟩ := exists_wall_list γ (β := (curveLaw γ W).map v) (Lib.N26_1Fin.ae_push std_curve hv.aemeasurable (by
    filter_upwards [hR, hve] with c a b
    rw [← b]; exact ⟨a.1.1.walls, a.1.2 _⟩))
  have hK : 0 < dual (γ ^ 2) := by have := hγ'.1; unfold dual; positivity
  have pc : IsProbabilityMeasure (critical (dual (γ ^ 2))) := Lib.N3_2.prob_adj hK _ _
  obtain ⟨K₀, hG, hKc⟩ := hb.2.2.2
  have hc : Conditional (curveLaw γ W) v id fun A ρ => ChordsIn A (critical (dual (γ ^ 2))) ρ :=
    ⟨K₀, Lib.N25_1Fin.given_congr_left hG hve, by rw [Measure.map_congr hve.symm]; exact hKc⟩
  obtain ⟨g, hg, hgx, hJ⟩ := chords_law H (ζ := coneField γ W) hv hc (by
    filter_upwards [hR, hve] with c a b
    rw [← b]; exact a.1.1.cut.cross)
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have p1 : IsProbabilityMeasure (oneCurve (critical (dual (γ ^ 2)))) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  -- field and walls as a function of field and curve
  have mg : Measurable fun y : PlaneField × Curve => (y.1, v y.2) := measurable_fst.prodMk (hv.comp measurable_snd)
  have eg : ((coneField γ W).prod (curveLaw γ W)).map (fun y => (y.1, v y.2)) = (coneField γ W).prod ((curveLaw γ W).map v) := by
    have := Measure.map_prod_map (coneField γ W) (curveLaw γ W) measurable_id hv
    rw [Measure.map_id] at this; exact this.symm
  have hsn : ∀ {q : Curve → Prop}, (∀ᵐ c ∂curveLaw γ W, q c) → ∀ᵐ y ∂(coneField γ W).prod (curveLaw γ W), q y.2 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae h
  have hls := hsn (ae_of_ae_map hv.aemeasurable hDo)
  have hEm := hE v hv hve.symm
  have h0 : HasLawOn ((coneField γ W).prod ((curveLaw γ W).map v)) (fun r => (E r.1 r.2, plainBeads γ (D r.1 r.2).out)) (α.prod (wedge γ (midW γ))) := by
    have k1 : AEMeasurable (fun r : PlaneField × (Side → Curve) => (E r.1 r.2, plainBeads γ (D r.1 r.2).out)) ((coneField γ W).prod ((curveLaw γ W).map v)) :=
      hEm.prodMk ((measurable_plainBeads γ).comp hD).aemeasurable
    refine ⟨k1, ?_⟩
    rw [← eg] at k1 ⊢
    rw [AEMeasurable.map_map_of_aemeasurable k1 mg.aemeasurable, ← h.2]
    refine Measure.map_congr ?_
    filter_upwards [hsn hve, hsn hR, hls] with y a b c
    show (E y.1 (v y.2), plainBeads γ (D y.1 (v y.2)).out) = _
    rw [← a] at c ⊢
    exact Prod.ext rfl (chain_of (q := ((y.1, Fin.elim0) : Dec ⊤ 0)) (A := fun _ => coneWall y.2) b.1.1.walls (c y.1).1).symm
  have hJD := Dc.joint_deco (n := 1) hγ' hw0 (μ := oneCurve (critical (dual (γ ^ 2)))) (Dc.inv_chord hK) hD h0
  -- the chords as families
  let x : (PlaneField × Curve) × (ℕ → Curve) → ℕ → Curve := fun ω m => if v ω.1.2 ∈ T m then g m (v ω.1.2, ω.1.2) else ω.2 m
  have mx : Measurable x := measurable_pi_iff.2 fun m => Measurable.ite ((hv.comp (measurable_snd.comp measurable_fst)) (H.meas m))
    ((hg m).comp ((hv.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))) ((measurable_pi_apply m).comp measurable_snd)
  have ml : Measurable fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m :=
    measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => measurable_pi_apply m
  have mT : Measurable fun ω : (PlaneField × Curve) × (ℕ → Curve) => ((ω.1.1, v ω.1.2), fun m (_ : Fin 1) => x ω m) :=
    (mg.comp measurable_fst).prodMk (ml.comp mx)
  have eT : (((coneField γ W).prod (curveLaw γ W)).prod (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2)))).map
      (fun ω => ((ω.1.1, v ω.1.2), fun m (_ : Fin 1) => x ω m)) =
      ((coneField γ W).prod ((curveLaw γ W).map v)).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2))))) := by
    have k1 := Measure.map_prod_map ((coneField γ W).prod ((curveLaw γ W).map v)) (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2))) measurable_id ml
    rw [Measure.map_id, S16C2L.lift_law, ← hJ] at k1
    exact ((Measure.map_map (measurable_id.prodMap ml) ((mg.comp measurable_fst).prodMk mx)).symm.trans k1.symm)
  rw [← eT] at hJD
  -- the two sides agree at almost every sample
  have key : ∀ᵐ ω ∂((coneField γ W).prod (curveLaw γ W)).prod (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2))), ∀ z : ℕ → Fin 1 → Curve,
      (∀ m, v ω.1.2 ∈ T m → z m 0 = g m (v ω.1.2, ω.1.2)) →
      (E ω.1.1 (v ω.1.2), beads γ (attach ((D ω.1.1 (v ω.1.2)).out, z))) = (E ω.1.1 (coneWall ω.1.2), beads γ (coneMiddle γ (ω.1.1, fun _ => ω.1.2))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hsn hve), Measure.quasiMeasurePreserving_fst.ae (hsn hR),
      Measure.quasiMeasurePreserving_fst.ae hls, Measure.quasiMeasurePreserving_fst.ae (hsn hgx)] with ω a b c k z hz
    refine Prod.ext (by rw [a]) (middle_eq (q := ((ω.1.1, fun _ => ω.1.2) : Dec ⊤ 1)) b.1.1 ?_ fun m hm => ?_).symm
    · exact of_walls (n := 0) (n' := 1) (h := ω.1.1) (v := Fin.elim0) (v' := fun _ => ω.1.2) (A := fun _ => v ω.1.2) (A' := coneMid) a.symm (c ω.1.1).1
    · have hT := (((c ω.1.1).2 m).1).1 hm
      rw [((c ω.1.1).2 m).2, hz m hT]; exact k m hT
  refine law_fst (θ := Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2))) ?_ ?_
  · have k1 : AEMeasurable (fun y : PlaneField × Curve => (E y.1 (v y.2), beads γ (attach ((D y.1 (v y.2)).out, fun m (_ : Fin 1) => g m (v y.2, y.2)))))
        ((coneField γ W).prod (curveLaw γ W)) := by
      have k0 : AEMeasurable (fun r : PlaneField × (Side → Curve) => E r.1 r.2) (((coneField γ W).prod (curveLaw γ W)).map fun y => (y.1, v y.2)) := by
        rw [eg]; exact hEm
      refine AEMeasurable.prodMk (k0.comp_measurable mg) (Measurable.aemeasurable ?_)
      exact (measurable_beads γ 1).comp (S15O1.measurable_attach.comp ((hD.comp mg).prodMk
        (measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => (hg m).comp ((hv.comp measurable_snd).prodMk measurable_snd))))
    refine k1.congr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod key] with y hy
    exact hy.exists.choose_spec _ fun _ _ => rfl
  · have k2 : (fun ω : (PlaneField × Curve) × (ℕ → Curve) => (E ω.1.1 (v ω.1.2), beads γ (attach ((D ω.1.1 (v ω.1.2)).out, fun m (_ : Fin 1) => x ω m))))
        =ᵐ[((coneField γ W).prod (curveLaw γ W)).prod (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2)))]
        fun ω => (E ω.1.1 (coneWall ω.1.2), beads γ (coneMiddle γ (ω.1.1, fun _ => ω.1.2))) := by
      filter_upwards [key] with ω hω
      exact hω _ fun m hm => ite_eq_left hm
    exact ⟨(hJD.1.comp_aemeasurable mT.aemeasurable).congr k2, by
      rw [← Measure.map_congr k2]; exact (AEMeasurable.map_map_of_aemeasurable hJD.1 mT.aemeasurable).symm.trans hJD.2⟩

end MoT.S28C5
