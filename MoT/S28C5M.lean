import MoT.S28C5L
import MoT.S28C5G

/-!
# Piece 28.K2, part M: clauses 1 and 2

`clause_two`: the lists of the background and the chain `coneRest`. `clause_one`: the law of background and middle. For `W > w` the chains are those of
the cut along the right wall (`walls_cut`); for `W = w` the background is empty and the middle is the cone cut along the only wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S28K1 MoT.Sk28

variable {γ W : ℝ}

/-- A law of a function of `f`. -/
theorem law_trans {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {f : Ω → X} {μ : Measure X} {g : X → Y}
    {ν : Measure Y} (hf : HasLawOn P f μ) (hg : HasLawOn μ g ν) : HasLawOn P (fun ω => g (f ω)) ν := by
  have h1 : AEMeasurable g (P.map f) := hf.2 ▸ hg.1
  exact ⟨h1.comp_aemeasurable hf.1, by rw [← hg.2, ← hf.2]; exact (AEMeasurable.map_map_of_aemeasurable h1 hf.1).symm⟩

theorem law_ae {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {f : Ω → X} {μ : Measure X} (hf : HasLawOn P f μ) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, p (f ω) := ae_of_ae_map hf.1 (hf.2.symm ▸ hp)

/-- A law with the field in front. -/
theorem prod_law {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {M : Measure X} [IsProbabilityMeasure M] {f : X → Y}
    {ν : Measure Y} (ζ : Measure Z) [IsProbabilityMeasure ζ] (h : HasLawOn M f ν) :
    HasLawOn (ζ.prod M) (fun y => (y.1, f y.2)) (ζ.prod ν) := by
  refine ⟨measurable_fst.aemeasurable.prodMk (h.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), ?_⟩
  have h1 := Measure.map_prod_map ζ M measurable_id h.1.measurable_mk
  rw [Measure.map_id, ← Measure.map_congr h.1.ae_eq_mk] at h1
  refine Eq.trans ?_ (h1.symm.trans (by rw [show M.map f = ν from h.2]))
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h.1.ae_eq_mk] with q hq
  exact Prod.ext rfl hq

/-- The sample as field and curve. -/
theorem to_curve (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    HasLawOn (counterCone γ W) (fun q => (q.1, q.2 0)) ((coneField γ W).prod (curveLaw γ W)) := by
  have := prob_curve hγ hW
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have : IsProbabilityMeasure (oneCurve (curveLaw γ W)) := (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 inferInstance
  have h2 : HasLawOn (oneCurve (curveLaw γ W)) (fun v : Fin 1 → Curve => v 0) (curveLaw γ W) := by
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    unfold oneCurve
    rw [Measure.map_map (measurable_pi_apply 0) m1, show (fun v : Fin 1 → Curve => v 0) ∘ (fun (c : Curve) (_ : Fin 1) => c) = id from rfl,
      Measure.map_id]
  exact prod_law (coneField γ W) h2

theorem one_eq (q : Dec ⊤ 1) : ((q.1, fun _ => q.2 0) : Dec ⊤ 1) = q := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])

/-- Almost every curve gives almost every sample. -/
theorem ae_curve (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) {p : Curve → Prop} (h : ∀ᵐ c ∂curveLaw γ W, p c) : ∀ᵐ q ∂counterCone γ W, p (q.2 0) := by
  have := prob_curve hγ hW
  exact law_ae (to_curve hγ hW) (p := fun y => p y.2) (Measure.quasiMeasurePreserving_snd.ae h)

/-- The lists of the background are the lists of the plane between the walls in the other order. -/
theorem rest_lists {q : Dec ⊤ 1} (hc : RunShape (q.2 0)) (hB : Banks (q.2 0)) (d : CutData) :
    d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) ↔ d.Of γ planeRegion coneRestWalls (RawChain.single q) := by
  have key := fun p => rest_iff hc.cut (fun p p' hp hp' => ?_) p
  · exact ⟨of_pieces (A := coneRestWalls) (A' := coneRestWalls) key d, of_pieces (A := coneRestWalls) (A' := coneRestWalls) (fun p => (key p).symm) d⟩
  · have e1 : (fun t => coneWall (q.2 0) t.opp) = S16C3A.AB .left (coneWall (q.2 0) .right) (coneWall (q.2 0) .left) := by
      funext t; cases t <;> simp [S16C3A.AB, Side.opp]
    have e2 : coneWall (q.2 0) = S16C3A.AB .right (coneWall (q.2 0) .right) (coneWall (q.2 0) .left) := by
      funext t; cases t <;> simp [S16C3A.AB]
    rw [e1] at hp; rw [e2] at hp'
    exact S16C3A.one_side hB.two hp hp'

theorem rest_good {c : Curve} (hB : Banks c) : S13C0.GoodWalls fun t => coneWall c t.opp := by
  have e1 : (fun t => coneWall c t.opp) = S16C3A.AB .left (coneWall c .right) (coneWall c .left) := by
    funext t; cases t <;> simp [S16C3A.AB, Side.opp]
  rw [e1]; exact hB.two.walls _

/-- The background as a chain between walls. -/
theorem rest_chain {q : Dec ⊤ 1} (hc : RunShape (q.2 0)) (hB : Banks (q.2 0)) :
    coneRest γ q = chain γ q.1 fun t => coneWall (q.2 0) t.opp := by
  have hK := (S13C0.pieces_chain (γ := γ) (open_plane.sdiff (trace_closed (q.2 0))) (V := ⊤) (A := coneRestWalls) (sdiff_subset.trans Subset.rfl)
    (S13C0.labelled_single q) fun i l h c e => by obtain ⟨-, rfl⟩ := S13C0.single_eq e; exact rest_good hB)
  obtain ⟨d, hd⟩ := hK.1
  exact (hK.2.2 d hd).trans (chain_of (A := coneRestWalls) (rest_good hB) ((rest_lists hc hB d).1 hd)).symm

theorem ae_banks (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    ∀ᵐ c ∂curveLaw γ W, RunShape c ∧ (midW γ < W → Banks c) ∧ (W = midW γ → coneWall c .left = coneWall c .right ∧
      ∀ p, ¬ IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p) := by
  have h4 : ∀ᵐ c ∂curveLaw γ W, W = midW γ → coneWall c .left = coneWall c .right ∧
      ∀ p, ¬ IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p := by
    by_cases e : W = midW γ
    · filter_upwards [(banks_and_middle γ W hγ hW).2.2.2.1 e] with c hc _ using ⟨hc.1, hc.2.2⟩
    · exact ae_of_all _ fun _ h => absurd h e
  filter_upwards [ae_runShape hγ hW, h4] with c a b using ⟨a.1.1, a.2, b⟩

/-- The background is empty where it has no piece. -/
theorem rest_empty {q : Dec ⊤ 1} (h0 : ∀ p, ¬ IsPiece (planeRegion \ (q.2 0).trace) (coneRestWalls q.2) p) {d : CutData}
    (hd : d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)) : plainBeads γ d.out = default := by
  have e : d.out = fun _ => none := by
    funext m
    rcases hm : d.out m with _ | ⟨l, g⟩
    · rfl
    · obtain ⟨l', h, c, h1, h2, -⟩ := hd.1 _ _ _ hm
      obtain ⟨-, rfl⟩ := S13C0.single_eq h1
      exact absurd h2 (h0 _)
  rw [e]; rfl

/-- **Clause 2.** -/
theorem clause_two (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    ∀ᵐ q ∂counterCone γ W, (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      (∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → coneRest γ q = plainBeads γ d.out := by
  filter_upwards [ae_curve hγ hW (ae_banks hγ hW)] with q ⟨h1, h2, h3⟩
  have h := h1.cut.exists_cuts γ q rfl
  refine ⟨h.2.1, h.2.2, fun d hd => ?_⟩
  rcases hW.lt_or_eq with hlt | he
  · rw [rest_chain h1 (h2 hlt)]
    exact chain_of (A := coneRestWalls) (rest_good (h2 hlt)) ((rest_lists h1 (h2 hlt) d).1 hd)
  · have h0 := (h3 he.symm).2
    show cut γ _ _ _ = _
    unfold cut
    rw [dite_eq_left h.2.2, rest_empty h0 h.2.2.choose_spec, rest_empty h0 hd]

/-- The two chains between the walls, for field and curve. -/
theorem rest_mid_law (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ < W) :
    HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => (chain γ y.1 (fun t => coneWall y.2 t.opp), chain γ y.1 (coneWall y.2)))
      ((wedge γ (W - midW γ)).prod (wedge γ (midW γ))) := by
  have hw0 : 0 < midW γ := by
    have h1 : γ ^ 2 < 4 := by nlinarith [hγ.2, (Real.sqrt_nonneg 2).trans_lt hγ.1]
    unfold midW; linarith
  have h := (walls_cut hγ hW (sub_pos.2 hW) hw0 (by ring) .right ((banks_and_middle γ W hγ hW.le).2.2.1 hW)).1
  have e : ∀ (t : Side) (c : Curve), S16C3A.AB t (coneWall c .right) (coneWall c Side.right.opp) =
      if t = .right then coneWall c else fun u => coneWall c u.opp := AB_pair .right
  simp only [e] at h
  exact h

/-- For `W = w` the chain between the walls is the cone cut along the wall. -/
theorem mid_law (hγ : γ ∈ Ioo (√2) 2) (hW : W = midW γ) :
    HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => chain γ y.1 (coneWall y.2)) (wedge γ (midW γ)) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hw0 : 0 < W := by
    have h1 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
    rw [hW]; unfold midW; linarith
  have := prob_curve hγ hW.ge
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hb := (banks_and_middle γ W hγ hW.ge).2.1 .left
  have h1 : HasLawOn (curveLaw γ W) (fun c (_ : Fin 1) => coneWall c .left) (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) :=
    ⟨m1.comp_aemeasurable hb.1, by
      unfold oneCurve; rw [← hb.2]; exact (AEMeasurable.map_map_of_aemeasurable m1.aemeasurable hb.1).symm⟩
  have h2 : HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => ((y.1, fun _ => coneWall y.2 .left) : Dec ⊤ 1)) (coneSlit γ W) := prod_law _ h1
  have h3 := law_trans h2 (Sk16.n16_C1 hγ' hw0)
  have e : (fun y : PlaneField × Curve => coneCut γ ((y.1, fun _ => coneWall y.2 .left) : Dec ⊤ 1)) =ᵐ[(coneField γ W).prod (curveLaw γ W)]
      fun y => chain γ y.1 (coneWall y.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_banks hγ hW.ge)] with y ⟨a, _, b⟩
    have e1 : coneWall y.2 = slitWalls fun _ => coneWall y.2 .left := by
      funext t; cases t
      · rfl
      · exact (b hW).1.symm
    have h4 := S13C0.coneCut_chain (γ := γ) ((y.1, fun _ => coneWall y.2 .left) : Dec ⊤ 1) (a.walls.once .left)
    obtain ⟨d, hd⟩ := h4.1
    rw [h4.2 d hd]
    have h5 := chain_of (γ := γ) (q := ((y.1, fun _ => coneWall y.2 .left) : Dec ⊤ 1)) (A := slitWalls) (S13C0.goodWalls_slit (a.walls.once .left)) hd
    rw [← h5, ← e1]
  have h6 := h3.1.congr e
  exact ⟨h6, by rw [← Measure.map_congr e, h3.2, hW]⟩

/-- **Clause 1.** -/
theorem clause_one (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    HasLawOn (counterCone γ W) (fun q => (coneRest γ q, beads γ (coneMiddle γ q)))
      ((wedge₀ γ (W - midW γ)).prod ((critOut γ).map (beads γ))) := by
  have := prob_curve hγ hW
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : Countable Side := S13C2.countable_side
  have hb := ae_banks hγ hW
  have key : ∃ E : PlaneField → (Side → Curve) → Chain (Bead γ),
      (∀ᵐ q ∂counterCone γ W, coneRest γ q = E q.1 (coneWall (q.2 0))) ∧
      HasLawOn ((coneField γ W).prod (curveLaw γ W)) (fun y => (E y.1 (coneWall y.2), beads γ (coneMiddle γ (y.1, fun _ => y.2))))
        ((wedge₀ γ (W - midW γ)).prod ((critOut γ).map (beads γ))) := by
    rcases hW.lt_or_eq with hlt | he
    · refine ⟨fun h A => chain γ h fun t => A t.opp, ?_, ?_⟩
      · filter_upwards [ae_curve hγ hW hb] with q h using rest_chain h.1 (h.2.1 hlt)
      · have e0 : wedge₀ γ (W - midW γ) = wedge γ (W - midW γ) := ite_eq_right (sub_pos.2 hlt).ne'
        rw [e0]
        refine mid_deco hγ hW (E := fun h A => chain γ h fun t => A t.opp) (fun v hv hve => ?_) (rest_mid_law hγ hlt)
        have := (Measure.isProbabilityMeasure_map_iff (μ := curveLaw γ W) hv.aemeasurable).2 inferInstance
        refine chain_aem γ (w := fun (A : Side → Curve) t => A t.opp) (measurable_pi_iff.2 fun t => measurable_pi_apply _).aemeasurable ?_
        have h2 : ∀ᵐ c ∂curveLaw γ W, S13C0.GoodWalls (fun t : Side => v c t.opp) ∧ (v c Side.left.opp).run 0 = pt 0 := by
          filter_upwards [ae_runShape hγ hW, hve] with c a b
          rw [b]; exact ⟨rest_good (a.2 hlt), a.1.2 _⟩
        filter_upwards [S16C3B.ae_map_exists hv h2] with A ⟨c, hc, hA⟩
        rw [← hA]; exact hc
    · refine ⟨fun _ _ => default, ?_, ?_⟩
      · filter_upwards [ae_curve hγ hW hb, clause_two hγ hW] with q h h'
        obtain ⟨d, hd⟩ := h'.2.1
        rw [h'.2.2 d hd]; exact rest_empty (h.2.2 he.symm).2 hd
      · have e0 : wedge₀ γ (W - midW γ) = Measure.dirac default := ite_eq_left (by rw [he, sub_self])
        rw [e0]
        have h1 := mid_law hγ he.symm
        refine mid_deco hγ hW (E := fun _ _ => (default : Chain (Bead γ))) (fun v hv hve => aemeasurable_const) ⟨aemeasurable_const.prodMk h1.1, ?_⟩
        rw [Measure.dirac_prod, ← h1.2]
        exact (AEMeasurable.map_map_of_aemeasurable (measurable_const.prodMk measurable_id).aemeasurable h1.1).symm
  obtain ⟨E, k1, k2⟩ := key
  have k3 := law_trans (to_curve hγ hW) k2
  have e : (fun q : Dec ⊤ 1 => (E q.1 (coneWall (q.2 0)), beads γ (coneMiddle γ (q.1, fun _ => q.2 0)))) =ᵐ[counterCone γ W]
      fun q => (coneRest γ q, beads γ (coneMiddle γ q)) := by
    filter_upwards [k1] with q a
    rw [one_eq q, a]
  exact ⟨k3.1.congr e, by rw [← Measure.map_congr e]; exact k3.2⟩

end MoT.S28C5
