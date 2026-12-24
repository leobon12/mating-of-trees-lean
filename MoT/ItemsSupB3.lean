import MoT.ItemsSupB1
import MoT.ItemsSupB2
import MoT.ItemsC

/-!
# Supplements to the list of Section 1 (`Items.lean`): 1.16 and 1.17

* `item_1_16_full_sides`: the two full sides of 1.16 are, as surfaces, independent forested wedges.
* `item_1_16_components`: the components which the curve surrounds are the disks of the two forests.
* `item_1_17_components`: every component of the complement of the curve is in one of the three surfaces; the outer boundaries are parts of the curve.

The words are those of the table in `Items.lean`; `Sup.Fills` is explained in `ItemsSupB2.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.For MoT.Full MoT.S16RB IGBlueprint.Lib

local notation "I" => unitInterval

/-! ## Helpers -/

namespace Sup

theorem half_ray (s : Side) : Disjoint half (closure s.physicalRay) := by
  refine Disjoint.closure_right ?_ S13C0.isOpen_half
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨x, -, e⟩
  have : (x : ℂ) = z := OnePoint.coe_injective e
  have h0 : 0 < z.im := hz
  rw [← this, Complex.ofReal_im] at h0
  exact lt_irrefl _ h0

/-- Inside `ℍ` the outer boundary of a chord is a part of the chord. -/
theorem half_wall {c : Curve} (h : ∀ s, ∃! w, IsWall c s w) (s : Side) : half ∩ (wall c s).trace ⊆ c.trace := fun x hx => by
  have hw : IsWall c s (wall c s) := Classical.epsilon_spec (h s).exists
  rcases hw.2.2.1 hx.2 with h1 | h1
  exacts [h1, absurd h1 (Set.disjoint_left.1 (half_ray s) hx.1)]

variable {γ ρ₁ ρ₂ : ℝ}

/-- The two forests of 1.16 are unique, in every presentation. -/
theorem unique_wedge (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)) (hm : HasLawOn P (fun ω => beads γ (m ω)) ((counterWedge γ ρ₁ ρ₂).map (beads γ))) :
    ∀ᵐ ω ∂P, ∃! F, IsWelded γ (middle γ half midWalls (m ω)) F := by
  have h0 := Sk28.gt_of_range hγ
  obtain ⟨c1, -, -, -⟩ := MoT.S28C4.n28_C4 γ ρ₁ ρ₂ h0 h₁ h₂
  have hmid : HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => beads γ (Sk28.mid γ r)) ((Sk28.critOut γ).map (beads γ)) :=
    Zip.HasLawOn.trans' c1 (g := fun x => x.2.1) ⟨(measurable_fst.comp measurable_snd).aemeasurable, by
      show Measure.map (Prod.fst ∘ Prod.snd) _ = _
      rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
        measure_univ, one_smul]⟩
  have k := unique_crit hγ _ (Sk28.mid γ) hmid
  obtain ⟨-, -, c3, -⟩ := Full.item1_16 γ ρ₁ ρ₂ h0 h₁ h₂
  refine S16RA.every_presentation h0 (S28C4.midW_sum h0 h₁ h₂) (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) P m hm
    (fun r => ∃! F, IsWelded γ (middle γ half midWalls r) F) ?_
  filter_upwards [k, ae_geometry h0 h₁ h₂, c3] with r a b c r' h
  rw [(same_parts h b.1 b.2 c.2).2]; exact a

/-- The words `Fills` for the wedge, in every presentation. -/
theorem fills_wedge (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Ω → RawChain (Dec hWin 1)) (hm : HasLawOn P (fun ω => beads γ (m ω)) ((counterWedge γ ρ₁ ρ₂).map (beads γ))) :
    ∀ᵐ ω ∂P, Fills γ half midWalls (m ω) (sideForests γ (m ω)) := by
  obtain ⟨B, -, H⟩ := item1_16_chain γ ρ₁ ρ₂ (Sk28.gt_of_range hγ) h₁ h₂
  have h := H P m hm
  filter_upwards [unique_wedge hγ h₁ h₂ P m hm, h.walls, h.lists] with ω a b c
  exact fills_of c.1 a fun i l h c e s => half_wall (b i l h c e).1 s

instance prob_forested (γ W : ℝ) (s : Side) : IsProbabilityMeasure (forestedWedge γ W s) := by
  have h : Measurable (forested : Chain (Bead γ) × Forest γ s → FSurf γ) := measurable_forested
  unfold forestedWedge; exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

/-- A product law, said with the two laws and the independence. -/
theorem split_law {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} {f : Ω → S} {g : Ω → T} {μ : Measure S}
    {ν : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (H : HasLawOn P (fun ω => (f ω, g ω)) (μ.prod ν)) :
    HasLawOn P f μ ∧ HasLawOn P g ν ∧ IndepFun f g P := by
  have h1 : HasLawOn P f μ := Zip.HasLawOn.trans' H (g := Prod.fst) ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod]; simp⟩
  have h2 : HasLawOn P g ν := Zip.HasLawOn.trans' H (g := Prod.snd) ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod]; simp⟩
  exact ⟨h1, h2, (indepFun_iff_map_prod_eq_prod_map_map h1.1 h2.1).2 (by rw [h1.2, h2.2]; exact H.2)⟩

/-! ### The cone -/

theorem cont_run (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem closed_trace (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (cont_run c)).isClosed

/-- An outer boundary of one lift, projected to the plane, is a part of the curve. -/
theorem cone_wall {A w : Curve} {s : Side} (h : IsConeWall A s w) : w.trace ⊆ A.trace := by
  obtain ⟨-, -, ℓ, v, hℓ, hv, -, -, -, hf⟩ := h
  have hc : Continuous fun z : ℂ => pt (Complex.exp z) := OnePoint.continuous_coe.comp Complex.continuous_exp
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, w.run t ∈ A.trace := by
    intro t ht
    rw [hv.2 t ht]
    by_contra hn
    have hz : v t ∈ frontier (beyond ℓ s) := by rw [hf]; exact ⟨t, ht, rfl⟩
    have ho : IsOpen {z : ℂ | pt (Complex.exp z) ∉ A.trace} := (closed_trace A).isOpen_compl.preimage hc
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho (v t) hn
    have hB : Metric.ball (v t) ε ⊆ (ℓ '' Ioo 0 1)ᶜ := by
      rintro z hz' ⟨u, hu, rfl⟩
      exact hb hz' (by rw [← hℓ.2 u hu]; exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩)
    obtain ⟨y, hyB, hy⟩ := mem_closure_iff_nhds.1 hz.1 _ (Metric.ball_mem_nhds _ hε)
    refine hz.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds _ hε) fun x hx => ?_))
    obtain ⟨M, hM⟩ := hy
    refine ⟨M, fun r hr => ?_⟩
    rw [connectedComponentIn_eq (hM r hr)]
    exact (convex_ball (v t) ε).isPreconnected.subset_connectedComponentIn hyB hB hx
  rintro _ ⟨t, ht, rfl⟩
  have h1 : closure (w.run '' Ioo 0 1) ⊆ A.trace := closure_minimal (image_subset_iff.2 key) (closed_trace A)
  refine h1 (image_closure_subset_closure_image (cont_run w) ⟨t, ?_, rfl⟩)
  rwa [closure_Ioo zero_ne_one]

/-- Every component of the complement of the curve is one of the remaining pieces or lies in a piece between the outer boundaries. -/
theorem cone_components {c : Curve} (hs : ∀ s, (coneWall c s).trace ⊆ c.trace)
    (h2 : ∀ U, IsComp (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace)) U →
      (∃ p, IsPiece planeRegion (coneWall c) p ∧ p.U = U) ∨ ∃ p, IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p ∧ p.U = U) :
    ∀ U, IsComp (planeRegion \ c.trace) U →
      (∃ p, IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p ∧ p.U = U) ∨ ∃ p, IsPiece planeRegion (coneWall c) p ∧ U ⊆ p.U := by
  have hw := union_subset (hs .left) (hs .right)
  rintro U ⟨z, hz, rfl⟩
  have hd : planeRegion \ c.trace ⊆ planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace) := sdiff_subset_sdiff_right hw
  have hsub := connectedComponentIn_mono z hd
  rcases h2 _ ⟨z, hd hz, rfl⟩ with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
  · exact .inr ⟨p, hp, e ▸ hsub⟩
  · refine .inl ⟨p, hp, ?_⟩
    obtain ⟨y, hy, hV⟩ := hp.1
    have e' : (planeRegion \ c.trace) \ ((coneWall c Side.left.opp).trace ∪ (coneWall c Side.right.opp).trace) = planeRegion \ c.trace :=
      sdiff_eq_left.2 (disjoint_left.2 fun x hx hy => hx.2 (union_subset (hs _) (hs _) hy))
    rw [e'] at hV
    have hzV : z ∈ connectedComponentIn (planeRegion \ c.trace) y := hV ▸ e ▸ mem_connectedComponentIn (hd hz)
    rw [hV, connectedComponentIn_eq hzV]

/-- The two forests of 1.17 are unique, in every embedding of the cone. -/
theorem unique_cone {W : ℝ} (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve) (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0)))) :
    ∀ᵐ ω ∂P, ∃! F, IsWelded γ (middle γ planeRegion coneMid (RawChain.single ((h ω, c ω) : Dec ⊤ 1))) F := by
  have h0 := Sk28.gt_of_range hγ
  have := MoT.For.isProb_cone h0 hW
  obtain ⟨k1, -⟩ := MoT.S28C5.cone_cut γ W hγ hW
  have hmid : HasLawOn (counterCone γ W) (fun q => beads γ (Sk28.coneMiddle γ q)) ((Sk28.critOut γ).map (beads γ)) :=
    Zip.HasLawOn.trans' k1 (g := Prod.snd) ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hu := unique_crit hγ _ (Sk28.coneMiddle γ) hmid
  obtain ⟨g, -, hF⟩ := ae_coneFine hγ hW
  obtain ⟨f, f1, f2, f3⟩ := cone_coupling h0 ((S28C4.midW_pos h0).trans_le hW) hh hc
  have h1 : ∀ᵐ q ∂P.prod (volume : Measure I), ConeFine γ W g (f q) ∧ ∃! F, IsWelded γ (Sk28.coneMiddle γ (f q)) F :=
    ae_of_ae_map f1.aemeasurable (by rw [f2]; exact hF.and hu)
  refine ae_strip (ν := (volume : Measure I)) ?_
  filter_upwards [h1, f3] with q ⟨F, u⟩ ⟨a, ha, e⟩
  have hb := inv_ne_zero ha
  have hr' : ConeRun ((mulDec γ a (f q)).2 0) := F.run.mv hb
  let T : Two γ planeRegion planeRegion (RawChain.single (f q)) (RawChain.single (mulDec γ a (f q))) := coneTwo ha Subset.rfl (plane_mv hb)
  have l1 : T.L.Cv coneMid := cv_cone ha rfl F.run id
  have l2 : T.R.Cv coneMid := cv_cone hb (mulDec_inv ha) hr' id
  have k3 := T.middle l1 l2
  rw [e]
  exact k3 ▸ u

end Sup

/-! ## Theorem 1.16 -/

/-- **Theorem 1.16, last part** (page 34: "Suppose further that `γ ∈ (√2, 2)`. Then the beaded surface `𝒲̃₁` (resp. `𝒲̃₂`) which consists of those
components of `ℍ ∖ η'` whose boundary is drawn by the left (resp. right) side of `η'` is a forested wedge of weight `W₁` (resp. `W₂`). Moreover, `𝒲̃₁`
and `𝒲̃₂` are independent"). In the setting of `item_1_16`, for `γ > √2`:
1. The pair of the two full sides, as surfaces, has the product of the two laws of Definition 1.14: so the left one is a forested wedge of weight
   `W₁ = γ² - 2 + γ²ρ₁/4`, the right one is a forested wedge of weight `W₂`, and they are independent.
2. The same said with each law by itself and with independence as its own clause.

*In addition to `item_1_16`:* there the law of the records (wedge, forest) of the two sides is given, not that of the glued surfaces. For `W_i = 0` the
forested wedge is the bare forested line. That `𝒲̃₁`, `𝒲̃₂` consist of these components is `item_1_16_components`. -/
theorem item_1_16_full_sides (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)))) :
    let m := fun ω => attach (X ω, c ω)
    HasLawOn P (fun ω => (fullSide γ (m ω) .left, fullSide γ (m ω) .right))
      ((forestedWedge γ (sideW γ ρ₁) .left).prod (forestedWedge γ (sideW γ ρ₂) .right)) ∧
    HasLawOn P (fun ω => fullSide γ (m ω) .left) (forestedWedge γ (sideW γ ρ₁) .left) ∧
    HasLawOn P (fun ω => fullSide γ (m ω) .right) (forestedWedge γ (sideW γ ρ₂) .right) ∧
    IndepFun (fun ω => fullSide γ (m ω) .left) (fun ω => fullSide γ (m ω) .right) P := by
  intro m
  obtain ⟨⟨B, -, K⟩, -⟩ := item_1_16 γ ρ₁ ρ₂ (Sk28.gt_of_range hγ) h₁ h₂
  have H := ((K P X c hX hc).2.2.2 hγ.1).2.2.1
  have hl : Measurable (forested : Chain (Bead γ) × Forest γ .left → FSurf γ) := measurable_forested
  have hr : Measurable (forested : Chain (Bead γ) × Forest γ .right → FSurf γ) := measurable_forested
  have := Sup.prob_forested γ (sideW γ ρ₁) .left
  have := Sup.prob_forested γ (sideW γ ρ₂) .right
  have J : HasLawOn P (fun ω => (fullSide γ (m ω) .left, fullSide γ (m ω) .right))
      ((forestedWedge γ (sideW γ ρ₁) .left).prod (forestedWedge γ (sideW γ ρ₂) .right)) :=
    Zip.HasLawOn.trans' H (g := Prod.map forested forested) ⟨(hl.prodMap hr).aemeasurable, by
      rw [← Measure.map_prod_map _ _ hl hr]; rfl⟩
  exact ⟨J, Sup.split_law J⟩

/-- **Theorem 1.16, "those components of `ℍ ∖ η'` whose boundary is drawn by the left (resp. right) side of `η'`"** (page 34). In the setting of
`item_1_16`, for `γ > √2`, almost surely:
1. in every bead every component of the complement of the curve is outside the curve on the left, or outside on the right, or lies in a piece between the
   two outer boundaries;
2. the components of the last kind are exactly the disks of the two forests, each the disk of one loop of one forest, and the pair of the forests is the
   only one which is glued to the curve in this way (`Sup.Fills`, clauses `unique` and `disks`).

So the full side `.left` consists of the components outside on the left and of those which the curve surrounds on its left: the disk of a loop of the
forest `.left` lies on the left of the contour.

*In addition to `item_1_16`:* there it is only said that the forests are glued to the curve, not that the pair is unique nor what each disk is in `ℍ`. -/
theorem item_1_16_components (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)))) :
    let m := fun ω => attach (X ω, c ω)
    ∀ᵐ ω ∂P, (∀ i l h c, m ω i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
        Outer (c 0) .left U ∨ Outer (c 0) .right U ∨ ∃ p, IsPiece half (wall (c 0)) p ∧ U ⊆ p.U) ∧
      Sup.Fills γ half midWalls (m ω) (sideForests γ (m ω)) := by
  intro m
  have h0 := Sk28.gt_of_range hγ
  have := S28C4.prob_line h0 h₁ h₂
  have := S28C4.prob_one (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)
  have hk : 0 < dual (γ ^ 2) := by have := S28C1.four_lt h0; linarith
  have hm := beads_law h0 (S28C4.midW_sum h0 h₁ h₂) (S13R1.inv_chord hk) hX hc
  obtain ⟨⟨B, -, K⟩, -⟩ := item_1_16 γ ρ₁ ρ₂ h0 h₁ h₂
  filter_upwards [(K P X c hX hc).1, Sup.fills_wedge hγ h₁ h₂ P m hm] with ω a b
  exact ⟨fun i l h c e U hU => ((a i l h c e).2.2 U hU).1, b⟩

/-! ## Theorem 1.17 -/

/-- **Theorem 1.17, "those components of `ℂ ∖ η'` which are surrounded by `η'` on its left (resp. right) side" and "the remaining components of
`ℂ ∖ η'`"** (page 35). In the setting of `item_1_17` (any embedding of the cone), almost surely, with `C` the curve:
1. the two outer boundaries `coneWall C s` are parts of the curve;
2. every component of the complement of the CURVE is one of the remaining pieces, which make up `𝒲₃`, or lies in a piece between the two boundaries;
3. the components of the second kind are exactly the disks of the two forests `𝒲₁`, `𝒲₂`, each the disk of one loop of one forest, and the pair of the
   forests is the only one which is glued to the curve in this way (`Sup.Fills`, clauses `unique` and `disks`).

*In addition to `item_1_17`:* there clause 2 speaks of the components of the complement of the two boundaries, and the uniqueness of the forests is not
said. -/
theorem item_1_17_components (γ W : ℝ) (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0)))) :
    ∀ᵐ ω ∂P, let C := c ω 0
      let q : Dec ⊤ 1 := (h ω, c ω)
      (∀ s, (coneWall C s).trace ⊆ C.trace) ∧
      (∀ U, IsComp (planeRegion \ C.trace) U →
        (∃ p, IsPiece (planeRegion \ C.trace) (fun t => coneWall C t.opp) p ∧ p.U = U) ∨ ∃ p, IsPiece planeRegion (coneWall C) p ∧ U ⊆ p.U) ∧
      Sup.Fills γ planeRegion coneMid (RawChain.single q) (coneForests γ q) := by
  obtain ⟨⟨B, -, K⟩, -⟩ := item_1_17 γ W hγ hW
  obtain ⟨k1, k2, -⟩ := K P h c hh hc
  filter_upwards [k1, k2, Sup.unique_cone hγ hW P h c hh hc] with ω a b u
  have hs : ∀ s, (coneWall (c ω 0) s).trace ⊆ (c ω 0).trace := fun s => Sup.cone_wall (Classical.epsilon_spec (a.1 s).exists)
  refine ⟨hs, Sup.cone_components hs b.2, Sup.fills_of a.2.1 u fun i l h' c' e s => ?_⟩
  obtain ⟨-, e2⟩ := S13C0.single_eq e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact inter_subset_right.trans (hs s)

end MoT.Items
