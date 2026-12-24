import MoT.FullES
import MoT.FullEM
import MoT.S28C1K

/-!
# Every embedding, part T: item 1.17 for every embedding of the cone

`ConeFine γ W g q`: all clauses for one cone with its curve. `ConeFine.mv`: they pass to the chart multiplied by `a`, with the same three surfaces.
`cone_coupling`: a cone in any embedding with an independent curve is, with one uniform variable, a sample in another chart. `item1_17_any`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S28K1

local notation "I" => unitInterval

variable {γ W : ℝ}

/-- The three surfaces of 1.17. -/
def coneRec (γ : ℝ) (q : Dec ⊤ 1) : Chain (Bead γ) × Forest γ .left × Forest γ .right := (coneRest γ q, coneForests γ q .left, coneForests γ q .right)

/-- All clauses of 1.17 for one cone with its curve. -/
structure ConeFine (γ W : ℝ) (g : Chain (Bead γ) × FSurf γ × FSurf γ → DSphere γ 1) (q : Dec ⊤ 1) : Prop where
  run : ConeRun (q.2 0)
  all : ConeAll (q.2 0)
  one : W = midW γ → coneWall (q.2 0) .left = coneWall (q.2 0) .right
  mid : ∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m
  rest : (∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q)) ∧
    ∀ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → coneRest γ q = plainBeads γ d.out
  welded : IsWelded γ (middle γ planeRegion coneMid (RawChain.single q)) (coneForests γ q)
  matched : ∀ d e : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) → e.Of γ planeRegion coneMid (RawChain.single q) →
    (midW γ < W → ∀ s, Matched γ d s e s.opp) ∧ (W = midW γ → Matched γ e .left e .right)
  back : g (coneRest γ q, lineSurf (coneForests γ q .left), lineSurf (coneForests γ q .right)) = DSphere.mk γ q

/-- One cone in two charts, with given regions. -/
def coneTwo {q : Dec ⊤ 1} {a : ℂ} (ha : a ≠ 0) {K K' : Region} (hK : K ⊆ planeRegion) (h : mul a⁻¹ '' K = K') :
    Two γ K K' (RawChain.single q) (RawChain.single (mulDec γ a q)) where
  L := .single ha rfl
  R := .single (inv_ne_zero ha) (mulDec_inv ha)
  hV := hK
  hV' := h ▸ (image_mono hK).trans (plane_mul (inv_ne_zero ha)).subset
  hK _ := h
  hK' _ := by
    show mul a⁻¹⁻¹ '' K' = K
    have := im_cancel (inv_ne_zero (inv_ne_zero ha)) K
    rw [← h]; simpa only [inv_inv] using this

/-- The cone walls go along with the factor. -/
theorem cv_cone {p p' : Dec ⊤ 1} {a : ℂ} (ha : a ≠ 0) (h : p' = mulDec γ a p) (hp : ConeRun (p.2 0)) (t : Side → Side) :
    (Lnk.single (γ := γ) ha h).Cv fun c s => coneWall (c 0) (t s) := by
  rintro m l x e s
  obtain ⟨-, h2⟩ := S13C0.single_eq e
  have : x = p := h2.symm
  subst this
  exact hp.wall (inv_ne_zero ha) (t s)

/-- **All clauses pass to every chart, with the same three surfaces.** -/
theorem ConeFine.mv {g : Chain (Bead γ) × FSurf γ × FSurf γ → DSphere γ 1} {q : Dec ⊤ 1} (F : ConeFine γ W g q) {a : ℂ} (ha : a ≠ 0) :
    ConeFine γ W g (mulDec γ a q) ∧ coneRec γ (mulDec γ a q) = coneRec γ q := by
  have hb := inv_ne_zero ha
  have hr' : ConeRun ((mulDec γ a q).2 0) := F.run.mv hb
  let T : Two γ (planeRegion \ (q.2 0).trace) (planeRegion \ ((mulDec γ a q).2 0).trace) (RawChain.single q) (RawChain.single (mulDec γ a q)) :=
    coneTwo ha sdiff_subset (off_mv hb _)
  let T₁ : Two γ planeRegion planeRegion (RawChain.single q) (RawChain.single (mulDec γ a q)) := coneTwo ha Subset.rfl (plane_mv hb)
  have l1 : T.L.Cv coneRestWalls := cv_cone ha rfl F.run Side.opp
  have l2 : T.R.Cv coneRestWalls := cv_cone hb (mulDec_inv ha) hr' Side.opp
  have l3 : T₁.L.Cv coneMid := cv_cone ha rfl F.run id
  have l4 : T₁.R.Cv coneMid := cv_cone hb (mulDec_inv ha) hr' id
  have k1 := T.cut l1 l2 F.rest
  have k2 := T₁.isMiddle l3 l4
  have k3 := T₁.middle l3 l4
  have e1 : coneRest γ (mulDec γ a q) = coneRest γ q := k1.1
  have e2 : coneForests γ (mulDec γ a q) = coneForests γ q := by unfold coneForests; rw [k3]
  have hone : W = midW γ → coneWall ((mulDec γ a q).2 0) .left = coneWall ((mulDec γ a q).2 0) .right := fun h => by
    have e := F.run.wall hb
    exact (e .left).trans ((congrArg (fun c : Curve => c.map (mul a⁻¹)) (F.one h)).trans (e .right).symm)
  have hcv : ∀ j, (RawChain.single (mulDec γ a q) j).isSome → cvsC (RawChain.single (mulDec γ a q)) j = (mulDec γ a q).2 := fun j hj => by
    obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨-, h2⟩ := S13C0.single_eq hx
    rw [cvsC_eq hx]; exact (congrArg Prod.snd h2).symm
  obtain ⟨d₀, hd₀⟩ := F.rest.1
  refine ⟨⟨hr', coneAll_mv hb F.run F.all, hone, by rw [k2]; exact F.mid, k1.2, by rw [k3, e2]; exact F.welded, fun d e hd he => ⟨fun h s => ?_, fun h => ?_⟩, ?_⟩, ?_⟩
  · exact T.matched T₁ rfl l2 l4 (fun j _ => rfl) (fun d e hd he => (F.matched d e hd he).1 h s) d e hd he
  · refine (matched_moveL T₁.R he he fun j hj => ?_).1 ((F.matched d₀ _ hd₀ (T₁.back l4 he)).2 h)
    rw [hcv j hj]; exact hone h
  · rw [e1, e2, F.back]; exact (DSphere.mk_eq_iff γ _ _).2 ⟨a, ha, rfl⟩
  · unfold coneRec; rw [e1, e2]

/-! ## The coupling -/

/-- The law of the curve of 1.17. -/
def spiral (γ W : ℝ) : Measure (Fin 1 → Curve) := oneCurve (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0)

theorem spiral_prob (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : IsProbabilityMeasure (spiral γ W) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hρ : -2 < 4 * W / γ ^ 2 - 2 := by have : 0 < 4 * W / γ ^ 2 := by positivity
                                         linarith
  have h4 := S28C1.four_lt hγ
  have := (Lib.N73_1Fin.wp_law (ρ := 4 * W / γ ^ 2 - 2) 0 (by linarith : 0 < dual (γ ^ 2)) hρ).1
  have : IsProbabilityMeasure (wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0) := by unfold wpTrace; infer_instance
  unfold spiral oneCurve
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance

end MoT.Full
