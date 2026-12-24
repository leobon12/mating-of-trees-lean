import MoT.ItemsSupB3
import MoT.Sk28bJoin

/-!
# Supplements to the list of Section 1 (`Items.lean`): 1.18 and 1.19

* `item_1_18_setting`: the hypothesis of 1.18 in separate sentences, with the independences written out.
* `item_1_18_pieces`: in 1.18 the exteriors, the forests and the lengths are those of the actual curve, in every embedding.
* `item_1_18_clock`: quantum natural time exists as a limit, is continuous and strictly increasing, in every embedding.
* `item_1_19_point`: the net change of the length does not depend on the reference point.

The words are those of the table in `Items.lean`; `Sup.Fills` is explained in `ItemsSupB2.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Zip MoT.Full MoT.Sk35 MoT.S35Z2A

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp}

namespace Sup

/-- The chain with one bead is a function of the decorated surface. -/
theorem beads_one {x x' : HField × Curve} (e : deco γ x = deco γ x') : beads γ (one x) = beads γ (one x') := by
  have k : ∀ y : HField × Curve, (one y).map (DBead.mk γ) = RawChain.single (deco γ y) := fun y => by
    funext n; by_cases hn : n = 0 <;> simp [one, RawChain.map, RawChain.single, deco, hn]
  show Chain.mk ((one x).map (DBead.mk γ)) = Chain.mk ((one x').map (DBead.mk γ))
  rw [k, k, e]

/-- In every embedding the wedge of 1.18 with its curve is, as a chain, the wedge of 1.16 with `ρ₁ = ρ₂ = 0`. -/
theorem one_beads (hγ : Range γ) (H : SurfFull γ P h c F) :
    HasLawOn P (fun ω => beads γ (one (h ω, c ω))) ((For.counterWedge γ 0 0).map (beads γ)) := by
  obtain ⟨h', c', H', hd⟩ := H.chart hγ
  have k : HasLawOn P (fun ω => beads γ (one (h' ω, c' ω))) ((For.counterWedge γ 0 0).map (beads γ)) :=
    HasLawOn.trans' (one_law hγ H'.setting) ⟨(measurable_beads γ 1).aemeasurable, rfl⟩
  exact hasLawOn_congr k (hd.mono fun ω a => (beads_one a).symm)

theorem crit_le (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith

/-- The clock in the dilated chart. -/
theorem clock_dl {x : HField × Curve} {s : ℝ≥0} (hs : 0 < s) (hF : S35J3.Fine γ x)
    (h1 : TendstoLocallyUniformly (fun ε t => clockApp γ x t ε) (fun t => (natClock γ x t : ℝ)) (𝓝[>] 0)) :
    natClock γ (S35J3.dl γ s x) = natClock γ x ∘ (fun t => (s ^ 2)⁻¹ * t) ∧
      TendstoLocallyUniformly (fun ε t => clockApp γ (S35J3.dl γ s x) t ε) (fun t => (natClock γ (S35J3.dl γ s x) t : ℝ)) (𝓝[>] 0) := by
  have h2 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  have e1 : natClock γ (S35J3.dl γ s x) = natClock γ x ∘ (fun t => (s ^ 2)⁻¹ * t) := funext fun t => by
    rw [Function.comp_apply, ← hF.clock_dl hs, mul_inv_cancel_left₀ h2]
  refine ⟨e1, ?_⟩
  have e2 : (fun (ε : ℝ) t => clockApp γ (S35J3.dl γ s x) t ε) = fun ε => (fun t => clockApp γ x t ε) ∘ fun t => (s ^ 2)⁻¹ * t :=
    funext fun ε => funext fun t => by
      show clockApp γ (S35J3.dl γ s x) t ε = clockApp γ x ((s ^ 2)⁻¹ * t) ε
      unfold clockApp; rw [← hF.count_dl hs, mul_inv_cancel_left₀ h2]
  rw [e1, e2]
  exact h1.comp _ (continuous_const.mul continuous_id)

/-- A strictly increasing clock from `0` to `∞` which is continuous is a homeomorphism, and `invR` is its inverse. -/
theorem clock_inverse {N : ℝ≥0 → ℝ≥0} (hc : Continuous N) (hm : StrictMono N) (h0 : N 0 = 0) (ht : Tendsto N atTop atTop) :
    Continuous (Lev.invR N) ∧ StrictMono (Lev.invR N) ∧ (∀ u, N (Lev.invR N u) = u) ∧ ∀ t, Lev.invR N (N t) = t := by
  have hs : Function.Surjective N := fun y => by
    obtain ⟨b, hb⟩ := (ht.eventually_ge_atTop y).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) hc.continuousOn ⟨by rw [h0]; exact zero_le, hb⟩
    exact ⟨z, hz⟩
  let e : ℝ≥0 ≃o ℝ≥0 := hm.orderIsoOfSurjective _ hs
  have he : Lev.invR N = e.symm := funext fun u => Sk28.invR_eq hm (fun u => e.apply_symm_apply u) u
  rw [he]
  exact ⟨e.symm.continuous, e.symm.strictMono, e.apply_symm_apply, e.symm_apply_apply⟩

end Sup

/-! ## Theorem 1.18 -/

/-- **Theorem 1.18, the setting** (page 37: "let `𝒲 = (ℍ, h, 0, ∞)` be a quantum wedge of weight `3γ²/2 - 2` and let `η'` be an independent `SLE_{κ'}`
process, `κ' = 16/γ²`, in `ℍ` from `0` to `∞`"; pages 37 to 38: "Each of the forested lines hanging off the bottom of the image in Figure 1.19 is an
independent forested line of the sort described by the top row of Figure 1.15"). The hypothesis `SurfFull γ P h c F` of `item_1_18` and `item_1_19` says exactly this:
1. `P` is a probability measure;
2. the path-decorated surface `(ℍ, h, c; 0, ∞)` has the law of the surface of a pair with the product law of the field of the wedge of weight
   `3γ²/2 - 2` and of `SLE_{κ'}`; so field and curve are independent, in some embedding;
3. each of the two lower forests has the law of a forested line;
4. the two lower forests are independent;
5. the pair of them is independent of the decorated surface.

*In addition to `item_1_18`:* there these sentences are one equation of laws. -/
theorem item_1_18_setting (hγ : γ ∈ Ioo (√2) 2) : SurfFull γ P h c F ↔
    IsProbabilityMeasure P ∧
    HasLawOn P (fun ω => deco γ (h ω, c ω)) (((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map (deco γ)) ∧
    (∀ e, HasLawOn P (F e) (For.forestLaw γ e.opp)) ∧
    IndepFun (F .left) (F .right) P ∧
    IndepFun (fun ω => deco γ (h ω, c ω)) (fun ω => (F .left ω, F .right ω)) P := by
  have := prob_chord hγ
  have : IsProbabilityMeasure (((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map (deco γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_deco γ).aemeasurable).2 inferInstance
  have e : (figLaw γ).map Fig.surf = (((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map (deco γ)).prod
      ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp)) := by
    unfold figLaw
    have k := Measure.map_prod_map ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0))
      ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp)) (measurable_deco γ) measurable_id
    rw [Measure.map_id] at k
    exact k.symm
  constructor
  · intro H
    have := H.prob
    have l := H.law
    rw [e] at l
    obtain ⟨a, b, i⟩ := Sup.split_law l
    obtain ⟨a', b', i'⟩ := Sup.split_law b
    exact ⟨H.prob, a, fun s => by cases s; exacts [a', b'], i', i⟩
  · rintro ⟨hp, a, b, i', i⟩
    refine ⟨hp, a.1.prodMk ((b .left).1.prodMk (b .right).1), ?_⟩
    rw [e, (indepFun_iff_map_prod_eq_prod_map_map a.1 ((b .left).1.prodMk (b .right).1)).1 i, a.2,
      (indepFun_iff_map_prod_eq_prod_map_map (b .left).1 (b .right).1).1 i', (b .left).2, (b .right).2]

/-- **Theorem 1.18, "Then `η'` divides `𝒲` into two independent forested wedges both with weight `γ² - 2`"** (page 37): the two forested wedges are the actual pieces of the actual
curve. For every embedding of the surface, almost surely, with `x = (h, c)`:
1. the curve has exactly one left and one right outer boundary; every component of the complement of the curve is outside on the left, or outside on the
   right, or lies in a piece between the two outer boundaries;
2. for each side `e` there is a list of the pieces outside the curve on this side (`IsExtList`), and `exterior` is the chain of the surfaces of every such
   list;
3. the two forests `forestOf` are the gluing data of the curve: they are the only pair of forested lines whose gluing at equal natural times is the
   region between the outer boundaries with the curve, and their disks are exactly the components in this region (`Sup.Fills`);
4. the pieces fit together by quantum length: the inner bank of the exterior of the side `e` and the line of the forest of this side are the same curve,
   and points of the two banks agree exactly if they are at the same quantum length.

*In addition to `item_1_18`:* there `exterior`, `forestOf` and `fullSide` are used, but it is not said that they are these pieces. -/
theorem item_1_18_pieces (hγ : γ ∈ Ioo (√2) 2) (H : SurfFull γ P h c F) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ((∀ e, ∃! w, For.IsWall (c ω) e w) ∧ ∀ U, IsComp (half \ (c ω).trace) U →
        For.Outer (c ω) .left U ∨ For.Outer (c ω) .right U ∨ ∃ p, IsPiece half (For.wall (c ω)) p ∧ U ⊆ p.U) ∧
      (∀ e, (∃ d, IsExtList γ x e d) ∧ ∀ d, IsExtList γ x e d → For.exterior γ e (one x) = plainBeads γ d.out) ∧
      Sup.Fills γ half For.midWalls (one x) (forestOf γ x) ∧
      ∀ (d : Side → CutData) (m : CutData), (∀ e, IsExtList γ x e (d e)) → m.Of γ half For.midWalls (one x) → ∀ e, Matched γ (d e) e.opp m e := by
  have := H.prob
  have hc := Sup.crit_le hγ
  have hm := Sup.one_beads hγ H
  obtain ⟨B, -, K⟩ := item1_16_chain γ 0 0 (Sk28.gt_of_range hγ) hc hc
  have k := K P _ hm
  filter_upwards [k.walls, k.lists, k.matched hγ.1, Sup.fills_wedge hγ hc hc P _ hm] with ω a b d f
  have a' := a 0 0 (h ω) (fun _ => c ω) rfl
  exact ⟨⟨a'.1, fun U hU => (a'.2.2 U hU).1⟩, b.2, f, d⟩

/-- **Theorem 1.18, quantum natural time** (page 36: "another notion of time parameterization for an `SLE_{κ'}` process `η'`, namely the time
parameterization associated with the pair of independent stable Lévy processes which encode the boundary lengths of the bubbles cut off by `η'`"; page 37:
"We will write `𝔮_u` for the (random) function which converts from quantum natural time `u` to capacity time"). For every embedding of the surface, almost surely:
1. the quantum natural time `natClock` at the capacity time `t` is a true limit, locally uniformly in `t`: it is the limit as `ε → 0` of
   `const · ε^{κ'/4}` times the number of the bubbles of boundary length greater than `ε` which the curve has cut off by the time `t` (`clockApp`);
2. it is `0` at `0`, continuous, strictly increasing, and tends to `∞`;
3. `u ↦ 𝔮_u` is its inverse, continuous and strictly increasing.

*In addition to `item_1_18`:* there only the strict increase of `u ↦ 𝔮_u` is said. That the lengths in this time are the pair of Lévy processes is
`item_1_19`. -/
theorem item_1_18_clock (hγ : γ ∈ Ioo (√2) 2) (H : SurfFull γ P h c F) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      TendstoLocallyUniformly (fun ε t => clockApp γ x t ε) (fun t => (natClock γ x t : ℝ)) (𝓝[>] 0) ∧
      (natClock γ x 0 = 0 ∧ Continuous (natClock γ x) ∧ StrictMono (natClock γ x) ∧ Tendsto (natClock γ x) atTop atTop) ∧
      (∀ u, natClock γ x (qnt γ x u) = u) ∧ (∀ t, qnt γ x (natClock γ x t) = t) ∧ Continuous (qnt γ x) ∧ StrictMono (qnt γ x) := by
  obtain ⟨h', c', H', hd⟩ := H.chart hγ
  have S := H'.setting
  filter_upwards [hd, MoT.S29N4.count hγ S, Sk28.natClock_eq hγ S, Sk28.ae_contourTime hγ S, S35J3.ae_fine hγ S (S34J1.chord_nice hγ S)] with ω e a b k f
  obtain ⟨-, -, c3, c4, c5, c6⟩ := Sk28.clock_facts k
  rw [← b] at a c3 c4 c5 c6
  obtain ⟨s, hs, ex⟩ := S35J3.exists_dl e
  obtain ⟨g1, g2⟩ := Sup.clock_dl hs f a
  have hp : 0 < (s ^ 2)⁻¹ := inv_pos.2 (pow_pos hs 2)
  have n1 : natClock γ (S35J3.dl γ s (h' ω, c' ω)) 0 = 0 := by rw [g1]; simpa using c5
  have n2 : Continuous (natClock γ (S35J3.dl γ s (h' ω, c' ω))) := by rw [g1]; exact c3.comp (continuous_const.mul continuous_id)
  have n3 : StrictMono (natClock γ (S35J3.dl γ s (h' ω, c' ω))) := by rw [g1]; exact c4.comp (strictMono_id.const_mul hp)
  have n4 : Tendsto (natClock γ (S35J3.dl γ s (h' ω, c' ω))) atTop atTop := by rw [g1]; exact c6.comp (tendsto_id.const_mul_atTop hp)
  obtain ⟨q1, q2, q3, q4⟩ := Sup.clock_inverse n2 n3 n1 n4
  rw [ex]
  exact ⟨g2, ⟨n1, n2, n3, n4⟩, q3, q4, q1, q2⟩

/-! ## Corollary 1.19 -/

/-- **Corollary 1.19, "the net change in the `γ`-LQG length of `ℝ₋` and `ℝ₊`"** (page 39; page 38: "how the `γ`-LQG length of `ℝ₋` and `ℝ₊` changes
when we zip and unzip the image shown in Figure 1.19"). Both half-lines have infinite length, so the change is measured up to a reference point. For every embedding of the surface,
almost surely, for both sides `e`, all quantum natural times `u ≥ 0` and all real points `y` on the side `e` (`y` is the distance from `0`) which lie
beyond all points of this side which the curve has hit by the time `𝔮_u`, at once:
1. the length of the half-line from `0` to `y` is finite;
2. after the cut at the time `u` the length from `0` to the image of `y` is finite;
3. their difference is `netChange`, whatever the point `y` is.

*In addition to `item_1_19`:* there `netChange` is defined by one point, at distance `1` beyond the outermost point which was hit. -/
theorem item_1_19_point (hγ : γ ∈ Ioo (√2) 2) (H : SurfFull γ P h c F) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, Zip.outer (capOf x.2) e (qnt γ x u) < y →
        let before := bankLen γ x.1 e (Ioc 0 y)
        let after := bankLen γ (cutNat γ x u).1 e (Ioc 0 (imgPos (capOf x.2) e (qnt γ x u) y))
        before < ⊤ ∧ after < ⊤ ∧ after.toReal - before.toReal = netChange γ x e u := by
  obtain ⟨h', c', -, hS⟩ := H.same hγ
  filter_upwards [hS] with ω a x e u y hy
  obtain ⟨b1, b2, b3⟩ := a.2.change e u y hy
  exact ⟨b1, b2, by rw [a.2.netChange]; exact b3⟩

end MoT.Items
