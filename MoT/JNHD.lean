import IGBlueprint.S36Jordan
import MoT.S28C4F
import MoT.SfcSides

/-!
# 19.1, the law of the decoration

* `inv_fill`: the law of the chordal filling does not change under dilations (36.2, the clause on the scale).
* `split`: a family indexed by `Side × ℕ` is a pair of independent families.
* `decorationLaw`: 13.R with a condition (`S28C4.joint_deco`), used for the left and then for the right chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc MoT.Anc

theorem inv_fill {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : S13R1.Inv (fillLaw γ) := fun a ha => by
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hK : 4 < dual (γ ^ 2) := by unfold dual; rw [lt_div_iff₀ h0]; linarith
  obtain ⟨⟨h1, -⟩, -, h3, -⟩ := (n36_2 (dual (γ ^ 2)) hK).1
  have hm : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hd := S13R1.measurable_dilc ha
  have key : (chordFill γ).map (fun c => c.map (atInfinity (mulChart (a : ℂ)))) = chordFill γ := by
    obtain ⟨s1, s2⟩ := N36_2Fin.Scl.law_scale (dual (γ ^ 2)) ha
    have s2 : (Word.bare.field (dual (γ ^ 2))).map (scaleField a) = Word.bare.field (dual (γ ^ 2)) := s2
    unfold chordFill
    rw [Measure.map_map hd h1]
    conv_lhs => rw [← s2, Measure.map_map (hd.comp h1) s1]
    exact Measure.map_congr (h3 a ha)
  unfold fillLaw
  rw [Measure.map_map (S13R1.measurable_dilcs ha) hm]
  conv_rhs => rw [← key, Measure.map_map hm hd]
  rfl

/-- A family indexed by `Side × ℕ` is a pair of independent families. -/
theorem split {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : Side × ℕ => μ).map (fun u => ((fun n => u (.left, n)), fun n => u (.right, n))) =
      (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ) := by
  have h1 := Measure.infinitePi_map_curry (ι := Side) (κ := ℕ) (X := X) fun _ _ => μ
  have hI : iIndepFun (fun (e : Side) (u : Side → ℕ → X) => u e) (Measure.infinitePi fun _ : Side => Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hi := hI.indepFun (i := Side.left) (j := Side.right) (by decide)
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable).1 hi
  rw [(measurePreserving_eval_infinitePi (fun _ : Side => Measure.infinitePi fun _ : ℕ => μ) Side.left).map_eq,
    (measurePreserving_eval_infinitePi (fun _ : Side => Measure.infinitePi fun _ : ℕ => μ) Side.right).map_eq, ← h1,
    Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (MeasurableEquiv.measurable _)] at h2
  exact h2

/-- **19.1, the law of the decoration.** -/
theorem decorationLaw : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (W : ℝ) (hW : 0 < W) (ν : Measure (Side → RawChain HField))
    [IsProbabilityMeasure ν]
    (hν : ν.map (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) = (wedge γ W).prod (wedge γ W)),
    (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (beads γ (attach (q.1 .left, fun n => q.2 (.left, n))),
          beads γ (attach (q.1 .right, fun n => q.2 (.right, n))))) =
      (((rawDecorated γ W (fillLaw γ)).map (beads γ)).prod ((rawDecorated γ W (fillLaw γ)).map (beads γ))) := by
  intro γ hγ W hW ν _ hν
  have hμ := inv_fill hγ
  have ea : asProb (fillLaw γ) = fillLaw γ := asProb_eq _
  set I := Measure.infinitePi fun _ : ℕ => fillLaw γ with hI
  have mp : Measurable (plainBeads γ) := measurable_plainBeads γ
  have me : ∀ e, Measurable fun x : Side → RawChain HField => x e := fun e => measurable_pi_apply e
  -- the left chain, given the right one
  have pw : IsProbabilityMeasure (wedge γ W) := inferInstance
  have hR : HasLawOn ν (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) ((wedge γ W).prod (wedge γ W)) :=
    ⟨((mp.comp (me _)).prodMk (mp.comp (me _))).aemeasurable, hν⟩
  have a1 := S28C4.joint_deco hγ hW hμ (me .right) hR
  rw [ea] at a1
  have pL : IsProbabilityMeasure ((rawDecorated γ W (fillLaw γ)).map (beads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  have a2 : HasLawOn (ν.prod I) (fun q => (S28C4.dress γ (fun x : Side → RawChain HField => x .right) q, plainBeads γ (q.1 .left)))
      (((rawDecorated γ W (fillLaw γ)).map (beads γ)).prod (wedge γ W)) := by
    refine ⟨measurable_swap.comp_aemeasurable a1.1, ?_⟩
    have := congrArg (Measure.map Prod.swap) a1.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable a1.1, Measure.prod_swap] at this
    exact this
  have a3 := S28C4.joint_deco hγ hW hμ (out := fun q : (Side → RawChain HField) × (ℕ → Fin 1 → Curve) => q.1 .left) ((me .left).comp measurable_fst) a2
  rw [ea] at a3
  have a4 := congrArg (Measure.map Prod.swap) a3.2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable a3.1, Measure.prod_swap] at a4
  rw [← a4]
  -- the fillings on both sides
  let s : (Side × ℕ → Fin 1 → Curve) → (ℕ → Fin 1 → Curve) × (ℕ → Fin 1 → Curve) := fun u => (fun n => u (.right, n), fun n => u (.left, n))
  have hs : Measurable s := (measurable_pi_iff.2 fun n => measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have b1 : (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ).map s = I.prod I := by
    have h1 : Measurable fun u : Side × ℕ → Fin 1 → Curve => ((fun n => u (.left, n)), fun n => u (.right, n)) :=
      (measurable_pi_iff.2 fun n => measurable_pi_apply (Side.left, n)).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply (Side.right, n))
    have := congrArg (Measure.map Prod.swap) (split (fillLaw γ))
    rw [Measure.map_map measurable_swap h1, Measure.prod_swap] at this
    exact this
  have b2 : (ν.prod I).prod I = (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map fun q => ((q.1, (s q.2).1), (s q.2).2) := by
    have c1 : ν.prod (I.prod I) = (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map (Prod.map id s) := by
      rw [← Measure.map_prod_map ν _ measurable_id hs, Measure.map_id, b1]
    have c2 : (ν.prod I).prod I = (ν.prod (I.prod I)).map MeasurableEquiv.prodAssoc.symm := by
      rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _), MeasurableEquiv.symm_comp_self,
        Measure.map_id]
    rw [c2, c1, Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hs)]
    rfl
  have b3 : Measurable fun q : (Side → RawChain HField) × (Side × ℕ → Fin 1 → Curve) => ((q.1, (s q.2).1), (s q.2).2) :=
    (measurable_fst.prodMk (measurable_fst.comp (hs.comp measurable_snd))).prodMk (measurable_snd.comp (hs.comp measurable_snd))
  rw [b2] at a3 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_swap.comp_aemeasurable a3.1) b3.aemeasurable]
  rfl

end MoT.JNH
