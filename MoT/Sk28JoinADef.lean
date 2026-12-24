import IGBlueprint.S17Reversal
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.ForTest
import MoT.ZipItemsDef
import MoT.Sk28Def

/-! # Definitions and lemmas for `Sk28JoinA` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For

variable {γ : ℝ}

/-! ## Chains -/

theorem measurable_undress (γ : ℝ) (n : ℕ) : Measurable (undress γ (n := n)) := by
  intro A hA
  exact ((Bead.measurable_of γ).comp measurable_fst) hA

theorem measurable_turn (γ : ℝ) : Measurable (turn γ) := by
  have h : Measurable fun p : Dec hWin 1 => DBead.mk γ (p.1, fun j => (p.2 j).rev) :=
    (DBead.measurable_mk γ 1).comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
      Lib.N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))
  intro A hA
  exact h hA

theorem measurable_chainMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) :
    Measurable (chainMap f) := by
  intro A hA
  exact (Chain.measurable_mk.comp (RawChain.measurable_map hf)) hA

theorem rawMap_map {X Y Z : Type} (f : X → Y) (g : Y → Z) (r : RawChain X) : (r.map f).map g = r.map (g ∘ f) := by
  funext n; simp [RawChain.map, Function.comp_def]

theorem chainMap_undress (r : RawChain (Dec hWin 1)) : chainMap (undress γ) (beads γ r) = plainBeads γ (forget r) := by
  show Chain.mk ((r.map (DBead.mk γ)).map (undress γ)) = Chain.mk ((r.map Prod.fst).map (Bead.of γ))
  rw [rawMap_map, rawMap_map]; rfl

theorem chainMap_turn (r : RawChain (Dec hWin 1)) : chainMap (turn γ) (beads γ r) = beads γ (outwards r) := by
  show Chain.mk ((r.map (DBead.mk γ)).map (turn γ)) = Chain.mk ((r.map fun q => (q.1, fun j => (q.2 j).rev)).map (DBead.mk γ))
  rw [rawMap_map, rawMap_map]; rfl

theorem outwards_outwards (r : RawChain (Dec hWin 1)) : outwards (outwards r) = r := by
  have h : ((fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) ∘ fun q : Dec hWin 1 => (q.1, fun j => (q.2 j).rev)) = id := by
    funext q; exact Prod.ext rfl (funext fun j => Lib.N14_1.rev_rev_curve _)
  unfold outwards
  rw [rawMap_map, h]
  funext n; simp [RawChain.map]

theorem measurable_outwards : Measurable outwards :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
    Lib.N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))

theorem forget_attach (r : RawChain HField) (c : ℕ → Fin 1 → Curve) : forget (attach (r, c)) = r := by
  funext n; simp [forget, attach, RawChain.map, Function.comp_def]

theorem gt_of_range (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-- The chain of the middle, curves forgotten, is the wedge of weight `2 - k/2`. -/
theorem critOut_plain (γ : ℝ) : HasLawOn ((critOut γ).map (beads γ)) (chainMap (undress γ)) (wedge γ (midW γ)) := by
  refine ⟨(measurable_chainMap (measurable_undress γ 1)).aemeasurable, ?_⟩
  rw [Measure.map_map (measurable_chainMap (measurable_undress γ 1)) (measurable_beads γ 1)]
  have h : chainMap (undress γ) ∘ beads γ = fun r => plainBeads γ (forget r) := funext chainMap_undress
  have hf : Measurable fun r : RawChain (Dec hWin 1) => plainBeads γ (forget r) :=
    (measurable_plainBeads γ).comp (RawChain.measurable_map measurable_fst)
  rw [h]
  unfold critOut rawDecorated wedge
  rw [Measure.map_map hf Zip.measurable_attach]
  have h2 : ((fun r : RawChain (Dec hWin 1) => plainBeads γ (forget r)) ∘ attach) = plainBeads γ ∘ Prod.fst := by
    funext ⟨r, c⟩; exact congrArg _ (forget_attach r c)
  rw [h2, ← Measure.map_map (measurable_plainBeads γ) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The middle with outward chords is the wedge of 27.3 with its chords reversed. -/
theorem critOut_eq (hγ : γ ∈ Ioo (√2) 2) : HasLawOn (critOut γ) outwards (critWedge γ) := by
  have h0 := gt_of_range hγ
  have hK : narrow (dual (γ ^ 2)) := Zip.ctr_range hγ
  have hrev : (critical (dual (γ ^ 2))).map (fun c => c.rev) = inwardCrit γ := (n17_3 _ _ _ hK le_rfl le_rfl).1.1
  refine ⟨measurable_outwards.aemeasurable, ?_⟩
  let R : (Fin 1 → Curve) → Fin 1 → Curve := fun c j => (c j).rev
  have hR : Measurable R := measurable_pi_iff.2 fun j => Lib.N15_8Fin.measurable_rev.comp (measurable_pi_apply j)
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h1 : (oneCurve (critical (dual (γ ^ 2)))).map R = oneCurve (inwardCrit γ) := by
    rw [← hrev]; unfold oneCurve
    rw [Measure.map_map hR hc, Measure.map_map hc Lib.N15_8Fin.measurable_rev]; rfl
  have h2 : (asProb (oneCurve (critical (dual (γ ^ 2))))).map R = asProb (oneCurve (inwardCrit γ)) := by
    have e : asProb (oneCurve (critical (dual (γ ^ 2)))) = oneCurve (critical (dual (γ ^ 2))) := asProb_chord h0 le_rfl le_rfl
    rw [e, (asProb_inwardCrit h0).2, h1]
  have h3 : outwards ∘ attach = attach ∘ Prod.map (id : RawChain HField → _) fun (c : ℕ → Fin 1 → Curve) i => R (c i) := by
    funext ⟨r, c⟩; funext n
    simp [outwards, attach, RawChain.map, R, Function.comp_def]
  have h4 : Measurable fun (c : ℕ → Fin 1 → Curve) i => R (c i) :=
    measurable_pi_iff.2 fun i => hR.comp (measurable_pi_apply i)
  unfold critOut critWedge rawDecorated
  rw [Measure.map_map measurable_outwards Zip.measurable_attach, h3, ← Measure.map_map Zip.measurable_attach (measurable_id.prodMap h4),
    ← Measure.map_prod_map _ _ measurable_id h4, Measure.map_id, Measure.infinitePi_map_pi (μ := fun _ : ℕ => asProb (oneCurve (critical (dual (γ ^ 2))))) (fun _ => hR)]
  simp only [h2]

/-! ## 27.3 and 27.6 for a random chain with this chain law -/

/-- What 27.3 and 27.6 say about one chain `r` (curves outwards), with fixed Borel maps `A` and `B`. -/
structure Cut27 (γ : ℝ) (A : Chain (DBead γ 1) → Forest γ .left × Forest γ .right) (B : FSurf γ × FSurf γ → Chain (DBead γ 1))
    (r : RawChain (Dec hWin 1)) : Prop where
  welded : IsWelded γ r (forestsOf γ r)
  read : (forestsOf γ r .left, forestsOf γ r .right) = A (beads γ r)
  back : B (lineSurf (forestsOf γ r .left), lineSurf (forestsOf γ r .right)) = beads γ r

end MoT.Sk28
