import MoT.Sk28JoinADef
import MoT.S28C4
import MoT.S28C5K

/-! # Definitions and lemmas for `Sk28Join` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For

variable {γ : ℝ}

/-! ## 28.1, first half -/

/-- **28.1, first half**, the statement `For.thm28_1`. -/
theorem join28_1 : ∀ (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂),
    HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => (exterior γ .left r, between γ r, exterior γ .right r))
      ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) := by
  intro γ ρ₁ ρ₂ hγ h₁ h₂
  obtain ⟨c1, c2, -⟩ := MoT.S28C4.n28_C4 γ ρ₁ ρ₂ hγ h₁ h₂
  have hu := measurable_chainMap (measurable_undress γ 1)
  have hF : Measurable (Prod.map (id : Chain (Bead γ) → _) (Prod.map (chainMap (undress γ (n := 1))) (id : Chain (Bead γ) → _))) :=
    measurable_id.prodMap (hu.prodMap measurable_id)
  have h3 := Zip.HasLawOn.trans' c1 (g := Prod.map (id : Chain (Bead γ) → _) (Prod.map (chainMap (undress γ (n := 1))) (id : Chain (Bead γ) → _)))
    (ν := (wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂))))
    ⟨hF.aemeasurable, by
      rw [← Measure.map_prod_map _ _ measurable_id (hu.prodMap measurable_id), ← Measure.map_prod_map _ _ hu measurable_id,
        Measure.map_id, Measure.map_id, (critOut_plain γ).2]⟩
  have e : (fun r => Prod.map (id : Chain (Bead γ) → _) (Prod.map (chainMap (undress γ (n := 1))) (id : Chain (Bead γ) → _))
      (exterior γ .left r, beads γ (mid γ r), exterior γ .right r)) =ᵐ[counterWedge γ ρ₁ ρ₂]
      fun r => (exterior γ .left r, between γ r, exterior γ .right r) := by
    filter_upwards [c2] with r hr
    show (exterior γ .left r, chainMap (undress γ) (beads γ (mid γ r)), exterior γ .right r) = _
    rw [chainMap_undress, ← hr.2.1]
  exact ⟨h3.1.congr e, by rw [← Measure.map_congr e]; exact h3.2⟩

/-! ## Reading background and forest from a full side -/

theorem measurableSet_default (γ : ℝ) : MeasurableSet {q : Chain (Bead γ) | q = default} := by
  have h : MeasurableSet {r : RawChain (Bead γ) | ∀ n, r n = none} := by
    have : {r : RawChain (Bead γ) | ∀ n, r n = none} = ⋂ n, (fun r : RawChain (Bead γ) => r n) ⁻¹' {none} := by ext r; simp
    rw [this]
    exact MeasurableSet.iInter fun n => measurable_pi_apply n (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  have e : (Chain.mk : RawChain (Bead γ) → _) ⁻¹' {q | q = default} = {r | ∀ n, r n = none} := by
    ext r
    constructor
    · intro hr n
      obtain ⟨e, -⟩ := Quotient.exact (hr : Chain.mk r = Chain.mk fun _ => none)
      by_contra hn
      have := (e ⟨n, Option.isSome_iff_ne_none.2 hn⟩).2
      simp at this
    · intro hr
      show Chain.mk r = _
      rw [show r = fun _ => none from funext hr]; rfl
  have h' : MeasurableSet ((Chain.mk : RawChain (Bead γ) → _) ⁻¹' {q | q = default}) := e ▸ h
  exact h'

/-! ## 28.1, second half -/

theorem map_rearrange {X Y Z V : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V] (a : Measure X)
    (l : Measure Y) (r : Measure Z) (b : Measure V) [SFinite a] [SFinite l] [SFinite r] [SFinite b] :
    (a.prod ((l.prod r).prod b)).map (fun x => ((x.1, x.2.1.1), (x.2.2, x.2.1.2))) = (a.prod l).prod (b.prod r) := by
  have h1 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc l r b)
  have h2 := (measurePreserving_prodAssoc a l (r.prod b)).symm
  have h3 := (MeasurePreserving.id (a.prod l)).prod (Measure.measurePreserving_swap (μ := r) (ν := b))
  exact (h3.comp (h2.comp h1)).map_eq

/-! ## Obligations of `ForOpen` -/

theorem join_ae_counter_cut : ∀ {γ : ℝ} {ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂),
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, (∃ m, IsMiddle γ half midWalls r m) ∧ ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧
      ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out := by
  intro γ ρ₁ ρ₂ hγ h₁ h₂
  filter_upwards [(MoT.S28C4.n28_C4 γ ρ₁ ρ₂ hγ h₁ h₂).2.1] with r hr
  exact ⟨hr.1, hr.2.2⟩

/-- An almost sure property of the curve of 28.K1, on the cone with its curve. -/
theorem ae_cone_curve {W : ℝ} (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) {p : Curve → Prop} (h : ∀ᵐ c ∂S28K1.curveLaw γ W, p c) :
    ∀ᵐ q ∂counterCone γ W, p (q.2 0) := by
  have hp : IsProbabilityMeasure (S28K1.curveLaw γ W) := by
    have hg := gt_of_range hγ
    have hk : 0 < γ ^ 2 := by have := hg.1; positivity
    have hW0 : 0 < W := (midW_pos hg).trans_le hW
    have hρ : -2 < 4 * W / γ ^ 2 - 2 := by
      have : 0 < 4 * W / γ ^ 2 := by positivity
      linarith
    have := (Lib.N73_1Fin.wp_law (ρ := 4 * W / γ ^ 2 - 2) 0 (by linarith [dual_gt hg] : 0 < dual (γ ^ 2)) hρ).1
    unfold S28K1.curveLaw wpTrace; infer_instance
  have hp' : IsProbabilityMeasure (oneCurve (S28K1.curveLaw γ W)) := by unfold oneCurve; infer_instance
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e : (oneCurve (S28K1.curveLaw γ W)).map (fun c => c 0) = S28K1.curveLaw γ W := by
    unfold oneCurve; rw [Measure.map_map (measurable_pi_apply 0) hc]; exact Measure.map_id
  rw [← e] at h
  exact Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map (measurable_pi_apply 0).aemeasurable h)

theorem join_ae_cone_cut : ∀ {γ : ℝ} {W : ℝ} (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W),
    ∀ᵐ q ∂counterCone γ W, (∀ s, ∃! w, IsConeWall (q.2 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      ∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) := by
  intro γ W hγ hW
  filter_upwards [ae_cone_curve hγ hW (S28K1.banks_and_middle γ W hγ hW).1, (MoT.S28C5.cone_cut γ W hγ hW).2.1] with q hq h2
  exact ⟨hq.walls, h2.1, h2.2.1⟩

end MoT.Sk28
