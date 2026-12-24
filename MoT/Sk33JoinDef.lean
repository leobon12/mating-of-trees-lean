import MoT.S33M3
import MoT.Sk28JoinDef

/-! # Definitions and lemmas for `Sk33Join` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk33

open MoT.Zip

/-- **Lemma 33.1.** -/
theorem n33_1 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {p : ℝ}
    (hp : 1 < p ∧ p < 2) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Lev.IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path X) MeasurableSpace.pi) (fun ω => Lev.jumps (Lev.path X ω)) D
      (fun r ω => K (Lev.jump (Lev.path X ω) r))) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a),
    let fwd := fun (y : ℝ) ω => fwdRec (Lev.path X ω) (Lev.path D ω) y a
    let back := fun ω => backRec (Lev.path X ω) (Lev.path D ω) x a
    IdentDistrib back (fwd 0) P P ∧ Recovers P back (fwd x) ∧ Recovers P (fwd x) back ∧
    ∀ᵐ ω ∂P, let X₀ := Lev.path X ω
      let X' := compPath p (back ω).2
      let S := Lev.lineTime X₀ (x + a)
      (∀ r ∈ segJumps X₀ x a, Lev.jump X' (S - Lev.circleTime X₀ r 0) = Lev.jump X₀ r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (Lev.jump X₀ r)),
          Lev.circleTime X' (S - Lev.circleTime X₀ r 0) (Lev.jump X₀ r - h') = S - Lev.circleTime X₀ r h') ∧
        Lev.circleTime X' (S - Lev.circleTime X₀ r 0) 0 = S - r) ∧
      ∀ᵐ y ∂volume.restrict (Ioo 0 a), Lev.lineTime X' (a - y) = S - Lev.lineTime X₀ (x + y) := by
  intro Ω _ P 𝓓 _ _ K _ p hp _ X hX D hD x a hx ha
  obtain ⟨h1, h2, h3, h4⟩ := MoT.S33M3.mirror K hp hX D hD hx ha
  exact ⟨h1, h2, h3, by filter_upwards [h4] with ω hω using ⟨hω.1, hω.2.1⟩⟩

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem range_mem (hγ : Range γ) : γ ∈ Ioo 0 2 := ⟨(sq_range hγ).1, hγ.2⟩

theorem crit_nonpos (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith

/-- The two records of a side of the chord: exterior chain and forest. -/
def sideRec (γ : ℝ) (x : HField × Curve) (e : Side) : Chain (Bead γ) × For.Forest γ e := (For.exterior γ e (one x), forestOf γ x e)

theorem ae_ext (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, (∃ d, IsExtList γ (h ω, c ω) e d) ∧
      ∀ d, IsExtList γ (h ω, c ω) e d → plainBeads γ d.out = For.exterior γ e (one (h ω, c ω)) := by
  filter_upwards [HasLawOn.ae (one_law hγ H) (MoT.Sk28.join_ae_counter_cut (range_mem hγ) (crit_nonpos hγ) (crit_nonpos hγ))] with ω hω e
  exact ⟨(hω.2 e).1, fun d hd => ((hω.2 e).2 d hd).symm⟩

theorem raw_law (γ : ℝ) (e : Side) :
    HasLawOn ((rawWedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) (Prod.map (plainBeads γ) id)
      ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) := by
  refine ⟨((measurable_plainBeads γ).prodMap measurable_id).aemeasurable, ?_⟩
  rw [← Measure.map_prod_map _ _ (measurable_plainBeads γ) measurable_id, Measure.map_id]
  rfl

end MoT.Sk33
