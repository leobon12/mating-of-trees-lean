import MoT.Pf.S19_N7o
import MoT.Pf.S19_N6
import MoT.Pf.S19_N5

/-!
# 19.N19.7, first part: laws of the increments

From the two halves at a time (19.1) and the reading of the increments in a half (19.2): the increments are measurable,
their law over an interval depends on its length only and not on the setting, and they are independent over disjoint
intervals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Pf.S19_N7o
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

/-- The pair of increments between the times `s` and `t`. -/
def D (γ : ℝ) (h : PlaneField) (c : Contour) (s t : ℝ) : ℝ × ℝ :=
  (increment γ h c .left s t, increment γ h c .right s t)

theorem coord_D (γ : ℝ) (h : PlaneField) (c : Contour) (i : Side) (s t : ℝ) :
    coord i (D γ h c s t) = increment γ h c i s t := by
  cases i <;> rfl

instance isProb_halfLaw (γ : ℝ) : IsProbabilityMeasure (halfLaw γ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- The curve of the setting. -/
abbrev eta (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (x : Ω) : Contour := quantumCurve γ (h x) (ξ x)

/-- The increments of the setting. -/
abbrev Dx (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (s t : ℝ) (x : Ω) : ℝ × ℝ :=
  D γ (h x) (eta γ h ξ x) s t

/-- `g` reads the increments over the time `u` of the side `e`, in every setting and at every time. -/
def Reads (γ : ℝ) (e : Side) (u : ℝ) (g : Chain (DBead γ 1) → ℝ × ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u)

theorem exists_reads (hγ : γ ∈ Ioo 0 2) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g, Measurable g ∧ Reads γ e u g :=
  MoT.Pf.S19_N5.lemma19_2_one γ hγ e u hu

/-- The two halves at the time `a`, as random chains: each has the law of a half, they are independent, and they give the
increments from `a`. -/
theorem halves (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∃ B : Side → Ω → Chain (DBead γ 1), (∀ e, AEMeasurable (B e) P) ∧ (∀ e, P.map (B e) = halfLaw γ) ∧
      IndepFun (B .left) (B .right) P ∧
      ∀ e u g, Reads γ e u g → ∀ᵐ x ∂P, g (B e x) = Dx γ h ξ a (a + e.sign * u) x := by
  have := hC.prob
  obtain ⟨r, hr, hhalf, hlaw⟩ := prop19_1 γ hγ P h ξ hC a
  set B : Side → Ω → Chain (DBead γ 1) := fun e x => beads γ (r e x) with hB
  have hBm : ∀ e, AEMeasurable (B e) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hpair : AEMeasurable (fun x => (B .left x, B .right x)) P := (hBm _).prodMk (hBm _)
  have hmarg : ∀ e, P.map (B e) = halfLaw γ := by
    intro e
    cases e
    · have := congrArg (Measure.map Prod.fst) hlaw
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair,
        Measure.map_fst_prod, measure_univ, one_smul] at this
      exact this
    · have := congrArg (Measure.map Prod.snd) hlaw
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair,
        Measure.map_snd_prod, measure_univ, one_smul] at this
      exact this
  refine ⟨B, hBm, hmarg, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map (hBm _) (hBm _), hmarg, hmarg]
    exact hlaw
  · intro e u g hg
    filter_upwards [hg P h ξ hC a, hhalf] with x h1 h2
    exact coord_ext fun i => by rw [coord_D]; exact h1 (r e x) (h2 e) i

theorem aemeasurable_Dx (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (s t : ℝ) :
    AEMeasurable (Dx γ h ξ s t) P := by
  obtain ⟨B, hBm, -, -, hread⟩ := halves hγ hC s
  rcases le_total s t with hst | hst
  · obtain ⟨g, hgm, hg⟩ := exists_reads hγ .right (t - s) (sub_nonneg.2 hst)
    have he : s + Side.right.sign * (t - s) = t := by simp [Side.sign]
    refine (hgm.comp_aemeasurable (hBm .right)).congr ?_
    filter_upwards [hread _ _ _ hg] with x hx
    rw [Function.comp_apply, hx, he]
  · obtain ⟨g, hgm, hg⟩ := exists_reads hγ .left (s - t) (sub_nonneg.2 hst)
    have he : s + Side.left.sign * (s - t) = t := by simp [Side.sign]
    refine (hgm.comp_aemeasurable (hBm .left)).congr ?_
    filter_upwards [hread _ _ _ hg] with x hx
    rw [Function.comp_apply, hx, he]

/-- The law of the increments from `a` over the time `u` of the side `e` is that of the reading of a half. -/
theorem map_Dx (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a : ℝ) {e : Side} {u : ℝ}
    {g : Chain (DBead γ 1) → ℝ × ℝ} (hgm : Measurable g) (hg : Reads γ e u g) :
    P.map (Dx γ h ξ a (a + e.sign * u)) = (halfLaw γ).map g := by
  obtain ⟨B, hBm, hmarg, -, hread⟩ := halves hγ hC a
  rw [← hmarg e, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable (hBm e)]
  refine Measure.map_congr ?_
  filter_upwards [hread _ _ _ hg] with x hx
  exact hx.symm

/-- Stationarity, also across settings. -/
theorem identDistrib_Dx (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} {h' : Ω' → PlaneField} {ξ' : Ω' → Contour} (hC' : Coupled γ P' h' ξ') {s t s' t' : ℝ}
    (hst : s ≤ t) (hlen : t' - s' = t - s) : IdentDistrib (Dx γ h ξ s t) (Dx γ h' ξ' s' t') P P' := by
  refine ⟨aemeasurable_Dx hγ hC _ _, aemeasurable_Dx hγ hC' _ _, ?_⟩
  obtain ⟨g, hgm, hg⟩ := exists_reads hγ .right (t - s) (sub_nonneg.2 hst)
  have e1 : s + Side.right.sign * (t - s) = t := by simp [Side.sign]
  have e2 : s' + Side.right.sign * (t - s) = t' := by simp [Side.sign]; linarith
  rw [← e1, map_Dx hγ hC s hgm hg, ← e2, map_Dx hγ hC' s' hgm hg]

end MoT.Pf.S19_N7
