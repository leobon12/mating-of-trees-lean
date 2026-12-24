import MoT.S14LRG
import MoT.S14LRE
import MoT.S27GCH
import MoT.S27WF

/-!
# DMS 1.14, reflection, part H: almost every record, and the Borel map of surfaces

`ae_reflection`: for almost every record of a forested wedge of weight `W ≥ 0`, the surface of the mirrored record is the mirror image of the surface.
`exists_map`: the mirror image is, almost surely, a Borel function of the surface. `law_mirror`: the laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.S13X

variable {γ W : ℝ} {s : Side}

theorem measurable_opt {X : Type} [MeasurableSpace X] : Measurable fun o : Option X => o.isSome := by
  have h : (fun o : Option X => o.isSome) = fun o => o.elim false fun _ => true := by funext o; cases o <;> rfl
  rw [h]; exact S33P1.measurable_elim measurable_const _

/-- The empty chain is a measurable point. -/
theorem measurableSet_default : MeasurableSet {c : Chain (Bead γ) | c = default} := by
  show MeasurableSet {r : RawChain (Bead γ) | Chain.mk r = default}
  have e : {r : RawChain (Bead γ) | Chain.mk r = default} = ⋂ n, (fun r => r n) ⁻¹' {o | o.isSome}ᶜ := by
    ext r
    simp only [mem_iInter, mem_preimage, mem_compl_iff]
    constructor
    · intro h n hn
      obtain ⟨e, -, -⟩ : SameChain r (fun _ => none) := Quotient.exact h
      have h1 := (e ⟨n, hn⟩).2
      simp at h1
    · intro h
      show Chain.mk r = Chain.mk fun _ => none
      congr 1; funext n
      by_contra hn
      exact h n (Option.isSome_iff_ne_none.2 hn)
  rw [e]
  exact MeasurableSet.iInter fun n => measurable_pi_apply n (measurable_opt (measurableSet_singleton true)).compl

theorem wedge₀_zero : wedge₀ γ 0 = Measure.dirac default := ite_eq_left rfl
theorem wedge₀_pos (hW : 0 < W) : wedge₀ γ W = wedge γ W := ite_eq_right hW.ne'

/-- A measurable function of records which depends on the surface only is a Borel function of the surface. -/
theorem lift {T : Type} [MeasurableSpace T] {f : Rec γ → T} (hf : Measurable f) (h : ∀ R R', SameSurf γ R R' → f R = f R') :
    ∃ g : FSurf γ → T, Measurable g ∧ ∀ R, g (FSurf.mk R) = f R := ⟨Quot.lift f h, fun _ hA => hf hA, fun _ => rfl⟩

/-- The reading of 27.4 for all weights `W ≥ 0`: the record is a Borel function of the surface, and almost every record is well-formed. -/
theorem reading (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) : ∃ g : FSurf γ → Chain (Bead γ) × Forest γ s, Measurable g ∧
    ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), WellFormed (q.1, only s q.2) ∧ g (forested q) = q := by
  rcases hW.eq_or_lt with rfl | hW
  · obtain ⟨f, hf, h1, h2⟩ := S27WF.n27_O1b hγ s
    obtain ⟨g, hg, h3⟩ := lift hf h1
    refine ⟨fun x => (default, g x), measurable_const.prodMk hg, ?_⟩
    have h0 : ∀ᵐ c ∂wedge₀ γ 0, c = default := by
      rw [wedge₀_zero, ae_dirac_iff measurableSet_default]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae h2] with q k1 k2
    obtain ⟨c, F⟩ := q
    obtain rfl : c = default := k1
    exact ⟨k2.1, congrArg (Prod.mk _) ((h3 _).trans k2.2)⟩
  · obtain ⟨f, hf, h1, h2⟩ := (S27WF.n27_O2b hγ hW).1 s
    obtain ⟨g, hg, h3⟩ := lift hf h1
    rw [wedge₀_pos hW]
    exact ⟨g, hg, h2.mono fun q hq => ⟨hq.1, (h3 _).trans hq.2⟩⟩

/-- **Almost surely the mirrored record has the mirror image as surface.** -/
theorem ae_reflection (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) :
    ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), IsReflection γ (forested q) (forested (mirrorRec γ s q)) := by
  obtain ⟨g, -, h⟩ := reading hγ hW s
  filter_upwards [h, Measure.quasiMeasurePreserving_snd.ae (S27GC.ae_full hγ)] with q h1 h2
  exact isReflection_record ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩ h1.1 h2

/-- **The mirrored record has the law of the record of the other side**, `W ≥ 0`. -/
theorem law_mirror (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) :
    HasLawOn ((wedge₀ γ W).prod (forestLaw γ s)) (mirrorRec γ s) ((wedge₀ γ W).prod (forestLaw γ s.opp)) := by
  rcases hW.eq_or_lt with rfl | hW
  · refine ⟨measurable_mirrorRec.aemeasurable, ?_⟩
    have h := Measure.map_prod_map (wedge₀ γ 0) (forestLaw γ s) (measurable_cF (γ := γ)) (measurable_reflect (γ := γ) (s := s))
    rw [(forest_reflect hγ s).2, wedge₀_zero, Measure.map_dirac' measurable_cF, cF_default] at h
    rw [wedge₀_zero]; exact h.symm
  · rw [wedge₀_pos hW]; exact record_reflect hγ W s

/-- **The mirror image is a Borel function of the surface**, for forests of side `s`. -/
theorem exists_map (hγ : γ ∈ Ioo (√2) 2) (hW : 0 ≤ W) (s : Side) : ∃ m : FSurf γ → FSurf γ, Measurable m ∧
    HasLawOn (forestedWedge γ W s) m (forestedWedge γ W s.opp) ∧
    ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), m (forested q) = forested (mirrorRec γ s q) := by
  obtain ⟨g, hg, h⟩ := reading hγ hW s
  have hm : Measurable fun x => forested (mirrorRec γ s (g x)) := measurable_forested.comp (measurable_mirrorRec.comp hg)
  have h1 : ∀ᵐ q ∂(wedge₀ γ W).prod (forestLaw γ s), forested (mirrorRec γ s (g (forested q))) = forested (mirrorRec γ s q) :=
    h.mono fun q hq => by rw [hq.2]
  refine ⟨_, hm, ⟨hm.aemeasurable, ?_⟩, h1⟩
  unfold forestedWedge
  rw [Measure.map_map hm measurable_forested, ← (law_mirror hγ hW s).2, Measure.map_map measurable_forested measurable_mirrorRec]
  exact Measure.map_congr h1

end MoT.S14LR
