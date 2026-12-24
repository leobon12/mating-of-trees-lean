import MoT.S31B2AC
import MoT.S31B2AD
import MoT.S31B2AE

/-!
# 31.B2a: the second sample with the shifted lists

Text `48-bank.tex` lines 43 to 107.

*Proof.* The two lists after `u` have the joint law of the two lists (part D, from 35.J1). Field and chord are a Borel function `Ψ` of the two lists: 33.P5 gives the
surface, and in the first-hit chart the surface has just one embedding (part B). Put `x' = Ψ (lists after u)`; it has the law of `x`. The lists of `x'` agree with the
shifted lists almost surely on each measurable set, by equality of laws (`transfer`); they are locally finite (part E), and their disks have a Borel normal
form (part C); so they are equal almost surely (`ae_eq_of_section`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2A

open MoT.Sk31

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The disks of the lists are in a set `D` which contains all disks of the chord. -/
theorem list_marks {D : Set (For.RDisk γ)} (hD : MeasurableSet D) {x : HField × Curve}
    (hx : ∀ e U b, Zip.IsBubble (Zip.capOf x.2) e U b → For.RDisk.mk γ (Zip.bubbleField γ x.1 b) ∈ D) (e : Side) :
    Zip.cutList γ x e {q | q.2 ∉ {d : ℝ × For.RDisk γ | d.2 ∈ D}} = 0 := by
  have hA : MeasurableSet {q : ℝ≥0 × ℝ × For.RDisk γ | q.2 ∉ {d : ℝ × For.RDisk γ | d.2 ∈ D}} := (measurable_snd.comp measurable_snd) hD.compl
  unfold Zip.cutList
  rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  intro U
  rw [Measure.dirac_apply' _ hA, indicator_of_notMem]
  exact fun h => h (hx e U.1 _ U.2.choose_spec)

/-- **31.B2a.** The welded surface of the lists shifted by `u` exists, as a sample of the setting on the same probability space. -/
theorem shifted_sample : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0),
    ∃ (h' : Ω → HField) (c' : Ω → Curve), Shifted γ P h c h' c' u := by
  intro γ Ω _ P h c hγ H u
  have := H.prob
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp : 1 < Zip.pIdx γ ∧ Zip.pIdx γ < 2 := (Zip.pIdx_eq hγ).2
  obtain ⟨D, r, hD, hr, hrD, hmem⟩ := exists_normal hγ
  obtain ⟨ρ, hρ, hρ'⟩ := exists_chart hγ
  obtain ⟨-, Φ, hΦ, hΦ'⟩ := (MoT.Sk33.n33_2 hγ H).2.2.2.2.2.2
  have hid := lists_ident hγ H u
  let N : Ω → _ := fun ω => lists γ (h ω, c ω)
  let N' : Ω → _ := fun ω => Prod.map (shiftList u) (shiftList u) (lists γ (h ω, c ω))
  let Ψ := fun n => ρ (Φ n)
  have hΨ : Measurable Ψ := hρ.comp hΦ
  have hx : ∀ᵐ ω ∂P, Ψ (N ω) = (h ω, c ω) := by
    filter_upwards [hΦ', Zip.HasLawOn.ae H.law hρ'] with ω h1 h2
    exact (congrArg ρ h1).trans h2
  have hlaw : HasLawOn P (fun ω => Ψ (N' ω)) ((thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0)) :=
    ⟨hΨ.comp_aemeasurable hid.aemeasurable_fst, ((hid.comp hΨ).map_eq.trans (Measure.map_congr hx)).trans H.law.2⟩
  have H' : Zip.Setting γ P (fun ω => (Ψ (N' ω)).1) fun ω => (Ψ (N' ω)).2 := ⟨this, hlaw⟩
  refine ⟨_, _, H', ?_⟩
  have hL : AEMeasurable (lists γ) (P.map fun ω => Ψ (N' ω)) := by rw [hlaw.2]; exact aemeasurable_lists hγ
  have key : ∀ {f : _ → ℝ≥0∞}, Measurable f → ∀ᵐ ω ∂P, f (lists γ (Ψ (N' ω))) = f (N' ω) := fun hf =>
    transfer hid hΨ hx hL (fun _ => rfl) hf
  have hmk : Measurable (Prod.map id (For.RDisk.mk γ) : ℝ × HField → ℝ × For.RDisk γ) := measurable_id.prodMap (For.RDisk.measurable_mk γ)
  have hr' : Measurable (Prod.map id r : ℝ × For.RDisk γ → ℝ × HField) := measurable_id.prodMap hr
  have hD' : MeasurableSet {d : ℝ × For.RDisk γ | d.2 ∈ D} := measurable_snd hD
  have hrD' : ∀ d ∈ {d : ℝ × For.RDisk γ | d.2 ∈ D}, (Prod.map id (For.RDisk.mk γ) : ℝ × HField → _) (Prod.map id r d) = d := fun d hd =>
    Prod.ext rfl (hrD _ hd)
  have hfin := list_finite hγ hp H'
  have hmarks := hmem Ω P _ _ H'
  have one : ∀ (e : Side) (ν : Ω → Measure (ℝ≥0 × ℝ × For.RDisk γ)),
      (∀ A, MeasurableSet A → ∀ᵐ ω ∂P, Zip.cutList γ (Ψ (N' ω)) e A = ν ω A) → ∀ᵐ ω ∂P, Zip.cutList γ (Ψ (N' ω)) e = ν ω := fun e ν hν => by
    refine ae_eq_of_section hmk hr' hD' hrD' (B := big) measurable_big iUnion_big ?_ ?_ hν
    · filter_upwards [hfin] with ω hω n using hω e n
    · filter_upwards [hmarks] with ω hω using list_marks hD hω e
  have l := one .left (fun ω => (N' ω).1) fun A hA => key ((Measure.measurable_coe hA).comp measurable_fst)
  have g := one .right (fun ω => (N' ω).2) fun A hA => key ((Measure.measurable_coe hA).comp measurable_snd)
  filter_upwards [l, g] with ω h1 h2
  exact Prod.ext h1 h2

end MoT.S31B2A
