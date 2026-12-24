import MoT.FullVE
import MoT.Sk35JoinA

/-!
# Theorem 35.2, law and recovery, with càdlàg paths in the σ-algebra

`CadCode γ`: the codes of the figure, two paths on `ℝ` with a disk for each downward jump. Its σ-algebra is generated, for each side, by the values of
the path, the point measure of its marked jumps, and the event that the path is right continuous with left limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.Sk35

variable {γ : ℝ}

/-- **The codes of the figure**, with the σ-algebra which contains the event "the path is càdlàg". -/
def CadCode (γ : ℝ) : Type := Side → SideCode γ

/-- For each side: values of the path, point measure of the marked jumps `(time, size, disk)`, and the event "the path is càdlàg". -/
instance (γ : ℝ) : MeasurableSpace (CadCode γ) :=
  @MeasurableSpace.pi Side (fun _ => SideCode γ) fun _ =>
    MeasurableSpace.comap (fun s : SideCode γ => ((s.path, s.list), IsCadlag s.path)) inferInstance

/-- The event "both paths are right continuous with left limits" is measurable. -/
theorem measurableSet_cadlag (e : Side) : MeasurableSet {s : CadCode γ | IsCadlag (s e).path} := by
  have h1 : @Measurable (CadCode γ) (SideCode γ) _ (sideMeas γ) fun s => s e :=
    @measurable_pi_apply Side (fun _ => SideCode γ) (fun _ => sideMeas γ) e
  have h2 : @Measurable (SideCode γ) _ (sideMeas γ) _ fun s : SideCode γ => ((s.path, s.list), IsCadlag s.path) := comap_measurable _
  exact measurableSet_setOfPred.2 (measurable_snd.comp (@Measurable.comp _ _ _ _ (sideMeas γ) _ _ _ h2 h1))

/-- The same code as a point of `Zip.Code`. -/
def toCode (s : CadCode γ) : Code γ := s

/-- The σ-algebra of `Zip.Code` is contained in the new one. -/
theorem measurable_toCode : Measurable (toCode (γ := γ)) := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : @Measurable (CadCode γ) (SideCode γ) _ (sideMeas γ) fun s => s e :=
    @measurable_pi_apply Side (fun _ => SideCode γ) (fun _ => sideMeas γ) e
  have h2 : @Measurable (SideCode γ) _ (sideMeas γ) _ fun s : SideCode γ => ((s.path, s.list), IsCadlag s.path) := comap_measurable _
  exact measurable_comap_iff.2 (measurable_fst.comp (@Measurable.comp _ _ _ _ (sideMeas γ) _ _ _ h2 h1))

/-- Both sides of a code made càdlàg; the identity on codes with càdlàg paths. -/
def tidyCode (s : Code γ) : CadCode γ := fun e => tidy (s e)

theorem measurable_tidyCode : Measurable (tidyCode (γ := γ)) := by
  refine @measurable_pi_iff (Code γ) Side (fun _ => SideCode γ) _ (fun _ => sideMeas γ) _ |>.2 fun e => ?_
  exact @Measurable.comp _ _ _ _ _ (sideMeas γ) _ _ measurable_tidy (measurable_pi_apply e)

theorem tidyCode_eq {s : Code γ} (h : ∀ e, IsCadlag (s e).path) : tidyCode s = s := funext fun e => tidy_eq (h e)

theorem shift_cadlag {y : ℝ → ℝ} (hy : IsCadlag y) (u : ℝ) : IsCadlag fun t => y (u + t) - y u := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ((hy.isRightContinuous (u + t)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).sub_const (y u)
    · exact ((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right hs u
  · obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT (u + t)
    refine ⟨l - y u, (hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).sub_const (y u)⟩
    · exact ((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right hs u

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- **Theorem 35.2, invariance and recovery [fixed time], with càdlàg paths.** `s` is the code of the figure, as a point of `CadCode γ`, whose
σ-algebra contains the event "the paths are right continuous with left limits".
1. The code is a random variable for this σ-algebra, and almost surely both paths are càdlàg.
2. For every fixed `u ∈ ℝ` the code shifted by the quantum natural time `u` has the same law, on this σ-algebra.
3. The code determines the figure (the upper surface with its path, the two lower forests), and the figure determines the code: by maps which
are measurable for this σ-algebra. -/
theorem thm35_2_law (hγ : Range γ) (H : Zip.Full γ P h c F) :
    let s : Ω → CadCode γ := fun ω => codeOf γ (h ω, c ω) fun e => F e ω
    let shifted : ℝ → Ω → CadCode γ := fun u ω => Code.shift u (s ω)
    let fig := fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)
    (AEMeasurable s P ∧ ∀ᵐ ω ∂P, ∀ e, IsCadlag (s ω e).path) ∧
    (∀ u : ℝ, IdentDistrib (shifted u) s P P) ∧ Recovers P s fig ∧ Recovers P fig s := by
  intro s shifted fig
  obtain ⟨h1, ⟨h2, f, mf, hf⟩, h3, g, mg, hg⟩ := Sk35.thm35_2_law hγ H
  have hc : ∀ᵐ ω ∂P, ∀ e, IsCadlag (s ω e).path := by
    filter_upwards [(S35J1.code_law hγ H).2.1] with ω hω e
    have := (hω e).2.1
    rwa [figOf_code] at this
  have m := measurable_tidyCode (γ := γ)
  have e0 : ∀ᵐ ω ∂P, tidyCode (codeOf γ (h ω, c ω) fun e => F e ω) = s ω := hc.mono fun ω hω => tidyCode_eq hω
  have e1 : ∀ u, ∀ᵐ ω ∂P, tidyCode (Code.shift u (codeOf γ (h ω, c ω) fun e => F e ω)) = shifted u ω := fun u =>
    hc.mono fun ω hω => tidyCode_eq fun e => shift_cadlag (hω e) u
  have ms : AEMeasurable s P := (m.comp_aemeasurable h2).congr e0
  refine ⟨⟨ms, hc⟩, fun u => ?_, ⟨ms, fun x => f (toCode x), mf.comp measurable_toCode, hf⟩, ⟨h3, fun x => tidyCode (g x), m.comp mg, ?_⟩⟩
  · have i := (h1 u).comp m
    exact ⟨i.aemeasurable_fst.congr (e1 u), i.aemeasurable_snd.congr e0,
      (Measure.map_congr (e1 u)).symm.trans (i.map_eq.trans (Measure.map_congr e0))⟩
  · filter_upwards [hg, e0] with ω h4 h5
    exact (congrArg tidyCode h4).trans h5

end MoT.Full
