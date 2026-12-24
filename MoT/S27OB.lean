import MoT.S27OBI
import MoT.S27OADef
import MoT.S27OAC
import MoT.S27OBBase
import MoT.S27OBE

/-!
# 27.O1b: the forested line is a Borel function of its surface (40a-order.tex 227-272)

Almost every record of the text is well-formed, and the theorem says so for the forested line.

The statement of `Sk27` asks the same for ALL records and looks false: a measurable set of records sees the path at countably many times only, so a path
with one wrong value at one other time can move a tree along the line without being seen.

Proof, shorter than the plan: no selection theorem and no descriptive set theory. The order in which a forest of side `s` meets the disks is written down for
every record on the bare line, with forests on one or both sides (`Bf`); it is intrinsic (`intrinsic`) and Borel (`Fam.bf`). The clock 27.F8 along `δ = 2^{-n}`
gives the times, the compensated sum the path (`asm`). A background with beads never has the surface of a line with forests (`chain_thread`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.S33P3A MoT.S33P5A

variable {γ : ℝ} {s : Side}

/-- **27.O1b, the reading is Borel** (40a-order 227-272). A measurable function of records which depends on the surface only, among well-formed records of
every kind (another clock, the other side, two forests on one line, a background with beads), and gives back almost every forested line. -/
theorem n27_O1b (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∃ f : Rec γ → Forest γ s, Measurable f ∧ (∀ R R', WF R → WF R' → SameRec γ R R' → f R = f R') ∧
      ∀ᵐ F ∂forestLaw γ s, WF (default, only s F) ∧ f (default, only s F) = F := by
  obtain ⟨ϖ, hϖ, hϖ'⟩ := exists_perim γ
  obtain ⟨A, hA, hae⟩ := exists_good hγ s
  have hfit : ∀ e, MeasurableSet {F : Forest γ e | Fit ϖ F} := fun e => (exists_circles hϖ).1
  set W : Set (Rec γ) := {R | R.1 = default ∧ ∀ e, Fit ϖ (fo R.2 e)} with hW
  have hWm : MeasurableSet W := by
    refine (measurable_fst measurableSet_bare).inter ?_
    show MeasurableSet {R : Rec γ | ∀ e, Fit ϖ (fo R.2 e)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => ((measurable_fo e).comp measurable_snd) (hfit e)
  let G : Rec γ → (e : Side) → Forest γ e := fun R e => if R ∈ W then fo R.2 e else default
  have hG : ∀ e, Measurable fun R => G R e := fun e => Measurable.ite hWm ((measurable_fo e).comp measurable_snd) measurable_const
  have hGf : ∀ R e, Fit ϖ (G R e) := fun R e => by
    by_cases h : R ∈ W
    · rw [show G R e = fo R.2 e from ite_eq_left h]; exact h.2 e
    · rw [show G R e = default from ite_eq_right h]; exact fit_default ϖ e
  have hin : ∀ {R}, R ∈ W → G R = fo R.2 := fun h => funext fun e => ite_eq_left h
  have hout : ∀ {R}, R ∉ W → G R = fun _ => default := fun h => funext fun e => ite_eq_right h
  refine ⟨fun R => asm s hA (G R), measurable_asm hϖ hG hGf hA, ?_, ?_⟩
  · rintro R R' h h' ⟨r, r', hr, hr', hs⟩
    show asm s hA (G R) = asm s hA (G R')
    by_cases h0 : R.1 = default
    · have h0' := no_chain h h' hr hr' hs h0
      obtain rfl := S27OA.bare_of (hr.trans h0)
      obtain rfl := S27OA.bare_of (hr'.trans h0')
      obtain ⟨T, hT, h1, h2⟩ := intrinsic h.1 h'.1 hs
      have hi := fit_iff (R := ϖ) (reg_fo h.1) (reg_fo h'.1) hT h1
      by_cases hR : R ∈ W
      · have hR' : R' ∈ W := ⟨h0', hi.1 hR.2⟩
        rw [hin hR, hin hR']
        exact asm_congr hA hT h1 (h2 s)
      · have hR' : R' ∉ W := fun hR' => hR ⟨h0, hi.2 hR'.2⟩
        rw [hout hR, hout hR']
    · have h0' : R'.1 ≠ default := fun h0' => h0 (no_chain h' h hr' hr hs.symm h0')
      rw [hout fun hR => h0 hR.1, hout fun hR => h0' hR.1]
  · have h1 := ae_reg (s := s) hγ
    have h2 : ∀ᵐ F ∂forestLaw γ s, Fit ϖ F := (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) (hfit s)).2 (ae_fit hγ s hϖ')
    filter_upwards [h1, h2, hae, S27OA.ae_stack (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ) (h1.mono fun F h => h.path),
      S27OA.ae_clocked (s := s) hγ] with F a b c d e
    have hwf : ∀ t G, only s F t = some G → Reg G := fun t G hG => by
      by_cases h : t = s
      · subst h
        rw [show only t F t = some F from Function.update_self _ _ _] at hG
        obtain rfl := Option.some.inj hG
        exact a
      · rw [show only s F t = none from Function.update_of_ne h _ _] at hG
        cases hG
    refine ⟨⟨hwf, fun r hr i j hi => ?_⟩, ?_⟩
    · rw [S27OA.bare_of hr] at hi
      exact absurd hi (by simp [bare])
    · have hR : ((default, only s F) : Rec γ) ∈ W := ⟨rfl, fun e => by
        by_cases h : e = s
        · subst h; rw [fo_self]; exact b
        · rw [fo_other h]; exact fit_default ϖ e⟩
      show asm s hA (G _) = F
      rw [hin hR]
      exact asm_typical hγ hA a.path d e c.2.1 c.2.2

end MoT.S27OB
