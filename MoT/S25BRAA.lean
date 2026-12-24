import MoT.Pf.S25_Fl2
import MoT.S27UCB
import MoT.S25JA
import MoT.Sk25Test

/-!
# 25.Fl2, bridge, part A: one bead

`S25BRA.n25_Fl2_kernel` and `S25BRA.n25_Fl2_chord` of `Sk25a.lean`, from the proved forms `Pf.S25_Fl2.disint` (law of the field given the critical chord) and
`n48_3` (the paired filling projects to the chord).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRA

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25
open MoT.Pf.S25_Fl2 (comp disint)

/-- The code of the component of any point is a Borel function of the chord: `n51_1` for a boundary list which begins with `∞`. -/
theorem recovers (K : ℝ) (hK : narrow K) (q : ℂ) (hq : q ∈ H) :
    Recovers ((criticalPair K).field K) (graphPath K (criticalPair K)) (fun g => (fusedAt K (criticalPair K) g q).code) := by
  obtain ⟨e, he, -⟩ := Pf.S25_Fl2.exists_list
  have hbd := (n51_1 K (criticalPair K) e hK (Pf.S25_Fl1.profiles K hK).2.2.2 he).1
  obtain ⟨-, f, hf, hfe⟩ := (hbd.2.1 q hq).1
  refine ⟨(Pf.S25_Fl2.hasLaw_chord K hK).1, fun c => f (Pf.S25_Fl2.branches e c), hf.comp (Pf.S25_Fl2.measurable_branches e), ?_⟩
  have h : ∀ᵐ g ∂(criticalPair K).field K, ∀ i,
      targetBranch K (criticalPair K) (e i) g = (graphPath K (criticalPair K) g).through {e i} :=
    ae_all_iff.2 fun i => Pf.S25_Fl1.targetBranch_eq_through K hK (e i) (he.1 (mem_range_self i))
  filter_upwards [h, hfe] with g a b
  have e1 : Pf.S25_Fl2.branches e (graphPath K (criticalPair K) g) = boundaryTree K (criticalPair K) e g :=
    funext fun i => (a i).symm
  show f (Pf.S25_Fl2.branches e _) = _
  rw [e1]; exact b

/-- What the conditional law `L` of the field given the chord `c` satisfies. -/
def OneBead (K : ℝ) (z : SeedList) (c : Curve) (L : Measure HField) : Prop :=
  ∃ s : ℕ → Side,
    (∀ᵐ g ∂L, ∀ i, (fusedAt K (criticalPair K) g (z i)).side = s i ∧ (fusedAt K (criticalPair K) g (z i)).cell = c.offCell (z i) ∧
      ∃ t, c.born (c.offCell (z i)) t ∧ c.part 0 t = (fusedAt K (criticalPair K) g (z i)).past) ∧
    (∀ i, HasLawOn L (fun g => (fusedAt K (criticalPair K) g (z i)).unsigned) ((s i).rootLaw K)) ∧
    ∀ (m : ℕ) (l : Fin m → ℕ), Function.Injective (fun j => c.offCell (z (l j))) →
      iIndepFun (fun j g => (fusedAt K (criticalPair K) g (z (l j))).unsigned) L

theorem oneBead (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    Conditional ((criticalPair K).field K) (graphPath K (criticalPair K)) id (OneBead K z) := by
  have : IsProbabilityMeasure ((criticalPair K).field K) := N15_8Fin.isProb_field _ _
  obtain ⟨σ, code, -, -, -, -, -, h⟩ := disint K hK z hz
  obtain ⟨κ, hG, hc, -⟩ := h id measurable_id id (ae_of_all _ fun _ => rfl)
  simp only [Measure.map_id] at hG
  refine ⟨κ, hG, ?_⟩
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, ∀ i,
      (fusedAt K (criticalPair K) g (z i)).cell = (graphPath K (criticalPair K) g).offCell (z i) ∧
      ∃ t, (graphPath K (criticalPair K) g).born ((graphPath K (criticalPair K) g).offCell (z i)) t ∧
        (graphPath K (criticalPair K) g).part 0 t = (fusedAt K (criticalPair K) g (z i)).past := by
    filter_upwards [Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz] with g hg i
    obtain ⟨-, -, -, hfaces, T, -, hall⟩ := hg
    obtain ⟨hi, t, ht, hp, -⟩ := hall i
    have hm : pt (z i) ∈ (fusedAt K (criticalPair K) g (z i)).cell := hi.1.1.2.2.1
    have hV : (fusedAt K (criticalPair K) g (z i)).cell ∈ (graphPath K (criticalPair K) g).faces := hfaces ▸ mem_range_self i
    obtain ⟨x, -, hx⟩ := hV
    have e : (fusedAt K (criticalPair K) g (z i)).cell = (graphPath K (criticalPair K) g).offCell (z i) := by
      have hx' : connectedComponentIn (half \ (graphPath K (criticalPair K) g).trace) x = (fusedAt K (criticalPair K) g (z i)).cell := hx.symm
      rw [← hx'] at hm ⊢
      exact (connectedComponentIn_eq hm)
    exact ⟨e, t, e ▸ ht, hp⟩
  filter_upwards [hc, S27UC.given_ae hG h1, S27UC.given_fib hG] with c hc h2 h3
  obtain ⟨-, hlaw, hside, hind⟩ := hc
  refine ⟨σ c, ?_, hlaw, fun m l hl => hind m l hl⟩
  filter_upwards [hside, h2, h3] with g a b d i
  rw [d] at b
  exact ⟨a i, b i⟩

/-- **25.Fl2, one bead.** -/
theorem n25_Fl2_kernel : ∀ (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z),
    let w := criticalPair K
    (∀ q ∈ H, Recovers (w.field K) (graphPath K w) (fun g => (fusedAt K w g q).code)) ∧
    Conditional (w.field K) (graphPath K w) id (fun c L => ∃ s : ℕ → Side,
      (∀ᵐ g ∂L, ∀ i, (fusedAt K w g (z i)).side = s i ∧ (fusedAt K w g (z i)).cell = c.offCell (z i) ∧
        ∃ t, c.born (c.offCell (z i)) t ∧ c.part 0 t = (fusedAt K w g (z i)).past) ∧
      (∀ i, HasLawOn L (fun g => (fusedAt K w g (z i)).unsigned) ((s i).rootLaw K)) ∧
      ∀ (m : ℕ) (l : Fin m → ℕ), Function.Injective (fun j => c.offCell (z (l j))) →
        iIndepFun (fun j g => (fusedAt K w g (z (l j))).unsigned) L) := by
  intro K hK z hz
  exact ⟨recovers K hK, oneBead K hK z hz⟩

/-- **25.Fl2, the chord is the projection**, in all charts at once. -/
theorem n25_Fl2_chord : ∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c) := by
  intro K hK
  have h1 : FillingGraph K (criticalPair K) (pairedFill K) := (n48_5 K hK).2.1.1.1
  filter_upwards [(n48_3 K hK).1, h1.2.2.1] with g g1 g2 c hc
  have h := N36_2Fin.Phy.projects_map (S25J.dil_cont hc).continuousOn (S25J.dil_inj hc).injOn g2.2.2.2.1.subset g1.1
  rw [S25J.dil_half hc, N6_5.dilation_pole] at h
  exact ⟨h, chordOf_eq h⟩

end MoT.S25BRA
