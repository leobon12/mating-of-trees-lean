import IGBlueprint.Lib.N19_4FinLower
import IGBlueprint.Lib.N63_1FinRun
import IGBlueprint.Lib.N38_1FinDn
import IGBlueprint.Lib.N47_2FinBanGap
import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N51_3FinFlt

/-!
# Piece 28.C1: a left walk whose first line dies at once

The mirror of `N19_4Fin.dead_right`: when the data on the left are at least `λ'`, the left walk is the negative ray and `0` is its only
ordinary point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S28C1

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin IGBlueprint.Lib.N19_4Fin
open IGBlueprint.Lib.N5_3Fin (Good)
open QuantumZipper (chiC)
open InteractingSLE.Sec7.StripSysField PiecewiseConstantBoundaryData

variable {K l r : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- The ordinary points of the left walk are those of its first piece. -/
theorem left_ord {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} (h0 : (D 0).2 = 0)
    (h1 : -sleLambda κ < rightLim b 0 + θ * chiC κ) (h2 : sleLambda κ ≤ leftLim b 0 + θ * chiC κ)
    (h3 : ∀ x ∈ jumpSet b J, 0 ≤ x) :
    ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ false) D = (Chart.id.recenter 0).tipSet (still (D 0)) 0 := by
  obtain ⟨rR, rL, e1⟩ := state_one (θ := θ) h0
  have hlen := walk_length b J θ false
  have hC : (jumpSet b J).filter (fun x => x < 0 ∧ leftLim b x + θ * chiC κ < sleLambda κ) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx h => absurd h.1 (not_lt.2 (h3 x hx))
  have hs : ExplState.contStep κ b J (stateOne (D 0) θ rR rL) none false =
      ExplState.moveToEnd (stateOne (D 0) θ rR rL) false := by
    unfold ExplState.contStep stateOne
    simp only [h2, not_le.2 h1, false_and, ite_false, ite_true, hC, Finset.not_nonempty_empty, dite_false]
  have r2 : ExplState.run κ b J (boundaryWalkSpec b J θ false) D 2 =
      ExplState.moveToEnd (stateOne (D 0) θ rR rL) false := by
    rw [Theorem14.GW1W.run_succ_walk_cont (by omega) (by norm_num),
      Theorem14.GW1Conn.run_one_boundaryWalkSpec, e1, hs]
  have r3 := Theorem14.SB.Lx.run_eq_of_done (κ := κ) (b := b) (jumps := J) (boundaryWalkSpec b J θ false) D
    (n := 2) (by rw [r2]; rfl) (boundaryWalkSpec b J θ false).2.2.length (by omega)
  unfold ExplState.ordinarySet
  rw [r3, r2]
  simp [ExplState.moveToEnd, stateOne]

/-- **The left walk is the negative ray** when the data on the left are at least `λ'`. -/
theorem dead_left (hK : 4 < K) (F : N17_1Fin.Frame K b w P h X E) (hR : -sleLambda K ≤ rightLim b.value 0)
    (hL : sleLambda K ≤ leftLim b.value 0) (hJ : ∀ x ∈ jumpSet b.value b.changes, 0 ≤ x) :
    ∀ᵐ ω ∂P, ((↑) : ℝ → ℂ) '' Iic 0 ⊆ boundaryWalkSet (dual K) b E .left ω ∧
      ∀ p ∈ ordOf (dual K) b E .left ω, p = 0 := by
  have hK0 : 0 < K := by linarith
  have hk0 := dual_pos' hK0
  have hl := lam_pos hK0
  have hk := lam_pos hk0
  have h1 := half_chi hK0
  obtain ⟨-, hχ⟩ := half_pos_chi hK
  have a1 : -sleLambda (dual K) < rightLim b.value 0 + (Real.pi / 2) * chiC (dual K) := by linarith
  have a2 : sleLambda (dual K) ≤ leftLim b.value 0 + (Real.pi / 2) * chiC (dual K) := by linarith
  set spec := boundaryWalkSpec b.value b.changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec b.value b.changes
      ⟨by linarith [Real.pi_pos], le_rfl⟩ false
  have hspec0 : spec.2.2[0]? = some (Sum.inl (Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have e : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  filter_upwards [first_dead hk0 F.valid F.gff (F.hist spec hprog).1
    fun h => absurd h.1 (not_lt.2 a2), (F.hist spec hprog).2] with ω h0 h4
  constructor
  · have := N63_1Fin.end_left (D := fun j => E spec j ω) h0.1 a1 a2 hJ
    unfold boundaryWalkSet
    simpa only [e, reduceCtorEq, decide_false] using this
  · intro p hp
    have h5 := left_ord (D := fun j => E spec j ω) h0.1 a1 a2 hJ
    have h6 : p ∈ ExplState.ordinarySet (dual K) b.value b.changes spec fun j => E spec j ω := by
      rw [ordOf] at hp
      simpa only [e, reduceCtorEq, decide_false] using hp
    rw [h5] at h6
    obtain ⟨h7, hW, η, hη, -⟩ := h4 0 (Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
      rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
      rfl)
    rw [top_inf_eq] at hW hη
    have h8 := N19_1Cor.tips_eq h7 hW hη
    simp only [h0.1] at h8
    have h9 : p ∈ (Chart.id.recenter 0).tipSet (fun r : ℝ≥0 => (E spec 0 ω).1 (min (r : ℝ≥0∞) 0).toNNReal) 0 := h6
    rw [h8] at h9
    obtain ⟨t, ht, rfl⟩ := h9
    have ht0 : t = 0 := by
      have : (t : ℝ≥0∞) ≤ 0 := ht
      exact_mod_cast le_antisymm this bot_le
    rw [ht0]; exact hη.1

theorem ray_good' : Good (alongRay .left) := ⟨N7_3Fin.alongRay_simple _, N9_4Fin.ray_chord _⟩

theorem ray_finite' : (alongRay .left).finiteTrace = ((↑) : ℝ → ℂ) '' Iic 0 := by
  ext z
  constructor
  · intro hz
    have h : pt z ∈ (alongRay .left).trace := hz
    rw [N7_3Fin.alongRay_trace] at h
    rcases h with h | ⟨x, hx, h⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · refine ⟨x, ?_, OnePoint.coe_injective h⟩
      have : 0 ≤ Side.left.sign * x := hx
      simp only [Side.sign] at this
      show x ≤ 0
      linarith
  · rintro ⟨y, hy, rfl⟩
    show pt _ ∈ (alongRay .left).trace
    rw [N7_3Fin.alongRay_trace]
    refine Or.inr ⟨y, ?_, rfl⟩
    show 0 ≤ Side.left.sign * y
    simp only [Side.sign]
    linarith [show y ≤ 0 from hy]

theorem left_wall {L R c : Curve} (h : Front L R c) (hL : ((↑) : ℝ → ℂ) '' Iic 0 ⊆ L.finiteTrace) : L = alongRay .left := by
  have h1 : Good L := ⟨h.order.1, h.order.2.2.1⟩
  exact (chord_sub ray_good' h1 (trace_sub_of_finite ray_good'.2 h1.2 (by rw [ray_finite']; exact hL))).symm

end MoT.S28C1
