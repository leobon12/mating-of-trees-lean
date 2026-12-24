import MoT.S28C1G

/-!
# Piece 28.C1: a frame with the two walls of a counterflow line

`Seen`: a probability space with a counterflow line of weights `(l; r)`, both `≥ K/2 - 4`, and its two walls `A = (L, R)` in the chart
`z ↦ -1/z`. `exists_seen`: it exists, a wall of critical weight is the ray, the others are flow lines, and given both walls the pieces are
independent critical chords.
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

variable {K l r : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

theorem duo_rightLim : rightLim (duo K l r).value 0 = sleLambda K * (l - crit K - 1) :=
  N16_1Fin.rightLim_of_eq (v := 1) one_pos fun _ hx => duo_right hx.1

theorem duo_leftLim : leftLim (duo K l r).value 0 = sleLambda K * (crit K + 1 - r) :=
  N16_1Fin.leftLim_of_eq (u := -1) (by norm_num) fun _ hx => duo_left hx.2

theorem duo_jump {x : ℝ} (hx : x ∈ jumpSet (duo K l r).value (duo K l r).changes) : x = 0 := by
  have h := (Finset.mem_filter.1 hx).1
  simpa [duo] using h

/-- **The right walk of a frame.** -/
theorem right_side (hK : 4 < K) (hl : crit K ≤ l) (hr : crit K ≤ r) (F : N17_1Fin.Frame K (duo K l r) w P h X E) :
    ∃ R : Ω → Curve, AEMeasurable R P ∧
      (∀ᵐ ω ∂P, ∀ L' R' : Curve, Front L' R' ((X ω).path.map exchange) →
        R'.finiteTrace = boundaryWalkSet (dual K) (duo K l r) E .right ω → R' = R ω) ∧
      (∀ᵐ ω ∂P, ∀ p ∈ boundaryWalkSet (dual K) (duo K l r) E .right ω, p ≠ 0 →
        (open Classical in if p ∈ ordOf (dual K) (duo K l r) E .right ω then -sleLambda K else (duo K l r).value p.re) =
          -sleLambda K) ∧
      (l = crit K → ∀ ω, R ω = alongRay .right) ∧
      (crit K < l → ∃ (Δ : Ω → ℝ≥0 → ℂ) (ξ : Ω → ℝ≥0∞), R = lineOf Δ ξ ∧
        IsFlowLine (dual K) (duo K l r).value (duo K l r).changes 0 (ang .right) P h Δ ξ) := by
  have hc : -2 < crit K := by unfold crit; linarith
  have hlam := lam_pos (show 0 < K by linarith)
  rcases hl.lt_or_eq with h1 | rfl
  · obtain ⟨q1, q2⟩ := duo_legal hK .right (hc.trans h1) (hc.trans_le hr) (fun _ => h1) (by simp)
    have w2 := wall_word (K := K) (l := l) (r := r) .right
    obtain ⟨Δ, ξ, g1, g2⟩ := first_line' hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
    have m2 := line_law' hK q1 q2 w2 g1
    refine ⟨lineOf Δ ξ, m2.1, ?_, ?_, fun e => absurd e h1.ne', fun _ => ⟨Δ, ξ, rfl, g1⟩⟩
    · filter_upwards [g2] with ω a2 L R a3 a5
      exact (front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)).symm
    · filter_upwards [g2, F.front hK] with ω a2 ⟨L, R, a3, a4, a5⟩ p hp _
      have := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
      rw [ite_eq_left (a2.2.1 (by rw [this, a5]; exact hp))]
  · have hd := dead_right hK F (by rw [duo_rightLim]; nlinarith) (by rw [duo_leftLim]; nlinarith) fun x hx => (duo_jump hx).le
    refine ⟨fun _ => alongRay .right, aemeasurable_const, ?_, ?_, fun _ _ => rfl, fun e => absurd e (lt_irrefl _)⟩
    · filter_upwards [hd] with ω a6 L R a3 a5
      exact right_wall a3 (a5 ▸ a6.1)
    · filter_upwards [hd, F.front hK] with ω a4 ⟨L, R, a3, _, a5⟩ p hp hp0
      have h1 : p ∈ R.finiteTrace := a5 ▸ hp
      rw [right_wall a3 (a5 ▸ a4.1), ray_finite] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      rw [ite_eq_right fun h => hp0 (a4.2 _ h), Complex.ofReal_re,
        duo_right (lt_of_le_of_ne hx fun h => hp0 (by rw [← h, Complex.ofReal_zero]))]
      ring

/-- **The left walk of a frame.** -/
theorem left_side (hK : 4 < K) (hl : crit K ≤ l) (hr : crit K ≤ r) (F : N17_1Fin.Frame K (duo K l r) w P h X E) :
    ∃ L : Ω → Curve, AEMeasurable L P ∧
      (∀ᵐ ω ∂P, ∀ L' R' : Curve, Front L' R' ((X ω).path.map exchange) →
        L'.finiteTrace = boundaryWalkSet (dual K) (duo K l r) E .left ω → L' = L ω) ∧
      (∀ᵐ ω ∂P, ∀ p ∈ boundaryWalkSet (dual K) (duo K l r) E .left ω, p ≠ 0 →
        (open Classical in if p ∈ ordOf (dual K) (duo K l r) E .left ω then sleLambda K else (duo K l r).value p.re) =
          sleLambda K) ∧
      (r = crit K → ∀ ω, L ω = alongRay .left) ∧
      (crit K < r → ∃ (Γ : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞), L = lineOf Γ ζ ∧
        IsFlowLine (dual K) (duo K l r).value (duo K l r).changes 0 (ang .left) P h Γ ζ) := by
  have hc : -2 < crit K := by unfold crit; linarith
  have hlam := lam_pos (show 0 < K by linarith)
  rcases hr.lt_or_eq with h1 | rfl
  · obtain ⟨q1, q2⟩ := duo_legal hK .left (hc.trans_le hl) (hc.trans h1) (by simp) (fun _ => h1)
    have w2 := wall_word (K := K) (l := l) (r := r) .left
    obtain ⟨Δ, ξ, g1, g2⟩ := first_line' hK F .left (by rw [w2]; exact N7_1.legal_adj q1 q2)
    have m2 := line_law' hK q1 q2 w2 g1
    refine ⟨lineOf Δ ξ, m2.1, ?_, ?_, fun e => absurd e h1.ne', fun _ => ⟨Δ, ξ, rfl, g1⟩⟩
    · filter_upwards [g2] with ω a2 L R a3 a5
      exact (front_line a2.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a5 ▸ a2.2.2)).symm
    · filter_upwards [g2, F.front hK] with ω a2 ⟨L, R, a3, a5, _⟩ p hp _
      have := front_line a2.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a5 ▸ a2.2.2)
      rw [ite_eq_left (a2.2.1 (by rw [this, a5]; exact hp))]
  · have hd := dead_left hK F (by rw [duo_rightLim]; nlinarith) (by rw [duo_leftLim]; nlinarith) fun x hx => (duo_jump hx).ge
    refine ⟨fun _ => alongRay .left, aemeasurable_const, ?_, ?_, fun _ _ => rfl, fun e => absurd e (lt_irrefl _)⟩
    · filter_upwards [hd] with ω a6 L R a3 a5
      exact left_wall a3 (a5 ▸ a6.1)
    · filter_upwards [hd, F.front hK] with ω a4 ⟨L, R, a3, a5, _⟩ p hp hp0
      have h1 : p ∈ L.finiteTrace := a5 ▸ hp
      rw [left_wall a3 (a5 ▸ a4.1), ray_finite'] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      rw [ite_eq_right fun h => hp0 (a4.2 _ h), Complex.ofReal_re,
        duo_left (lt_of_le_of_ne hx fun h => hp0 (by rw [h, Complex.ofReal_zero]))]
      ring

/-- A counterflow line `X` of weights `(l; r)` with its walls `A` as seen from `∞`. -/
structure Seen (K l r : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Curve) (A : Ω → Curve × Curve) : Prop where
  law : HasLawOn P X (adjLaw K l r)
  meas : AEMeasurable A P
  chord : ∀ᵐ ω ∂P, halfChord (X ω)
  front : ∀ᵐ ω ∂P, Front (A ω).1 (A ω).2 ((X ω).map exchange)
  rayR : l = crit K → ∀ ω, (A ω).2 = alongRay .right
  rayL : r = crit K → ∀ ω, (A ω).1 = alongRay .left
  lawR : crit K < l → HasLawOn P (fun ω => (A ω).2) (adjLaw (dual K)
    (-(sleLambda K * (crit K + 1 - r) + ang .right * chiC (dual K)) / sleLambda (dual K) - 1)
    ((sleLambda K * (l - crit K - 1) + ang .right * chiC (dual K)) / sleLambda (dual K) - 1))
  lawL : crit K < r → HasLawOn P (fun ω => (A ω).1) (adjLaw (dual K)
    (-(sleLambda K * (crit K + 1 - r) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1)
    ((sleLambda K * (l - crit K - 1) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1))
  givenL : crit K < l → crit K < r → ∃ (Y : Type) (_ : MeasurableSpace Y) (G : Ω → Y),
    Conditional P (fun ω => (A ω).1) (fun ω => ((A ω).2, G ω)) fun c μ => HolderLaw (dual K) (.adjacent
      (-(sleLambda K * (crit K + 1 - r) + ang .right * chiC (dual K)) / sleLambda (dual K) - 1)
      ((sleLambda K * (l - crit K - 1) + ang .right * chiC (dual K)) / sleLambda (dual K) - 1)) .right
      ((ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) c (μ.map Prod.fst)
  givenR : crit K < l → crit K < r → ∃ (Y : Type) (_ : MeasurableSpace Y) (G : Ω → Y),
    Conditional P (fun ω => (A ω).2) (fun ω => ((A ω).1, G ω)) fun c μ => HolderLaw (dual K) (.adjacent
      (-(sleLambda K * (crit K + 1 - r) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1)
      ((sleLambda K * (l - crit K - 1) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1)) .left
      ((ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) c (μ.map Prod.fst)
  kernel : ∃ θ : Kernel (Curve × Curve) Curve, IsMarkovKernel θ ∧
      (P.map A ⊗ₘ θ).map Prod.snd = inChart exchange (adjLaw K l r) ∧
      (∀ᵐ a ∂P.map A, independentPieces (θ a) {C | C.gap a.1 a.2} (fun C => inChart C.chart (critical K))) ∧
      (∀ᵐ z ∂P.map A ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2) ∧ ∀ᵐ z ∂P.map A ⊗ₘ θ, Wal z.1.1 z.1.2 z.2

/-- **The frame with its walls.** -/
theorem exists_seen (hK : 4 < K) (hl : crit K ≤ l) (hr : crit K ≤ r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Curve) (A : Ω → Curve × Curve), Seen K l r P X A := by
  have hK0 : 0 < K := by linarith
  have hk := N19_1Cor.dual_flow hK
  have hc : -2 < crit K := by unfold crit; linarith
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨L, L1, L2, L3, L4, L5⟩ := left_side hK hl hr F
  obtain ⟨R, R1, R2, R3, R4, R5⟩ := right_side hK hl hr F
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  have w2 := wall_word (K := K) (l := l) (r := r) .right
  have hang : ang .right < ang .left := by simp [ang, Side.sign]; linarith [Real.pi_pos]
  have hw : ∀ᵐ ω ∂P, N17_3Fin.Walls K (duo K l r) X E (fun ω => (L ω, R ω)) ω := by
    filter_upwards [L2, R2, F.front hK] with ω a1 a2 ⟨L', R', a3, a4, a5⟩
    have e1 := a1 _ _ a3 a4
    have e2 := a2 _ _ a3 a5
    subst e1; subst e2
    exact ⟨⟨a3.order.1, a3.order.2.2.1⟩, ⟨a3.order.2.1, a3.order.2.2.2.1⟩, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, Shows K (duo K l r) E (crit K) (crit K) ω := by
    filter_upwards [L3, R3, hw] with ω a1 a2 a3
    have z1 : (0 : ℂ) ∈ (L ω).finiteTrace := by
      show pt 0 ∈ (L ω).trace
      rw [← a3.1.2.1]; exact N15_8Fin.start_mem _
    have z2 : (0 : ℂ) ∈ (R ω).finiteTrace := by
      show pt 0 ∈ (R ω).trace
      rw [← a3.2.1.2.1]; exact N15_8Fin.start_mem _
    refine ⟨fun p hp hn => ?_, fun p hp hn => ?_⟩
    · rw [a2 p hp (by rintro rfl; exact hn (a3.2.2.2.1 ▸ z1))]; ring
    · rw [a1 p hp (by rintro rfl; exact hn (a3.2.2.2.2 ▸ z2))]; ring
  refine ⟨Ω, _, ‹_›, P, ‹_›, fun ω => (X ω).path, fun ω => (L ω, R ω), ⟨F.meas, F.law⟩, L1.prodMk R1,
    F.live.mono fun ω hω => hω.halfChord, hw.mono fun ω h => h.2.2.1,
    R4, L4, fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    gap_pair hK hc hc (by linarith) F hv (L1.prodMk R1) hw⟩
  · obtain ⟨Δ, ξ, rfl, g1⟩ := R5 h1
    obtain ⟨q1, q2⟩ := duo_legal hK .right (hc.trans h1) (hc.trans_le hr) (fun _ => h1) (by simp)
    exact line_law' hK q1 q2 w2 g1
  · obtain ⟨Δ, ξ, rfl, g1⟩ := L5 h1
    obtain ⟨q1, q2⟩ := duo_legal hK .left (hc.trans_le hl) (hc.trans h1) (by simp) (fun _ => h1)
    exact line_law' hK q1 q2 w1 g1
  all_goals
    obtain ⟨Δ, ξ, rfl, g1⟩ := R5 h1
    obtain ⟨Γ, ζ, rfl, f1⟩ := L5 h2
    obtain ⟨p1, p2⟩ := duo_legal hK .left (hc.trans h1) (hc.trans h2) (by simp) fun _ => h2
    obtain ⟨q1, q2⟩ := duo_legal hK .right (hc.trans h1) (hc.trans h2) (fun _ => h1) (by simp)
    obtain ⟨hD, ⟨M, hM, hR⟩, ⟨N, hN, hS⟩⟩ := N27_4Fin.pair_law hk F.valid hang (by rw [w1]; exact N7_1.legal_adj p1 p2)
      (by rw [w2]; exact N7_1.legal_adj q1 q2) f1 g1
  · exact ⟨_, _, _, M, hM, hR.mono fun c h => by rw [← w2]; exact h.1⟩
  · exact ⟨_, _, _, N, hN, hS.mono fun c h => by rw [← w1]; exact h.1⟩

end MoT.S28C1
