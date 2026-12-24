import MoT.S28C1J
import MoT.S28C1I

/-!
# Piece 28.C1: the counterflow line given its walls, and the weights

`Seen.between`: given both walls, the pieces between them are independent critical chords. `weights`: the forces of the library in the
weights `W₁`, `W₂`, `w` of the text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S28C1

open IGBlueprint IGBlueprint.Lib MoT.For InteractingSLE
open IGBlueprint.Lib.N17_1Fin (Front)
open IGBlueprint.Lib.N17_3Fin (ang)
open QuantumZipper (chiC)

variable {K l r : ℝ} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Curve} {A : Ω → Curve × Curve}

theorem crit_chord (hK : 4 < K) : ∀ᵐ c ∂critical K, halfChord c := by
  have hc : -2 < crit K := by unfold crit; linarith
  obtain ⟨Ω, _, _, P, _, X, A, S⟩ := exists_seen hK (le_refl (crit K)) (le_refl (crit K))
  exact (S.shape hK hc hc).mono fun c h => h.2.2.1

/-- **The line given its walls.** -/
theorem Seen.between (S : Seen K l r P X A) (hK : 4 < K) (hl : -2 < l) (hr : -2 < r) :
    Conditional (adjLaw K l r) bothWalls id (CriticalBetween K) := by
  obtain ⟨θ, hθ, e1, h2, -, h4⟩ := S.kernel
  have hm : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff S.meas).2 inferInstance
  set J := P.map A ⊗ₘ θ with hJ
  have hG : Measurable fun z : (Curve × Curve) × Curve => ex z.2 := measurable_ex.comp measurable_snd
  have hs : J.map (fun z => ex z.2) = adjLaw K l r := by
    have e2 : J.map (fun z => ex z.2) = (J.map Prod.snd).map ex := (Measure.map_map measurable_ex measurable_snd).symm
    rw [e2, e1, inChart]
    show ((adjLaw K l r).map ex).map ex = _
    rw [Measure.map_map measurable_ex measurable_ex, show ex ∘ ex = id from funext ex_ex, Measure.map_id]
  have hz : ∀ᵐ z ∂J, Front z.1.1 z.1.2 ((ex z.2).map exchange) ∧ NoSimplePiece (ex z.2) ∧ halfChord (ex z.2) := by
    have h5 := ae_of_ae_map hG.aemeasurable (hs.symm ▸ S.shape hK hl hr)
    filter_upwards [h5, h4] with z ⟨⟨L, R, a1⟩, a2, a3, _⟩ a4
    refine ⟨?_, a2, a3⟩
    have e : (ex z.2).map exchange = z.2 := ex_ex z.2
    have a5 := N19_4Fin.wal_of a1
    rw [e] at a5
    obtain ⟨b1, b2⟩ := N19_4Fin.wal_unique a5 a4
    rw [← b1, ← b2]; exact a1
  have hg := N17_1Fin.given_fine (m := P.map A) θ hG measurable_swap measurable_swap (Eventually.of_forall swap_swap)
  have hj : (adjLaw K l r).map (fun c => (bothWalls c, id c)) = J.map fun z => (swap z.1.1 z.1.2, ex z.2) := by
    have hw := S.meas_walls
    rw [← hs] at hw ⊢
    rw [AEMeasurable.map_map_of_aemeasurable (hw.prodMk aemeasurable_id) hG.aemeasurable]
    refine Measure.map_congr (hz.mono fun z h => ?_)
    show (bothWalls (ex z.2), ex z.2) = _
    rw [walls_eq h.1]
  refine ⟨_, N17_1Fin.given_of_joint hg S.meas_walls aemeasurable_id hj, ?_⟩
  have hx : (adjLaw K l r).map bothWalls = (P.map A).map fun a => swap a.1 a.2 := by
    rw [S.map_eq S.meas_walls S.walls, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable S.meas]; rfl
  rw [hx]
  refine AeFactor.ae_map_of_ae measurable_swap ?_
  filter_upwards [h2, Measure.ae_ae_of_ae_compProd hz] with a b1 b2
  rw [swap_swap]
  exact critical_between hK (crit_chord hK) b1 (AeFactor.ae_map_of_ae measurable_ex b2)

/-! ### The weights -/

variable {γ : ℝ}

theorem dual_two (hγ : 0 < γ) : dual (dual (γ ^ 2)) = γ ^ 2 := by unfold dual; field_simp

theorem four_lt (hγ : γ ∈ Ioo (0 : ℝ) 2) : 4 < dual (γ ^ 2) := by
  have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have h1 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  unfold dual
  rw [lt_div_iff₀ h0]; linarith

/-- The four forces and the force between the two lines. -/
theorem weights (hγ : γ ∈ Ioo (0 : ℝ) 2) : let K := dual (γ ^ 2)
    (∀ r, -(sleLambda K * (crit K + 1 - r) + ang .right * chiC (γ ^ 2)) / sleLambda (γ ^ 2) - 1 = sideW γ r + midW γ - 2) ∧
    (∀ l, (sleLambda K * (l - crit K - 1) + ang .right * chiC (γ ^ 2)) / sleLambda (γ ^ 2) - 1 = sideW γ l - 2) ∧
    (∀ r, -(sleLambda K * (crit K + 1 - r) + ang .left * chiC (γ ^ 2)) / sleLambda (γ ^ 2) - 1 = sideW γ r - 2) ∧
    (∀ l, (sleLambda K * (l - crit K - 1) + ang .left * chiC (γ ^ 2)) / sleLambda (γ ^ 2) - 1 = sideW γ l + midW γ - 2) ∧
    (ang .left - ang .right) * chi (γ ^ 2) / lam (γ ^ 2) - 2 = midW γ - 2 := by
  intro K
  have hK0 : 0 < K := by linarith [four_lt hγ]
  have h0 : γ ≠ 0 := hγ.1.ne'
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have e1 := N17_1Fin.lam_eq hK0
  have e2 := N17_1Fin.chi_eq hK0
  rw [dual_two hγ.1] at e1 e2
  have hl : 0 < sleLambda (γ ^ 2) := N17_1Fin.lam_pos hk0
  have hcr : crit K = 8 / γ ^ 2 - 4 := by simp only [K, crit, dual]; field_simp; ring
  have aR : ang .right * chiC (γ ^ 2) = -((1 - γ ^ 2 / 4) * sleLambda (γ ^ 2)) := by
    have : ang .right * chiC (γ ^ 2) = -(Real.pi * chiC (γ ^ 2)) / 2 := by simp [ang, Side.sign]; ring
    rw [this, e2]; ring
  have aL : ang .left * chiC (γ ^ 2) = (1 - γ ^ 2 / 4) * sleLambda (γ ^ 2) := by
    have : ang .left * chiC (γ ^ 2) = (Real.pi * chiC (γ ^ 2)) / 2 := by simp [ang, Side.sign]; ring
    rw [this, e2]; ring
  have hl' := hl.ne'
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · rw [aR, e1, hcr]; unfold sideW midW; field_simp; ring
  · rw [aR, e1, hcr]; unfold sideW; field_simp; ring
  · rw [aL, e1, hcr]; unfold sideW; field_simp; ring
  · rw [aL, e1, hcr]; unfold sideW midW; field_simp; ring
  · show (ang .left - ang .right) * chiC (γ ^ 2) / sleLambda (γ ^ 2) - 2 = _
    rw [sub_mul, aL, aR]; unfold midW; field_simp; ring

end MoT.S28C1
