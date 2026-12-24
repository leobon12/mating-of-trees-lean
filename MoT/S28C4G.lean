import MoT.S28C4F
import MoT.Sk28Def

/-!
# Piece 28.C4, part G: the lists of a wedge with a counterflow line (clause 2 of the theorem)

`LineOK`: what is used of one counterflow line `c` with the curves `f c` of its frame; `ae_line`: it holds almost surely, in every bead.
`lists`: the lists of the middle and of the exteriors exist, and the surfaces do not depend on them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S13C0 MoT.Anc MoT.Sk13

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

/-- The geometric facts on one counterflow line. -/
structure LineOK (γ ρ₁ ρ₂ : ℝ) (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (j : Side → Fin (n + 1)) (c : Curve) : Prop where
  shape : WallShape c
  mid : MoT.walls i (f c) = wall c
  good : ∀ a, GoodWalls (MoT.walls a (f c))
  side : ∀ s, 0 < sw γ ρ₁ ρ₂ s → MoT.walls (j s) (f c) = extWalls s fun _ => c
  zero : ∀ s, sw γ ρ₁ ρ₂ s = 0 → wall c s = rayCurve s

theorem ae_line (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) :
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, LineOK γ ρ₁ ρ₂ f i j c := by
  have h1 : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ a, GoodWalls (MoT.walls a (f c)) :=
    ae_of_ae_map Fr.meas.aemeasurable (by rw [Fr.law]; exact (S13C1.walls_geometry hγ v Fr.pos).mono fun _ h => h.1)
  have h2 : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, 0 < sw γ ρ₁ ρ₂ s → MoT.walls (j s) (f c) = extWalls s fun _ => c := by
    refine ae_all_iff.2 fun s => ?_
    by_cases h : 0 < sw γ ρ₁ ρ₂ s
    · exact (Fr.side s h).mono fun _ e _ => e
    · exact ae_of_all _ fun _ e => absurd e h
  have h3 : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, sw γ ρ₁ ρ₂ s = 0 → wall c s = rayCurve s := by
    refine ae_all_iff.2 fun s => ?_
    by_cases h : sw γ ρ₁ ρ₂ s = 0
    · exact (Fr.zero s h).mono fun _ e _ => e
    · exact ae_of_all _ fun _ e => absurd e h
  filter_upwards [(S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).1, Fr.walls, h1, h2, h3] with c a b d e g using ⟨a, b, d, e, g⟩

/-- The curves of the frame as a function of the family with one curve. -/
def fam (f : Curve → Fin n → Curve) (c : Fin 1 → Curve) : Fin n → Curve := f (c 0)

/-- All beads are good. -/
structure ChainOK (γ ρ₁ ρ₂ : ℝ) (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (j : Side → Fin (n + 1)) (r : RawChain (Dec hWin 1)) : Prop where
  reg : RegChain γ (forget r)
  line : ∀ k l g c, r k = some (l, g, c) → LineOK γ ρ₁ ρ₂ f i j (c 0)

theorem midW_sum (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    0 < sideW γ ρ₁ + midW γ + sideW γ ρ₂ := by
  have := midW_pos hγ; have := sideW_nonneg hγ.1 h₁; have := sideW_nonneg hγ.1 h₂; linarith

theorem prob_one (μ : Measure Curve) [IsProbabilityMeasure μ] : IsProbabilityMeasure (oneCurve μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_one1.aemeasurable).2 inferInstance

theorem ae_chain (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ChainOK γ ρ₁ ρ₂ f i j r := by
  have := prob_line hγ h₁ h₂
  have := prob_one (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)
  filter_upwards [ae_curves hγ h₁ h₂ (ae_line hγ h₁ h₂ Fr), ae_reg hγ (midW_sum hγ h₁ h₂) (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂))] with r a b
    using ⟨b, a⟩

variable {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} {r : RawChain (Dec hWin 1)}

theorem good_ext {c : Curve} (h : WallShape c) (s : Side) : GoodWalls (extWalls s fun _ => c) := by
  rw [ext_walls]
  exact goodWalls_chord (h.isWall s).2.1 (S13C1.outwards (wall_good h s)) _

namespace ChainOK

variable (H : ChainOK γ ρ₁ ρ₂ f i j r)

include H

theorem labelled : Labelled r := labelled_forget H.reg.labels

theorem shapes : ∀ k l g c, r k = some (l, g, c) → WallShape (c 0) ∧ GoodWalls (wall (c 0)) := fun k l g c hk =>
  ⟨(H.line k l g c hk).shape, (H.line k l g c hk).mid ▸ (H.line k l g c hk).good i⟩

/-- The lists of the middle are those of the sector `i` of the frame. -/
theorem of_mid (d : CutData) : d.Of γ half (MoT.walls i) (r.map (onCurves (fam f))) ↔ d.Of γ half midWalls r := by
  rw [of_map]
  exact of_iff (fun k l g c hk => (H.line k l g c hk).mid) d

theorem of_side {s : Side} (hs : 0 < sw γ ρ₁ ρ₂ s) (d : CutData) :
    d.Of γ half (MoT.walls (j s)) (r.map (onCurves (fam f))) ↔ d.Of γ half (extWalls s) r := by
  rw [of_map]
  refine of_iff (fun k l g c hk => ?_) d
  have h1 := (H.line k l g c hk).side s hs
  have h2 : (extWalls s fun _ : Fin 1 => c 0) = extWalls s c := by funext t; unfold extWalls; rfl
  exact h1.trans h2

theorem mid_eq : sector γ i (r.map (onCurves (fam f))) = between γ r := cut_eq_of H.of_mid

theorem side_eq {s : Side} (hs : 0 < sw γ ρ₁ ρ₂ s) : sector γ (j s) (r.map (onCurves (fam f))) = exterior γ s r := cut_eq_of (H.of_side hs)

theorem side_zero {s : Side} (hs : sw γ ρ₁ ρ₂ s = 0) : exterior γ s r = default :=
  exterior_of_ray fun k l g c hk => (H.line k l g c hk).zero s hs

theorem triple_eq (hn : ∀ s, 0 ≤ sw γ ρ₁ ρ₂ s) :
    triple γ ρ₁ ρ₂ i j (fun a => sector γ a (r.map (onCurves (fam f)))) = (exterior γ .left r, between γ r, exterior γ .right r) := by
  unfold triple
  have h : ∀ s, (if sw γ ρ₁ ρ₂ s = 0 then default else sector γ (j s) (r.map (onCurves (fam f)))) = exterior γ s r := fun s => by
    by_cases e : sw γ ρ₁ ρ₂ s = 0
    · rw [ite_eq_left e, H.side_zero e]
    · rw [ite_eq_right e, H.side_eq (lt_of_le_of_ne (hn s) (Ne.symm e))]
  rw [h, h]
  show (_, sector γ i _, _) = _
  rw [H.mid_eq]

theorem isMiddle_mid : IsMiddle γ half midWalls r (Sk28.mid γ r) := by
  obtain ⟨d, hd⟩ := (pieces_chain (γ := γ) (A := midWalls) isOpen_half (V := hWin) Subset.rfl H.labelled fun k l g c hk => (H.shapes k l g c hk).2).1
  have h := middle_exists (fun k l g c hk => (H.shapes k l g c hk).1) hd
  unfold Sk28.mid middle
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **Clause 2.** -/
theorem lists : (∃ m, IsMiddle γ half midWalls r m) ∧ between γ r = plainBeads γ (forget (Sk28.mid γ r)) ∧
    ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧ ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out := by
  have h1 := H.isMiddle_mid
  refine ⟨⟨_, h1⟩, ?_, fun s => ?_⟩
  · obtain ⟨d, hd, e, -⟩ := h1
    rw [e]
    exact (pieces_chain (γ := γ) (A := midWalls) isOpen_half (V := hWin) Subset.rfl H.labelled fun k l g c hk => (H.shapes k l g c hk).2).2.2 d hd
  · have h2 := pieces_chain (γ := γ) (A := extWalls s) isOpen_half (V := hWin) Subset.rfl H.labelled fun k l g c hk => by
      have h3 := good_ext (H.shapes k l g c hk).1 s
      have h4 : (extWalls s fun _ : Fin 1 => c 0) = extWalls s c := by funext t; unfold extWalls; rfl
      rwa [h4] at h3
    exact ⟨h2.1, h2.2.2⟩

end ChainOK

end MoT.S28C4
