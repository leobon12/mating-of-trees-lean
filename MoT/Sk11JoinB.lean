import MoT.S11M2H

/-!
# Join of Section 11, part B: 11.2 from the pieces

The pairing of the two sides of the slit is read from `SlitGeom`, the equal lengths from `S11M2.equal_slit'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc

variable {a : Stage} {y : ℝ}

theorem SlitGeom.inj (h : SlitGeom a y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : etaLine a s = etaLine a t) : s = t :=
  h.chord.2.2.1 hs ht e

theorem SlitGeom.start (h : SlitGeom a y) : etaLine a 0 = 0 := h.chord.1

/-- A real boundary value: none of the points of the chord after its start. -/
theorem SlitGeom.real_ne (h : SlitGeom a y) {t v : ℝ} (ht : 0 ≤ t) (hv : v ≠ 0) : etaLine a t ≠ (v : ℂ) := by
  intro e
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.start] at e; exact hv (by exact_mod_cast e.symm)
  · have h1 : 0 < (etaLine a t).im := h.chord.2.2.2.1 t ht
    rw [e] at h1; simp at h1

/-- The roots of the boundary value: exactly the two accesses. -/
theorem SlitGeom.roots (h : SlitGeom a y) (x : ℝ) : bdry (slitMap a) x = 0 ↔ x = -1 ∨ x = y := by
  obtain ⟨τ, hτc, hτm, hτ1, hτ0, hτ⟩ := h.left
  obtain ⟨ρ, hρc, hρm, hρ0, hρy, hρ⟩ := h.right
  obtain ⟨g, hgm, hg, hge⟩ := h.outerL
  obtain ⟨g', hgm', hg', hge'⟩ := h.outerR
  have hy := h.y_pos
  have l1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have r1 : y ∈ Icc (0 : ℝ) y := ⟨hy.le, le_rfl⟩
  constructor
  · intro e
    rcases lt_or_ge x (-1) with h1 | h1
    · have h2 : g x ∈ Iio (0 : ℝ) := hg ▸ mem_image_of_mem g h1
      rw [hge x h1] at e
      exact absurd (by exact_mod_cast e) (ne_of_lt h2)
    rcases le_or_gt x 0 with h2 | h2
    · left
      have hx : x ∈ Icc (-1 : ℝ) 0 := ⟨h1, h2⟩
      have h3 : 0 ≤ τ x := hτ1 ▸ hτm.monotoneOn l1 hx h1
      rw [hτ x hx, ← h.start] at e
      exact hτm.injOn hx l1 ((h.inj h3 le_rfl e).trans hτ1.symm)
    rcases le_or_gt x y with h3 | h3
    · right
      have hx : x ∈ Icc (0 : ℝ) y := ⟨h2.le, h3⟩
      have h4 : 0 ≤ ρ x := hρy ▸ hρm.antitoneOn hx r1 h3
      rw [hρ x hx, ← h.start] at e
      exact hρm.injOn hx r1 ((h.inj h4 le_rfl e).trans hρy.symm)
    · have h4 : g' x ∈ Ioi (0 : ℝ) := hg' ▸ mem_image_of_mem g' h3
      rw [hge' x h3] at e
      exact absurd (by exact_mod_cast e) (ne_of_gt h4)
  · rintro (rfl | rfl)
    · rw [hτ _ l1, hτ1, h.start]
    · rw [hρ _ r1, hρy, h.start]

/-- Each point of `[-1,0]` has exactly one partner in `[0,y]`, and conversely. -/
theorem SlitGeom.pairing (h : SlitGeom a y) :
    (∀ x' ∈ Icc (-1 : ℝ) 0, ∃! y', y' ∈ Icc 0 y ∧ bdry (slitMap a) x' = bdry (slitMap a) y') ∧
    ∀ y' ∈ Icc (0 : ℝ) y, ∃! x', x' ∈ Icc (-1 : ℝ) 0 ∧ bdry (slitMap a) x' = bdry (slitMap a) y' := by
  obtain ⟨τ, hτc, hτm, hτ1, hτ0, hτ⟩ := h.left
  obtain ⟨ρ, hρc, hρm, hρ0, hρy, hρ⟩ := h.right
  have hy := h.y_pos
  have l1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have l0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have r1 : y ∈ Icc (0 : ℝ) y := ⟨hy.le, le_rfl⟩
  have r0 : (0 : ℝ) ∈ Icc (0 : ℝ) y := ⟨le_rfl, hy.le⟩
  have mτ : ∀ x ∈ Icc (-1 : ℝ) 0, τ x ∈ Icc (0 : ℝ) (lastVisit a) := fun x hx =>
    ⟨hτ1 ▸ hτm.monotoneOn l1 hx hx.1, hτ0 ▸ hτm.monotoneOn hx l0 hx.2⟩
  have mρ : ∀ x ∈ Icc (0 : ℝ) y, ρ x ∈ Icc (0 : ℝ) (lastVisit a) := fun x hx =>
    ⟨hρy ▸ hρm.antitoneOn hx r1 hx.2, hρ0 ▸ hρm.antitoneOn r0 hx hx.1⟩
  constructor
  · intro x hx
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Icc (0 : ℝ) y, ρ z = τ x :=
      intermediate_value_Icc' hy.le hρc (show τ x ∈ Icc (ρ y) (ρ 0) by rw [hρy, hρ0]; exact mτ x hx)
    refine ⟨z, ⟨hz, by rw [hτ x hx, hρ z hz, hzx]⟩, ?_⟩
    rintro z' ⟨hz', e⟩
    rw [hτ x hx, hρ z' hz'] at e
    exact hρm.injOn hz' hz ((h.inj (mτ x hx).1 (mρ z' hz').1 e).symm.trans hzx.symm)
  · intro x hx
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Icc (-1 : ℝ) 0, τ z = ρ x :=
      intermediate_value_Icc (by norm_num) hτc (show ρ x ∈ Icc (τ (-1)) (τ 0) by rw [hτ1, hτ0]; exact mρ x hx)
    refine ⟨z, ⟨hz, by rw [hτ z hz, hρ x hx, hzx]⟩, ?_⟩
    rintro z' ⟨hz', e⟩
    rw [hτ z' hz', hρ x hx] at e
    exact hτm.injOn hz' hz ((h.inj (mτ z' hz').1 (mρ x hx).1 e).trans hzx.symm)

theorem join_11_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ) :
    ∀ᵐ ω ∂P,
      (∀ x : ℝ, Tendsto (slitMap (S ω)) (𝓝[H] (x : ℂ)) (𝓝 (bdry (slitMap (S ω)) x))) ∧
      QuantumZipper.IsVagueLimitOnR {-1, 0}ᶜ (lenSeq γ (fieldS γ w σ (S ω) (G ω)))
        (qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω))) ∧
      diffuseSupport {-1, 0}ᶜ (qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω))) ∧
      ∃ y : ℝ, 0 < y ∧ (∀ x : ℝ, bdry (slitMap (S ω)) x = 0 ↔ x = -1 ∨ x = y) ∧
        (∀ x' ∈ Icc (-1 : ℝ) 0, ∃! y', y' ∈ Icc 0 y ∧
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y') ∧
        (∀ y' ∈ Icc (0 : ℝ) y, ∃! x', x' ∈ Icc (-1 : ℝ) 0 ∧
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y') ∧
        ∀ x' ∈ Icc (-1 : ℝ) 0, ∀ y' ∈ Icc (0 : ℝ) y,
          bdry (slitMap (S ω)) x' = bdry (slitMap (S ω)) y' →
            qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc x' 0) =
              qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc 0 y') ∧
            qLenOn γ {-1, 0}ᶜ (fieldS γ w σ (S ω) (G ω)) (Icc x' 0) < ⊤ := by
  have h2 := MoT.S11S2.slit_geometry hγ hw
  rw [← hS.chord.2] at h2
  filter_upwards [ae_of_ae_map hS.chord.1 h2, MoT.S11S4.slit_len hγ hw hS, MoT.S11M2.equal_slit' hγ hw hS] with ω ⟨y, hg⟩ hl hm
  exact ⟨hg.lim, hl.limH, hl.diffH, y, hg.y_pos, hg.roots, hg.pairing.1, hg.pairing.2,
    fun x hx x' hx' e => ⟨hm x hx x' hx'.1 e, hl.finH _ _⟩⟩

end MoT.Sk11
