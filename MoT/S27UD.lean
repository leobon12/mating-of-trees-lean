import MoT.JNHF
import MoT.S27UB
import MoT.S27UC

/-!
# 27.U3: the two forests determine wedge and chord (`41-unforest` 39-55, 184-195)

`A` = the two forests, `B` = the timed fillings of their disks, `C` = the chain of the half with its chords.
1. `C` is a Borel function of `(A,B)`: the path by 27.U2, the half by 23.T10, the chords by 25.Fl2 (`chain_of_pair`).
2. `A` is a Borel function of `C` (`forests_read`, part B; this is 27.G4, line 48 of the text). It is needed: 27.U3a compares integrals over events
   of `C` only, and gives the independence of `B` and `C` given `A` only together with it.
3. By 27.U3a and `factor` (part A) the record of `C` (5.M5b, a point of a standard Borel space) is a Borel function of `A`.
Steps 2 and 3 are done for the constant `κ₀` of 27.C4; another constant only changes the clock of the forests (`halfPair_slow`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27

variable {γ : ℝ}

/-- The increments of a path from the time zero on, as a function on the line: the argument of 23.T10. -/
def ext (z : ℝ≥0 → ℝ × ℝ) (u : ℝ) : ℝ × ℝ := if 0 ≤ u then z u.toNNReal - z 0 else 0

theorem measurable_ext : Measurable ext := measurable_pi_iff.2 fun u => by
  unfold ext
  by_cases h : 0 ≤ u
  · simp only [h, ite_true]; exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  · simp only [h, ite_false]; exact measurable_const

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **Step 1**: forests and fillings determine the half with its chords. -/
theorem chain_of_pair (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ D : (Forest γ .left × Forest γ .right) × Measure (ℝ≥0 × TDisk) → Chain (DBead γ 1), Measurable D ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η 0 .right r →
          beads γ (Sk25.chorded r) = D (halfPair γ κ (h x) η (path ℓ x), fillings γ κ (h x) η (path ℓ x)) := by
  obtain ⟨Ψ, hΨ, h1⟩ := MoT.S27UB.n27_U2 hγ hS hκ
  obtain ⟨E, hE, h2⟩ := MoT.JNH.T10_half_decoder γ (range_pos hγ)
  obtain ⟨R, hR, -, -, h3⟩ := MoT.S25BRB.n25_Fl2_read hγ
  refine ⟨fun q => R (E .right (ext (Ψ q))), hR.comp ((hE _).comp (measurable_ext.comp hΨ)), ?_⟩
  filter_upwards [h1, h2 P h ξ hS.coupled 0 .right, h3 P h ξ hS.coupled 0] with x k1 k2 k3
  intro η r hr
  show _ = R (E .right (ext (Ψ (halfPair γ κ (h x) η (path ℓ x), fillings γ κ (h x) η (path ℓ x)))))
  rw [k1, ← k3 r hr, k2 r hr]
  congr 2
  funext u
  unfold ext futPath
  split_ifs with hu
  · simp [Side.sign, Real.coe_toNNReal u hu]
  · rfl

end Sample

/-- **27.U3, the forests determine wedge and chord** (`41-unforest` 184-195). -/
theorem n27_U3 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ),
    ∃ R : Forest γ .left × Forest γ .right → Chain (DBead γ 1), Measurable R ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η 0 .right r → R (halfPair γ κ (h x) η (path ℓ x)) = beads γ (Sk25.chorded r) := by
  intro γ hγ Ω _ P h ξ σ ℓ hS κ hκ
  have := hS.coupled.prob
  obtain ⟨κ₀, hκ₀, G, hG, h1⟩ := forests_read hγ
  obtain ⟨r, hr, hl⟩ := exists_half hγ hS.coupled
  have hAG := h1 hS r hr hl
  obtain ⟨D, hD, h2⟩ := chain_of_pair hγ hS hκ₀
  set C : Ω → Chain (DBead γ 1) := fun x => beads γ (Sk25.chorded (r x)) with hC
  -- all lists of the half have the same chain
  have hCr : ∀ᵐ x ∂P, ∀ r', IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right r' → C x = beads γ (Sk25.chorded r') := by
    filter_upwards [hr, h2] with x k1 k2 r' hr'
    exact (k2 _ k1).trans (k2 _ hr').symm
  obtain ⟨hA, hB, hk⟩ := MoT.S27UC.n27_U3a hγ hS hκ₀ hl.1 hCr
  have hCD : ∀ᵐ x ∂P, C x = D (halfPair γ κ₀ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x),
      fillings γ κ₀ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) := by
    filter_upwards [hr, h2] with x k1 k2 using k2 _ k1
  -- the record of the chain
  have := S16RA.std_rawDec 1
  have : Nonempty (RawChain (Dec hWin 1)) := ⟨fun _ => none⟩
  obtain ⟨J, hJ, h3⟩ := S05M5.record_borel (range_pos hγ) (midW_pos (range_pos hγ)) (oneCurve (inwardCrit γ))
  obtain ⟨R, hR, h4⟩ := factor hA hB hl.1 hG hAG hD hCD hJ hk
  have h5 : ∀ᵐ x ∂P, beads γ (J (C x)) = C x := (Zip.HasLawOn.ae hl h3).mono fun x hx => hx.1
  -- the constant `κ`
  refine ⟨fun q => beads γ (R (Prod.map (resc (mulIso (div_pos hκ₀ hκ))) (resc (mulIso (div_pos hκ₀ hκ))) q)),
    (measurable_beads γ 1).comp (hR.comp ((measurable_resc _).prodMap (measurable_resc _))), ?_⟩
  filter_upwards [h4, h5, hCr] with x k1 k2 k3
  intro η r' hr'
  show beads γ (R (Prod.map _ _ (halfPair γ κ (h x) η (path ℓ x)))) = _
  rw [← halfPair_slow hκ hκ₀, k1, k2, k3 r' hr']

end MoT.S27UD
