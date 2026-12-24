import MoT.Pf.S02_C5
import MoT.Sk24tJoin

/-!
# Lemma 2.3 and Proposition 24.5 in the wording of the text

* `lemma_2_3_whitened`: Lemma 2.3 for the whitened path `B = AZ` (`lemma_2_3` has the observed process `Z`; the change is linear).
* `prop24_5_given_disk`: Proposition 24.5 "given the unmarked disk"; `prop24_5_total_length`: the length measure of the boundary has mass `l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Full

open MoT.Lev

/-! ## Lemma 2.3 -/

section Regen

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The hypotheses of Lemma 2.1 pass from the observed process `X` to every continuous linear image of it. -/
theorem isRegen_linear {E E' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E']
    [MeasurableSpace E'] [BorelSpace E'] [NormedSpace ℝ E] [NormedSpace ℝ E'] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) (A : E →L[ℝ] E') : IsRegen 𝓕 F (fun t ω => A (X t ω)) P := by
  let g : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E') := fun q => (q.1, fun t => A (q.2 t))
  have hg : Measurable g := measurable_fst.prodMk
    (measurable_pi_iff.2 fun t => A.continuous.measurable.comp ((measurable_pi_apply t).comp measurable_snd))
  refine ⟨h.null, h.closed, h.zero_mem, h.unbdd, h.dilation, h.observed, fun t => A.continuous.measurable.comp (h.adapted t), ?_, ?_, ?_⟩
  · filter_upwards [h.cadlag] with ω hω
    exact hω.continuous_comp A.continuous
  · filter_upwards [h.zero] with ω hω
    rw [hω, map_zero]
  · intro S hS hSF
    obtain ⟨h1, h2⟩ := h.restart S hS hSF
    have e : ∀ ω, (next (shiftSet (F ω) (S ω)), fun t => A (X (S ω + t) ω) - A (X (S ω) ω)) =
        g (next (shiftSet (F ω) (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) := fun ω => by simp [g]
    refine ⟨?_, fun G hG B hB => ?_⟩
    · simp only [e]; exact h1.comp hg
    · simp only [e]; exact h2 G hG (g ⁻¹' B) (hg hB)

/-- `whiten` as a continuous linear map. -/
def whitenL (σ ρ : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := whiten σ ρ
      map_add' := fun x y => by
        simp only [whiten, Prod.fst_add, Prod.snd_add]
        push_cast
        ring
      map_smul' := fun a x => by
        simp only [whiten, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        push_cast
        ring }

/-- **Lemma 2.3, first part, as in the text**: the ancestor-free set of `Z` satisfies the hypotheses of Lemma 2.1 with the
observed process `B = AZ`. -/
theorem lemma_2_3_whitened [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ)
    (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => ancFree (path Z ω)) (fun t ω => whiten σ ρ (Z t ω)) P :=
  isRegen_linear (Pf.S02_C5.lemma_2_3 hσ hρ hZ h𝓕) (whitenL σ ρ)

end Regen

/-! ## Proposition 24.5 -/

/-- **Proposition 24.5, "given the unmarked disk".** `G` is any observation of the disk of boundary length `l` which does not change
when the two marks move. The marks are two independent points from the normalized boundary length, given the unmarked disk. -/
theorem prop24_5_given_disk {γ : ℝ} (hγ : Zip.Range γ) {l : ℝ} (hl : 0 < l) (F G : Bead γ → ℝ≥0∞) (hF : Measurable F)
    (hG : Measurable G) (hfin : ∀ x, G x ≠ ⊤)
    (hinv : ∀ (h : HField) (a b : ℝ), G (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) = G (Bead.of γ h)) :
    ∫⁻ h, G (Bead.of γ h) * F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, G (Bead.of γ h) * ((ENNReal.ofReal l)⁻¹ ^ 2 *
        ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) ∂qLen γ h ∂qLen γ h) ∂diskAt γ 2 l := by
  refine (Sk24t.thm24_5 hγ hl (fun x => G x * F x) (hG.mul hF)).trans (lintegral_congr fun h => ?_)
  simp only [hinv, lintegral_const_mul' _ _ (hfin _)]
  ring

/-- The boundary length of the disk has total mass `l`, so `l⁻¹` in `prop24_5_given_disk` normalizes it. -/
theorem prop24_5_total_length {γ : ℝ} (hγ : Zip.Range γ) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskAt γ 2 l, qLen γ h univ = ENNReal.ofReal l := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_pos.2 two_pos).trans hγ.1, hγ.2⟩
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ'.1, hγ'.2]
  filter_upwards [(MoT.GEN.diskAt_spec hγ' (W := 2) (by linarith) (by nlinarith [hγ'.1]) hl).2, S24N9B.ae_evt hγ' hl] with h h1 h2
  rw [← h1, ← S24N9B.per_eq h2, ENNReal.ofReal_toReal h2.2.2.ne]

end MoT.Full
