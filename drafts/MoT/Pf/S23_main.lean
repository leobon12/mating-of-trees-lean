import MoT.Pf.S23_T11
import MoT.SrfGroup

/-!
# Theorem 23.3 from 23.T9 and 23.T10

A **reduction**. It rests on three statements, taken as hypotheses:

* 23.T9, part (i) (`MoT.Pf.S23_T11.T9`): curve and field, turned by the argument of `η(1)`, are a Borel function of `Z`;
* 23.T9, part (ii) (`T9cap`): the same after the dilation which gives `η[-1,1]` capacity one;
* 23.T10 (`T10`): each intrinsic half is a Borel function of its own increments, one function for each side.

Each of the three clauses of `MoT.Sfc.thm23_3` comes from one of them, so no clause is left without a piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open IGBlueprint

namespace MoT.Pf.S23_main

open MoT.Sfc

/-- 23.T9, part (ii). -/
def T9cap : Prop :=
  ∀ (γ : ℝ) (_ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r : ℝ, HasCap ((η x).interval (-1) 1) r ∧
          similar γ (((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ))) (h x, η x) =
            Φ (Z x)

/-- 23.T10. -/
def T10 : Prop :=
  ∀ (γ : ℝ) (_ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0)

private theorem similar_similar (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (p : PlaneField × Contour) :
    similar γ a (similar γ b p) = similar γ (b * a) p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (mulChart a⁻¹) (chg γ ⊤ (mulChart b⁻¹) p.1) = chg γ ⊤ (mulChart (b * a)⁻¹) p.1
    rw [chg_comp γ (conf_mul_plane (inv_ne_zero hb)) (conf_mul_plane (inv_ne_zero ha))]
    congr 1
    funext z
    show b⁻¹ * (a⁻¹ * z) = (b * a)⁻¹ * z
    rw [mul_inv, mul_assoc]
  · show dilate a (dilate b p.2) = dilate (b * a) p.2
    simp [dilate, mul_assoc, mul_comm]

private theorem similar_one (γ : ℝ) (p : PlaneField × Contour) : similar γ 1 p = p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (fun z => (1 : ℂ)⁻¹ * z) p.1 = p.1
    have : (fun z : ℂ => (1 : ℂ)⁻¹ * z) = id := by funext z; simp
    rw [this, chg_id]
  · show dilate 1 p.2 = p.2
    simp [dilate]

/-- A turn which is known is undone by a rotation. -/
private theorem undo (γ : ℝ) {v : ℂ} (hv : v ≠ 0) {p q : PlaneField × Contour}
    (h : similar γ ((starRingEnd ℂ) v / (‖v‖ : ℂ)) p = q) : ∃ θ : ℝ, p = similar γ (cis θ) q := by
  set u : ℂ := (starRingEnd ℂ) v / (‖v‖ : ℂ) with hu
  have hn : ‖u‖ = 1 := by
    rw [hu, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hc : cis u⁻¹.arg = u⁻¹ := by
    have := Complex.norm_mul_exp_arg_mul_I u⁻¹
    rw [norm_inv, hn, inv_one, Complex.ofReal_one, one_mul] at this
    simpa [cis] using this
  refine ⟨u⁻¹.arg, ?_⟩
  rw [hc, ← h, similar_similar γ (inv_ne_zero h0) h0, mul_inv_cancel₀ h0, similar_one]

/-- **Theorem 23.3** from 23.T9 and 23.T10. -/
theorem thm23_3_of (h9 : MoT.Pf.S23_T11.T9) (h9c : T9cap) (h10 : T10) {Ω : Type} [MeasurableSpace Ω]
    (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ r, HasCap ((η x).interval (-1) 1) r ∧
        ∃ θ : ℝ, similar γ ((r⁻¹ : ℝ) : ℂ) (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
        beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  intro η Z
  obtain ⟨Φ, hΦ, H⟩ := h9 γ hγ
  refine ⟨⟨Φ, hΦ, (H P h ξ hC).mono fun x hx => undo γ hx.1 hx.2⟩, ?_, fun a e => ?_⟩
  · obtain ⟨Ψ, hΨ, H'⟩ := h9c γ hγ
    refine ⟨Ψ, hΨ, ?_⟩
    filter_upwards [H P h ξ hC, H' P h ξ hC] with x hx hx'
    obtain ⟨r, hr, e⟩ := hx'
    refine ⟨r, hr, undo γ hx.1 ?_⟩
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hr.1).ne'
    have h0 : (starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ) ≠ 0 :=
      div_ne_zero ((map_ne_zero _).2 hx.1) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.1))
    rw [similar_similar γ h0 hr0]
    exact e
  · obtain ⟨G, hG, H'⟩ := h10 γ hγ
    exact ⟨G e, hG e, H' P h ξ hC a e⟩

end MoT.Pf.S23_main
