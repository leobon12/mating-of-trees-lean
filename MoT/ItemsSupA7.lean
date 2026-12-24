import MoT.ItemsB

/-!
# Supplement to item 1.11, part 1: every way to fix the scale

Theorem 1.11 says "up to a rotation". This needs a rule which fixes the scale of the embedding. Here the rule is arbitrary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full

namespace Sup

/-- Division by the scale `s` (by 1 if `s = 0`). -/
def norml (γ : ℝ) (s : ℂ) (p : PlaneField × Contour) : PlaneField × Contour := similar γ (S16RA.nz s)⁻¹ p

theorem measurable_norml (γ : ℝ) : Measurable fun q : ℂ × (PlaneField × Contour) => norml γ q.1 q.2 := by
  refine Measurable.prodMk (f := fun q : ℂ × (PlaneField × Contour) => (norml γ q.1 q.2).1) (g := fun q => (norml γ q.1 q.2).2) ?_ ?_
  · have h : Measurable fun q : ℂ × (PlaneField × Contour) => (q.1, (q.2.1, (0 : C(ℝ, ℂ)))) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const)
    have := ((measurable_actC γ).comp h).fst
    have e : (fun q : ℂ × (PlaneField × Contour) => (norml γ q.1 q.2).1) = fun q => (actC γ q.1 (q.2.1, (0 : C(ℝ, ℂ)))).1 := by
      funext q; simp only [norml, similar, actC, inv_inv]; rfl
    exact e ▸ this
  · have hz : Measurable fun q : ℂ × (PlaneField × Contour) => (S16RA.nz q.1)⁻¹ := (S16RA.measurable_nz.comp measurable_fst).inv
    have hb : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
    have hc : Measurable fun q : ℂ × (PlaneField × Contour) => (q.2.2.η, decide (Continuous q.2.2.η)) := hb.comp (measurable_snd.comp measurable_snd)
    refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 fun t => hz.mul ((measurable_pi_apply t).comp hc.fst)) ?_)
    have e : (fun q : ℂ × (PlaneField × Contour) => decide (Continuous (norml γ q.1 q.2).2.η)) = fun q => decide (Continuous q.2.2.η) := by
      funext q
      refine decide_eq_decide.2 ⟨fun h => ?_, fun h => continuous_const.mul h⟩
      have h1 := (continuous_const (y := S16RA.nz q.1)).mul h
      refine h1.congr fun t => ?_
      show S16RA.nz q.1 * ((S16RA.nz q.1)⁻¹ * q.2.2.η t) = _
      rw [mul_inv_cancel_left₀ (S16RA.nz_ne _)]
    rw [show (fun q : ℂ × (PlaneField × Contour) => decide (Continuous ((norml γ q.1 q.2).2).η)) = _ from e]
    exact hc.snd

theorem eq_rotate (γ : ℝ) (S : PlaneField × Contour → ℝ) (p g : PlaneField × Contour) (a : ℂ) (ha : a ≠ 0) (e : p = similar γ a g)
    (h2 : ∀ b : ℂ, b ≠ 0 → S (similar γ b p) = ‖b‖) : ∃ θ : ℝ, p = similar γ (cis θ) (norml γ (S g : ℂ) g) := by
  have hi : g = similar γ a⁻¹ p := by
    rw [e, similar_similar γ (inv_ne_zero ha) ha, inv_mul_cancel₀ ha]
    refine Prod.ext ?_ ?_
    · have : similar γ 1 g = (chg γ ⊤ (mulChart (1 : ℂ)⁻¹) g.1, dilate 1 g.2) := rfl
      rw [this, inv_one, chg_one]
    · simp [similar, dilate]
  have hn : S g = ‖a‖⁻¹ := by
    have := h2 _ (inv_ne_zero ha)
    rw [← hi, norm_inv] at this; exact this
  have hna : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have hz : (S16RA.nz (S g : ℂ))⁻¹ = ((‖a‖ : ℝ) : ℂ) := by
    rw [hn, Complex.ofReal_inv, S16RA.nz_eq (inv_ne_zero hna), inv_inv]
  refine ⟨a.arg, ?_⟩
  rw [norml, hz, similar_similar γ (show cis a.arg ≠ 0 from Complex.exp_ne_zero _) hna,
    show cis a.arg * ((‖a‖ : ℝ) : ℂ) = a by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I a]
  exact e

theorem measurable_two {γ : ℝ} {X : Type} [MeasurableSpace X] {f : X → ℂ} {g : X → PlaneField × Contour} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z => norml γ (f z) (g z) := by
  have h := (measurable_norml γ).comp (hf.prodMk hg)
  exact h

end Sup

/-- **Theorem 1.11 for every way to fix the scale** (page 29 of the paper: "the pair `(L, R)` a.s. determines both `η'` and `h`
(up to a rigid rotation of the complex plane about the origin)").

*In Lean:* `S` is any rule which reads a scale from field and curve, a Borel function which is multiplied by `|a|` if field and curve are moved by
`z ↦ a z`. The embedding is the one in which this scale is `1`: this is the hypothesis `S (similar γ a (h, η)) = |a|` for all `a ≠ 0`. Examples
are the largest radius at which the circle average (with `Q log` of the radius added) is zero, or the outer conformal radius of `η([-1,1])`. Then
there is a Borel map `G`, chosen before the probability space, with `(h, η) = G(L, R)` up to a rotation, almost surely.

*Difference from the paper.* None; the paper has one rule in mind, see `item_1_11_lastZero`. -/
theorem item_1_11_any_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (S : PlaneField × Contour → ℝ) (hS : Measurable S) :
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        (∀ᵐ x ∂P, ∀ a : ℂ, a ≠ 0 → S (similar γ a (h x, η x)) = ‖a‖) →
        ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) := by
  obtain ⟨G, _, hG, _, H⟩ := (item_1_11 γ hγ).1
  have hm : Measurable fun z => ((S (G z) : ℝ) : ℂ) := Complex.measurable_ofReal.comp (hS.comp hG)
  refine ⟨fun z => Sup.norml γ ((S (G z) : ℝ) : ℂ) (G z), Sup.measurable_two hm hG, fun P h ξ hC => ?_⟩
  intro η hs
  filter_upwards [H P h ξ hC, hs] with x hx h2
  obtain ⟨a, ha, e⟩ := hx.1
  exact Sup.eq_rotate γ S _ _ a ha e h2

end MoT.Items
