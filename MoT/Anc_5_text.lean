import MoT.S03A11
import MoT.Sk06JoinA

/-!
# Section 5, "Marked charts and observation" (`07-charts.tex`; to M5)

The text has no numbered statements. Already proved elsewhere and not repeated: the joint measurability of components, Riemann maps, inverses and boundary
values (M2, `S05M2.lean`); one Borel rule for all charts at once (A11, `S03A11.all_charts`). M1 is `anc_5_text_observation`, proved from `S03A11`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **The spaces are standard Borel**: "It suffices to work with the following concrete spaces": fields on a fixed domain, and curves up to
parametrization. Needed to use M1 and A11 with fields and curves. -/
theorem anc_5_text_spaces : (∀ U : Window, StandardBorelSpace (Fld U)) ∧ StandardBorelSpace Curve :=
  MoT.Sk06.spaces

/-- **Observation** (M1): if two draws of `Y`, independent given `X`, agree almost surely, then `Y = f(X)` with `f` Borel, and `f` inverts every Borel `g` with
`X = g(Y)`. -/
theorem anc_5_text_observation {Ω E F : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    {X : Ω → E} {Y : Ω → F} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hdiag : ∀ᵐ p ∂((P.map X) ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Y X P)), p.2.1 = p.2.2) :
    ∃ f : E → F, Measurable f ∧ (∀ᵐ ω ∂P, Y ω = f (X ω)) ∧
      ∀ g : F → E, Measurable g → (∀ᵐ ω ∂P, X ω = g (Y ω)) →
        (∀ᵐ y ∂(P.map Y), f (g y) = y) ∧ (∀ᵐ x ∂(P.map X), g (f x) = x) :=
  S03A11.determination P hX hY hdiag

/-- **Common one-sided arc** (M3): "If two domains agree on one side of an open simple boundary arc, with the indicated same access on that side, the
transition between flat charts extends analytically and with nonzero derivative on the corresponding interval", and "identifies the ordinary
lengths there". `W` is the common part, `k₁, k₂` fields on the two domains which agree on `W`; the rule of the length is asked for the second chart
(it holds almost surely by 3.1 under a local free edge law). -/
theorem anc_5_text_arc {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : HalfNbhd F₁ W I₁) (hI₂ : HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) :
    (∃ T : ℂ → ℂ, ∀ x ∈ I₁, AnalyticAt ℂ T x ∧ T x = g x ∧ (∃ d : ℝ, 0 < d ∧ deriv T x = d) ∧
      ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F₂ (T z) = F₁ z) ∧
    ∀ (k₁ : Fld D₁) (k₂ : Fld D₂), restrictField W k₁ = restrictField W k₂ → EdgeRule γ hWin I₂ (chg γ hWin F₂ k₂) →
      QuantumZipper.IsVagueLimitOnR I₁ (lenSeq γ (chg γ hWin F₁ k₁)) (qLenOn γ I₁ (chg γ hWin F₁ k₁)) ∧
      ∀ B ⊆ I₁, MeasurableSet B → qLenOn γ I₁ (chg γ hWin F₁ k₁) B = qLenOn γ I₂ (chg γ hWin F₂ k₂) (g '' B) :=
  MoT.Sk06.arc hγ hW₁ hW₂ hF₁ hF₂ hI₁ hI₂ hg ht

/-- **A criterion for the hypotheses of the last statement**: the common part contains a Jordan domain `Ω`, and the physical arc `J = c(A)` of its boundary
belongs to neither domain ("first restrict to a smaller Jordan neighborhood on that side by crosscuts"). The boundedness of the two preimages says
that the point `∞` of the charts is not on the arc. Then `J` is seen from the two charts as two open intervals, on which the charts are
continuous and injective. -/
theorem anc_5_text_jordan {D₁ D₂ Ω : Window} (hΩ₁ : Ω ≤ D₁) (hΩ₂ : Ω ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {c : Circle → ℂ} (hc : IsJordan Ω c) {A : Set Circle} (hA : IsOpen A) (hA' : IsConnected A)
    (hJ₁ : Disjoint (c '' A) (points D₁)) (hJ₂ : Disjoint (c '' A) (points D₂))
    (hb₁ : Bornology.IsBounded (points hWin ∩ F₁ ⁻¹' points Ω)) (hb₂ : Bornology.IsBounded (points hWin ∩ F₂ ⁻¹' points Ω)) :
    ∃ (I₁ I₂ : Set ℝ) (p₁ p₂ : ℝ → ℂ) (g : ℝ → ℝ), I₁.OrdConnected ∧ I₂.OrdConnected ∧ HalfNbhd F₁ Ω I₁ ∧ HalfNbhd F₂ Ω I₂ ∧
      (BijOn p₁ I₁ (c '' A) ∧ ContinuousOn p₁ I₁ ∧ ∀ x ∈ I₁, Tendsto F₁ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₁ x))) ∧
      (BijOn p₂ I₂ (c '' A) ∧ ContinuousOn p₂ I₂ ∧ ∀ x ∈ I₂, Tendsto F₂ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₂ x))) ∧
      BijOn g I₁ I₂ ∧ (∀ x ∈ I₁, p₂ (g x) = p₁ x) ∧
      ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)) :=
  MoT.Sk06.jordan hΩ₁ hΩ₂ hF₁ hF₂ hc hA hA' hJ₁ hJ₂ hb₁ hb₂

/-- **Gauges** (M4), "these choices exist uniquely and are Borel": in a thick wedge each size `m` (length on either bank, or area) is attained at exactly one
distance from the opening; in a finite bead half the area at exactly one; in a cone each area at exactly one radius. The normalized field is a Borel
function of the field, and is the same for all charts, on one event. -/
theorem anc_5_text_gauge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ (W : ℝ) (g : Gauge), γ ^ 2 / 2 ≤ W → AEMeasurable (unitChart γ g) (thickField γ W) ∧ ∀ᵐ h ∂thickField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ g.size γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℝ, 0 < s → unitChart γ g (chg γ hWin (mulChart s) h) = unitChart γ g h) ∧
    (∀ c : ℝ, 0 < c → AEMeasurable (halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ Gauged γ (halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → halfChart γ (chg γ hWin (mulChart s) h) = halfChart γ h) ∧
    ∀ W : ℝ, 0 < W → AEMeasurable (unitChartC γ) (coneField γ W) ∧ ∀ᵐ h ∂coneField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ discSize γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℂ, s ≠ 0 → unitChartC γ (chg γ ⊤ (mulChart s) h) = chg γ ⊤ (mulChart (s / ‖s‖)) (unitChartC γ h) :=
  MoT.Sk06.gauge hγ

/-- **The soft gauge**: "one may use the unique `u` with `∫ 1/(1+exp(x-u)) dμ = ½ μ(S)`", for every finite nonzero measure on the half-plane, `x = log|z|`,
`u = log a`; it is Borel and equivariant under dilations. -/
theorem anc_5_text_soft : ∃ A : Measure ℂ → ℝ, Measurable A ∧ ∀ μ : Measure ℂ, IsFiniteMeasure μ → μ ≠ 0 → μ (points hWin)ᶜ = 0 →
    (∀ a : ℝ, (0 < a ∧ ∫ z, 1 / (1 + ‖z‖ / a) ∂μ = μ.real univ / 2) ↔ a = A μ) ∧
    ∀ s : ℝ, 0 < s → A (μ.map (mulChart s)) = s * A μ :=
  MoT.Sk06.soft

/-- **The rotation of a decorated cone**: "a specified nonzero finite path point can fix the rotation". If `z(p) ≠ 0` is a point read from the decorated
field `p`, equivariant on the orbit of `p`, then the chart in which this point is `1` does not depend on the chart one starts from. -/
theorem anc_5_text_rotation (γ : ℝ) {n : ℕ} (z : Dec ⊤ n → ℂ) (p : Dec ⊤ n) (h0 : z p ≠ 0)
    (hz : ∀ a : ℂ, a ≠ 0 → z (mulDec γ a p) = a⁻¹ * z p) (a : ℂ) (ha : a ≠ 0) :
    z (mulDec γ (z p) p) = 1 ∧ mulDec γ (z (mulDec γ a p)) (mulDec γ a p) = mulDec γ (z p) p := by
  have hc : ∀ b : ℂ, b ≠ 0 → Conf (mulChart b) ⊤ ⊤ := fun b hb =>
    ⟨(differentiable_id.const_mul b).differentiableOn, fun x _ y _ h => mul_left_cancel₀ hb h, fun _ _ => trivial⟩
  refine ⟨by rw [hz _ h0, inv_mul_cancel₀ h0], ?_⟩
  have h1 : a⁻¹ * z p ≠ 0 := mul_ne_zero (inv_ne_zero ha) h0
  rw [hz a ha, mulDec_mul γ ha h1 (hc _ ha) (hc _ h1), mul_inv_cancel_left₀ ha]

/-- **Chains as records** (M5): almost every decorated chain of a wedge, thick or thin, has exactly one record; the record is a Borel function `Ψ` of the chain,
and the chain is a Borel function of the record. So chains may be replaced by their records, which lie in a countable product of standard Borel
spaces (`anc_5_text_spaces`). Prefix lengths are Borel functions of the record. -/
theorem anc_5_text_record {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    (∀ᵐ r ∂rawDecorated γ W μ, ∃! s : RawChain (Dec hWin n), beads γ s = beads γ r ∧ IsRecord γ (forget s)) ∧
    (∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧
      ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ IsRecord γ (forget (Ψ c))) ∧
    ∀ (s : Side) (i : ℕ), AEMeasurable (fun r => (prefixLen γ (forget r) s i, endLen γ (forget r) s i)) (rawDecorated γ W μ) :=
  MoT.Sk06.record hγ hW μ

end MoT.Anc
