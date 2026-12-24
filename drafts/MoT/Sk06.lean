import MoT.Sk06Def
import MoT.S06O2
import MoT.S05M6
import MoT.S05M2
import MoT.Anc5Def

/-!
# Skeleton of Section 5 (`07-charts.tex`; report docs/reading/sections-03-06.md, M3 to M5)

Open pieces, body `sorry`. `5.M1`, `5.M2`, `5.M6`, `5.M7` are proved: `S03A11.lean`, `S05M2.lean`, `S05M6.lean`, `S05M7.lean`.
That laws of chains may be tested on the lists of the beads of area above `ε` (last sentences of 5.M5, lines 153 to 157) is `Sk09.n9g1`. The join is `Sk06Join.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc

/-- **5.M3, first part: the transition is analytic** (lines 99 to 110). Two domains `D₁, D₂` with charts `F₁, F₂` agree on one side `W` of a common arc, which is
the interval `I₁` in one chart and `I₂` in the other; `g` are the boundary values of `F₂⁻¹ ∘ F₁`. Then `F₂⁻¹ ∘ F₁` extends analytically across `I₁` with
positive derivative. Proof: near `x ∈ I₁` the map `F₂⁻¹ ∘ F₁` is holomorphic on a half-disk with continuous real boundary values: Schwarz reflection
(`QuantumZipper` BasicsReflection); the derivative is not zero because the reflected map is injective, and positive because `ℍ` goes to `ℍ`.
Suppliers: none (library). -/
theorem n5_M3a {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : HalfNbhd F₁ W I₁) (hI₂ : HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) :
    ∃ T : ℂ → ℂ, ∀ x ∈ I₁, AnalyticAt ℂ T x ∧ T x = g x ∧ (∃ d : ℝ, 0 < d ∧ deriv T x = d) ∧
      ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F₂ (T z) = F₁ z := by
  sorry

/-- **5.M3, second part: both charts read the same length** (lines 106 to 110). Fields `k₁, k₂` on the two domains agree on `W`; the rule of the length holds
for the second chart. Then the length of the first chart exists as a limit on `I₁`, and `g` carries it to the length of the second.
Proof: apply `EdgeRule` to the chart `F₂⁻¹ ∘ F₁` on the open set `F₁⁻¹(W)` with the edge `I₁` (`EdgeChart`); the approximations of the length on a compact
part of `I₁` read the field only near `I₁`, where `F₁⁻¹(W)` contains half-disks, so they are those of the field on `ℍ` (`edgeDens_half`).
Suppliers: `n5_M3a` is not needed; `Anc3Def` (words), `SrfGroup.chg_comp`. -/
theorem n5_M3b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {D₁ D₂ W : Window} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {I₁ I₂ : Set ℝ} (hI₁ : HalfNbhd F₁ W I₁) (hI₂ : HalfNbhd F₂ W I₂) {g : ℝ → ℝ} (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)))
    (k₁ : Fld D₁) (k₂ : Fld D₂) (hk : restrictField W k₁ = restrictField W k₂) (hr : EdgeRule γ hWin I₂ (chg γ hWin F₂ k₂)) :
    QuantumZipper.IsVagueLimitOnR I₁ (lenSeq γ (chg γ hWin F₁ k₁)) (qLenOn γ I₁ (chg γ hWin F₁ k₁)) ∧
      ∀ B ⊆ I₁, MeasurableSet B → qLenOn γ I₁ (chg γ hWin F₁ k₁) B = qLenOn γ I₂ (chg γ hWin F₂ k₂) (g '' B) := by
  sorry

/-- **5.M3, third part: a criterion for the hypotheses** (lines 104 to 106): the common part contains a Jordan domain `Ω` whose boundary arc `J = c(A)` belongs to
neither domain, and `∞` of the charts is not on the arc. Then `J` is an open interval in each chart, on which the chart is continuous and
injective. Proof: Carathéodory for `Ω`; the preimages `F_i⁻¹(Ω)` are domains in `ℍ`, and a map from the disk onto them extends across the open arc with
real boundary values (`S05M2.bval_eq_of_extends`, `InteractingSLE.Sec6.continuousOn_extendFrom_ball`). Suppliers: 5.M2. -/
theorem n5_M3c {D₁ D₂ Ω : Window} (hΩ₁ : Ω ≤ D₁) (hΩ₂ : Ω ≤ D₂) {F₁ F₂ : ℂ → ℂ} (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) {c : Circle → ℂ} (hc : IsJordan Ω c) {A : Set Circle} (hA : IsOpen A) (hA' : IsConnected A)
    (hJ₁ : Disjoint (c '' A) (points D₁)) (hJ₂ : Disjoint (c '' A) (points D₂))
    (hb₁ : Bornology.IsBounded (points hWin ∩ F₁ ⁻¹' points Ω)) (hb₂ : Bornology.IsBounded (points hWin ∩ F₂ ⁻¹' points Ω)) :
    ∃ (I₁ I₂ : Set ℝ) (p₁ p₂ : ℝ → ℂ) (g : ℝ → ℝ), I₁.OrdConnected ∧ I₂.OrdConnected ∧ HalfNbhd F₁ Ω I₁ ∧ HalfNbhd F₂ Ω I₂ ∧
      (BijOn p₁ I₁ (c '' A) ∧ ContinuousOn p₁ I₁ ∧ ∀ x ∈ I₁, Tendsto F₁ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₁ x))) ∧
      (BijOn p₂ I₂ (c '' A) ∧ ContinuousOn p₂ I₂ ∧ ∀ x ∈ I₂, Tendsto F₂ (𝓝[points hWin] (x : ℂ)) (𝓝 (p₂ x))) ∧
      BijOn g I₁ I₂ ∧ (∀ x ∈ I₁, p₂ (g x) = p₁ x) ∧
      ∀ x ∈ I₁, Tendsto (fun z => Function.invFunOn F₂ (points hWin) (F₁ z)) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)) := by
  sorry

/-- **5.M4, thick wedge** (lines 112 to 116): each size `m` (length on either bank, or area) is attained at exactly one distance from the opening; the chart with size one
is Borel and the same for all charts. Suppliers: 4.L5, 3.A5, 3.A8 (`anc_3_2`), 3.A4 (`anc_3_1`, rule), 5.M6. -/
theorem n5_M4a {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (g : Anc.Gauge) (hW : γ ^ 2 / 2 ≤ W) :
    AEMeasurable (unitChart γ g) (thickField γ W) ∧ ∀ᵐ h ∂thickField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ g.size γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℝ, 0 < s → unitChart γ g (chg γ hWin (mulChart s) h) = unitChart γ g h := by
  sorry

/-- **5.M4, finite bead** (lines 116 to 120): half the area. Suppliers: 4.C1 (`anc_4_text_tails`, positive finite area), 3.A5, 3.A8, 3.A4, 5.M6. -/
theorem n5_M4b {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) (hc : 0 < c) :
    AEMeasurable (halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ Gauged γ (halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → halfChart γ (chg γ hWin (mulChart s) h) = halfChart γ h := by
  sorry

/-- **5.M4, cone** (lines 128 to 136): scale by area one; rotations stay. Suppliers: 4.L5, 3.A5, 3.A8, 3.A4, 5.M6. -/
theorem n5_M4c {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (hW : 0 < W) :
    AEMeasurable (unitChartC γ) (coneField γ W) ∧ ∀ᵐ h ∂coneField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ discSize γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℂ, s ≠ 0 → unitChartC γ (chg γ ⊤ (mulChart s) h) = chg γ ⊤ (mulChart (s / ‖s‖)) (unitChartC γ h) := by
  sorry

/-- **5.M4, the soft gauge** (lines 121 to 127), for every finite nonzero measure on the half-plane. Proof: `a ↦ ∫ 1/(1+‖z‖/a) dμ` is continuous and strictly
increasing from `0` to `μ(ℍ)`; Borel, since `{A μ < q}` is a condition on one integral. Suppliers: none. -/
theorem n5_M4d : ∃ A : Measure ℂ → ℝ, Measurable A ∧ ∀ μ : Measure ℂ, IsFiniteMeasure μ → μ ≠ 0 → μ (points hWin)ᶜ = 0 →
    (∀ a : ℝ, (0 < a ∧ ∫ z, 1 / (1 + ‖z‖ / a) ∂μ = μ.real univ / 2) ↔ a = A μ) ∧
    ∀ s : ℝ, 0 < s → A (μ.map (mulChart s)) = s * A μ := by
  sorry

/-- **5.M5, first part: the record** (lines 138 to 150): almost every decorated chain has exactly one record. Suppliers: 4.C2 (`ae_thin`), 4.L5, `n5_M4a`, `n5_M4b`. -/
theorem n5_M5a {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    ∀ᵐ r ∂rawDecorated γ W μ, ∃! s : RawChain (Dec hWin n), beads γ s = beads γ r ∧ IsRecord γ (forget s) := by
  sorry

/-- **5.M5, second part: the record is a Borel function of the chain** (a quotient). Proof: average over the dilations of each bead as in `S03A11.all_charts`, so that the set
of good labelled chains may be taken invariant. Suppliers: `n5_M5a`, 5.M1, 5.M6, `n5_M4b`. -/
theorem n5_M5b {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    ∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧
      ∀ᵐ c ∂(rawDecorated γ W μ).map (beads γ), beads γ (Ψ c) = c ∧ IsRecord γ (forget (Ψ c)) := by
  sorry

/-- **5.M5, third part: prefix lengths are Borel** (lines 150 to 153), "the supremum of its finite subsums". Suppliers: 3.A4 (`anc_3_1`: `edgeLen` is measurable). -/
theorem n5_M5c {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) (s : Side) (i : ℕ) :
    AEMeasurable (fun r => (prefixLen γ (forget r) s i, endLen γ (forget r) s i)) (rawDecorated γ W μ) := by
  sorry

end MoT.Sk06
