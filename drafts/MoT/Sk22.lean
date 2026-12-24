import MoT.Sk22Def
import MoT.Sec22
import MoT.Sec22G8

/-!
# Skeleton of Section 22: the open pieces 22.C3, G4, G6, G7, G9, G10 (and the word form of 22.G5, which belongs to the other group)

Text `29-records.tex`, `30-gap.tex`, `31-comparison.tex`; report `reader/R07.md`, nodes C3 to G10. `k = γ²`, `K = kappa' γ = 16/k`,
`q = K/2 - 2 = 8/k - 2`, `p = expo r`, `d = wedgeDrift γ (2 - k/2) = (2 - k)/γ`.

* 22.C3 is cut in `n22_C3a` (survival) and `n22_C3b` (records near time one); `p = 4/k` for `2 < k < 4` is *proved* from them in `Sk22Join`.
* 22.G6 is cut in `n22_G6a` (the chord), `n22_G6b` (marks and clock), `n22_G6c` (the chart of the future at time one).
* 22.G7 is cut in `n22_G7a` (field) and `n22_G7b` (curve); the assembly is *proved* in `Sk22Join`.
* 22.C4 is *proved* in `Sk22Join`.
Not here, because typed or proved by the other group: 22.C1 (`c22_1`, `c22_1_pinch`, `c22_1_index`), 22.C2 (`Pf.S22_C2.overshoot`), 22.G1
(`Pf.S22_G1.exterior_cap_diam`, `exterior_tail`, `Pf.S22_G1h.hull_exterior`), 22.G2 (`Pf.S22_G2.two_gaps_upper`, `two_gaps_lower`), 22.G3
(`Pf.S22_G3.n22_G3`), 22.G8 (`Sec22.g8`, `g8_neg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint MoT.Sfc MoT.Lev

namespace MoT.Sk22

universe u

/-! ## Brownian estimates -/

/-- **22.C3 (a).** Both coordinates of a planar Brownian motion of correlation `ρ` stay above `-δ` up to the time `t` with probability of order `δ^p`,
`p = π / arccos(-ρ)`; for `t = 1` the same order with the extra requirement that both coordinates are in `[1,2]` at the end. All `-1 < ρ < 1`.
Text 29-records 78-100 and `eq:Epower`; R07 C3 (a). Suppliers 2.C0, 2.C3 (`Pf.S02_C3.survival_bisector`, entrance density `tendsto_integral_coneKernel_div_harm`). -/
theorem n22_C3a {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    (∀ t : ℝ≥0, 0 < t → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ),
      IsPlanarBM σ ρ Z P → ∀ δ ∈ Ioc (0 : ℝ) 1,
        c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ t} ∧ P.real {ω | path Z ω ∈ shallow δ t} ≤ C * δ ^ expo ρ) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ Z P → ∀ δ ∈ Ioc (0 : ℝ) 1,
      c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ 1 ∧ (Z 1 ω).1 ∈ Icc (1 : ℝ) 2 ∧ (Z 1 ω).2 ∈ Icc (1 : ℝ) 2} := by
  sorry

/-- **22.C3 (b).** A simultaneous running minimum lies in `[1,1+ε]` with probability at most `C ε^{p/2}`, for every correlation; and for `ρ > 0`
(that is `θ > π/2`) with probability at least `c ε^{p/2}`. Text 29-records 78-100; R07 C3 (b). Suppliers 2.C0, 2.C3, 2.C6; the two bounds for
`ρ > 0` are `Pf.S24_N1.meets_le`, `meets_ge`; for `ρ ≤ 0` the proof of `meets_le` needs only a higher moment of the maximal increment. -/
theorem n22_C3b {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ)
    (hZ : IsPlanarBM σ ρ Z P) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → P.real {ω | (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty} ≤ C * (ε : ℝ) ^ (expo ρ / 2)) ∧
    (0 < ρ → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      c * (ε : ℝ) ^ (expo ρ / 2) ≤ P.real {ω | (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty}) := by
  sorry

/-! ## Field estimates -/

/-- **22.G4**, eq. `xmoment`. In the first-hit field of a thick wedge of drift `d ≥ 0` the distance `x_{δ,i}` of the bank point at quantum length `δ` has
`E (1 ∧ x_{δ,i})^{λ₀} ≤ C δ^u` whenever `γ u d/2 + (γ u/2)² < λ₀`. Critical weight included. Text 30-gap 109-165; R07 G4. Suppliers 22.G3
(`Pf.S22_G3.n22_G3`), 4.L1 (norm representation), 3.F3, 4.L4. -/
theorem n22_G4 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) {lam u : ℝ} (hu : 0 < u)
    (hlam : γ * u * wedgeDrift γ W / 2 + (γ * u / 2) ^ 2 < lam) :
    (∀ (i : Side) (δ : ℝ), AEMeasurable (fun h => bankDist γ h i δ) (thickField γ W)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ i : Side,
      ∫⁻ h, ENNReal.ofReal (min 1 (bankDist γ h i δ) ^ lam) ∂thickField γ W ≤ ENNReal.ofReal (C * δ ^ u) := by
  sorry

/-- **22.G5** (piece of the other group; typed here because 22.G7a needs it). `R = R^{2,d}`, `T` its last visit to `y > 0`, `d' = √(d² + 4q)`.
`E e^{-qT} = e^{-(d'-d)y/2}`; under the law tilted by `e^{-qT}` the path up to `T` is `R^{2,d'}` up to its last visit to `y`, and `R_{T+·} - y` keeps
the law `R^{2,d}` and stays independent of it. Text 30-gap 172-186; R07 G5. Supplier 4.L2 (`S04L2.last_passage`), QuantumZipper Girsanov. -/
theorem n22_G5 {d q y : ℝ} (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) :
    (∫ x, Real.exp (-q * lastVisit x y) ∂condPosLaw 2 d = Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y))) ∧
    ∀ (F : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0∞) (G : C(ℝ≥0, ℝ) → ℝ≥0∞), Measurable F → Measurable G →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-q * lastVisit x y)) * (F (lastVisit x y, toC fun u => x (min u (lastVisit x y))) *
          G (toC fun u => x (lastVisit x y + u) - y)) ∂condPosLaw 2 d =
        ENNReal.ofReal (Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y))) *
          ((∫⁻ x, F (lastVisit x y, toC fun u => x (min u (lastVisit x y))) ∂condPosLaw 2 (√(d ^ 2 + 4 * q))) * ∫⁻ x, G x ∂condPosLaw 2 d) := by
  sorry

/-! ## The chord in the future half, `k ≤ 2` -/

section Chord

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- **22.G6, the chord.** For `k ≤ 2` the future half at time zero, in its first-hit chart, is a field `h₀` of the thick wedge of weight `2 - k/2` with an
independent ordinary chordal `SLE_K`, here in capacity time with its driver. Text 29-records 104-118; R07 G6. Suppliers 19.N19.3
(`Sfc.prop19_1`), 4.L4 (first-hit chart), `IGBlueprint.n36_2` (last clause of `intrinsicPlain`: for `K ≥ 8` the filling is the chord), `n29_3`. -/
theorem n22_G6a (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) :
    ∃ (h₀ : Ω → HField) (X : Ω → Stage), HalfChord γ P h ξ h₀ X := by
  sorry

/-- **22.G6 (a), marks and clock.** Almost surely for all quantum times `u ≥ 0`: the hull at `u` has area `u`; and for every real point at distance `y` on
the bank `i`, with `ℓ` the quantum length from `0` to it: `b_i(u) < ℓ` implies that it is not swallowed at `u`, and if it is not swallowed at `u` then
`b_i(u) ≤ ℓ`. Text 29-records 104-188; R07 G6 (a). Suppliers 21.H2, 19.N19.7, 20.N20.4, 3.A5, 4.L5 (area), `n38_1`, `n33_1`, `n34_3`, `n29_3`. -/
theorem n22_G6b (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ : Ω → HField} {X : Ω → Stage} (hX : HalfChord γ P h ξ h₀ X) :
    ∀ᵐ x ∂P, let Z := lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))
      ∀ u : ℝ, 0 ≤ u → qArea γ (h₀ x) (quantumHull γ (h₀ x) (X x).toDrive u) = ENNReal.ofReal u ∧
        ∀ (i : Side) (y : ℝ), 0 < y →
          let T := QuantumZipper.swallowTime (X x).realDriver ((i.sign * y : ℝ) : ℂ)
          let s : ℝ≥0 := chordTime γ (h₀ x) (X x).toDrive u
          (ENNReal.ofReal (runDepth Z i u) < bankLen γ (h₀ x) i (Ioc 0 y) → (s : ℝ≥0∞) < T) ∧
          ((s : ℝ≥0∞) < T → ENNReal.ofReal (runDepth Z i u) ≤ bankLen γ (h₀ x) i (Ioc 0 y)) := by
  sorry

/-- **22.G6 (b), the chart of the future.** At the quantum time one the map `g = a(φ - U)` takes the rest of the half-plane to the first-hit chart of the
future half at time one: its field `h₁` has the law of `h₀` and is independent of `(Z_s)_{s ≤ 1}`, and the support interval, seen from the tip, consists
of two intervals of `h₁`-length `Z^i_1 + b_i(1)`. Text 29-records 150-188, 31-comparison 1-43; R07 G6 (b). Suppliers 19.N19.3, 19.N19.4, 19.N19.5
(the past determines `Z` on `[0,1]`), 19.N19.7, 17.N17.6, 20.N20.4, 21.H2, 3.A4, 4.L4, 22.G1 (`hull_exterior`), `n29_3`. -/
theorem n22_G6c (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ : Ω → HField} {X : Ω → Stage} (hX : HalfChord γ P h ξ h₀ X) :
    ∃ h₁ : Ω → HField, FutureChart γ P h₀ X (fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) h₁ := by
  sorry

/-! ## `p ≤ 4/k` -/

/-- **22.G7, the field part.** Given a compact set `B` of centres and a radius `ρ`, the disks staying in `ℍ`: there is `c₁ > 0` such that for all small `δ`
there is a Borel distance `f(h₀) ∈ [0,1/4)`; where it is positive, both quantum lengths up to `f` are less than `δ` and every disk of radius `ρ`
with centre in `B` has area at least `c₁`; and `E f^q ≥ c δ^{4/k}`. (`f` is `x = e^{-T_y}` of the text, or a larger Borel function of the field, on
the good event, and `0` elsewhere.) Text 30-gap 167-222; R07 G7. Suppliers 22.G5, 3.A5, 3.F3, 4.L1, 4.L4. -/
theorem n22_G7a (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) {B : Set ℂ} (hB : IsCompact B) {ρ : ℝ} (hρ : 0 < ρ)
    (hBρ : ∀ z ∈ B, Metric.closedBall z ρ ⊆ QuantumZipper.H) :
    ∃ c₁ c δ₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ f : HField → ℝ, Measurable f ∧ (∀ h₀, f h₀ ∈ Ico (0 : ℝ) (1 / 4)) ∧
      (∀ᵐ h₀ ∂thickField γ (2 - γ ^ 2 / 2), 0 < f h₀ → (∀ i, bankLen γ h₀ i (Ioc 0 (f h₀)) < ENNReal.ofReal δ) ∧
        ∀ z ∈ B, ENNReal.ofReal c₁ ≤ qArea γ h₀ (Metric.closedBall z ρ)) ∧
      c * δ ^ (4 / γ ^ 2) ≤ ∫ h₀, f h₀ ^ (kappa' γ / 2 - 2) ∂thickField γ (2 - γ ^ 2 / 2) := by
  sorry

/-- **22.G7, the curve part.** For chordal `SLE_K`, `K ≥ 8`, there are a compact set `B ⊆ ℍ`, a radius `ρ` and `c₂ > 0`: for every `x < 1/4`, with probability at
least `c₂ x^q` the chord has filled a disk of radius `ρ` with centre in `B` while the points `±x` are not yet swallowed. The event is Borel in `x`
and the chord together. Text 30-gap 223-256; R07 G7. Suppliers 22.G2 (`two_gaps_lower`, `c = 1`), 22.G1 (`hull_exterior`), `KoebeQuarter`,
`n34_3` or `n33_1` (every time interval fills a disk). -/
theorem n22_G7b {K : ℝ} (hK : 8 ≤ K) :
    ∃ (B : Set ℂ) (ρ c₂ : ℝ) (E : Set (ℝ × Stage)), IsCompact B ∧ 0 < ρ ∧ (∀ z ∈ B, Metric.closedBall z ρ ⊆ QuantumZipper.H) ∧ 0 < c₂ ∧
      MeasurableSet E ∧
      (∀ᵐ X ∂stageLaw K .bare, ∀ x ∈ Ioo (0 : ℝ) (1 / 4), (x, X) ∈ E →
        ∃ s : ℝ≥0, alive X.realDriver s x ∧ ∃ z ∈ B, Metric.closedBall z ρ ⊆ X.hull s) ∧
      ∀ x ∈ Ioo (0 : ℝ) (1 / 4), c₂ * x ^ (K / 2 - 2) ≤ (stageLaw K .bare).real {X | (x, X) ∈ E} := by
  sorry

/-! ## `p ≥ 4/k` -/

/-- **22.G9**, eq. `condsize`. The first piece is not small: `b_L(1), b_R(1) ≤ δ` and the diameter `D₀` of the chord at the quantum time one, in the chart of `h₀`,
is at least `c`, with probability at least `c' δ^p`. Text 31-comparison 1-158; R07 G9. Suppliers 22.C3a (box), 22.G1 (`hull_exterior`), 22.G8 (`Sec22.g8`,
`g8_neg`), 22.G6c (hypothesis `h₁`), 4.L4, 4.L5, 3.A5 (lengths of `h₁` on short and long intervals). -/
theorem n22_G9 (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {h₀ h₁ : Ω → HField} {X : Ω → Stage} (hX : HalfChord γ P h ξ h₀ X)
    (h1 : FutureChart γ P h₀ X (fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) h₁) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) :
    ∃ c c' δ₀ : ℝ, 0 < c ∧ 0 < c' ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      c' * δ ^ expo r ≤ P.real {x | (∀ i, runDepth (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) i 1 ≤ δ) ∧
        c ≤ Metric.diam (quantumHull γ (h₀ x) (X x).toDrive 1)} := by
  sorry

/-- **22.G10.** For `k ≤ 2`: `p ≥ 4/k`. On the event of 22.G9 the points `±x`, `x = max_i x_{2δ,i}`, are not swallowed up to the quantum time one (22.G6b), so their
gap has reached `c` (22.G1); 22.G2 (upper bound) given `h₀` and 22.G4 with `λ₀ = α q` give `c' δ^p ≤ C δ^u` for all `u < 4/k`.
Text 31-comparison 139-158; R07 G10. Suppliers 22.G1, 22.G2, 22.G4, 22.G6a, 22.G6b, 22.G6c, 22.G9. -/
theorem n22_G10 (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) (hC : Coupled γ P h ξ) {σ r : ℝ} (hσ : 0 < σ) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hZ : BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) : 4 / γ ^ 2 ≤ expo r := by
  sorry

end Chord

end MoT.Sk22
