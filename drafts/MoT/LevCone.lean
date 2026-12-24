import MoT.LevRegen

/-!
# Probabilistic words, part 3: the cone, ancestor-free times, Brownian excursions of the quadrant with given ends;
numbers 2.3 to 2.6 of the text and item 1.13 of the paper (task LEV)

`ρ` is the correlation, `θ = arccos (-ρ) ∈ (0,π)` the angle, `p = π/θ`. A gap exists iff `θ > π/2` iff `ρ > 0` iff `1 < p < 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ## The whitened quadrant and its kernels -/

/-- The angle: `cos θ = -ρ`. -/
def angle (ρ : ℝ) : ℝ := Real.arccos (-ρ)

/-- The exponent `p = π/θ`. -/
def expo (ρ : ℝ) : ℝ := π / angle ρ

/-- The linear map `A` which whitens the covariance and takes the open positive quadrant to the sector `0 < arg < θ`, orientation
preserved: `A(x,y) = (x + y cos θ + i y sin θ) / (σ sin θ)`. -/
def whiten (σ ρ : ℝ) (z : ℝ × ℝ) : ℂ :=
  (((z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) : ℝ) : ℂ) + ((z.2 / σ : ℝ) : ℂ) * Complex.I

/-- The open sector `G = {r e^{iφ} : 0 < φ < θ}`. -/
def sector (θ : ℝ) : Set ℂ := {y | 0 < y.arg ∧ y.arg < θ}

/-- The open positive quadrant. -/
def quadrant : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}

/-- `h(r e^{iφ}) = r^p sin(pφ)`. -/
def harm (p : ℝ) (y : ℂ) : ℝ := ‖y‖ ^ p * Real.sin (p * y.arg)

/-- `b_p = 2 / (θ 2^p Γ(p+1))` with `θ = π/p`, formula (vertex). -/
def bConst (p : ℝ) : ℝ := 2 * p / (π * 2 ^ p * Real.Gamma (p + 1))

/-- The entrance density from the vertex: `f_t(y) = b_p t^{-p-1} h(y) e^{-|y|²/(2t)}`. -/
def entrance (p t : ℝ) (y : ℂ) : ℝ := bConst p * t ^ (-p - 1) * harm p y * Real.exp (-‖y‖ ^ 2 / (2 * t))

/-- The exit density at the boundary point `ξ ≠ 0` of the sector, per length on the ray:
`J_ξ(y) = (p r^{p-1}/π) h(y) / |y^p - ξ^p|²`, `r = |ξ|` (`ξ^p = ± r^p`). -/
def exitDens (p : ℝ) (ξ y : ℂ) : ℝ := p * ‖ξ‖ ^ (p - 1) / π * harm p y / ‖y ^ (p : ℂ) - ξ ^ (p : ℂ)‖ ^ 2

/-- `j(r) = (p/π) r^{-p-1}`, the limit of `J_ξ(y)/h(y)` at the vertex. -/
def exitVertex (p r : ℝ) : ℝ := p / π * r ^ (-p - 1)

/-- Integral of `Φ` over the Brownian path from `y` killed on leaving the sector, on survival to age `t` and stopped there:
the finite-dimensional laws are the killed kernels `P_t` of (sector). -/
def killedInt (θ : ℝ) (t : ℝ≥0) (y : ℂ) (Φ : C(ℝ≥0, ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, {w : C(ℝ≥0, ℂ) | ∀ u ≤ t, y + w u ∈ sector θ}.indicator (fun w => Φ (toC fun u => y + w (min u t))) w ∂wienerC

/-- The path `x` seen from age `s` to age `s + t`, constant afterwards. -/
def window {E : Type*} [TopologicalSpace E] [Zero E] (x : ℝ≥0 → E) (s t : ℝ≥0) : C(ℝ≥0, E) := toC fun u => x (s + min u t)

/-! ## Excursions of the quadrant from the vertex to a given boundary point -/

/-- `μ` is the law (path stopped at its end, lifetime) of the normalized Brownian excursion of covariance `(σ,ρ)` in the quadrant from
the vertex to the boundary point `w ≠ 0`. Text, proof of Lemma 2.6: in whitened coordinates the path at positive ages before death has
the entrance density `f_s(y)/j(r)`, then the killed Brownian kernels, then the factor `J_ξ` at the last age, `ξ = A w`.
This is Definition 4.1 of Ang and Gwynne (limit of interior starts, conformal image): see `coneExc_limit`. -/
structure IsConeExc (σ ρ : ℝ) (w : ℝ × ℝ) (μ : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : Prop where
  prob : IsProbabilityMeasure μ
  start : ∀ᵐ q ∂μ, q.1 0 = 0
  life : ∀ᵐ q ∂μ, 0 < q.2
  inside : ∀ᵐ q ∂μ, ∀ u, 0 < u → u < q.2 → q.1 u ∈ quadrant
  stop : ∀ᵐ q ∂μ, ∀ u, q.2 ≤ u → q.1 u = w
  markov : ∀ (s t : ℝ≥0), 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
    ∫⁻ q, {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | s + t < q.2}.indicator (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂μ =
      ∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y / exitVertex (expo ρ) ‖whiten σ ρ w‖) *
        killedInt (angle ρ) t y (fun x => Φ x * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ w) (x t)))

/-- The boundary of the quadrant without the vertex. -/
def axes : Set (ℝ × ℝ) := {w | (0 < w.1 ∧ w.2 = 0) ∨ (w.1 = 0 ∧ 0 < w.2)}

/-- The excursion law exists and is unique. -/
theorem existsUnique_coneExc {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) :
    ∃! μ, IsConeExc σ ρ w μ := by
  sorry

/-- The law of the normalized excursion of the quadrant from the vertex to `w`; junk `0` for `w` not on an open axis. -/
def coneExc (σ ρ : ℝ) (w : ℝ × ℝ) : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) :=
  if h : ∃ μ, IsConeExc σ ρ w μ then h.choose else 0

/-! ## Ancestors -/

/-- Paper §1.4.2: `s ≺ t` if `L_r > L_s` and `R_r > R_s` for all `r ∈ (s,t]`, `s < t`. -/
def IsAnc (z : ℝ≥0 → ℝ × ℝ) (s t : ℝ≥0) : Prop := s < t ∧ ∀ r ∈ Ioc s t, (z s).1 < (z r).1 ∧ (z s).2 < (z r).2

/-- "A point `t ≥ 0` is ancestor free if there is no `s ∈ (0,t)` that is an ancestor of `t`". The time `0` is not counted. -/
def ancFree (z : ℝ≥0 → ℝ × ℝ) : Set ℝ≥0 := {t | ∀ s, 0 < s → ¬ IsAnc z s t}

/-- `t` is a simultaneous running minimum of both coordinates ("cut times"; text §24: `D^L_t = D^R_t = 0`). -/
def simMin (z : ℝ≥0 → ℝ × ℝ) : Set ℝ≥0 := {t | ∀ s ≤ t, (z t).1 ≤ (z s).1 ∧ (z t).2 ≤ (z s).2}

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Lemma 2.3**, first part: the ancestor-free set satisfies the hypotheses of Lemma 2.1, with the observed process `Z`
(the text observes `B = AZ`, a linear image). -/
theorem lemma_2_3 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => ancFree (path Z ω)) Z P := by
  sorry

/-- **Lemma 2.3**, second part: for `θ > π/2`, that is `ρ > 0`, with positive probability there is a gap, and with positive probability
there is `t ∈ [1,2]` at which both coordinates are running minima below `-1`. -/
theorem lemma_2_3_gap (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    0 < P {ω | ∃ a b, IsGap (ancFree (path Z ω)) a b} ∧
      0 < P {ω | ∃ t ∈ Icc (1 : ℝ≥0) 2, t ∈ simMin (path Z ω) ∧ (Z t ω).1 < -1 ∧ (Z t ω).2 < -1} := by
  sorry

/-- **Theorem 2.4**, first part: for `θ ≤ π/2`, that is `ρ ≤ 0`, every time is ancestor free. -/
theorem theorem_2_4_le (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ ≤ 0) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ancFree (path Z ω) = univ := by
  sorry

/-- **Theorem 2.4**, second part: for `ρ > 0` the index is `β = p/2`, and `Z_{T_v}` consists of two independent, identically
distributed spectrally positive strictly `p`-stable processes. Replacing `ℓ` by `a ℓ` changes only the speed, `c` to `c/a`. -/
theorem theorem_2_4 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    β = expo ρ / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
      IsPosStablePair (expo ρ) (c / a) (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) P := by
  sorry

/-- "In particular for `ρ = -cos(πk/4)`, `2 < k < 4`, the index is `4/k`." -/
theorem expo_eq {k : ℝ} (hk : 0 < k ∧ k ≤ 4) : expo (-Real.cos (π * k / 4)) = 4 / k := by
  have h : angle (-Real.cos (π * k / 4)) = π * k / 4 := by
    rw [angle, neg_neg, Real.arccos_cos] <;> nlinarith [Real.pi_pos, hk.1, hk.2]
  rw [expo, h]
  have := Real.pi_pos.ne'
  have := hk.1.ne'
  field_simp

/-- **Lemma 2.5 (A quantifier at a gap opening).** Almost surely, simultaneously for `s ∈ F` and `t > s`: `t ∈ F` if and only if `t`
has no ancestor in `(s,t)`. -/
theorem lemma_2_5 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ s ∈ ancFree (path Z ω), ∀ t, s < t → (t ∈ ancFree (path Z ω) ↔ ∀ r ∈ Ioo s t, ¬ IsAnc (path Z ω) r t) := by
  sorry

/-- The displacement `Z_{T_v} - Z_{T_{v-}}` of the sampled process at the label `v`. -/
def sampledJump (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (v : ℝ≥0) : ℝ × ℝ := z (invR ℓ v) - z (invL ℓ v)

/-- **Lemma 2.6 (The conditional mark).** Almost surely the displacement over each gap is on an open axis, so the gaps are the jumps of
the sampled process. Given `𝓢 = σ(Z_{T_v} : v ≥ 0)`, the increment paths of the gaps with their durations are independent, with the laws
of the normalized excursions of the quadrant from the vertex to the jump vectors. Neither `T` nor the physical times are in `𝓢`. -/
theorem lemma_2_6 (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    (∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
      CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance)
        (fun ω => gapLabels (path ℓ ω)) (fun v ω => gapMark (path ℓ ω) (path Z ω) v)
        (fun v ω => coneExc σ ρ (sampledJump (path ℓ ω) (path Z ω) v)) := by
  sorry

/-- **Item 1.13 of the paper**, for a Brownian motion with the covariance of Theorems 1.9 and 1.10: for `4 < K < 8` the set of
ancestor-free times has a local time, and for every multiple `a ℓ` of it, `t(s) = inf {u : a ℓ_u > s}`, the processes `L_{t(s)}` and
`R_{t(s)}` are independent totally asymmetric `K/4`-stable processes with upward jumps. `Z` is the pair `(L,R)` on `[0,∞)`. -/
theorem item_1_13 {K : ℝ} (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) (hZ : IsPlanarBM σ (-Real.cos (4 * π / K)) Z P) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) ∧
      (∀ᵐ ω ∂P, GapClock (K / 8) (ancFree (path Z ω)) (path ℓ ω)) ∧
      ∀ a : ℝ≥0, 0 < a →
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1) P ∧
        IsAsymStable (K / 4) (fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P ∧
        IndepFun (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).1)
          (path fun s ω => (Z (invR (fun u => a * ℓ u ω) s) ω).2) P := by
  sorry

end Statements

/-- The excursion law is the limit of Brownian motion from an interior point `y → 0` conditioned to leave the quadrant at `w`
(Ang and Gwynne, (4.3) and Definition 4.1; text, proof of Lemma 2.6). Stated on the ages `[s,s+t]`, `s > 0`, for bounded continuous `Φ`.
The conditioned law is Doob's transform by `J_ξ`. -/
theorem coneExc_limit {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) (s t : ℝ≥0) (hs : 0 < s)
    (Φ : C(ℝ≥0, ℂ) → ℝ≥0) (hΦ : Continuous Φ) (hb : ∃ C, ∀ x, Φ x ≤ C) :
    Tendsto (fun y => killedInt (angle ρ) (s + t) y (fun x => Φ (window x s t) *
        ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ w) (x (s + t)) / exitDens (expo ρ) (whiten σ ρ w) y)))
      (𝓝[sector (angle ρ)] 0)
      (𝓝 (∫⁻ q, {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | s + t < q.2}.indicator
        (fun q => (Φ (window (fun u => whiten σ ρ (q.1 u)) s t) : ℝ≥0∞)) q ∂coneExc σ ρ w)) := by
  sorry

end MoT.Lev
