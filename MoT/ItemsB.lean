import MoT.FullD
import MoT.ItemsP

/-!
# Duplantier, Miller, Sheffield, "Liouville quantum gravity as a mating of trees", Section 1: items 1.9 to 1.13

The words are explained in the table of `Items.lean`. Throughout `κ' = 16/γ²` (`kappa' γ`).

**The setting** (`AnyCoupled γ P h ξ`): `(ℂ, h, 0, ∞)` is a `γ`-quantum cone, that is of weight `4 - γ²`, in any embedding; `ξ` is a
whole-plane space-filling `SLE_{κ'}` from `∞` to `∞`, independent of `h`. Then `η = quantumCurve γ h ξ` is this curve parametrized by
quantum area with `η(0) = 0`, and `Z = (L, R) = lengthPair γ h η` is the pair of the changes of the lengths of its left and right boundary
since time `0`. If the law of the *field* `h` is `coneField γ (4 - γ²)`, the embedding is called normal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full

/-- **Theorem 1.9.** Take a `γ`-quantum cone (weight `4 - γ²`) with an independent space-filling `SLE_{κ'}` `η` from `∞` to `∞`, parametrized by
quantum area. The changes `(L_t, R_t)` of the left and right boundary length are a correlated two-sided planar Brownian motion. If
`κ' ∈ (4, 8]` then, up to a deterministic linear change of time, `var L_t = var R_t = |t|` and `cov(L_t, R_t) = -cos(4π/κ') |t|`. The law of
`(h, η)`, as a decorated surface, does not change if one shifts the time by `t` and recentres at `η(t)`. The surfaces `η([0,∞))` and
`η((-∞,0])` are independent quantum wedges of weight `2 - γ²/2`.

*In Lean:* the correlation `ρ ∈ (-1,1)` and the speed `v > 0` depend on `γ` only; `ρ = -cos(4π/κ')` if `κ' ∈ (4,8]`. Then, for every
probability space and every embedding of the cone:
1. The clock: `μ_h(η([s,t])) = t - s`, `η(0) = 0`, `η` is continuous and tends to `∞` at both ends, and it is the given curve `ξ` up to an
   increasing change of time which fixes `0`.
2. `Z = (L, R)` is continuous, and for almost every `t` it is the change of the boundary lengths: length from `η(t)` to the merging point
   minus length from `η(0)` to it, left and right.
3. "Defined for all `t`", at all times at once: for all `s, t` the boundary walks from `η(s)` and `η(t)` of one side, parametrized by
   length, run together after the lengths `v'` and `u`, and `u - v'` is the increment of `Z`; the two walks from `η(t)` together are the
   common boundary of past and future.
4. If the embedding is normal, `Z_t` is the change of the boundary lengths almost surely for *each* fixed `t`.
5. `t ↦ Z(v t)` is a two-sided Brownian motion, zero at `0`, with variances `|t|` and covariance `ρ |t|`.
6. Invariance: for each `t` the decorated surfaces of `(h, η)` and of `(h(· + η(t)), η(· + t) - η(t))` have one law.
7. The two halves at time `0` exist as lists `r` of their components, with field and curve (`IsHalf`). As surfaces they are independent
   wedges of weight `2 - γ²/2`; with their pieces of the curve they are independent of the law `halfLaw γ`, the wedge with independent
   chordal space-filling `SLE_{κ'}` in its beads.

*Difference from the paper.* A half is cut open along its banks; its closed image in the plane need not have the topology of the wedge. The
curve in the past half is read backwards, from `0` to `∞`. -/
theorem item_1_9 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ ρ ∈ Ioo (-1 : ℝ) 1, (kappa' γ ∈ Ioc 4 8 → ρ = -Real.cos (4 * π / kappa' γ)) ∧ ∃ v > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).η 0 = 0 ∧ (η x).proper ∧ ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (η x) τ) ∧
      (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
      (∀ᵐ x ∂P, (∀ i s t, ∃ u ≥ 0, ∃ v' ≥ 0, u - v' = coord i (Z x t) - coord i (Z x s) ∧
          ∀ w ≥ 0, lengthWalk (η x).η (fun t => coord i (Z x t)) t (u + w) = lengthWalk (η x).η (fun t => coord i (Z x t)) s (v' + w)) ∧
        ∀ t, Sfc.cut (η x) t = ⋃ i, lengthWalk (η x).η (fun t => coord i (Z x t)) t '' Ici 0) ∧
      (HasLawOn P h (coneField γ (4 - γ ^ 2)) → ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t) ∧
      BrownianPair 1 ρ (fun t x => Z x (v * t)) P ∧
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧ (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
        P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
          (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) :=
  have ⟨v, hv, B⟩ := Full.item1_10_any γ hγ
  have ⟨_, _, N⟩ := MoT.Sk22.join1_10 γ hγ
  ⟨_, (correlation_mem hγ).2, fun _ => rfl, v, hv, fun P h ξ hC =>
    have b := B P h ξ hC
    have s := (Full.item1_9_any γ hγ).2 P h ξ hC
    ⟨s.1, b.2.1, b.2.2.2, fun hF => (N P h ξ ⟨hC.prob, hF, hC.curve, hC.indep⟩).2.2, b.1, s.2.1, s.2.2⟩⟩

/-- **Remark 1.10.** The formula `var L_t = var R_t = |t|`, `cov(L_t, R_t) = -cos(4π/κ') |t|`, up to a deterministic linear change of time,
holds for all `κ' > 4`, not only for `κ' ∈ (4, 8]`.

*In Lean:* `γ` runs through all of `(0,2)`, that is `κ' = 16/γ²` through all of `(4,∞)`. The speed `v` depends on `γ` only. For every
embedding of the cone `t ↦ Z(v t)` is the two-sided Brownian motion with this covariance, and `Z` is the pair of the changes of the boundary
lengths.

*Difference from the paper.* None. The paper refers to a later article for `κ' > 8`; here the whole range is included. -/
theorem item_1_10 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x (v * t)) P ∧ ∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x) :=
  have ⟨v, hv, B⟩ := Full.item1_10_any γ hγ
  ⟨v, hv, fun P h ξ hC => ⟨(B P h ξ hC).1, (B P h ξ hC).2.1⟩⟩

/-- **Theorem 1.11 (the mating determines everything).** In the setting of Theorem 1.9 the pair `(L, R)` almost surely determines the curve `η`
and the field `h`, up to a rotation of the plane about the origin.

*In Lean:* `similar γ a (h, η)` is field and curve moved by `z ↦ a z`; `cis θ = e^{iθ}`.
1. There is a Borel map `G` of the pair of paths to (field, curve), and a Borel map `S` to the decorated surface, chosen before the
   probability space, such that for every embedding of the cone almost surely `(h, η)` is `G(L, R)` moved by some `z ↦ a z`, `a ≠ 0`, and
   the decorated surface of `(h, η)` is `S(L, R)`.
2. In the normal embedding, where the scale is read from the field, `(h, η)` is a Borel function of `(L, R)` up to a rotation. This is the
   statement of the paper.

*Difference from the paper.* The scale of the embedding must be fixed for "up to a rotation"; see `item_1_11_scale`. -/
theorem item_1_11 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∃ (G : (ℝ → ℝ × ℝ) → PlaneField × Contour) (S : (ℝ → ℝ × ℝ) → DSphere γ 1), Measurable G ∧ Measurable S ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (∃ a : ℂ, a ≠ 0 ∧ (h x, η x) = similar γ a (G (Z x))) ∧ onSphere₁ γ (h x) (η x) = S (Z x)) ∧
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) :=
  ⟨Full.item1_11_any γ hγ, Full.item1_11 γ hγ⟩

/-- **Theorem 1.11 for one half.** In the setting of Theorem 1.9 fix a time `a` and look at the past `η((-∞, a])` or at the future `η([a, ∞))`,
as a quantum surface of its own with its part of the curve. This half is almost surely determined by the changes of the two boundary lengths
on its own side of the time `a`; the other half of the path `(L, R)` is not needed.

*In Lean:* `e` is the side: `.left` (sign `-1`) for the past, `.right` (sign `1`) for the future. There is a Borel map `G`, chosen before
the probability space, such that for every embedding of the cone, almost surely:
1. the half has a list `r` of its components with field and curve (`IsHalf`);
2. for every such list the ordered chain of decorated surfaces is `G` of the path `u ↦ Z_{a ± u} - Z_a`, `u ≥ 0`, where `Z = (L, R)`.

*Difference from the paper.* This is not a part of the theorem in the paper. The paper uses it for `a = 0` and the future, in the proof of
Theorem 1.15. -/
theorem item_1_11_halves (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (e : Side) :
    ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (∃ r, IsHalf γ (h x) (η x) a e r) ∧
          ∀ r, IsHalf γ (h x) (η x) a e r → beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) :=
  halves_any γ hγ a e

/-- **Theorem 1.11, why the scale must be fixed.** Move the cone in the normal embedding, with its curve, by an independent random dilation
`z ↦ a z`, where `a` is `1` or `2` with probability `1/2` each. The result is again a `γ`-quantum cone with its curve.

*In Lean:* 1. The pair of lengths has not changed. 2. No Borel function of the pair gives the moved curve up to a rotation. So for an
arbitrary embedding "up to a rotation" would be false, and "up to `z ↦ a z`" is the right statement. -/
theorem item_1_11_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : Ω → ℝ) (ha : Measurable a) (hi : IndepFun a (fun x => (h x, ξ x)) P)
    (h1 : P (a ⁻¹' {1}) = 1 / 2) (h2 : P (a ⁻¹' {2}) = 1 / 2) :
    let p := fun x => similar γ (a x) (h x, quantumCurve γ (h x) (ξ x))
    (∀ᵐ x ∂P, lengthPair γ (p x).1 (p x).2 = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) ∧
      ¬∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ x ∂P, ∃ θ : ℝ, (p x).2 = rotate θ (G (lengthPair γ (p x).1 (p x).2)) :=
  MoT.Pf.SfcItem11s.item1_11_scale γ hγ P h ξ hC a ha hi h1 h2

/-- **Remark 1.12.** Observe `(L, R)` only at the times which are multiples of `1/n`. As `n → ∞` the conditional law of the decorated surface
`(h, η)` given these observations becomes deterministic.

*In Lean:* `f` is any bounded Borel function of the decorated surface. There are Borel functions `g n` of the observations
`(Z(j/n))_{j ∈ ℤ}`, chosen before the probability space, such that for every embedding of the cone the mean square distance of `f(h, η)` and
`g n` tends to `0`. The best `g n` is the conditional mean, so this says that the mean conditional variance of every such `f` tends to `0`.

*Difference from the paper.* The meshes `1/n` need not be nested. The last sentence of the remark, on the analogue for Euclidean area (a
theorem of Holden and Sun), is a theorem of its own, `MoT.N23.item_1_12_last`. The other sentences of the remark compare methods of proof and contain no claim. -/
theorem item_1_12 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (f : DSphere γ 1 → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        Tendsto (fun n : ℕ => eLpNorm (fun x => f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0) :=
  Full.item1_12_any γ hγ f hf hb

/-- **Proposition 1.13, for a Brownian motion.** Let `4 < K < 8` and let `Z = (L, R)` on `[0,∞)` be a planar Brownian motion with the covariance
of (1.8) for `κ' = K`, of any speed `σ²`. A time `t` is ancestor free if no `s ∈ (0,t)` satisfies `L_r > L_s` and `R_r > R_s` for all
`r ∈ (s,t]`. Let `t(s)` be the first time at which the local time of the set of ancestor free times exceeds `s`. Then `L_{t(s)}` and
`R_{t(s)}` are independent totally asymmetric `K/4`-stable processes.

*In Lean:* there is a random clock `ℓ` with:
1. `ℓ_t` is measurable for each `t`.
2. Almost surely `ℓ` is continuous and nondecreasing, goes from `0` to `∞`, and increases exactly at the ancestor free times.
3. Almost surely `ℓ_t = Γ(1 - K/8) lim δ^{K/8} #{gaps longer than δ before t}`, locally uniformly in `t`. This makes it *the* local time.
4. With one constant `c > 0`, for every multiple `a ℓ`, `a > 0`: the two processes at the inverse `t(s)` of `a ℓ` are independent, both with
   `E e^{-λ X_s} = e^{(c/a) s λ^{K/4}}`, `λ ≥ 0`: they are `K/4`-stable, have only upward jumps, and have the same law.

*Difference from the paper.* The sign of the jumps and the equality of the two laws are said. -/
theorem item_1_13_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {K : ℝ}
    (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) (hZ : Lev.IsPlanarBM σ (-Real.cos (4 * π / K)) Z P) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, Lev.IsClock (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
      (∀ᵐ ω ∂P, Lev.GapClock (K / 8) (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
        Lev.IsPosStablePair (K / 4) (c / a) (fun s ω => Z (Lev.invR (fun u => a * ℓ u ω) s) ω) P :=
  Full.item1_13 hK hσ hZ

/-- The range `√2 < γ < 2` is the range `4 < κ' < 8`. -/
theorem kappa'_range {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : 4 < kappa' γ ∧ kappa' γ < 8 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 : 2 < γ ^ 2 := by nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2, Real.sqrt_nonneg 2]
  unfold kappa'
  exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by rw [div_lt_iff₀ (by linarith)]; linarith⟩

/-- **Proposition 1.13.** Let `√2 < γ < 2`, that is `4 < κ' < 8`, and let `(L, R)` be the pair of boundary lengths of Theorem 1.9 on `[0,∞)`. At
the inverse local time `t(s)` of the set of ancestor free times the processes `L_{t(s)}` and `R_{t(s)}` are independent totally asymmetric
`κ'/4`-stable processes.

*In Lean:* for every embedding of the cone, `Z_t = (L, R)(v t)`, with a deterministic speed `v > 0` as in Theorem 1.9. The clauses on `ℓ`
are those of `item_1_13_brownian` with `K = κ'`.

*Difference from the paper.* The range of `γ` is that of Section 1.4.2 of the paper, where the proposition stands; for `γ ≤ √2` there are no
ancestors. -/
theorem item_1_13 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ v > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let Z := fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (v * t)
      ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ x ∂P, Lev.IsClock (Lev.ancFree (Lev.path Z x)) (Lev.path ℓ x)) ∧
        (∀ᵐ x ∂P, Lev.GapClock (kappa' γ / 8) (Lev.ancFree (Lev.path Z x)) (Lev.path ℓ x)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
          Lev.IsPosStablePair (kappa' γ / 4) (c / a) (fun s x => Z (Lev.invR (fun u => a * ℓ u x) s) x) P :=
  have ⟨v, hv, B⟩ := Full.item1_10_any γ ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  ⟨v, hv, fun P h ξ hC =>
    have := hC.prob
    Full.item1_13 (kappa'_range hγ) one_pos (S31B1.planar_of_pair (B P h ξ hC).1 (by rw [abs_neg]; exact Real.abs_cos_le_one _))⟩

end MoT.Items
