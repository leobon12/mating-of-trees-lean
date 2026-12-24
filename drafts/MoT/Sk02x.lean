import MoT.Sk02xDef

/-!
# 2.C10, 2.C11, 2.coneExc: statements of the open pieces (proofs open)

Text 04-cone 135-191 (Theorem 2.4), 236-337 (Lemma 2.6); report `reader/R01.md`, nodes C8b, C10, C11. The joins are in `Sk02xJoin.lean`.
`p = expo ρ`, `θ = angle ρ = π/p`; marks in the coordinates of the quadrant. `n` is the intensity of the marks of the gaps (Lemma 2.2);
it is determined by `hn` (`S02C9.gap_unique_measure`).

* `n2_C8b_x` (belongs to the other group): 2.C8b (e), the joint law under `n` of a window of the path and of the end point.
* `n2_C10a`: `n` in polar form: size of the end point times the law of the normalized mark (`IsShape`).
* `n2_C10b`: the normalized laws, scaled to size `l`, are the cone excursions to `l e_b`, for every `l > 0`.
* `n2_C10c`: given the sampled path the marks are independent with these laws.
* `n2_coneExc`: there is at most one cone excursion law to a given point. (Existence for `0 < ρ` is proved in the join from C10a, C10b.)
* `n2_coneExc_swap`: exchange of the two coordinates; for the users in Section 26, not for a numbered result.
* `n2_C11`: the index is `1` for `θ ≤ π/2`. (For `θ > π/2`: `S02C9.sampled_index`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.Sk02x

section Setting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **2.C8b (e)**, the part which 2.C10 needs and `Sec2.gapMeasure` does not contain. THEIRS (the other group proves 2.C8b).
Text 04-cone 256-300, report R01 C8b (d), (e). With one constant `H > 0` (`H = n_1(h)`) for both axes: the end point has on the axis `b`
the density `H j(r) dr`, and for ages `0 < s`, `s + t` the path in whitened coordinates on `[s,s+t]` together with the end point `x e_b`
has the "law" `H f_s(y) dy`, then the killed Brownian motion from `y` for the time `t`, then `J_ξ` at its last position, `ξ = A(x e_b)`.
`r = |ξ| = x |A e_b|`, so `dr = |A e_b| dx`. By the Markov property of the killed motion this contains all finite dimensional densities.
Suppliers: 2.B6, 2.B7, 2.C0, 2.C1, 2.C3, 2.C4, 2.C5, 2.C8a. -/
theorem n2_C8b_x (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    ∃ H : ℝ, 0 < H ∧ ∀ (b : Bool) (A : Set ℝ), MeasurableSet A → A ⊆ Ioi 0 →
      n {q | q ∈ Ax b ∧ cr b (endp q) ∈ A} =
          ∫⁻ x in A, ENNReal.ofReal (H * exitVertex (expo ρ) ‖whiten σ ρ (axPt b x)‖ * ‖whiten σ ρ (axPt b 1)‖) ∧
        ∀ s t : ℝ≥0, 0 < s → ∀ Φ : C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
          ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
              (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
            ∫⁻ x in A, ENNReal.ofReal (H * ‖whiten σ ρ (axPt b 1)‖) *
              ∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
                killedInt (angle ρ) t y (fun z => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t))) := by
  sorry

/-- **2.C10, first part: polar form of the gap measure.** Text 04-cone 328-337, report R01 C10 (its proof, first line).
`c` is the speed of the sampled path (`S02C9.sampled_stable` with `a = 1`), so `c c_p l^{-1-p} dl` is the jump measure on each axis.
`μ_b` is the image under `S_{1/|J|}` of `n( · | J on axis b, |J| > 1)`; by the scaling of `n` the normalized mark is independent of the size.
Suppliers: 2.C8b (`Sec2.gapMeasure`), 2.C9 (`S02C9.exists_exit`, `const_unique`), 2.C5 (`S02C9.ae_good_n`: end points on the axes). -/
theorem n2_C10a (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    (hs : IsPosStablePair (expo ρ) c (fun v ω => Z (invR (path ℓ ω) v) ω) P) :
    ∃ μ : Bool → Measure Mk, IsShape ρ c n μ := by
  sorry

/-- **2.C10, second part: the densities at every size.** Text 04-cone 283-300, report R01 C10 (last clause). The normalized law scaled to
the size `l` is the normalized Brownian excursion of the quadrant to the point `l e_b`, for every `l > 0` and not only for almost every one.
Suppliers: 2.C8b (e) (`n2_C8b_x`), 2.C4 and 2.C5 (inside the quadrant before the end), scaling of `entrance`, `killedInt`, `exitDens`. -/
theorem n2_C10b (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) (b : Bool) {l : ℝ} (hl : 0 < l) :
    IsConeExc σ ρ (axPt b l) (shapeLaw μ (axPt b l)) := by
  sorry

/-- **2.C10, third part: conditional independence.** Text 04-cone 238-246 and 330-337, report R01 C10. Given
`𝓢 = σ(Z(T_v) : v ≥ 0)` the marks of the gaps are independent, the one with the jump `J_v` has the law `(S_l)_* μ_b`, `J_v = l e_b`.
Suppliers: 2.B1b (`POIA.marks_apply` for the points (label, `J`) and the kernel `shapeLaw μ`), 2.C9 (`S02C9.sampled_same`, `sampled_jumps`). -/
theorem n2_C10c (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) {c : ℝ} (hc : 0 < c)
    {μ : Bool → Measure Mk} (hμ : IsShape ρ c n μ) :
    CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun ω => Z (invR (path ℓ ω) v) ω) inferInstance)
      (fun ω => gapLabels (path ℓ ω)) (fun v ω => gapMark (path ℓ ω) (path Z ω) v)
      (fun v ω => shapeLaw μ (sampledJump (path ℓ ω) (path Z ω) v)) := by
  sorry

/-- **2.C11: for `θ ≤ π/2` the index is `1`.** Text 04-cone 172-174, report R01 C11: if `β < 1`, then `β = p/2 ≥ 1`.
Suppliers: 2.C8b (`Sec2.gapMeasure`), 2.2 for the existence of `n`, 2.3 (`Pf.S02_C5.lemma_2_3`). -/
theorem n2_C11 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ ≤ 0) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (hβ : 0 < β ∧ β ≤ 1)
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) : β = 1 := by
  sorry

end Setting

/-- **2.coneExc, uniqueness.** Text 04-cone 298-300 ("such tests at rational times determine the paths, since the lifetime is the supremum
of the interior times and we retain the endpoint"). The events `{s + t < ζ, window on [s,s+t] ∈ B}` are stable under intersection
and, with the clauses `start`, `life`, `stop`, generate everything up to null sets; `whiten` is injective. No supplier. -/
theorem n2_coneExc {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) {μ ν : Measure Mk}
    (hμ : IsConeExc σ ρ w μ) (hν : IsConeExc σ ρ w ν) : μ = ν := by
  sorry

/-- **Exchange of the coordinates** (added; for "the reflected statement" in Section 26, reports R10 Tr15). In whitened coordinates it is
the reflection of the sector at its bisector, which preserves Brownian motion, `h`, and exchanges the two rays. No supplier. -/
theorem n2_coneExc_swap {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) {μ : Measure Mk}
    (hμ : IsConeExc σ ρ w μ) : IsConeExc σ ρ w.swap (μ.map swapMark) := by
  sorry

end MoT.Sk02x
