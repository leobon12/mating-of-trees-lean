import MoT.LevRegen
import MoT.LevCone

/-!
# Section 2: the forms of 2.B6, 2.B7 and 2.C7 which later sections use (statements; the proofs are open)

## 2.B6 (a) to (d): what the note adds to Lemma 2.1

`docs/reading/sections-01-02.md`, node B6; `paper/proof.tex`, proof of `l:range`. The main part is typed already: `lemma_2_1`
and `localTime_unique` of `MoT.LevRegen`; it is not repeated here. All theorems below are about any `ℓ` with `IsLocalTime`.

* (a) `localTime_stop`: for each `v`, `T_{v-}` is a stopping time, `T_{v-} = T_v`, `ℓ(T_v) = v`, and `T_v ∈ F`.
  The space is not complete and `ℓ` is a clock only almost surely, so `invL (path ℓ ω) v` itself need not be measurable:
  "is a stopping time" is typed as "is almost surely equal to a stopping time `S`".
* (b) `localTime_shift` (`β < 1`): the count formula holds after every point `s` of `F` at once, with the clock `ℓ_{s+·} - ℓ_s`.
  It is `GapClock`, not `IsClock`: if `s` is the left end of a gap then `0` is in `F - s` and the clock is flat there.
* `localTime_one` (`β = 1`, from the docstring of `lemma_2_1`): `F = [0,∞)` and `ℓ_t = t`.
* (c) `localTime_law`: `(F, ℓ)` has the law of `(F*, L)`, for any subordinator `T*` with exponent `q^β` on any space
  (for `β < 1` the Poisson sum of 2.B3 is one, by `sub_stable`).
* (d) `localTime_perfect` (`β < 1`): `F` has no isolated point.

## 2.B7: the marks of the gaps (Lemma 2.2, general form)

One theorem, `lemma_2_2_cadlagPath`, for a càdlàg observed process. It differs from `lemma_2_2_cadlag` (LevGood) in the
space of the marks: càdlàg paths instead of all functions `ℝ≥0 → E`. With the product σ-algebra on all functions the map
`(e,s) ↦ e s` is not measurable and the càdlàg functions are no measurable set, so 32.L3 (`∫_0^ζ G(rev_s e, e_s) ds`)
cannot be written with that mark. On `CadPath E` the evaluation is measurable (`measurable_cadEval`, proved here).

What the rows which use 2.B7 take from it:
* 2.2, 4.B3, 2.C8b, 2.C9, 2.C10 (continuous observed process): `lemma_2_2` of LevRegen as it stands, with marks in
  `C(ℝ≥0,E)`, a Polish space (2.C10 needs this to disintegrate). It is the image of the theorem below; nothing is restated.
* 24.N2, 26.Tr6: the Poisson property and the tail of the lifetimes.
* 32.L3, 32.L4, 32.L6 (càdlàg, final jump kept): the theorem below. Marks on the jumps are attached afterwards by the
  marking theorem (2.B1b), so the "further version with a marked point process" of the notes is not stated.
Not part of 2.B7: that `F` is Lebesgue null and `T_v` the sum of the lifetimes (2.B3/2.B5, 32.L5), and independence of
the marks after a label from the past (from `IsRegen.restart` at `T_v`).

## 2.C7: simultaneous records

`docs/reading/sections-01-02.md`, node C7; `θ > π/2`, that is `0 < ρ < 1`. `F_* = simMin (path Z ω)`.

Typed already and not repeated: (a) that `(F_*, Z)` satisfies `IsRegen`, with the index `1 - p/2`, is `MoT.Lev.simMin_regen`
(`drafts/MoT/LevRecord.lean`); it contains: a.s. `F_*` is closed, contains `0` and is unbounded.

* `isClosed_simMin`: (a) `F_*` is closed for every continuous path.
* `simMin_no_isolated`: (b) a.s. no point of `F_*` is isolated.
* `simMin_zero_lim`: (c) a.s. `0` is a limit of points of `F_* ∩ (0,∞)`.
* `simMin_lim_stopping`: (c) the same after every finite stopping time `S`, for the increments from `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal

namespace MoT.Sec2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

theorem localTime_stop {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) (v : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, S ω = invL (path ℓ ω) v ∧ invL (path ℓ ω) v = invR (path ℓ ω) v ∧
        ℓ (invR (path ℓ ω) v) ω = v ∧ S ω ∈ F ω := by
  sorry

theorem localTime_shift {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∀ᵐ ω ∂P, ∀ s ∈ F ω, GapClock β (shiftSet (F ω) s) (fun t => ℓ (s + t) ω - ℓ s ω) := by
  sorry

theorem localTime_one {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X 1 ℓ P) :
    ∀ᵐ ω ∂P, F ω = univ ∧ ∀ t, ℓ t ω = t := by
  sorry

theorem localTime_law {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}
    {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P)
    {T : ℝ≥0 → Ω' → ℝ≥0} (hT : IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P') :
    IdentDistrib (fun ω => (next (F ω), path ℓ ω))
      (fun ω => (next (closure (Set.range fun v => T v ω)), fun t => invR (fun v => T v ω) t)) P P' := by
  sorry

theorem localTime_perfect {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∀ᵐ ω ∂P, Perfect (F ω) := by
  sorry

end MoT.Sec2

end

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Càdlàg paths, with the σ-algebra of the evaluations. -/
abbrev CadPath (E : Type*) [TopologicalSpace E] := {e : ℝ≥0 → E // IsCadlag e}

/-- A function as a càdlàg path; `0` if it is not càdlàg. -/
noncomputable def toD (f : ℝ≥0 → E) : CadPath E := if h : IsCadlag f then ⟨f, h⟩ else ⟨fun _ => 0, continuous_const.isCadlag⟩

/-- The mark of the gap with label `v`: the increment path with the value at the closing time, and the lifetime. -/
noncomputable def gapMarkC (ℓ : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (v : ℝ≥0) : CadPath E × ℝ≥0 :=
  (toD (piece x (invL ℓ v) (invR ℓ v)), invR ℓ v - invL ℓ v)

/-- The evaluation of a càdlàg path is jointly measurable: limit from the right along dyadic times. -/
theorem measurable_cadEval [BorelSpace E] : Measurable fun q : CadPath E × ℝ≥0 => q.1.1 q.2 := by
  set d : ℕ → ℝ≥0 → ℝ≥0 := fun n s => (⌈s * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n with hd
  have hm : ∀ n, Measurable fun q : CadPath E × ℝ≥0 => q.1.1 (d n q.2) := by
    intro n
    have h1 : Measurable fun p : CadPath E × ℕ => p.1.1 ((p.2 : ℝ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)).comp measurable_subtype_coe
    exact h1.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).nat_ceil))
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun q => ?_)
  have hge : ∀ n, q.2 ≤ d n q.2 := fun n => by
    rw [hd]; exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
  have hle : ∀ n, d n q.2 ≤ q.2 + (1 / 2) ^ n := fun n => by
    rw [hd]; dsimp only
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    norm_num
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hlim : Tendsto (fun n => d n q.2) atTop (𝓝[≥] q.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    have h0 : Tendsto (fun n : ℕ => q.2 + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 q.2) := by
      simpa using tendsto_const_nhds.add
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle
  exact ((continuousWithinAt_Ioi_iff_Ici.1 (q.1.2.isRightContinuous q.2)).tendsto).comp hlim

/-- **2.B7, Lemma 2.2 with jumps.** For `β < 1` the points `(label, increment path with its end value, lifetime)` of the gaps
form a Poisson process with intensity `dv n(de, dζ)`; `n(ζ > t) = t^{-β}/Γ(1-β)`; `n`-almost every path starts at `0` and is
constant from `ζ` on; only finitely much mass has a path leaving a ball. -/
theorem lemma_2_2_cadlagPath {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure (CadPath E × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      (∀ᵐ q ∂n, q.1.1 0 = 0 ∧ ∀ u, q.2 ≤ u → q.1.1 u = q.1.1 q.2) ∧
      (∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1.1 u‖} < ⊤) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path X ω))) (leb.prod n) P := by
  sorry

end MoT.Lev

namespace MoT.Sec2C7

open MoT.Lev

theorem isClosed_simMin {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) : IsClosed (simMin z) := by
  sorry

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

theorem simMin_no_isolated (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ t ∈ simMin (path Z ω), ∀ ε : ℝ≥0, 0 < ε →
      ∃ u ∈ simMin (path Z ω), u ≠ t ∧ u < t + ε ∧ t < u + ε := by
  sorry

theorem simMin_zero_lim (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (path Z ω), 0 < u ∧ u < ε := by
  sorry

theorem simMin_lim_stopping (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (fun t => Z (S ω + t) ω - Z (S ω) ω), 0 < u ∧ u < ε := by
  sorry

end MoT.Sec2C7
