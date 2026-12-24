import MoT.Pf.S02_B7

/-!
# Section 2: the forms of 2.B6, 2.B7 and 2.C7 which later sections use (statements)

## 2.B6 (a) to (d): what the note adds to Lemma 2.1

`paper/proof.tex`, proof of `l:range`. The main part is typed already: `lemma_2_1`
and `Pf.S02_B6b.localTime_unique` of `MoT.LevRegen`; it is not repeated here. All theorems below are about any `ℓ` with `IsLocalTime`.

* (a) `Pf.S02_B6b.localTime_stop`: for each `v`, `T_{v-}` is a stopping time, `T_{v-} = T_v`, `ℓ(T_v) = v`, and `T_v ∈ F`.
  The space is not complete and `ℓ` is a clock only almost surely, so `invL (path ℓ ω) v` itself need not be measurable:
  "is a stopping time" is typed as "is almost surely equal to a stopping time `S`".
* (b) `Pf.S02_B6b.localTime_shift` (`β < 1`): the count formula holds after every point `s` of `F` at once, with the clock `ℓ_{s+·} - ℓ_s`.
  It is `GapClock`, not `IsClock`: if `s` is the left end of a gap then `0` is in `F - s` and the clock is flat there.
* `Pf.S02_B6b.localTime_one` (`β = 1`, from the docstring of `lemma_2_1`): `F = [0,∞)` and `ℓ_t = t`.
* (c) `Pf.S02_B6b.localTime_law`: `(F, ℓ)` has the law of `(F*, L)`, for any subordinator `T*` with exponent `q^β` on any space
  (for `β < 1` the Poisson sum of 2.B3 is one, by `sub_stable`).
* (d) `Pf.S02_B6b.localTime_perfect` (`β < 1`): `F` has no isolated point.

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

`θ > π/2`, that is `0 < ρ < 1`. `F_* = simMin (path Z ω)`.

Typed already and not repeated: (a) that `(F_*, Z)` satisfies `IsRegen`, with the index `1 - p/2`, is `Pf.S24_N1.simMin_regen`
(`MoT/LevRecord.lean`); it contains: a.s. `F_*` is closed, contains `0` and is unbounded.

* `Pf.S02_C7.isClosed_simMin`: (a) `F_*` is closed for every continuous path.
* `Pf.S02_C7.simMin_no_isolated`: (b) a.s. no point of `F_*` is isolated.
* `Pf.S02_C7.simMin_zero_lim`: (c) a.s. `0` is a limit of points of `F_* ∩ (0,∞)`.
* `Pf.S02_C7.simMin_lim_stopping`: (c) the same after every finite stopping time `S`, for the increments from `S`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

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
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path X ω))) (leb.prod n) P :=
  MoT.Pf.S02_B7.lemma_2_2_cadlagPath h h0 h1 hℓ

end MoT.Lev
