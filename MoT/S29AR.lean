import MoT.S29ARA
import MoT.S29ARC
import MoT.Sk28bJoin

/-!
# Lemma 29.2, the whole numbered statement

`paper/mating-of-trees-proof`, Lemma "areaclock" (TeX lines 15926 to 15941):
"There is a constant `C_A > 0` such that for `H = h`, locally uniformly in `t` almost surely,
`m_H[0,t] = lim_{ε↓0} ε^q/(2 C_A) #{B : d_B ≤ t, |B|_H > ε}` is the inverse of `u ↦ t(u)`. The same limit is obtained with perimeters and factor
`p ε^p/(2 c_p)`. The measure gives full mass to interior visits of the chord."

* `lemma29_2`: all of it. * `lemma29_2_area`: the count by areas alone. * `lemma29_2_interior`: the last sentence alone.

`Zip.lemma29_2_perimeter` (the count by perimeters) stays as it is; it is one clause here.

**The way.** Areas: by 33.2 the disks of one side, listed by disconnection, are a Poisson process with intensity `dt ⊗ c_p l^{-1-p} dl ⊗ K_l`; the area of a
disk of perimeter `l` is `l²` times one of perimeter one, whose moment of order `q = p/2 < p` is finite; so the tail is `C_A ε^{-q}` with
`C_A = (c_p/p) E V^q` (`area_tail`), and the strong law gives the count. The estimate of the text on the disks in progress is not needed, since the list
is ordered by disconnection from the start. Interior visits: 29.N2 at a random time which is independent of the forests, and Fubini (`ae_once`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29AR

open MoT.Zip

variable {γ : ℝ}

/-- **Lemma 29.2, the count by areas** [all times]. There is one constant `C_A > 0`, which depends on `γ` only (it is chosen before the probability space, the
field and the chord), such that almost surely
1. for all `t` and all `ε > 0` only finitely many disks of area above `ε` are disconnected by the time `t`;
2. `ε^q/(2 C_A) #{B : d_B ≤ t, |B|_h > ε}` tends to the clock `natClock` as `ε ↓ 0`, locally uniformly in the capacity time `t`; `q = p/2 = 2/γ²`.
The clock is the limit of the counts by perimeters, and the inverse of `u ↦ t(u)` (`Zip.lemma29_2_perimeter`). -/
theorem lemma29_2_area (hγ : Range γ) : ∃ C_A : ℝ, 0 < C_A ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}, Setting γ P h c →
    ∀ᵐ ω ∂P, (∀ t, ∀ ε > 0, (areaSet γ (h ω, c ω) t ε).Finite) ∧
      TendstoLocallyUniformly (fun ε t => areaClockApp γ C_A (h ω, c ω) t ε) (fun t => (natClock γ (h ω, c ω) t : ℝ)) (𝓝[>] 0) := by
  obtain ⟨C, hC, ht⟩ := area_tail hγ
  refine ⟨C, hC, fun {Ω _ P h c} H => ?_⟩
  filter_upwards [ae_all_iff.2 fun e => area_clock hγ hC ht H e, MoT.Sk28.join29_1 hγ H, MoT.Sk28.join29_2 hγ H, S29N1.ae_area hγ H] with ω h1 h2 h3 h4
  have hN := h3.2.2.1
  have hc := fun e q δ => list_count (e := e) h4.1 hN q δ
  have hf : ∀ e q δ, 0 < δ → (sideSet γ (h ω, c ω) e q δ).Finite := fun e q δ hδ => encard_ne_top_iff.1 fun h5 => by
    have h6 := (h1 e).1 δ hδ (natClock γ (h ω, c ω) q)
    rw [hc, h5] at h6
    exact h6 rfl
  have hs := fun q δ (hδ : 0 < δ) => area_split (x := (h ω, c ω)) h2.2 (q := q) (δ := δ) fun e => hf e q δ hδ
  refine ⟨fun t ε hε => (hs t ε hε).1, S29N4.mean_limit h3.2.1 (h1 .left).2 (h1 .right).2 fun ε hε q => ?_⟩
  have hr : ∀ e, (cutList γ (h ω, c ω) e (Iic (natClock γ (h ω, c ω) q) ×ˢ bigArea γ ε)).toReal = (sideSet γ (h ω, c ω) e q ε).ncard := fun e => by
    rw [hc, ← (hf e q ε hε).cast_ncard_eq]; simp
  rw [areaClockApp, (hs q ε hε).2, hr, hr]
  push_cast
  field_simp

/-- **Lemma 29.2, "The measure gives full mass to interior visits of the chord"** [all times]. The measure `m_h` on the capacity axis is the image of the
Lebesgue measure under `u ↦ t(u)`. So the assertion is: almost surely, for Lebesgue almost every `u ≥ 0` the chord is at the capacity time `t(u)` at a point
of the open half-plane, and it is at this point at no other time (`OnceAt`: interior, and visited once). -/
theorem lemma29_2_interior (hγ : Range γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ᵐ u ∂Lev.leb, OnceAt (capOf (c ω)) (qnt γ (h ω, c ω) u) := by
  filter_upwards [ae_once hγ H, Sk28.qnt_eq hγ H] with ω h1 h2
  rw [h2]; exact h1

/-- The measure whose distribution function is a clock `N` with inverse `T`: the image of the Lebesgue measure under `T`. -/
theorem exists_meas {N T : ℝ≥0 → ℝ≥0} (hc : Continuous N) (hN : StrictMono N) (hT : Monotone T) (h1 : ∀ u, N (T u) = u) (h2 : ∀ t, T (N t) = t)
    {A : Set ℝ≥0} (hA : ∀ᵐ u ∂Lev.leb, T u ∈ A) : ∃ m : Measure ℝ≥0, (∀ t, m (Iic t) = N t) ∧ m Aᶜ = 0 := by
  have hm : Measurable T := hT.measurable
  refine ⟨Lev.leb.map T, fun t => ?_, ?_⟩
  · have h3 : T ⁻¹' Iic t = Iic (N t) := by
      ext u
      show T u ≤ t ↔ u ≤ N t
      rw [← hN.le_iff_le, h1]
    rw [Measure.map_apply hm measurableSet_Iic, h3, S04C0.leb_Iic]
  · have h3 : Lev.leb (T ⁻¹' Aᶜ) = 0 := hA
    obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null h3
    refine measure_mono_null (t := N ⁻¹' B) (fun t ht => hB (show T (N t) ∈ Aᶜ by rwa [h2])) ?_
    rw [Measure.map_apply hm (hc.measurable hBm), show T ⁻¹' (N ⁻¹' B) = B by ext u; show N (T u) ∈ B ↔ _; rw [h1]]
    exact hB0

/-- **Lemma 29.2 (the clock)** [all times], the whole statement. `2 < k = γ² < 4`; `h` is the wedge of weight `3k/2 - 2` in its chart and `c` an independent
chordal `SLE_K` from `0` to `∞` (`Setting`), in capacity time `t`. `B` runs through the components of the complement of the whole chord, `d_B` is the capacity
time at which `B` is disconnected from `∞`, `|B|_h` its quantum area; `p = 4/k`, `q = p/2`.
(The chart of `Setting` has the scale of the first zero of the radial part, the text the scale of the last zero. The two differ by a dilation which
depends on the field only. It multiplies the capacity time by a positive factor and changes neither areas, perimeters nor the law of the chord, so
the statement is the same in both.)
There is one constant `C_A > 0`, which depends on `γ` only, such that almost surely there is a measure `m` (the `m_h` of the text) on `[0,∞)` with:
1. `m[0,t]` is the clock `natClock` at `t`, for all `t`; in particular it is finite;
2. the counts are finite: by the time `t` only finitely many disks of area above `ε > 0` are disconnected;
3. `m[0,t] = lim_{ε↓0} ε^q/(2 C_A) #{B : d_B ≤ t, |B|_h > ε}`, locally uniformly in `t` (`areaClockApp`);
4. "the same limit is obtained with perimeters and factor `p ε^p/(2 c_p)`", locally uniformly in `t` (`clockApp`);
5. `u ↦ t(u)` is an increasing homeomorphism of `[0,∞)`, and at the capacity time `t(u)` the chord is at the common contour point of time `u` of its two
   forests (`ContourTime`);
6. `t ↦ m[0,t]` "is the inverse of `u ↦ t(u)`": both compositions are the identity;
7. "the measure gives full mass to interior visits of the chord": the times `t` at which the chord is not at an interior point, or is at a point which it
   visits also at another time, have `m`-measure zero. -/
theorem lemma29_2 (hγ : Range γ) : ∃ C_A : ℝ, 0 < C_A ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}, Setting γ P h c →
    ∀ᵐ ω ∂P, ∃ m : Measure ℝ≥0,
      (∀ t, m (Iic t) = natClock γ (h ω, c ω) t) ∧
      (∀ t, ∀ ε > 0, (areaSet γ (h ω, c ω) t ε).Finite) ∧
      TendstoLocallyUniformly (fun ε t => areaClockApp γ C_A (h ω, c ω) t ε) (fun t => (m (Iic t)).toReal) (𝓝[>] 0) ∧
      TendstoLocallyUniformly (fun ε t => clockApp γ (h ω, c ω) t ε) (fun t => (m (Iic t)).toReal) (𝓝[>] 0) ∧
      Sk28.ContourTime γ (h ω, c ω) (qnt γ (h ω, c ω)) ∧
      ((∀ u, m (Iic (qnt γ (h ω, c ω) u)) = u) ∧ ∀ t, qnt γ (h ω, c ω) (m (Iic t)).toNNReal = t) ∧
      m {t | ¬ OnceAt (capOf (c ω)) t} = 0 := by
  obtain ⟨C, hC, hA⟩ := lemma29_2_area hγ
  refine ⟨C, hC, fun {Ω _ P h c} H => ?_⟩
  filter_upwards [hA H, MoT.Sk28.join29_2 hγ H, lemma29_2_interior hγ H, Sk28.qnt_eq hγ H, Sk28.ae_contourTime hγ H] with ω h1 h2 h3 h4 h5
  rw [← h4] at h5
  obtain ⟨p1, p2, p3, -, -, p6, p7⟩ := h2
  obtain ⟨m, m1, m2⟩ := exists_meas p2 p3 h5.mono.monotone p6 p7 (A := {t | OnceAt (capOf (c ω)) t}) h3
  have e : (fun t => (m (Iic t)).toReal) = fun t => (natClock γ (h ω, c ω) t : ℝ) := funext fun t => by rw [m1]; rfl
  refine ⟨m, m1, h1.1, e ▸ h1.2, e ▸ p1, h5, ⟨fun u => by rw [m1, p6], fun t => ?_⟩, m2⟩
  rw [m1]; exact p7 t

end MoT.S29AR
