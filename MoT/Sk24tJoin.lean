import MoT.Sk24tJoinC
import MoT.S24N9B

/-!
# Section 24, second part, the join: 24.4, 24.5, 24.6 from the pieces

* 24.4 (`thm24_4`) from 24.N8;
* 24.5 (`thm24_5`), exactly the form `S33P1.prop24_5` which 33.P1 uses, from 24.N9b;
* 24.6 (`thm24_6`) from `limit_sample` (part C), that is from 24.N12, N13, N15, the integration lemma `n16_J1` (24.N16) and the disintegration of the disk (4.C3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.Sk24t

open MoT.Anc MoT.For

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## 24.4 -/

/-- **Lemma 24.4** (`l:palmstrip`): bead of drift magnitude `a₀` (the text has `a₀ = c` and `a₀ = d`; true for all `a₀ > 0`), a third point from
lower-bank length. (1) The point translated to `0`: the law `C e^{(b-a₀)u} du`, `G - a₀|Re ·| + b K(·,0) + u`. (2) The point at `v ∈ [1,2]` by a uniform
translation: the joint law uses `K(·,v)` and the factor `w₀(v) dv`, `w₀` continuous and strictly positive. (`tagFld`, chart `ℍ`; ends at `0, ∞`.) -/
theorem thm24_4 {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) :
    (∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ F : HField → ℝ≥0∞, Measurable F →
      ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (atTag γ 0 (h, t)) ∂qLen γ h ∂beadMeasure γ a =
        C * ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, F (tagFld γ a 0 G u) ∂freeH) ∧
    ∃ w₀ : ℝ → ℝ, Continuous w₀ ∧ (∀ v, 0 < w₀ v) ∧ ∀ F : HField × ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ v in Icc (1 : ℝ) 2, ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (atTag γ v (h, t), v) ∂qLen γ h ∂beadMeasure γ a =
        ∫⁻ v in Icc (1 : ℝ) 2, ENNReal.ofReal (w₀ v) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, F (tagFld γ a v G u, v) ∂freeH := by
  obtain ⟨⟨C, hC, hC', h⟩, -⟩ := MoT.S24BRB.n8 hγ ha
  refine ⟨⟨C, hC, hC', fun F hF => ?_⟩, fun v => C.toReal * Real.exp (γ / 2 * (γ / 2 - a) * |v|), by fun_prop,
    fun v => mul_pos (ENNReal.toReal_pos hC.ne' hC'.ne) (Real.exp_pos _), fun F hF => ?_⟩
  · rw [h 0 F hF]; simp
  · refine lintegral_congr fun v => ?_
    rw [h v (fun k => F (k, v)) (hF.comp measurable_prodMk_right), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC'.ne]

/-! ## 24.5 -/

/-- **Proposition 24.5** (`p:diskmarks`), exactly in the form which its users have. -/
theorem thm24_5 : ∀ {γ : ℝ} (hγ : Zip.Range γ) {l : ℝ} (hl : 0 < l) (F : Bead γ → ℝ≥0∞) (hF : Measurable F),
    ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (MoT.S33P1.markChart a b) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l := fun hγ _ hl F hF => (MoT.S24N9B.resample (range_two hγ) F hF).2 _ hl

/-! ## 24.6 -/

/-- Passage between two samples of the same field: `f` under `T` and `g` under `P` have the same law; `O R` is what is observed, `long R` the event. -/
theorem transfer {X Y K E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {T : Measure X} {P : Measure Y} {f : X → K} {g : Y → K} (hf : AEMeasurable f T) (hg : AEMeasurable g P)
    (he : T.map f = P.map g) {O : ℝ → K → E} (hO : ∀ R, Measurable (O R)) {ℓ : E → ℝ} (hℓ : Continuous ℓ) {long : ℝ → Set X}
    (hanti : ∀ R R', R ≤ R' → long R' ⊆ long R) (hev : ∀ R, 0 < R → long R =ᵐ[T] f ⁻¹' {k | 1 < ℓ (O R k)})
    (hpos : ∀ᶠ R in atTop, 0 < P {y | 1 < ℓ (O R (g y))}) :
    (∀ R, 0 < T (long R)) ∧ ∀ (Φ : E →ᵇ ℝ) (a : ℝ),
      Tendsto (fun R => ∫ y, Φ (O R (g y)) ∂ProbabilityTheory.cond P {y | 1 < ℓ (O R (g y))}) atTop (𝓝 a) →
      Tendsto (fun R => ∫ x, Φ (O R (f x)) ∂ProbabilityTheory.cond T (long R)) atTop (𝓝 a) := by
  have hA (R) : MeasurableSet {k : K | 1 < ℓ (O R k)} := measurableSet_lt measurable_const (hℓ.measurable.comp (hO R))
  refine ⟨fun R => ?_, fun Φ a h => h.congr' ?_⟩
  · obtain ⟨R', h1, h2⟩ := (hpos.and (eventually_ge_atTop (max R 1))).exists
    have h3 : 0 < R' := one_pos.trans_le ((le_max_right _ _).trans h2)
    refine lt_of_lt_of_le ?_ (measure_mono (hanti R R' ((le_max_left _ _).trans h2)))
    rw [measure_congr (hev R' h3), ← Measure.map_apply_of_aemeasurable hf (hA R'), he, Measure.map_apply_of_aemeasurable hg (hA R')]
    exact h1
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have hΦ : Measurable fun k => Φ (O R k) := Φ.continuous.measurable.comp (hO R)
    rw [cond_congr (hev R hR), int_cond hf (hA R) hΦ, he]
    exact int_cond hg (hA R) hΦ

theorem limit_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) (Φ : Obs →ᵇ ℝ) :
    ∫ e, Φ e ∂ProbabilityTheory.cond (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | 1 < sideOf e} =
      ∫ h, Φ (diskObs γ φ h) ∂ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h} := by
  rw [map_beadObs hγ]
  exact (int_cond (measurable_diskObs hγ φ).aemeasurable (measurableSet_lt measurable_const continuous_sideOf.measurable)
    Φ.continuous.measurable).symm

/-- The event `y > R` read from the observation. -/
theorem long_ae {γ : ℝ} (hγ : Zip.Range γ) (φ : ℕ → C(Sph, ℝ)) (H : HField → ℝ) {R : ℝ} (hR : 0 < R) :
    Sk24.longBead γ R =ᵐ[Sk24.tagBead γ] atTag γ 1 ⁻¹' {k | 1 < sideOf (tagObs γ φ H R k)} := by
  obtain ⟨-, -, ⟨hmm, hTm, hTe⟩, hban, hinv⟩ := MoT.S24N12.n12 hγ
  have hPac : IGBlueprint.normalize (tagMod γ) ≪ tagMod γ := Measure.smul_absolutelyContinuous
  have hfin' : ∀ᵐ k ∂(Sk24.tagBead γ).map (atTag γ 1), bankTotal γ k .right < ⊤ := by
    rw [hTe]
    refine bank_fin (hmm.mono_ac hPac) ?_
    filter_upwards [hPac.ae_le hban] with p hp
    have e := hp.2.2.2.2.2.2
    exact e ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top hp.2.2.2.2.1.ne hp.2.1.ne')
  filter_upwards [ae_of_ae_map hTm hfin', hinv] with p h1 h2
  have h3 := long_iff h1 hR
  have h4 : ENNReal.ofReal R < bankTotal γ p.1 .right ↔ ENNReal.ofReal R < bankTotal γ (atTag γ 1 p) .right := by rw [h2.2 .right]
  exact propext (h4.trans h3)

/-- **Proposition 24.6** (`p:disklimit`), the disk limit. `Sk24.tagBead γ` is the law of the tagged bead of 24.3, `Sk24.longBead γ R` the event `y > R`.
There is one Borel function `H` of the bead (tag at `e` by a dilation, `atTag γ 1`) so that in the coordinates `e^H (ζ - e)`, tag at `0`, with lengths
divided by `R` and areas by `R²`, area and length as measures on the compact half-plane (with `∞`, so totals included), `y/R` and the opening mark converge
jointly in law, `R → ∞`, under the law conditioned on `y > R`. The other old end is `∞` for every `R`, and the opening mark tends to `∞`. The limit is the
disk `diskField γ 2` of perimeter larger than one, in its maximum chart, tag at `0`, root at `∞`, and `y/R` tends to its perimeter.
Convergence of the two measures is tested on arbitrary sequences `φ` of continuous functions, all at once (`Obs`).
Last clauses: the perimeter of the limit has the density `(p-1) l^{-p}` on `l > 1`, `p = 4/k`; given `l` it is `diskAt γ 2 l`; and there both marks are
independent samples from normalized length (24.5): "its root has normalized length law given the intrinsic unmarked disk". -/
theorem thm24_6 {γ : ℝ} (hγ : Zip.Range γ) :
    IsProbabilityMeasure (Sk24.tagBead γ) ∧ (∀ R : ℝ, 0 < Sk24.tagBead γ (Sk24.longBead γ R)) ∧
    (∃ H : HField → ℝ, Measurable H ∧ ∀ φ : ℕ → C(Sph, ℝ),
      (∀ R : ℝ, AEMeasurable (fun q => tagObs γ φ H R (atTag γ 1 q)) (Sk24.tagBead γ)) ∧
      ∀ Φ : Obs →ᵇ ℝ, Tendsto (fun R : ℝ => ∫ q, Φ (tagObs γ φ H R (atTag γ 1 q)) ∂ProbabilityTheory.cond (Sk24.tagBead γ) (Sk24.longBead γ R)) atTop
        (𝓝 (∫ h, Φ (diskObs γ φ h) ∂ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h}))) ∧
    ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h} = (Sk24.sizeLaw (4 / γ ^ 2)).bind (diskAt γ 2) ∧
    ∀ l : ℝ, 0 < l → ∀ F : Bead γ → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, F (Bead.of γ (chg γ hWin (S33P1.markChart a b) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l := by
  have hγ' := range_two hγ
  obtain ⟨-, ⟨hm0, hmt⟩, ⟨hmm, hTm, hTe⟩, -⟩ := MoT.S24N12.n12 hγ
  obtain ⟨H, hH, main⟩ := limit_sample hγ
  have hPp := prob_norm hm0 hmt
  have tr (φ : ℕ → C(Sph, ℝ)) := transfer hTm (hmm.mono_ac Measure.smul_absolutelyContinuous) hTe (measurable_tagObs hγ' φ hH) continuous_sideOf
    (long := Sk24.longBead γ) (fun R R' h p hp => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hp) (fun R hR => long_ae hγ φ H hR) (main φ).1
  refine ⟨?_, (tr fun _ => 0).1, ⟨H, hH, fun φ => ⟨fun R => (measurable_tagObs hγ' φ hH R).comp_aemeasurable hTm, fun Φ => ?_⟩⟩,
    (per_cond hγ').2.2, fun l hl F hF => (MoT.S24N9B.resample hγ' F hF).2 l hl⟩
  · have h1 : IsProbabilityMeasure ((Sk24.tagBead γ).map (atTag γ 1)) := by
      rw [hTe]; infer_instance
    exact Measure.isProbabilityMeasure_of_map hTm
  · rw [← limit_eq hγ' φ Φ]
    exact (tr φ).2 Φ _ ((main φ).2 Φ)

end MoT.Sk24t
