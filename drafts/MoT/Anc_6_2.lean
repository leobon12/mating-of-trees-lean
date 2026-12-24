import MoT.Anc6Def

/-!
# Anchor 6.2: the field beyond a cut (text Lemma 6.2, `l:mixed`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc6

/-- The observed field: the restriction of `h` to the random open set `exterior D (F ω)`. -/
def seenPatch {Ω : Type} (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) (ω : Ω) : Patch :=
  ⟨exterior D (F ω), restrictField (exterior D (F ω)) (h ω)⟩

/-- The observations of Lemma 6.2: the geometric data `𝒟` and the field on the exterior. -/
abbrev seen {Ω : Type} (𝒟 : MeasurableSpace Ω) (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) :
    MeasurableSpace Ω :=
  𝒟 ⊔ MeasurableSpace.comap (seenPatch D F h) inferInstance

/-- The same, but the field on the exterior only modulo constants. -/
abbrev seenMod {Ω : Type} (𝒟 : MeasurableSpace Ω) (D : Frame) (F : Ω → ℂ → ℂ) (h : Ω → Fld D.win) :
    MeasurableSpace Ω :=
  𝒟 ⊔ ⨆ φ : {φ : PlaneTest // ∫ z, φ z = 0},
    MeasurableSpace.comap (fun ω => (seenPatch D F h ω).read φ.1) inferInstance

end MoT.Anc6

namespace MoT.Anc

open Anc6

/-- **Lemma 6.2** (`paper/parts/08-crosscuts.tex`, lines 118 to 168). Given the geometric data `𝒟`, which
determine a component chart `F` with the geometry `FreeEnd` in the current chart `D = ℍ` or `𝔻`, let the
current field `h` be free plus the mean `eq:kernelmean`, modulo constants. Observe the field on the open
exterior of the right half-strip `F(S₊)`, "fixing its additive constant from that exterior". Then in strip
coordinates, given the observations, the field on `S₊` is `a_0(0) + d x + P_0(x,y) + G⁺`, where
`d = w/γ - γ/2`, the numbers `a_n(0)` are known, and `G⁺` is an independent mixed field.

Clauses: (0) the law of the mixed field exists; (1) the coefficients of the field in the strip have the
properties of Lemma 6.1; (2) those at the cut are known from the observations; (3), (4) `G⁺` has the law of
the mixed field and is independent of the observations; (5), (6) "the subsequent radial increments are
Brownian with drift `d` and variance rate two, independently of the fresh lateral modes" and of the
observations.

Readings and repairs (`docs/reading/sections-03-06.md`, G11):
* the observed set is the open exterior of the relatively closed right half-strip;
* all data may be random; fixed geometry is `𝒟 = ⊥`;
* `hpin` says that the additive constant is fixed from the exterior: what is observed is already known
  from `𝒟` and the exterior field modulo constants. Without it the constant could carry information about
  the field beyond the cut, and the statement would be false. It holds for each pin in the exterior, also
  one chosen from `𝒟` or from the observed field. -/
theorem anc_6_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    IsGaussField rightStrip mixKer mixField ∧
    ∀ (D : Anc6.Frame) (Ω : Type) (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
      (h : Ω → Fld D.win) (F : Ω → ℂ → ℂ) (U V : Ω → ℂ),
      FreeGiven 𝒟 P D.win D.ker (fun ω => D.mean γ (w + 2) (U ω) (V ω)) h →
      (∀ z ∈ points quantumStrip, Measurable[𝒟] fun ω => F ω z) →
      Measurable[𝒟] U → Measurable[𝒟] V →
      (∀ᵐ ω ∂P, FreeEnd D (F ω) (U ω) (V ω)) →
      ∀ _hpin : ∀ A, MeasurableSet[seen 𝒟 D F h] A → Known P (seenMod 𝒟 D F h) A,
      let H : Ω → Fld quantumStrip := fun ω => chg γ quantumStrip (F ω) (h ω)
      let d := wedgeDrift γ w
      let rad : ℝ≥0 → Ω → ℝ := fun t ω => (mode 0 (H ω) t - mode 0 (H ω) 0 - d * t) / √2
      let lat : Ω → ℕ → ℝ≥0 → ℝ := fun ω n t =>
        mode (n + 1) (H ω) t - Real.exp (-((n + 1 : ℕ) : ℝ) * t) * mode (n + 1) (H ω) 0
      (∀ᵐ ω ∂P, GoodModes (H ω)) ∧
      (∀ n, ∃ a : Ω → ℝ, Measurable[seen 𝒟 D F h] a ∧ (fun ω => mode n (H ω) 0) =ᵐ[P] a) ∧
      HasLawOn P (fun ω => fresh d (H ω)) mixField ∧
      Indep (seen 𝒟 D F h) (MeasurableSpace.comap (fun ω => fresh d (H ω)) inferInstance) P ∧
      IsBrownianReal rad P ∧
      Indep (MeasurableSpace.comap (fun ω t => rad t ω) inferInstance)
        (seen 𝒟 D F h ⊔ MeasurableSpace.comap lat inferInstance) P := by
  sorry

end MoT.Anc
