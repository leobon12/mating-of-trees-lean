import MoT.Num.N23_chaos_chart
import MoT.Num.N23_5_lengthDef
import MoT.Anc3Def

/-! # Lemma 23.5, the definitions of its two sentences

Text: "On compact interior parts of an independent ordinary chord, `M_h = c_k ν_h` for some deterministic `0 < c_k < ∞`, where `ν_h` is
ordinary bank length from either side. It suffices that locally the field is an independent GFF up to a continuous addition."

`ExistsAt` is the first sentence for the free field of the plane, with the content measure of the chord in the conclusion. `LocalAt` is the
second sentence: the field `k` is given on an open part `V` of `ℍ` only; its law is in the class `Anc.LocGFF` ("locally a GFF plus a
continuous function"); it is independent of the chord; and a further continuous addition `φ` on any smaller open set may depend on
everything. The constant `c` is a parameter, so that one constant serves both. `IsLengthIn` is the length of the part of the chord in `V`; it
asks that the limits exist, so no default value enters. This file has definitions only; the theorems are in `N23_5l_Main.lean`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- The times at which `A` is in `V`. -/
def timesIn (A : Curve) (V : Window) : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | A.run t ∈ onSphere V}

/-- The part of the half-plane which the chart `F` sends into `V`. -/
def chartWin (F : SphereMap) (V : Window) : Window := win (IGBlueprint.H ∩ localCoord F ⁻¹' points V)

/-- `ν` is the length of the part of `A` in `V`, for a field `k` on `V`, from both sides. In every shore chart `F` and on every arc `J` of
it whose times are in `V`, the length on the edge `J` exists as a limit, and it is `ν`. The field in the chart is known on `chartWin F V`,
which contains a half-disk at each point of `J`. No mass off `V`, and none at times which a side does not see. -/
structure IsLengthIn (γ : ℝ) {V : Window} (k : Fld V) (A : Curve) (ν : Measure ℝ) : Prop where
  supp : ν (timesIn A V)ᶜ = 0
  seen : ∀ i, ν (Sfc.seen A i)ᶜ = 0
  chart : ∀ i F J u, Sfc.ShoreChart A i F J u → u '' J ⊆ timesIn A V →
    QuantumZipper.IsVagueLimitOnR J (Anc.edgeSeq γ (chg γ (chartWin F V) (localCoord F) k))
      (Anc.edgeLen γ J (chg γ (chartWin F V) (localCoord F) k)) ∧
    ν.restrict (u '' J) = ((Anc.edgeLen γ J (chg γ (chartWin F V) (localCoord F) k)).restrict J).map u

/-- The conclusion for one field `k` on `V`, one curve and its content measure `m`. -/
def Prop235 (γ : ℝ) (c : ℝ≥0) {V : Window} (k : Fld V) (A : Curve) (m : Measure ℝ) : Prop :=
  ∃ (M : Measure ℂ) (ν : Measure ℝ), QuantumZipper.IsVagueLimitOn (points V) (chaosOn γ k (m.map (point A))) M ∧
    IsLengthIn γ k A ν ∧ M = (c : ℝ≥0∞) • ν.map (point A)

/-- The statement `n23_5` with the constant `c`: for every content measure of the chord. -/
def StepAt (γ : ℝ) (c : ℝ≥0) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
    HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
    ∀ᵐ x ∂P, ∀ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m →
      ∃ (M : Measure ℂ) (ν : Measure ℝ),
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
        Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
        M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x))

/-- **23.5, first sentence**, with the constant `c`: free field of the plane plus any continuous function, and an independent chord. Almost
surely the chord has a content measure `m`, the chaos over `m` converges in `ℍ` to some `M`, one `ν` is the length from both sides, and `M = c ν`. -/
def ExistsAt (γ : ℝ) (c : ℝ≥0) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (φ : Ω → ℂ → ℝ),
    HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P → (∀ x, Continuous (φ x)) →
    ∀ᵐ x ∂P, ∃ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m ∧
      ∃ (M : Measure ℂ) (ν : Measure ℝ),
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x + regular ⊤ (φ x)) (m.map (point (A x)))) M ∧
        Sfc.IsCommonLength γ (g x + regular ⊤ (φ x)) (A x) ν ∧
        M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x))

/-- **23.5, second sentence**, with the constant `c`. `k` is a field on an open `V ⊆ ℍ`, locally a GFF plus a continuous function
(`Anc.LocGFF`), and independent of the chord. Almost surely, for all open `W ⊆ V` and all `φ` continuous on `W` at once, `M = c ν` holds on `W` for
`k + φ`. `φ` may depend on everything and may explode at the edge of `W`. Other curves need the change of coordinates, which is not part of this. -/
def LocalAt (γ : ℝ) (c : ℝ≥0) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Window)
    (k : Ω → Fld V) (A : Ω → Curve),
    V ≤ hWin → AEMeasurable k P → Anc.LocGFF V (P.map k) → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun k A P →
    ∀ᵐ x ∂P, ∃ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m ∧
      ∀ (W : Window) (φ : ℂ → ℝ), W ≤ V → ContinuousOn φ (points W) →
        Prop235 γ c (restrictField W (k x) + regular W φ) (A x) m

end MoT.N23.Local
