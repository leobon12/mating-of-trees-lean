import MoT.SrfGroup
import MoT.SrfFan
import IGBlueprint.S76WeldingData
import IGBlueprint.Lib.N73_1FinKer

/-!
# Open obligations about the words

These are not numbered statements of the text. They say that the words of the files `Srf*.lean` are
neither empty nor trivial. Bodies are `sorry`, except where a proof is given.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-! ## 1. Existence of the ingredients -/

/-- The lateral field of the half-plane exists (text §3.2). Without this `gaussField` is a point mass. -/
theorem exists_latH : ∃ P, IsGaussField hWin latH P := by sorry

/-- The lateral field of the plane exists. -/
theorem exists_latC : ∃ P, IsGaussField ⊤ latC P := by sorry

theorem gaussField_spec {U : Window} {G : ℂ → ℂ → ℝ} (H : ∃ P, IsGaussField U G P) :
    IsGaussField U G (gaussField U G) := by
  unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec

/-- The construction gives a Poisson point process in the sense of LevBasic. It implies
`Lev.exists_poisson`. -/
theorem isPoisson_poissonSeq {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X)
    [SigmaFinite μ] : Lev.IsPoisson pointMeasure μ (poissonSeq μ) := by sorry

/-- The bead measure is `σ`-finite, on the maximum. -/
theorem sigmaFinite_beadMeasure {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    SigmaFinite (beadMeasure γ c) := by sorry

/-! ### The maps which define the laws are measurable (else `Measure.map` would be a point mass) -/

theorem aemeasurable_thick {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    AEMeasurable (fun p : TwoSided × HField => radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2)
      (fieldSample hWin latH) := by sorry

theorem aemeasurable_cone {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    AEMeasurable (fun p : TwoSided × PlaneField => radField γ (firstHit 1 (coneDrift γ W) p.1) p.2)
      (fieldSample ⊤ latC) := by sorry

theorem aemeasurable_bead {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    AEMeasurable (beadOf γ c (U := hWin) 2) ((fieldSample hWin latH).prod (maxInt 2 c)) := by sorry

theorem aemeasurable_sphere {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) :
    AEMeasurable (beadOf γ c (U := ⊤) 1) ((fieldSample ⊤ latC).prod (maxInt 1 c)) := by sorry

/-! ### The laws of the curves are probability measures -/

theorem asProb_adjLaw {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))) =
      oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))) := by
    unfold oneCurve; infer_instance
  exact asProb_eq _

theorem isProbabilityMeasure_wpTrace {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have := (Lib.N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
  unfold wpTrace; infer_instance

/-- The boundary data of the fan are admissible, the curves are measurable functions of the field. -/
theorem fanLaw_spec {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    (fanData γ (∑ i, w i)).valid ∧ IsProbabilityMeasure (fanLaw γ w) ∧
      ∀ θ, AEMeasurable ((fanData γ (∑ i, w i)).line (γ ^ 2) 0 θ) (fanData γ (∑ i, w i)).law := by
  sorry

/-- For one curve the fan is the curve of DMS 1.2, so item 1.3 with `n = 1` is item 1.2. -/
theorem fanLaw_one {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    fanLaw γ ![W₁, W₂] = oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := by sorry

/-! ## 2. Area and length (text Lemma 3.1, §4.3) -/

/-- The area exists as a limit, is diffuse with full support, and follows, on one event, every
continuous addition and every conformal chart: "One Borel choice made from the distribution on the open
domain commutes almost surely with all conformal changes of chart." -/
structure AreaReadings (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  limit : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)
  diffuse : diffuseSupport (points U) (qArea γ h)
  add : ∀ u : ℂ → ℝ, ContinuousOn u (points U) →
    qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))
  chart : ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V U → ∀ B ⊆ points V, MeasurableSet B →
    qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B)

/-- The same for the length on the two rays; charts are those which carry an open part `I` of the real
line into the real line. -/
structure LengthReadings (γ : ℝ) (h : HField) : Prop where
  limit : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h)
  diffuse : diffuseSupport {0}ᶜ (qLen γ h)
  add : ∀ u : ℂ → ℝ, ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0} →
    qLen γ (h + regular hWin u) =
      (qLen γ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))
  chart : ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → ∀ I : Set ℝ, IsOpen I → ∀ g : ℝ → ℝ,
    (∀ x ∈ I, g x ≠ 0 ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) →
    ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ h) B = qLen γ h (g '' B)

/-- Every bead of a wedge has its area and its length; initial pieces of a bank are finite. -/
theorem ae_wedge_area_length {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → AreaReadings γ h ∧ LengthReadings γ h ∧
      (∀ x, qArea γ h (Metric.ball 0 x) < ⊤) ∧ ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤ := by sorry

theorem ae_cone_area {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ h ∂coneField γ W, AreaReadings γ (restrictField deletedPlane h) ∧
      (∀ x, planeArea γ h (Metric.ball 0 x) < ⊤) ∧ planeArea γ h univ = ⊤ := by sorry

/-- The area is the one of the circle averages (DMS (1.1)), as the library `IGBlueprint` has it. -/
theorem ae_qArea_eq_areaLimit {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → qArea γ h = areaLimit γ h := by sorry

/-- A thick wedge has two infinite banks. -/
theorem ae_thick_bank {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    ∀ᵐ h ∂thickField γ W, qArea γ h univ = ⊤ ∧ ∀ s, bankTotal γ h s = ⊤ := by sorry

/-- A thin wedge: labels are positive, different, and densely ordered; beads have finite area and
length; "the prefix on a bank" is finite, and the whole bank is infinite. -/
theorem ae_thin {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ W,
      (∀ i, (r i).isSome → 0 < lab r i ∧ qArea γ (fieldAt r i) univ < ⊤ ∧
        ∀ s, 0 < bankTotal γ (fieldAt r i) s ∧ bankTotal γ (fieldAt r i) s < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ s, (∀ T, (∑' i, if (r i).isSome ∧ lab r i ≤ T then bankTotal γ (fieldAt r i) s else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then bankTotal γ (fieldAt r i) s else 0) = ⊤ := by sorry

/-! ## 3. Surfaces -/

/-- For undecorated half-planes the quotient is equality of surfaces in the sense of DMS Def. 1.1. -/
theorem sameDisk_iff_sameSrf (γ : ℝ) (h h' : HField) :
    SameDisk γ (h, (Fin.elim0 : Fin 0 → Curve)) (h', Fin.elim0) ↔
      SameSrf γ (halfSrf h) (halfSrf h') := by sorry

theorem sameSphere_iff_sameSrf (γ : ℝ) (h h' : PlaneField) :
    SameSphere γ (h, (Fin.elim0 : Fin 0 → Curve)) (h', Fin.elim0) ↔
      SameSrf γ (planeSrf h) (planeSrf h') := by sorry

/-- Adding a constant to the field does not change the law of a wedge or of a cone (text §4). -/
theorem wedge_shift {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ) :
    HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map fun h => shift h c)) (wedge γ W) := by sorry

theorem cone_shift {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ) :
    HasLawOn (coneField γ W) (fun h => DSphere.mk γ (shift h c, (Fin.elim0 : Fin 0 → Curve)))
      (cone γ W) := by sorry

/-- The weight is a function of the law: the wedges are different surfaces. Used in item 1.3. -/
theorem wedge_injOn {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : InjOn (wedge γ) (Ioi 0) := by sorry

theorem cone_injOn {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : InjOn (cone γ) (Ioi 0) := by sorry

/-! ### Disks and spheres of a given size (text §4.3, "disintegration")

The upper bounds on `W` are those of the biasing moment: `E D^a < ∞` only for `a < 4/γ^2`. The text needs `W = 2` for
disks and `W = 4 - γ^2` for spheres. -/

theorem diskAt_spec {γ W l : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2) (hl : 0 < l) :
    IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l := by sorry

theorem sphereAt_spec {γ W A : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4) (hA : 0 < A) :
    IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A := by sorry

theorem diskField_disintegration {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧ diskField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun l =>
        ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ W / γ))).bind (diskAt γ W) := by sorry

theorem sphereField_disintegration {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4) :
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧ sphereField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun A =>
        ENNReal.ofReal (C * A ^ (-1 - 2 * coneDrift γ W / γ))).bind (sphereAt γ W) := by sorry

/-! ## 4. Cutting -/

/-- The list of the pieces exists almost surely, and the sector does not depend on its choice. -/
theorem cut_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), ∀ i, (∃ d : CutData, d.Of γ half (walls i) r) ∧
      ∀ d : CutData, d.Of γ half (walls i) r → sector γ i r = plainBeads γ d.out := by sorry

theorem coneCut_eq {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
        coneCut γ q = plainBeads γ d.out := by sorry

/-! ## 5. Bridges to the wedges and cones of the libraries -/

/-- `QuantumZipper.IsQuantumWedge γ α` is the thick wedge of weight `W = k + 2 - γ α`, in the embedding
in which the unit half-disk has area one. -/
theorem quantumZipper_wedge {γ α : ℝ} (hγ : γ ∈ Ioo 0 2) (hα : α < Q γ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → QuantumZipper.FieldSample)
    (hY : QuantumZipper.IsQuantumWedge γ α Y P) :
    ∃ c : HField → ℝ, Measurable c ∧
      (∀ᵐ h ∂thickField γ (γ ^ 2 + 2 - γ * α), 0 < c h ∧ qArea γ h (Metric.ball 0 (c h)) = 1) ∧
      ∀ (n : ℕ) (φ : Fin n → Test hWin),
        (thickField γ (γ ^ 2 + 2 - γ * α)).map
            (fun h i => chg γ hWin (mulChart (c h : ℂ)) h (φ i)) =
          P.map fun ω i => QuantumZipper.pairRaw (Y ω) (φ i) := by sorry

/-- The thin wedge of `IGBlueprint` (edition 76.4) is ours; its beads live on the strip `0 < Im z < π`. -/
theorem igBlueprint_quantumWedge {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2)
    (P : Measure BeadSequence) (hP : quantumWedge γ W P) :
    HasLawOn P (fun D => plainBeads γ fun n =>
      some ((D n).1, chg γ hWin Complex.log (D n).2.field)) (wedge γ W) := by sorry

/-- The cone of `IGBlueprint` (edition 76.3) is ours. `thinCone` reads the field off `0` only, so a point mass at `0` must be excluded: this
is the hypothesis `hN`. -/
theorem igBlueprint_cone {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W)
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) (hN : ∀ᵐ a ∂P, NegSobolev (1 / 8) a.2) :
    HasLawOn P (fun a => DSphere.mk γ (a.2, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) := by sorry

end MoT
