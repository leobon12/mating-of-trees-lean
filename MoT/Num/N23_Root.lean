import MoT.Num.N23_RootDef
import MoT.Num.N23_5Def
import MoT.Num.N23_6Def
import MoT.Num.N23_4Root
import MoT.Num.N23_5_chaos
import MoT.Num.N23_5_constant
import MoT.Num.N23_5_energy
import MoT.Num.N23_5_length
import MoT.Num.N23_5_proportional
import MoT.Num.N23_6_con
import MoT.Num.N23_6_continuity
import MoT.Num.N23_6_relations
import MoT.Num.N23_6_twosided
import MoT.Num.N23_cover
import MoT.Num.N23_differences
import MoT.Num.N23_image
import MoT.Num.N23_mesh
import MoT.Num.N23_ratio
import MoT.Num.N23_seed
import MoT.Num.N23_weyl
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import MoT.Pf.S17_N17_3b

/-! # 23.5, 23.6 and the last sentence of 1.12 from the content of the chord

The two statements about the Minkowski content of `SLE` which are used are `chord_content` and `content_change_of_chart`
(`N23_Chord.lean`). Every further step is a named lemma, proved in a file of its own which this file imports.
No lemma may use another statement about the content: each gets the conclusions of the two as hypotheses (`IsChordContent γ m` for
`chord_content`, `type_of% @content_change_of_chart`). 23.4, which uses no content, is `n23_4_root`; 23.6 takes from it that the
tree relations determine the curve. The theorems `n23_5_root`, `n23_6_root`, `n1_12_area_root` have the types of `n23_5`,
`n23_6`, `n1_12_area`. The definitions are in `N23_RootDef.lean`; the file which proves a lemma imports that one and not
this one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23


/-- **23.5, a.** ("locally finite p-energy"). From the second moment on dyadic squares: the content of the chord has finite
`p`-energy for every `p < d`. No probability beyond the first moment of the sum over squares. -/
theorem n23_5_energy (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ p : ℝ, 0 < p → p < dim γ → HasFiniteEnergy ((m A).map (point A)) p :=
  Piece.n23_5_energy γ hγ m hm

/-- **23.5, b.** ("Chaos on the chord".) The chaos of the free field over an independent random measure of finite `p`-energy,
`p > γ²/4`, converges, and a continuous addition `φ` multiplies the limit by `e^{γφ/2}`, for all `φ` at once. -/
theorem n23_5_chaos (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) :
    ∀ᵐ x ∂P, ∃ M : Measure ℂ, ∀ φ : ℂ → ℝ, Continuous φ →
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x + regular ⊤ φ) (ρ (A x)))
        (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) :=
  Piece.n23_5_chaos γ hγ Ω P g A ρ hρ hg hA hi he

/-- **23.5, c.** The rule for the bank length under a continuous addition. -/
theorem n23_5_length_weyl (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) :
    ∀ᵐ x ∂P, ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν → ∀ φ : ℂ → ℝ, Continuous φ →
      Sfc.IsCommonLength γ (g x + regular ⊤ φ) (A x)
        (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point (A x) t)))) :=
  Piece.n23_5_length_weyl γ hγ Ω P g A hg hA hi

/-- **23.5, d.** The chord has a common quantum length (one measure which is the length from both sides). -/
theorem n23_5_length (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) :
    ∀ᵐ x ∂P, ∃ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν :=
  Piece.n23_5_length γ hγ Ω P g A hg hA hi

/-- **23.5, the ratio argument.** A random measure on the half line whose mean density over an interval has the same law for
every interval is a random multiple of Lebesgue measure (strict convexity of `e^{-x}` on two adjacent intervals). Measure
theory only; a tool for the next lemma. -/
theorem n23_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hfin : ∀ᵐ x ∂μ, ∀ b : ℝ, ρ x (Ioc 0 b) ≠ ∞)
    (hlaw : ∀ a b : ℝ, 0 ≤ a → a < b →
      μ.map (fun x => ρ x (Ioc a b) / ENNReal.ofReal (b - a)) = μ.map (fun x => ρ x (Ioc 0 1))) :
    ∀ᵐ x ∂μ, ∃ C : ℝ≥0∞, (ρ x).restrict (Ioi 0) = C • (volume : Measure ℝ).restrict (Ioi 0) :=
  Piece.n23_ratio μ ρ hρ hfin hlaw

/-- **23.5, e.** The chaos on the chord is a multiple of its length, by a positive finite number which may still depend on
the realization. The argument of the text: on the wedge of weight four with an independent chord, moving the mark along the
chord by common length keeps the law (the zipper), and adding a constant only dilates; so the mean density over every
interval of length has one law (`n23_ratio`); then the passage to the free field, which differs locally from the wedge field
by a continuous function (`n23_5_chaos`, `n23_5_length_weyl`). -/
theorem n23_5_proportional (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (m : Curve → Measure ℝ) (hm : IsChordContent γ m) (hchart : type_of% @content_change_of_chart) :
    ∀ᵐ x ∂P, ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
        ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x)) :=
  Piece.n23_5_proportional γ hγ Ω P g A hg hA hi m hm hchart

/-- **23.5, f.** The number is one constant which depends only on `γ`: it belongs to the germ at `0` of the field and the
chord, which is trivial. -/
theorem n23_5_constant (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ m : Curve → Measure ℝ, IsChordContent γ m → type_of% @content_change_of_chart →
      ∀ᵐ x ∂P, ∀ M : Measure ℂ,
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
        ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
        (∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x))) →
        M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) :=
  Piece.n23_5_constant γ hγ (fun m hm => n23_5_energy γ hγ m hm)
    (fun Ω _ P _ g A hg hA hi => n23_5_length_weyl γ hγ Ω P g A hg hA hi)
    (fun Ω _ P _ g A hg hA hi => n23_5_length γ hγ Ω P g A hg hA hi)
    (fun Ω _ P _ g A hg hA hi m hm hchart => n23_5_proportional γ hγ Ω P g A hg hA hi m hm hchart)
    (Piece.measurable_content_image γ)
    (fun Ω _ P _ g A hg hA hi => Piece.n23_5_edge γ hγ Ω P g A hg hA hi)

/-- **23.5, the identity** for the free field itself, from the three lemmas above. -/
theorem n23_5_identity (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Ω → PlaneField) (A : Ω → Curve),
      HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
      ∀ m : Curve → Measure ℝ, IsChordContent γ m → type_of% @content_change_of_chart →
      ∀ᵐ x ∂P, ∀ M : Measure ℂ,
        QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
        ∃ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν ∧
          M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  obtain ⟨c, hc, h⟩ := n23_5_constant γ hγ
  refine ⟨c, hc, fun Ω _ P _ g A hg hA hi m hm hchart => ?_⟩
  filter_upwards [n23_5_length γ hγ Ω P g A hg hA hi, n23_5_proportional γ hγ Ω P g A hg hA hi m hm hchart,
    h Ω P g A hg hA hi m hm hchart] with x hx hp hk
  obtain ⟨ν, hν⟩ := hx
  intro M hM
  exact ⟨ν, hν, hk M hM ν hν (hp M hM ν hν)⟩

/-! ## 23.6 -/

/-- **23.6, a.** ("The rays".) The frontier rays have content measures: they are covered by pieces which are ordinary chords
up to absolute continuity and a conformal change, and contents add over the pieces, also across returns. -/
theorem n23_6_rays (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ :=
  Piece.n23_6_rays_of_cover_only γ hγ m hm hchart (Piece.n23_6_rays_cover γ hγ)

/-- **The content near the seed is finite.** `chord_content` does not say it (its `finite` clause is for interior times). It
follows from the second moment on the Whitney squares `dyadicSquare n j 1` and Cauchy–Schwarz: the expected contents are
summable over a bounded part of `ℍ`. For the frontier rays from an interior point this has to be carried over with a moment
(a logarithmic one is enough); absolute continuity alone does not sum over the scales at the start. -/
theorem n23_seed (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ R : ℝ, (m A).map (point A) (Metric.ball 0 R) ≠ ∞ :=
  Piece.n23_seed γ hγ m hm

/-- **23.6, b.** ("A local comparison", "Continuity including the seeds".) Finite mass at the seed and a continuous version,
from 23.5 on localized patches. -/
theorem n23_6_continuity (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : Stmt23_5 γ)
    (hseed : type_of% (n23_seed γ hγ m hm))
    (hrays : type_of% (n23_6_rays γ hγ m hm hchart)) : ∃ H : Contour → ℝ → ℝ × ℝ, IsMassPair γ H :=
  Piece.n23_6_continuity γ hγ m hm hchart h5 (Piece.n23_6_rays_cover γ hγ)
    (Piece.n23_6_contacts_of_cover γ hγ m hm hchart (Piece.n23_6_rays_cover γ hγ)) hseed hrays

/-- **23.6, c.** The raw contents of the truncated differences: the contacts off the common tail have no mass. -/
theorem n23_6_differences (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i z, IsNetMass γ c t i z → IsNetContent γ c t i z :=
  Piece.n23_6_differences γ hγ m hm hchart

/-! ## The analogue of the mesh sentences of 1.12 -/

/-- **1.12, mesh.** A bounded Borel function of an almost surely continuous process is a limit in `L²` of functions of its
values at the multiples of `1/n`. Measure theory only. -/
theorem n23_mesh {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (X : α → ℝ → ℝ × ℝ) (hX : Measurable X)
    (hc : ∀ᵐ x ∂μ, Continuous (X x)) (F : (ℝ → ℝ × ℝ) → ℝ) (hF : Measurable F) (hb : ∃ M, ∀ y, |F y| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => F (X x) - g n fun j => X x (j / n)) 2 μ) atTop (𝓝 0) :=
  Piece.n23_mesh μ X hX hc F hF hb



/-- A curve has at most one content measure. -/
theorem content_measure_unique {d : ℝ} {A : Curve} {m m' : Measure ℝ} (h : IsContentMeasure d A m)
    (h' : IsContentMeasure d A m') : m = m' := by
  set S : ℕ → Set ℝ := fun n => Icc ((n : ℝ) + 2)⁻¹ (1 - ((n : ℝ) + 2)⁻¹) with hS
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := fun n => by positivity
  have hmono : Monotone S := fun a b hab => by
    have : ((b : ℝ) + 2)⁻¹ ≤ ((a : ℝ) + 2)⁻¹ := by gcongr
    exact Icc_subset_Icc this (by linarith)
  have hU : ⋃ n, S n = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, hS, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ => ⟨(hpos n).trans_le h1, lt_of_le_of_lt h2 (by linarith [hpos n])⟩, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [one_div]; gcongr; norm_num
    have := lt_min_iff.1 (hle.trans_lt hn)
    exact ⟨n, this.1.le, by linarith [this.2]⟩
  have hr : ∀ n, m.restrict (S n) = m'.restrict (S n) := fun n => by
    have h1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by linarith [hpos n]
    have hf : IsFiniteMeasure (m.restrict (S n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (h.finite _ _ (hpos n) h1)⟩
    refine Measure.ext_of_Icc _ _ fun a b _ => ?_
    rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, hS]
    simp only [Icc_inter_Icc]
    rcases le_or_gt (a ⊔ ((n : ℝ) + 2)⁻¹) (b ⊓ (1 - ((n : ℝ) + 2)⁻¹)) with hle | hlt
    · have hs : 0 < a ⊔ ((n : ℝ) + 2)⁻¹ := (hpos n).trans_le le_sup_right
      have ht : b ⊓ (1 - ((n : ℝ) + 2)⁻¹) < 1 := lt_of_le_of_lt inf_le_right h1
      exact tendsto_nhds_unique (h.content _ _ hs hle ht) (h'.content _ _ hs hle ht)
    · rw [Icc_eq_empty (not_le.2 hlt)]; simp
  have key : m.restrict (⋃ n, S n) = m'.restrict (⋃ n, S n) := Measure.restrict_iUnion_congr.2 hr
  rw [hU] at key
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h.supp), Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h'.supp)] at key

theorem measurable_point (A : Curve) : Measurable (point A) :=
  have : BorelSpace Sph := ⟨rfl⟩
  IGBlueprint.Lib.N1_1.measurable_value.comp (IGBlueprint.Lib.N17_2Window.continuous_run A).measurable

theorem regular_zero : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
  have h : ∃ h : Fld ⊤, ∀ φ : Test ⊤, h φ = ∫ z, (fun _ : ℂ => (0 : ℝ)) z * φ z := ⟨0, fun φ => by simp⟩
  refine DFunLike.ext _ _ fun φ => ?_
  have := Classical.epsilon_spec h φ
  simpa [regular] using this

/-- The image of the content measure in the plane has a version which depends on the curve in a Borel way. (For every Borel
`m` this is false: for the counting measure the image need not be a measurable function of the curve.) Where `m A` sits on
`(0,1)` and is finite on compact sets it is an s-finite kernel; put `0` off that set. -/
theorem measurable_content_image (γ : ℝ) (m : Curve → Measure ℝ) (hm : Measurable m)
    (h : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) a (m a)) :
    ∃ ρ : Curve → Measure ℂ, Measurable ρ ∧ ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ρ a = (m a).map (point a) :=
  Piece.measurable_content_image γ m hm h

/-- **23.5.** The statement of `N23_5.lean`. -/
theorem n23_5_root (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : Stmt23_5 γ := by
  obtain ⟨m, hm⟩ := chord_content γ hγ
  replace hm : IsChordContent γ m := hm
  obtain ⟨c, hc, hid⟩ := n23_5_identity γ hγ
  refine ⟨c, hc, fun Ω _ P _ g A φ hg hA hi hφ => ?_⟩
  have hae : AEMeasurable A P := hA.1
  have hcontent : ∀ᵐ x ∂P, IsContentMeasure (dim γ) (A x) (m (A x)) := by
    have := hm.2.1
    rw [← hA.2] at this
    exact ae_of_ae_map hae this
  obtain ⟨ρ, hρ, hρm⟩ := measurable_content_image γ m hm.1 hm.2.1
  have hρx : ∀ᵐ x ∂P, ρ (A x) = (m (A x)).map (point (A x)) := by
    have := hρm
    rw [← hA.2] at this
    exact ae_of_ae_map hae this
  have hen : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p := by
    filter_upwards [n23_5_energy γ hγ m hm, hρm] with a ha hρa
    rw [hρa]
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    have hd : (1 : ℝ) ≤ dim γ := by unfold dim; nlinarith [sq_nonneg γ]
    exact ⟨1, by linarith, ha 1 one_pos (by unfold dim; nlinarith [mul_pos hγ.1 hγ.1])⟩
  filter_upwards [hcontent, n23_5_chaos γ hγ Ω P g A ρ hρ hg hA hi hen, n23_5_length_weyl γ hγ Ω P g A hg hA hi,
    hid Ω P g A hg hA hi m hm @content_change_of_chart, hρx] with x hx hch hlen hidx hρx'
  intro m' hm'
  obtain rfl : m' = m (A x) := content_measure_unique hm' hx
  obtain ⟨M, hM⟩ := hch
  rw [hρx'] at hM
  have h0 := hM (fun _ => 0) continuous_const
  have e1 : (M.withDensity fun _ : ℂ => ENNReal.ofReal (Real.exp (γ / 2 * 0))) = M := by
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact withDensity_one
  rw [regular_zero, add_zero, e1] at h0
  obtain ⟨ν, hν, hMν⟩ := hidx M h0
  refine ⟨_, _, hM (φ x) (hφ x), hlen ν hν (φ x) (hφ x), ?_⟩
  set f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ x z)) with hf
  have hfm : Measurable f :=
    (Real.continuous_exp.comp (continuous_const.mul (hφ x))).measurable.ennreal_ofReal
  have hpm := measurable_point (A x)
  have e2 : (Measure.map (point (A x)) (ν.restrict (Ioo 0 1))).withDensity f =
      Measure.map (point (A x)) ((ν.restrict (Ioo 0 1)).withDensity (f ∘ point (A x))) := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hpm hs, withDensity_apply _ (hpm hs), setLIntegral_map hs hfm hpm]
    rfl
  rw [hMν, withDensity_smul_measure, e2, restrict_withDensity measurableSet_Ioo]
  rfl

/-- **23.6, d.** The pair has the tree relations of the pair of 23.4 (the minimum formula). -/
theorem n23_6_relations (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (H : Contour → ℝ → ℝ × ℝ) (hH : IsMassPair γ H) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      Sfc.treeRel (fun t => Sfc.coord i (H c t)) = Sfc.treeRel (fun t => Sfc.coord i (pairA γ c t)) := by
  have h5 := n23_5_root γ hγ
  have hrays := n23_6_rays γ hγ m hm hchart
  have hcov := Piece.n23_6_rays_cover γ hγ
  have hcon := Piece.n23_6_contacts_of_cover γ hγ m hm hchart hcov
  exact Piece.n23_6_relations γ hγ m hm hchart H hH (n23_4_min γ hγ)
    (fun y hy => Piece.ray_small_rat γ hγ m hm hchart h5 hcov hcon hrays y hy)
    (fun y hy => Piece.ray_cocycle_rat γ hγ m hm hchart h5 hcov hcon hrays y hy)
    (fun S hS y => Piece.ray_content γ hγ hrays S hS y)

/-- **23.6.** The statement of `N23_6.lean`. -/
theorem n23_6_root (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) := by
  obtain ⟨m, hm⟩ := chord_content γ hγ
  replace hm : IsChordContent γ m := hm
  have hchart := @content_change_of_chart
  obtain ⟨H, hH⟩ := n23_6_continuity γ hγ m hm hchart (n23_5_root γ hγ) (n23_seed γ hγ m hm)
    (n23_6_rays γ hγ m hm hchart)
  refine ⟨H, ⟨hH.meas, ae_of_all _ hH.cont, fun t => ?_⟩, ?_⟩
  · filter_upwards [hH.value t, n23_6_differences γ hγ m hm hchart t] with c h1 h2 i
    exact h2 i _ (h1 i)
  · obtain ⟨E, -, -, ⟨S, hS, hrec⟩, hrel, -⟩ := n23_4_root γ hγ
    set S' : Set Contour := S ∩ {c | ∀ i, relOf H i c = {p | (c, p) ∈ E i}} with hS'
    have hS'ae : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S' := by
      filter_upwards [hS, hrel, n23_6_relations γ hγ m hm hchart H hH] with c h1 h2 h3
      exact ⟨h1, fun i => (h3 i).trans (h2.2 i)⟩
    exact n23_4_inverse γ hγ H hH.meas hH.cont S' hS'ae fun c hc c' hc' h => hrec c hc.1 c' hc'.1 fun i p => by
      have : {q | (c, q) ∈ E i} = {q | (c', q) ∈ E i} := by rw [← hc.2 i, ← hc'.2 i]; exact h i
      exact Set.ext_iff.1 this p

/-- The net content is unique. -/
theorem net_content_unique {γ : ℝ} {c : Contour} {t : ℝ} {i : Side} {z z' : ℝ} (h : IsNetContent γ c t i z)
    (h' : IsNetContent γ c t i z') : z = z' := by
  obtain ⟨⟨r, hr⟩, ⟨r₀, hr₀⟩, hlim, -⟩ := h
  obtain ⟨a, b, hab, ht⟩ := hlim r r₀ hr hr₀
  obtain ⟨a', b', hab', ht'⟩ := h'.2.2.1 r r₀ hr hr₀
  refine tendsto_nhds_unique (ht.congr' ?_) ht'
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  rw [tendsto_nhds_unique (hab e he).2.2.1 (hab' e he).2.2.1, tendsto_nhds_unique (hab e he).2.2.2 (hab' e he).2.2.2]

theorem isFinite_curveLaw (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : IsFiniteMeasure (Sfc.curveLaw γ) := by
  have : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  infer_instance

/-- **The analogue of the mesh sentences of Remark 1.12.** The statement of `N1_12_area.lean`. It follows from
`item_1_12_last`, which is the last sentence of the remark (`area_of_last` in `N23_6Remark.lean`). -/
theorem n1_12_area_root (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (H : Contour → ℝ → ℝ × ℝ) (hH : IsContentPair γ H)
    (f : Contour → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ c, |f c| ≤ M) (hr : ∀ (θ : ℝ) (c : Contour), f (Sfc.rotate θ c) = f c) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun c => f c - g n fun j => H c (j / n)) 2 (Sfc.curveLaw γ)) atTop (𝓝 0) := by
  have hfin := isFinite_curveLaw γ hγ
  obtain ⟨H', hH', G, hG, hrec⟩ := n23_6_root γ hγ
  have hq : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ q : ℚ, H c q = H' c q := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hH.value q, hH'.value q] with c h1 h2
    have hco : ∀ i, Sfc.coord i (H c q) = Sfc.coord i (H' c q) := fun i => net_content_unique (h1 i) (h2 i)
    exact Prod.ext (hco .left) (hco .right)
  have heq : ∀ᵐ c ∂Sfc.curveLaw γ, H' c = H c := by
    filter_upwards [hq, hH.cont, hH'.cont] with c h1 h2 h3
    exact Rat.denseRange_cast.equalizer h3 h2 (funext fun q => (h1 q).symm)
  obtain ⟨M, hM⟩ := hb
  obtain ⟨g, hg, hlim⟩ := n23_mesh (Sfc.curveLaw γ) H hH.meas hH.cont (f ∘ G) (hf.comp hG) ⟨M, fun y => hM _⟩
  refine ⟨g, hg, hlim.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [heq, hrec] with c h1 h2
  obtain ⟨θ, hθ⟩ := h2
  have : f c = f (G (H c)) := by
    conv_lhs => rw [hθ]
    rw [hr, h1]
  simp only [Function.comp_apply, this]

end MoT.N23
