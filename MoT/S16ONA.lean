import MoT.S16C2LC
import MoT.Sk16Def

/-!
# 16.C2c on a given space, part A: a list of the pieces which is measurable only almost everywhere

`MeasList` gives, for each point of the closed half-plane, a chart value which is measurable off a null set depending on the point.
* `exists_good`: one Borel set `S` of full measure on which everything is Borel (`Listed`): use a countable dense set of points and continuity of the charts.
* `exists_reads`: the crossing of a piece as a Borel function of both curves, as `S16C2L.exists_reads`, for charts known on the closed half-plane only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.S16ON

open MoT.S28K1 MoT.S16C2L

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The entry `m` of the list, as a piece. -/
abbrev pieceOf (E : Curve → ℕ → Option (ℝ × Piece)) (m : ℕ) (A : Curve) : Piece := ((E A m).map Prod.snd).getD default

/-- The chart of a piece, continued by the identity off `T`. -/
def chartOn (p : Curve → Piece) (T : Set Curve) (A : Curve) : SphereMap := if A ∈ T then (p A).F else id

theorem chartOn_mem {p : Curve → Piece} {T : Set Curve} {A : Curve} (h : A ∈ T) : chartOn p T A = (p A).F := ite_eq_left h
theorem chartOn_not {p : Curve → Piece} {T : Set Curve} {A : Curve} (h : A ∉ T) : chartOn p T A = id := ite_eq_right h

theorem piece_ext {A : Curve} {p : Piece} (h : IsPiece planeRegion (fun _ => A) p) : Extended p.F half p.U := (h.2 .left).1.1

theorem chartOn_cont {p : Curve → Piece} {T : Set Curve} (hp : ∀ A ∈ T, IsPiece planeRegion (fun _ => A) (p A)) (A : Curve) :
    ContinuousOn (chartOn p T A) (closure half) := by
  by_cases h : A ∈ T
  · rw [chartOn_mem h]; exact (piece_ext (hp A h)).2
  · rw [chartOn_not h]; exact continuousOn_id

/-- The crossing of one random piece as a Borel function of both curves, almost everywhere where it is unique. -/
theorem exists_reads {p : Curve → Piece} {T : Set Curve} (hT : MeasurableSet T) (hF : ∀ x ∈ closure half, Measurable fun A => chartOn p T A x)
    (hp : ∀ A ∈ T, IsPiece planeRegion (fun _ => A) (p A)) (M : Measure (Curve × Curve)) [IsFiniteMeasure M] :
    ∃ g : Curve × Curve → Curve, Measurable g ∧ MeasurableSet {x : Curve × Curve | x.1 ∈ T → IsCrossing (p x.1) x.2 (g x)} ∧
      ∀ᵐ x ∂M, x.1 ∈ T → (∃! b, IsCrossing (p x.1) x.2 b) → IsCrossing (p x.1) x.2 (g x) := by
  have hi : ∀ A, InjOn (chartOn p T A) half := fun A => by
    by_cases h : A ∈ T
    · rw [chartOn_mem h]; exact (piece_ext (hp A h)).1.2.2.1.injOn
    · rw [chartOn_not h]; exact injOn_id _
  have ho : ∀ A, IsOpen (chartOn p T A '' half) := fun A => by
    by_cases h : A ∈ T
    · rw [chartOn_mem h, (piece_ext (hp A h)).1.2.2.1.image_eq]; exact (piece_ext (hp A h)).1.2.1.1
    · rw [chartOn_not h, image_id]; exact N1_2.isRegion_half.1
  have hG := meas_crossing hF (chartOn_cont hp) hi ho
  have e : ∀ {A B b : Curve}, A ∈ T → ((IsChord half (pt 0) pole b ∧ b.map (chartOn p T A) = B.inBlock (chartOn p T A '' half)) ↔
      IsCrossing (p A) B b) :=
    fun {A B b} h => by rw [chartOn_mem h, (piece_ext (hp A h)).1.2.2.1.image_eq]; exact Iff.rfl
  obtain ⟨g, hg, hgM⟩ := exists_section hG M
  refine ⟨g, hg, ?_, ?_⟩
  · have h1 : MeasurableSet {x : Curve × Curve | x.1 ∈ T} := measurable_fst hT
    have h2 := h1.compl.union ((measurable_id.prodMk hg) hG)
    convert h2 using 1
    ext ⟨A, B⟩
    by_cases h : A ∈ T
    · exact ⟨fun h3 => Or.inr ((e h).2 (h3 h)), fun h3 _ => (e h).1 (h3.resolve_left fun h4 => h4 h)⟩
    · exact ⟨fun _ => Or.inl h, fun _ h3 => absurd h3 h⟩
  · filter_upwards [hgM] with x hx h h3
    obtain ⟨b, hb, hu⟩ := h3
    exact (e h).1 (hx ⟨b, (e h).2 hb, fun b' hb' => hu b' ((e h).1 hb')⟩)

/-- On the set `S` the list `E` is right, and everything is Borel. `T m` is the part of `S` where the place `m` is occupied. -/
structure Listed (γ : ℝ) (E : Curve → ℕ → Option (ℝ × Piece)) (S : Set Curve) (T : ℕ → Set Curve) : Prop where
  cut : ∀ A ∈ S, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A))
  occ : ∀ A ∈ S, ∀ m, A ∈ T m ↔ (E A m).isSome
  meas : ∀ m, MeasurableSet (T m)
  chart : ∀ m, ∀ x ∈ closure half, Measurable fun A => chartOn (pieceOf E m) (T m) A x
  piece : ∀ m, ∀ A ∈ T m, IsPiece planeRegion (fun _ => A) (pieceOf E m A)
  inj : ∀ m m' A, A ∈ T m → A ∈ T m' → (pieceOf E m A).U = (pieceOf E m' A).U → m = m'

theorem out_some {γ : ℝ} {E : Curve → ℕ → Option (ℝ × Piece)} {h : PlaneField} {A : Curve} {m : ℕ} :
    ((slitList γ h (E A)).out m).isSome ↔ (E A m).isSome := by
  show (Option.map _ _).isSome = true ↔ _; simp

/-- **One null set for all points.** -/
theorem exists_good {γ W : ℝ} {E : Curve → ℕ → Option (ℝ × Piece)} (hE : MeasList γ W E) :
    ∃ S T, (∀ᵐ A ∂outLaw γ W, A ∈ S) ∧ Listed γ E S T := by
  let Kh := closure (half : Set Sph)
  have : Nonempty Kh := ⟨⟨pt Complex.I, subset_closure ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; norm_num, rfl⟩⟩⟩
  let e : ℕ → Kh := TopologicalSpace.denseSeq Kh
  have he : DenseRange e := TopologicalSpace.denseRange_denseSeq Kh
  choose O hOs hO hOe using fun m => (hE.occupied m).exists_measurable_superset_ae_eq
  let G : ℕ → ℕ → Curve → Sph := fun m n => (hE.chart m (e n) (e n).2).mk _
  have mG : ∀ m n, Measurable (G m n) := fun m n => (hE.chart m (e n) (e n).2).measurable_mk
  let ok : Set Curve := {A | (∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A))) ∧
    (∀ m, A ∈ O m ↔ (E A m).isSome) ∧ ∀ m n, (pieceOf E m A).F (e n) = G m n A}
  have hok : ∀ᵐ A ∂outLaw γ W, A ∈ ok := by
    have h1 : ∀ᵐ A ∂outLaw γ W, ∀ m, A ∈ O m ↔ (E A m).isSome := ae_all_iff.2 fun m => (hOe m).mem_iff
    have h2 : ∀ᵐ A ∂outLaw γ W, ∀ m n, (pieceOf E m A).F (e n) = G m n A :=
      ae_all_iff.2 fun m => ae_all_iff.2 fun n => (hE.chart m (e n) (e n).2).ae_eq_mk
    filter_upwards [hE.pieces, h1, h2] with A a b c using ⟨a, b, c⟩
  let S : Set Curve := (toMeasurable (outLaw γ W) okᶜ)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSg : ∀ A ∈ S, A ∈ ok := fun A hA => by_contra fun h => hA (subset_toMeasurable _ _ h)
  have hSo : ∀ᵐ A ∂outLaw γ W, A ∈ S := by
    have h2 : outLaw γ W (toMeasurable (outLaw γ W) okᶜ) = 0 := by rw [measure_toMeasurable]; exact hok
    exact compl_mem_ae_iff.2 h2
  let T : ℕ → Set Curve := fun m => S ∩ O m
  have hT : ∀ m, MeasurableSet (T m) := fun m => hS.inter (hO m)
  have hocc : ∀ A ∈ S, ∀ m, A ∈ T m ↔ (E A m).isSome := fun A hA m => ⟨fun h => ((hSg A hA).2.1 m).1 h.2, fun h => ⟨hA, ((hSg A hA).2.1 m).2 h⟩⟩
  have hpc : ∀ m, ∀ A ∈ T m, IsPiece planeRegion (fun _ => A) (pieceOf E m A) := fun m A hA => by
    obtain ⟨⟨l, f⟩, hlf⟩ := Option.isSome_iff_exists.1 ((out_some (γ := γ) (h := 0)).2 ((hocc A hA.1 m).1 hA))
    obtain ⟨l', h', c, hr, hp, -⟩ := ((hSg A hA.1).1 0).1 m l f hlf
    obtain ⟨-, h3⟩ := S13C0.single_eq hr
    obtain ⟨-, rfl⟩ := Prod.mk.inj h3
    exact hp
  refine ⟨S, T, hSo, fun A hA => (hSg A hA).1, hocc, hT, fun m x hx => ?_, hpc, fun m m' A hA hA' hU => ?_⟩
  · -- the points of the dense sequence, then limits
    have hd : ∀ n, Measurable fun A => chartOn (pieceOf E m) (T m) A (e n) := fun n =>
      S08S1.meas_ite (hT m) (mG m n) (measurable_const (a := (e n : Sph)))
        (fun A h => by rw [chartOn_mem h]; exact (hSg A h.1).2.2 m n) fun A h => by rw [chartOn_not h]; rfl
    obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 (he ⟨x, hx⟩)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable (f := fun k A => chartOn (pieceOf E m) (T m) A (e (n k))) (fun k => hd (n k)) ?_
    refine tendsto_pi_nhds.2 fun A => ?_
    have h1 := (continuousOn_iff_continuous_domRestrict.1 (chartOn_cont (hpc m) A)).tendsto ⟨x, hx⟩
    refine (h1.comp hul).congr fun k => ?_
    show chartOn _ _ A (u k) = _
    rw [← hn k]
  · exact ((hSg A hA.1).1 0).2.1 m m' (out_some.2 ((hocc A hA.1 m).1 hA)) (out_some.2 ((hocc A hA'.1 m').1 hA')) rfl hU

/-- **Given the first curve**, the crossings, filled up by independent chords, have the product law. -/
theorem reads_law {γ : ℝ} {E : Curve → ℕ → Option (ℝ × Piece)} {S : Set Curve} {T : ℕ → Set Curve} (H : Listed γ E S T)
    {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Curve}
    (hA : ChordsIn (fun _ => A) μ ν) {g : ℕ → Curve → Curve} (hg : ∀ m, Measurable (g m))
    (hgA : ∀ m, A ∈ T m → ∀ᵐ B ∂ν, IsCrossing (pieceOf E m A) B (g m B)) :
    (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun q : Curve × (ℕ → Curve) => fun m => if A ∈ T m then g m q.1 else q.2 m) =
      Measure.infinitePi fun _ : ℕ => μ := by
  -- the list which does not depend on the curve: only the value at `A` is used
  have G : Good (fun m _ => pieceOf E m A) (fun m => {B | B = A ∧ A ∈ T m}) := by
    refine ⟨fun m => (measurableSet_singleton A).inter (.const _), fun m x => measurable_const, ?_, ?_⟩
    · rintro m _ ⟨rfl, h⟩; exact H.piece m _ h
    · rintro m m' _ ⟨rfl, h⟩ ⟨-, h'⟩ hU; exact H.inj m m' _ h h' hU
  have h := S16C2L.reads_law G hA hg fun m hm => hgA m hm.2
  convert h using 4
  simp

end MoT.S16ON
