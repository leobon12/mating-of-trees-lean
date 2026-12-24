import MoT.S33J1FBase

/-!
# Piece 29.N1, part M: almost every sample

`ae_pre`: list of the middle, gluing, and all of `Fine`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem pairOf_forest (x : HField × Curve) : pairOf (forestOf γ x .left, forestOf γ x .right) = forestOf γ x := by
  funext s; cases s <;> rfl

/-- What holds for almost every pair of independent forests holds for the two forests of the chord. -/
theorem ae_pair (hγ : Range γ) (H : Setting γ P h c) {p : Forest γ .left × Forest γ .right → Prop}
    (hp : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), p q) :
    ∀ᵐ ω ∂P, p (forestOf γ (h ω, c ω) .left, forestOf γ (h ω, c ω) .right) := by
  have h1 := (MoT.Sk28.join28_1_forest γ 0 0 hγ (crit_nonpos hγ) (crit_nonpos hγ)).2.2.1
  have h2 := HasLawOn.ae h1 (p := fun z => p (z.1.2, z.2.2))
    ((MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd Measure.quasiMeasurePreserving_snd).ae hp)
  exact HasLawOn.ae (one_law hγ H) h2

theorem ae_area (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, AreaReadings γ (h ω) ∧ ∀ R, qArea γ (h ω) (Metric.ball 0 R) < ⊤ := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hW : γ ^ 2 / 2 ≤ topW γ := by unfold topW; linarith
  have h3 := MoT.GEN.ae_wedge_area_length (range_mem hγ) (W := topW γ) (by unfold topW; linarith)
  unfold rawWedge at h3
  rw [ite_eq_left hW] at h3
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h4 : ∀ᵐ f ∂thickField γ (topW γ), AreaReadings γ f ∧ ∀ R, qArea γ f (Metric.ball 0 R) < ⊤ := by
    filter_upwards [ae_of_ae_map RawChain.measurable_single.aemeasurable h3] with f hf
    have := hf 0 0 f rfl
    exact ⟨this.1, this.2.2.1⟩
  exact HasLawOn.ae H.law (Measure.quasiMeasurePreserving_fst.ae h4)

/-- The middle of a glued chain has its list: the empty chain has no gluing. -/
theorem middle_spec {r m : RawChain (Dec hWin 1)} (hm : m = middle γ half midWalls r) {F : (s : Side) → Forest γ s} (hw : IsWelded γ m F) :
    IsMiddle γ half midWalls r m := by
  subst hm
  unfold middle at hw ⊢
  split_ifs with h1
  · exact h1.choose_spec
  · exfalso
    rw [dite_eq_right h1] at hw
    obtain ⟨hg, φ, W⟩ := hw
    obtain ⟨v, hv, -⟩ := exists_jump (hg .left).2 (show (0 : ℝ≥0) < 1 from zero_lt_one)
    obtain ⟨i, l, f, b, hi, -⟩ := W.disks .left v hv
    exact absurd hi (by simp)

/-- **Almost every sample.** -/
theorem ae_pre (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, Fine γ (h ω, c ω) ∧ ∃ d φ, Pre γ (h ω, c ω) d φ := by
  have hcr := (ctr_range hγ).1
  have := isProb_chord (show 0 < ctr γ by linarith)
  have a1 := ae_chord hγ H
  have a2 : ∀ᵐ ω ∂P, NoSimplePiece (c ω) := HasLawOn.ae H.law (Measure.quasiMeasurePreserving_snd.ae (adj_noSimple hcr (by norm_num) (by norm_num)))
  have a3 := HasLawOn.ae (one_law hγ H) (MoT.Sk28.join28_1_forest γ 0 0 hγ (crit_nonpos hγ) (crit_nonpos hγ)).1
  have hN := S29N2.single_visits hγ
  have a4 := ae_pair hγ H (ae_all_iff.2 fun k : ℕ => show ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), 0 < dt k → OneVisit (pairOf q) (dt k) by
    by_cases hk : 0 < dt k
    · filter_upwards [hN.1 _ hk] with q hq _ using hq.1
    · exact Eventually.of_forall fun q h => absurd h hk)
  have a5 := ae_pair hγ H hN.2.1
  filter_upwards [a1, a2, a3, a4, a5, ae_area hγ H] with ω b1 b2 b3 b4 b5 b6
  simp only [pairOf_forest] at b4 b5
  have hw : IsWelded γ (mid γ (one (h ω, c ω))) (forestOf γ (h ω, c ω)) := b3
  obtain ⟨d, d1, d2, d3⟩ := middle_spec rfl hw
  obtain ⟨hg, φ, W⟩ := hw
  refine ⟨⟨(sq_range hγ).1, b1.2, b1.1, b2, fun v w hvw => ?_, hg, fun s => S27F6.core (hg s).1, fun s v hv => (b5 s v hv).mono fun _ hq => hq.1, b6.1, b6.2⟩,
    d, φ, b1.2, b1.1, b2, d1, d2, W, fun n l g b hn => ?_⟩
  · obtain ⟨_, h1, ⟨k, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ (isOpen_Ioo (a := v) (b := w)) (nonempty_Ioo.2 hvw)
    exact ⟨_, h1, b4 k (lt_of_le_of_lt zero_le h1.1)⟩
  · have h1 : d.out n = some (l, g) := by
      rw [← d2]; show Option.map _ (mid γ (one (h ω, c ω)) n) = _; rw [hn]; rfl
    obtain ⟨l', h', c', h2, -, -⟩ := d1.1 n l g h1
    obtain ⟨-, -, h3⟩ := one_some h2
    have h4 := d3 n l g b l' h' c' hn h2
    rw [h3] at h4
    exact h4

/-- **29.N1.** -/
theorem contour_time (hγ : Range γ) (H : Setting γ P h c) :
    (∀ᵐ ω ∂P, ∃! t, ContourTime γ (h ω, c ω) t) ∧ ∀ u, AEMeasurable (fun ω => cTime γ (h ω, c ω) u) P := by
  have h1 := ae_pre hγ H
  have h2 : ∀ᵐ ω ∂P, ∃! t, ContourTime γ (h ω, c ω) t := by
    filter_upwards [h1] with ω ⟨F, d, φ, W⟩
    obtain ⟨t, ht⟩ := W.exists_time F.dense
    exact ⟨t, ht, fun t' ht' => time_unique F ht' ht⟩
  refine ⟨h2, fun u => ?_⟩
  have m1 : ∀ e, AEMeasurable (fun ω => discArea (forestOf γ (h ω, c ω) e) u) P := fun e => (measurable_discArea e u).comp_aemeasurable (forest_law hγ H e).1
  have m2 : ∀ T, AEMeasurable (fun ω => sweptArea γ (h ω, c ω) T) P := fun T =>
    aem_swept γ T H.law.1 (h1.mono fun ω hω => ⟨_, hω.1.drives⟩)
  have h3 : ∀ᵐ ω ∂P, ∀ T, cTime γ (h ω, c ω) u < T ↔
      discArea (forestOf γ (h ω, c ω) .left) u + discArea (forestOf γ (h ω, c ω) .right) u < sweptArea γ (h ω, c ω) T := by
    filter_upwards [h1, h2] with ω hω hT T
    have ht : ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) := Classical.epsilon_spec hT.exists
    exact time_lt hω.1 ht u T
  have h4 : @Measurable (NullMeasurableSpace Ω P) ℝ≥0 _ _ fun ω => cTime γ (h ω, c ω) u := measurable_of_Iio fun T => by
    have h5 : NullMeasurableSet {ω | discArea (forestOf γ (h ω, c ω) .left) u + discArea (forestOf γ (h ω, c ω) .right) u < sweptArea γ (h ω, c ω) T} P :=
      nullMeasurableSet_lt ((m1 .left).add (m1 .right)) (m2 T)
    refine h5.congr ?_
    filter_upwards [h3] with ω hω
    exact propext (hω T).symm
  exact NullMeasurable.aemeasurable (μ := P) h4

end MoT.S29N1
