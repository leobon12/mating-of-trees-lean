import Mathlib

/-! # 25.Fl5: reading a filling at all times mapping into the component

Deterministic. `g` is the disk map of an inserted component `V = g(𝔻)`, `B` the block filling in disk coordinates.
`Disk` and `Good` are word for word those of the typed statement. -/

set_option autoImplicit false

namespace MoT.Pf.S25_Fl5

open Set Metric

/-- The closed unit disk. -/
abbrev Disk : Type := closedBall (0 : ℂ) 1

variable {X : Type*} [TopologicalSpace X] {c d : ℝ}

/-- `g` is injective on the open disk and maps the circle off `g(𝔻)`; `B` is in the open disk at a dense set of times. -/
def Good (g : C(Disk, X)) (B : C(Icc c d, Disk)) : Prop :=
  InjOn g {z : Disk | ‖(z : ℂ)‖ < 1} ∧ (∀ z w : Disk, ‖(z : ℂ)‖ = 1 → ‖(w : ℂ)‖ < 1 → g z ≠ g w) ∧
    Dense {t : Icc c d | ‖(B t : ℂ)‖ < 1}

/-- At every time at which `g ∘ B` is in `V`, the block is at the one disk coordinate of that point. -/
theorem eq_coordinate {g : C(Disk, X)} {B : C(Icc c d, Disk)} (h : Good g B) {t : Icc c d} {z : Disk}
    (hz : ‖(z : ℂ)‖ < 1) (ht : g (B t) = g z) : B t = z := by
  have hle : ‖(B t : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (B t).2
  rcases hle.lt_or_eq with hlt | heq
  · exact h.1 hlt hz ht
  · exact absurd ht (h.2.1 _ _ heq hz)

/-- `g ∘ B` determines `B`, among all continuous `B'`. -/
theorem eq_of_comp_eq [T2Space X] {g : C(Disk, X)} {B B' : C(Icc c d, Disk)} (h : Good g B)
    (h' : g.comp B' = g.comp B) : B' = B := by
  have heq : EqOn B' B {t : Icc c d | ‖(B t : ℂ)‖ < 1} := fun t ht => by
    have h1 : g (B' t) = g (B t) := by simpa using ContinuousMap.congr_fun h' t
    have hle : ‖(B' t : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (B' t).2
    rcases hle.lt_or_eq with hlt | h2
    · exact h.1 hlt ht h1
    · exact absurd h1 (h.2.1 _ _ h2 ht)
  exact DFunLike.coe_injective (Continuous.ext_on h.2.2 B'.continuous B.continuous heq)

/-- The disk maps which are injective on the open disk and map the circle off its image form a measurable set; so do
the fillings which are in the open disk at a dense set of times. -/
private theorem measurableSet_good [TopologicalSpace.MetrizableSpace X] [MeasurableSpace C(Disk, X)] [BorelSpace C(Disk, X)]
    [MeasurableSpace C(Icc c d, Disk)] [BorelSpace C(Icc c d, Disk)] :
    MeasurableSet {p : C(Disk, X) × C(Icc c d, Disk) | Good p.1 p.2} := by
  -- the closed disks which exhaust the open disk
  set K : ℕ → Set Disk := fun n => {z | ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1)} with hK
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  have hKlt : ∀ n, ∀ z ∈ K n, ‖(z : ℂ)‖ < 1 := fun n z hz => by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact lt_of_le_of_lt hz (by linarith)
  have hKex : ∀ z : Disk, ‖(z : ℂ)‖ < 1 → ∀ᶠ n in Filter.atTop, z ∈ K n := fun z hz => by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h.eventually_lt_const (sub_pos.2 hz)] with n hn
    show ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1)
    linarith
  -- the closed sets of maps which identify two points of compact sets
  have hclosed : ∀ S : Set (Disk × Disk), IsCompact S →
      IsClosed {g : C(Disk, X) | ∃ q ∈ S, g q.1 = g q.2} := fun S hS => by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hC : IsClosed {r : C(Disk, X) × S | r.1 r.2.1.1 = r.1 r.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))))
        (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))))
    convert isClosedMap_fst_of_compactSpace _ hC using 1
    ext g
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨(g, ⟨q, hq⟩), h, rfl⟩
    · rintro ⟨⟨g', q⟩, h, rfl⟩
      exact ⟨q.1, q.2, h⟩
  -- injectivity on the open disk
  have h1 : MeasurableSet {g : C(Disk, X) | InjOn g {z : Disk | ‖(z : ℂ)‖ < 1}} := by
    have : {g : C(Disk, X) | InjOn g {z : Disk | ‖(z : ℂ)‖ < 1}} =
        (⋃ n : ℕ, ⋃ m : ℕ, {g : C(Disk, X) | ∃ q ∈ (K n ×ˢ K n) ∩ {q | 1 / ((m : ℝ) + 1) ≤ dist q.1 q.2},
          g q.1 = g q.2})ᶜ := by
      ext g
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      constructor
      · rintro h n m q ⟨⟨⟨hq1, hq2⟩, hd⟩, he⟩
        have := h (hKlt n _ hq1) (hKlt n _ hq2) he
        rw [mem_ofPred_eq, this, dist_self] at hd
        exact absurd hd (not_le.2 (by positivity))
      · intro h z hz w hw he
        by_contra hne
        obtain ⟨n, hnz, hnw⟩ := ((hKex z hz).and (hKex w hw)).exists
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact h n m (z, w) ⟨⟨⟨hnz, hnw⟩, hm.le⟩, he⟩
    rw [this]
    refine (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => (hclosed _ ?_).measurableSet).compl
    exact ((hKc n).prod (hKc n)).inter_right (isClosed_le continuous_const continuous_dist)
  -- the circle is mapped off the image of the open disk
  have h2 : MeasurableSet {g : C(Disk, X) | ∀ z w : Disk, ‖(z : ℂ)‖ = 1 → ‖(w : ℂ)‖ < 1 → g z ≠ g w} := by
    have : {g : C(Disk, X) | ∀ z w : Disk, ‖(z : ℂ)‖ = 1 → ‖(w : ℂ)‖ < 1 → g z ≠ g w} =
        (⋃ n : ℕ, {g : C(Disk, X) | ∃ q ∈ {z : Disk | ‖(z : ℂ)‖ = 1} ×ˢ K n, g q.1 = g q.2})ᶜ := by
      ext g
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      constructor
      · rintro h n q ⟨⟨hq1, hq2⟩, he⟩
        exact h _ _ hq1 (hKlt n _ hq2) he
      · intro h z w hz hw he
        obtain ⟨n, hn⟩ := (hKex w hw).exists
        exact h n (z, w) ⟨⟨hz, hn⟩, he⟩
    rw [this]
    refine (MeasurableSet.iUnion fun n => (hclosed _ ?_).measurableSet).compl
    exact (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.prod (hKc n)
  -- the filling is in the open disk at a dense set of times
  have h3 : MeasurableSet {B : C(Icc c d, Disk) | Dense {t : Icc c d | ‖(B t : ℂ)‖ < 1}} := by
    have hb := TopologicalSpace.isBasis_countableBasis (Icc c d)
    have : {B : C(Icc c d, Disk) | Dense {t : Icc c d | ‖(B t : ℂ)‖ < 1}} =
        ⋂ U ∈ TopologicalSpace.countableBasis (Icc c d),
          {B : C(Icc c d, Disk) | U.Nonempty → ∃ t ∈ U, ‖(B t : ℂ)‖ < 1} := by
      ext B
      simp only [mem_iInter, mem_ofPred_eq, hb.dense_iff]
      rfl
    rw [this]
    refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis _) fun U _ => ?_
    refine IsOpen.measurableSet ?_
    by_cases hU : U.Nonempty
    · have : {B : C(Icc c d, Disk) | U.Nonempty → ∃ t ∈ U, ‖(B t : ℂ)‖ < 1} =
          ⋃ t ∈ U, {B : C(Icc c d, Disk) | ‖(B t : ℂ)‖ < 1} := by
        ext B
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        exact ⟨fun h => h hU, fun h _ => h⟩
      rw [this]
      exact isOpen_biUnion fun t _ => isOpen_lt
        (continuous_norm.comp (continuous_subtype_val.comp (ContinuousEvalConst.continuous_eval_const t)))
        continuous_const
    · simp [hU]
  exact (measurable_fst h1).inter ((measurable_fst h2).inter (measurable_snd h3))

/-- The rule `(g, g ∘ B) ↦ B` is Borel: the map `(g, B) ↦ (g, g ∘ B)` on good pairs is a measurable embedding. -/
theorem measurableEmbedding_comp [PolishSpace X] [MeasurableSpace C(Disk, X)] [BorelSpace C(Disk, X)]
    [MeasurableSpace C(Icc c d, Disk)] [BorelSpace C(Icc c d, Disk)]
    [MeasurableSpace C(Icc c d, X)] [BorelSpace C(Icc c d, X)] :
    MeasurableEmbedding (fun p : {p : C(Disk, X) × C(Icc c d, Disk) // Good p.1 p.2} =>
      (p.1.1, p.1.1.comp p.1.2)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have : StandardBorelSpace {p : C(Disk, X) × C(Icc c d, Disk) // Good p.1 p.2} :=
    (measurableSet_good (X := X) (c := c) (d := d)).standardBorel
  have hc : Continuous fun p : C(Disk, X) × C(Icc c d, Disk) => (p.1, p.1.comp p.2) :=
    continuous_fst.prodMk (ContinuousMap.continuous_comp'.comp (continuous_snd.prodMk continuous_fst))
  refine Measurable.measurableEmbedding (hc.measurable.comp measurable_subtype_coe) ?_
  rintro ⟨⟨g, B⟩, h⟩ ⟨⟨g', B'⟩, h'⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  dsimp only at e1 e2
  subst e1
  have := eq_of_comp_eq h e2.symm
  subst this
  rfl

end MoT.Pf.S25_Fl5
