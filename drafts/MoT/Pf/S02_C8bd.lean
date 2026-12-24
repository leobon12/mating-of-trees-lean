import MoT.Pf.S02_C8bc

/-!
2.C8b, fourth file: the first gap longer than `u`, as an event of the path of the motion. Its law does not depend on the
choice of the motion, and it scales with the path.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C8ba
  MoT.Pf.S02_C8bb MoT.Pf.S02_C8bc
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bd

noncomputable section

/-! ## The first gap longer than `u` -/

/-- The path of a gap `(a, b)` of the ancestor free set, with its length. -/
def gapPath (σ ρ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (a b : ℝ≥0) : C(ℝ≥0, ℂ) × ℝ≥0 :=
  (toC (piece (fun t => whiten σ ρ (z t)) a b), b - a)

/-- The first gap longer than `u` has its path in `A`. -/
def First (σ ρ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (u : ℝ≥0) (A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) : Prop :=
  ∃ a b, IsGap (ancFree z) a b ∧ 0 < a ∧ u < b - a ∧
    (∀ a' b', IsGap (ancFree z) a' b' → 0 < a' → u < b' - a' → a ≤ a') ∧ gapPath σ ρ z a b ∈ A

/-! ## The same event as a Borel set of paths -/

/-- The whitened path after the time `p.2`. -/
def wOf (σ ρ : ℝ) (p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : C(ℝ≥0, ℂ) :=
  ⟨fun s => whiten σ ρ (p.1 (p.2 + s) - p.1 p.2),
    continuous_whiten.comp ((p.1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)⟩

/-- The increments after `u`. -/
def shiftOf (u : ℝ≥0) (v : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) :=
  ⟨fun s => v (u + s) - v u, (v.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- The length of the gap which starts at `p.2` and lives longer than `u`. -/
def lenOf (σ ρ θ : ℝ) (u : ℝ≥0) (p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : ℝ≥0 :=
  u + exitAge θ (wOf σ ρ p u) (shiftOf u (wOf σ ρ p))

def mkOf (σ ρ θ : ℝ) (u : ℝ≥0) (p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : C(ℝ≥0, ℂ) × ℝ≥0 :=
  (⟨fun s => wOf σ ρ p (min s (lenOf σ ρ θ u p)),
    (wOf σ ρ p).continuous.comp (continuous_id.min continuous_const)⟩, lenOf σ ρ θ u p)

def gridSet (σ ρ θ : ℝ) (u : ℝ≥0) (j : ℕ) : Set (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) :=
  {p | 0 < p.2 ∧ j * (u / 2) - u / 2 ≤ p.2 ∧ p.2 < j * (u / 2) ∧ wOf σ ρ p ∈ stays (sector θ) u}

def firstSet (σ ρ θ : ℝ) (u : ℝ≥0) (A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) (g : ℕ → C(ℝ≥0, ℝ × ℝ) → ℝ≥0) :
    Set C(ℝ≥0, ℝ × ℝ) :=
  ⋃ j, {z | (z, g j z) ∈ gridSet σ ρ θ u j} ∩ (⋂ i ∈ Iio j, {z | (z, g i z) ∈ gridSet σ ρ θ u i}ᶜ) ∩
    {z | mkOf σ ρ θ u (z, g j z) ∈ A}

lemma measurable_wOf (σ ρ : ℝ) : Measurable (wOf σ ρ) := by
  refine measurable_path _ fun s => ?_
  have h : Continuous fun p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => whiten σ ρ (p.1 (p.2 + s) - p.1 p.2) :=
    continuous_whiten.comp (by fun_prop)
  exact h.measurable

lemma measurable_shiftOf (u : ℝ≥0) : Measurable (shiftOf u) :=
  measurable_path _ fun s => (ContinuousMap.measurable_eval (u + s)).sub (ContinuousMap.measurable_eval u)

lemma measurable_exitAge_comp {α : Type} [MeasurableSpace α] {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {f : α → ℂ}
    {g : α → C(ℝ≥0, ℂ)} (hf : Measurable f) (hg : Measurable g) : Measurable fun a => exitAge θ (f a) (g a) :=
  Measurable.comp (g := fun p : ℂ × C(ℝ≥0, ℂ) => exitAge θ p.1 p.2) (f := fun a => (f a, g a))
    (measurable_exitAge hθ) (Measurable.prodMk hf hg)

lemma measurable_apply_comp {α : Type} [MeasurableSpace α] {g : α → C(ℝ≥0, ℂ)} (hg : Measurable g) (u : ℝ≥0) :
    Measurable fun a => g a u :=
  (ContinuousMap.measurable_eval u).comp hg

lemma measurable_lenOf (σ ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (u : ℝ≥0) : Measurable (lenOf σ ρ θ u) :=
  measurable_const.add (measurable_exitAge_comp hθ (measurable_apply_comp (measurable_wOf σ ρ) u)
    ((measurable_shiftOf u).comp (measurable_wOf σ ρ)))

lemma measurable_mkOf (σ ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (u : ℝ≥0) : Measurable (mkOf σ ρ θ u) := by
  refine Measurable.prodMk (measurable_path _ fun s => ?_) (measurable_lenOf σ ρ hθ u)
  show Measurable fun p => wOf σ ρ p (min s (lenOf σ ρ θ u p))
  exact measurable_eval₂.comp ((measurable_wOf σ ρ).prodMk (measurable_const.min (measurable_lenOf σ ρ hθ u)))

lemma measurableSet_gridSet (σ ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {u : ℝ≥0} (hu : 0 < u) (j : ℕ) :
    MeasurableSet (gridSet σ ρ θ u j) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurable_wOf σ ρ (measurableSet_stays (MoT.Pf.S02_C1.isOpen_sector hθ) hu))))

lemma measurableSet_firstSet (σ ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {u : ℝ≥0} (hu : 0 < u)
    {A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hA : MeasurableSet A) {g : ℕ → C(ℝ≥0, ℝ × ℝ) → ℝ≥0} (hg : ∀ j, Measurable (g j)) :
    MeasurableSet (firstSet σ ρ θ u A g) := by
  have hp : ∀ j, Measurable fun z => (z, g j z) := fun j => measurable_id.prodMk (hg j)
  refine .iUnion fun j => ((hp j (measurableSet_gridSet σ ρ hθ hu j)).inter ?_).inter
    (hp j (measurable_mkOf σ ρ hθ u hA))
  exact .biInter (to_countable _) fun i _ => (hp i (measurableSet_gridSet σ ρ hθ hu i)).compl

/-! ### The two descriptions agree -/

lemma grid_iff {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : C(ℝ≥0, ℝ × ℝ)) {u : ℝ≥0} (hu : 0 < u) (j : ℕ) :
    Grid z u j ↔ (z, MoT.Pf.S02_C4.ancOrigin z (j * (u / 2))) ∈ gridSet σ ρ (angle ρ) u j := by
  set a := MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) with ha
  have hanc : IsAnc z a (a + u) ↔ wOf σ ρ (z, a) ∈ stays (sector (angle ρ)) u := by
    constructor
    · intro h r hr
      show whiten σ ρ (z (a + r) - z a) ∈ sector (angle ρ)
      rw [whiten_mem_sector hσ hρ, sub_mem_quadrant]
      exact h.2 _ ⟨lt_add_of_pos_right _ hr.1, add_le_add le_rfl hr.2⟩
    · intro h
      refine ⟨lt_add_of_pos_right _ hu, fun r hr => ?_⟩
      have h1 : 0 < r - a := tsub_pos_of_lt hr.1
      have h2 : r - a ≤ u := tsub_le_iff_left.2 hr.2
      have h3 : whiten σ ρ (z (a + (r - a)) - z a) ∈ sector (angle ρ) := h _ ⟨h1, h2⟩
      rw [add_tsub_cancel_of_le hr.1.le, whiten_mem_sector hσ hρ, sub_mem_quadrant] at h3
      exact h3
  show Grid z u j ↔ 0 < a ∧ j * (u / 2) - u / 2 ≤ a ∧ a < j * (u / 2) ∧ wOf σ ρ (z, a) ∈ stays (sector (angle ρ)) u
  rw [← hanc]
  rfl

/-- The exit of the whitened path after the start of a gap is the end of the gap. -/
lemma exitTime_gap {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {a b u : ℝ≥0}
    (hg : IsGap (ancFree z) a b) (ha : 0 < a) (hu : 0 < u) (hD : a + u < b) :
    exitTime (sector (angle ρ)) (fun r => whiten σ ρ (z (a + u + r) - z a)) = ((b - a - u : ℝ≥0) : ℝ≥0∞) := by
  have hlen : a + u + (b - a - u) = b := by
    rw [tsub_tsub, add_tsub_cancel_of_le hD.le]
  refine le_antisymm (iInf₂_le (b - a - u) ?_) (le_iInf₂ fun r hr => ENNReal.coe_le_coe.2 ?_)
  · show whiten σ ρ (z (a + u + (b - a - u)) - z a) ∉ sector (angle ρ)
    rw [hlen, whiten_mem_sector hσ hρ, sub_mem_quadrant]
    intro hq
    refine hg.right a ha ⟨hg.lt, fun x hx => ?_⟩
    rcases hx.2.lt_or_eq with hxb | rfl
    · exact ((MoT.Pf.S02_C4.gap_isAnc hz hg ha).1 x ⟨hx.1, hxb⟩).2 x ⟨hx.1, le_rfl⟩
    · exact hq
  · refine not_lt.1 fun hlt => hr ?_
    show whiten σ ρ (z (a + u + r) - z a) ∈ sector (angle ρ)
    have hxb : a + u + r < b := hlen ▸ add_lt_add_of_le_of_lt le_rfl hlt
    have hax : a < a + u + r := lt_of_lt_of_le (lt_add_of_pos_right a hu) le_self_add
    rw [whiten_mem_sector hσ hρ, sub_mem_quadrant]
    exact ((MoT.Pf.S02_C4.gap_isAnc hz hg ha).1 _ ⟨hax, hxb⟩).2 _ ⟨hax, le_rfl⟩

lemma mkOf_eq {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : C(ℝ≥0, ℝ × ℝ)) {a b u : ℝ≥0}
    (hg : IsGap (ancFree z) a b) (ha : 0 < a) (hu : 0 < u) (hD : a + u < b) :
    mkOf σ ρ (angle ρ) u (z, a) = gapPath σ ρ z a b := by
  have hlen : lenOf σ ρ (angle ρ) u (z, a) = b - a := by
    have e : (fun r => wOf σ ρ (z, a) u + shiftOf u (wOf σ ρ (z, a)) r) =
        fun r => whiten σ ρ (z (a + u + r) - z a) := by
      funext r
      show wOf σ ρ (z, a) u + (wOf σ ρ (z, a) (u + r) - wOf σ ρ (z, a) u) = _
      rw [add_sub_cancel, add_assoc]
      rfl
    have hau : u ≤ b - a := le_tsub_of_add_le_left hD.le
    rw [lenOf, exitAge, e, exitTime_gap hσ hρ z.continuous hg ha hu hD, ENNReal.toNNReal_coe,
      add_tsub_cancel_of_le hau]
  have hc : Continuous (piece (fun t => whiten σ ρ (z t)) a b) := by
    have hw : Continuous fun t => whiten σ ρ (z t) := continuous_whiten.comp z.continuous
    exact (hw.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  refine Prod.ext ?_ hlen
  ext s
  show whiten σ ρ (z (a + min s (lenOf σ ρ (angle ρ) u (z, a))) - z a) = toC (piece (fun t => whiten σ ρ (z t)) a b) s
  rw [hlen, toC, dite_eq_left hc]
  show _ = whiten σ ρ (z (a + min s (b - a))) - whiten σ ρ (z a)
  rw [whiten_sub]

lemma gap_right_unique {F : Set ℝ≥0} {a b b' : ℝ≥0} (h : IsGap F a b) (h' : IsGap F a b') : b = b' := by
  rcases lt_trichotomy b b' with hl | he | hl
  · exact absurd h.right (h'.empty b ⟨h.lt, hl⟩)
  · exact he
  · exact absurd h'.right (h.empty b' ⟨h'.lt, hl⟩)

lemma first_iff_firstSet {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : C(ℝ≥0, ℝ × ℝ))
    (hF : ¬ BddAbove (ancFree z)) (h0 : ∀ b, ¬ IsGap (ancFree z) 0 b) {u : ℝ≥0} (hu : 0 < u)
    (A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) :
    First σ ρ z u A ↔ z ∈ firstSet σ ρ (angle ρ) u A fun j w => MoT.Pf.S02_C4.ancOrigin w (j * (u / 2)) := by
  set a : ℕ → ℝ≥0 := fun j => MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) with hadef
  -- the gaps of the grid points are ordered as the grid points
  have hord : ∀ i j, Grid z u i → Grid z u j → i < j → a i < a j := by
    intro i j hi hj hij
    have h1 : a i < i * (u / 2) := hi.2.2.1
    have h2 : (j : ℝ≥0) * (u / 2) - u / 2 ≤ a j := hj.2.1
    refine h1.trans_le (le_trans ?_ h2)
    refine le_tsub_of_add_le_right ?_
    have : ((i : ℝ≥0) + 1) ≤ j := by exact_mod_cast hij
    calc (i : ℝ≥0) * (u / 2) + u / 2 = ((i : ℝ≥0) + 1) * (u / 2) := by rw [add_mul, one_mul]
      _ ≤ j * (u / 2) := mul_le_mul this le_rfl zero_le zero_le
  have hlong : ∀ j, Grid z u j → ∃ b, IsGap (ancFree z) (a j) b ∧ a j + u < b ∧
      mkOf σ ρ (angle ρ) u (z, a j) = gapPath σ ρ z (a j) b := by
    intro j hj
    obtain ⟨b, hg, -, hD⟩ := grid_gap z.continuous hF h0 hj
    exact ⟨b, hg, hD, mkOf_eq hσ hρ z hg hj.1 hu hD⟩
  have key : z ∈ (firstSet σ ρ (angle ρ) u A fun j w => MoT.Pf.S02_C4.ancOrigin w (j * (u / 2))) ↔
      ∃ j, Grid z u j ∧ (∀ i < j, ¬ Grid z u i) ∧ mkOf σ ρ (angle ρ) u (z, a j) ∈ A := by
    simp only [firstSet, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_Iio]
    refine exists_congr fun j => ?_
    rw [and_assoc]
    refine and_congr (grid_iff hσ hρ z hu j).symm (and_congr_left' ?_)
    exact forall₂_congr fun i _ => not_congr (grid_iff hσ hρ z hu i).symm
  rw [key]
  constructor
  · rintro ⟨c, d, hg, hc, hl, hmin, hA⟩
    obtain ⟨j, hj, hja⟩ := gap_grid z.continuous hu hg hc hl
    have hja' : a j = c := hja
    obtain ⟨b, hgb, -, hmk⟩ := hlong j hj
    rw [hja'] at hgb
    have hbd := gap_right_unique hgb hg
    refine ⟨j, hj, fun i hi hgi => ?_, ?_⟩
    · obtain ⟨b', hg', hD', -⟩ := hlong i hgi
      have h1 := hmin _ _ hg' hgi.1 (lt_tsub_iff_left.2 hD')
      exact absurd (hord i j hgi hj hi) (not_lt.2 (hja' ▸ h1))
    · rw [hmk, hja', hbd]
      exact hA
  · rintro ⟨j, hj, hmin, hA⟩
    obtain ⟨b, hg, hD, hmk⟩ := hlong j hj
    refine ⟨a j, b, hg, hj.1, lt_tsub_iff_left.2 hD, fun c d hg' hc hl => ?_, hmk ▸ hA⟩
    obtain ⟨i, hi, hia⟩ := gap_grid z.continuous hu hg' hc hl
    have hia' : a i = c := hia
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hi (hmin i h)
    · rw [← hia', h]
    · exact hia' ▸ (hord j i hj hi h).le

/-! ### Measurability of the ancestor origin on path space -/

lemma aemeasurable_ancOrigin (μ : Measure C(ℝ≥0, ℝ × ℝ)) [IsFiniteMeasure μ] (q : ℝ≥0) :
    AEMeasurable (fun z : C(ℝ≥0, ℝ × ℝ) => MoT.Pf.S02_C4.ancOrigin z q) μ := by
  have hS : ∀ s, NullMeasurableSet (Prod.fst '' {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 s ∧ IsAnc p.1 p.2 q}) μ :=
    fun s => QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet
      ((MoT.Pf.S02_C4.measurableSet_anc s q).analyticSet.image_of_continuous continuous_fst) μ
  have e : ∀ s, {z : C(ℝ≥0, ℝ × ℝ) | ∃ r ∈ Ioo 0 s, IsAnc z r q} =
      Prod.fst '' {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 s ∧ IsAnc p.1 p.2 q} := by
    intro s
    ext z
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨(z, r), ⟨hr, h⟩, rfl⟩
    · rintro ⟨⟨f, r⟩, ⟨hr, h⟩, rfl⟩
      exact ⟨r, hr, h⟩
  have h : NullMeasurable (fun z : C(ℝ≥0, ℝ × ℝ) => MoT.Pf.S02_C4.ancOrigin z q) μ := by
    refine measurable_of_Iio (δ := NullMeasurableSpace C(ℝ≥0, ℝ × ℝ) μ) fun x => ?_
    change NullMeasurableSet {z : C(ℝ≥0, ℝ × ℝ) | MoT.Pf.S02_C4.ancOrigin z q < x} μ
    rcases eq_zero_or_pos x with rfl | hx
    · have : {z : C(ℝ≥0, ℝ × ℝ) | MoT.Pf.S02_C4.ancOrigin z q < 0} = ∅ :=
        eq_empty_of_forall_notMem fun z (h : MoT.Pf.S02_C4.ancOrigin z q < 0) => not_lt_bot h
      rw [this]
      exact nullMeasurableSet_empty
    · have : {z : C(ℝ≥0, ℝ × ℝ) | MoT.Pf.S02_C4.ancOrigin z q < x} =
          {z : C(ℝ≥0, ℝ × ℝ) | ∃ r ∈ Ioo 0 (min x q), IsAnc z r q} ∪
            {z : C(ℝ≥0, ℝ × ℝ) | ∃ r ∈ Ioo 0 q, IsAnc z r q}ᶜ := by
        ext z
        exact MoT.Pf.S02_C4.ancOrigin_lt_iff _ _ hx
      rw [this, e, e]
      exact (hS _).union (hS _).compl
  exact h.aemeasurable

/-! ## The law of the event -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

/-- The event of the first gap has the same probability for any two versions of the motion. -/
lemma prob_first_congr (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {X Y : ℝ≥0 → Ω → ℝ × ℝ} (hX : IsPlanarBM σ ρ X P)
    (hY : IsPlanarBM σ ρ Y P) (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXc : ∀ ω, Continuous fun t => X t ω) (hYc : ∀ ω, Continuous fun t => Y t ω) {u : ℝ≥0} (hu : 0 < u)
    {A : Set (C(ℝ≥0, ℂ) × ℝ≥0)} (hA : MeasurableSet A) :
    P {ω | First σ ρ (path X ω) u A} = P {ω | First σ ρ (path Y ω) u A} := by
  set μ : Measure C(ℝ≥0, ℝ × ℝ) := P.map (MoT.Pf.S02_C5.pathC X hXc) with hμ
  have hlaw := MoT.Pf.S02_C5.identDistrib_pathC hX hY hXm hYm hXc hYc
  have hfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have ham := fun j : ℕ => aemeasurable_ancOrigin μ (j * (u / 2))
  set g : ℕ → C(ℝ≥0, ℝ × ℝ) → ℝ≥0 := fun j => (ham j).mk _ with hg
  have hgm : ∀ j, Measurable (g j) := fun j => (ham j).measurable_mk
  have hS := measurableSet_firstSet σ ρ (angle_mem hρ) hu hA hgm
  have one : ∀ (V : ℝ≥0 → Ω → ℝ × ℝ) (hV : IsPlanarBM σ ρ V P) (hVm : ∀ t, Measurable (V t))
      (hVc : ∀ ω, Continuous fun t => V t ω), P.map (MoT.Pf.S02_C5.pathC V hVc) = μ →
      P {ω | First σ ρ (path V ω) u A} = μ (firstSet σ ρ (angle ρ) u A g) := by
    intro V hV hVm hVc hmap
    have mV : Measurable (MoT.Pf.S02_C5.pathC V hVc) := MoT.Pf.S02_C5.measurable_pathC hVc hVm
    rw [← hmap, Measure.map_apply mV hS]
    refine measure_congr ?_
    have hae : ∀ᵐ ω ∂P, ∀ j : ℕ, MoT.Pf.S02_C4.ancOrigin (MoT.Pf.S02_C5.pathC V hVc ω) (j * (u / 2)) =
        g j (MoT.Pf.S02_C5.pathC V hVc ω) := by
      refine ae_all_iff.2 fun j => ae_of_ae_map (p := fun z => MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) = g j z)
        mV.aemeasurable ?_
      rw [hmap]
      exact (ham j).ae_eq_mk
    filter_upwards [hae, MoT.Pf.S02_C4.ae_no_gap_zero hσ hV, MoT.Pf.S02_C4.ae_unbounded_ancFree hσ hV] with ω h1 h0 hF
    refine propext ?_
    have h2 := first_iff_firstSet hσ hρ (MoT.Pf.S02_C5.pathC V hVc ω) hF h0 hu A
    refine h2.trans ?_
    show _ ∈ firstSet _ _ _ _ _ _ ↔ _ ∈ firstSet _ _ _ _ _ g
    simp only [firstSet, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, h1]
  rw [one X hX hXm hXc rfl, one Y hY hYm hYc hlaw.map_eq.symm]

/-! ## Scaling of the path -/

lemma whiten_smul (c : ℝ) (w : ℝ × ℝ) : whiten σ ρ (c • w) = c • whiten σ ρ w := by
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re, whiten_re, whiten_re]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [Complex.smul_im, whiten_im, whiten_im]
    simp only [Prod.smul_snd, smul_eq_mul]
    ring

section scale
variable {z z' : ℝ≥0 → ℝ × ℝ} {c k : ℝ≥0}

lemma isAnc_scale (hc : 0 < c) (hk : 0 < k) (hz : ∀ t, z' (k * t) = (c : ℝ) • z t) (s t : ℝ≥0) :
    IsAnc z' (k * s) (k * t) ↔ IsAnc z s t := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have key : ∀ r, ((z' (k * s)).1 < (z' (k * r)).1 ∧ (z' (k * s)).2 < (z' (k * r)).2) ↔
      (z s).1 < (z r).1 ∧ (z s).2 < (z r).2 := by
    intro r
    simp only [hz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_lt_mul_iff_right₀ hc']
  refine and_congr (mul_lt_mul_iff_right₀ hk) ⟨fun h r hr => ?_, fun h r hr => ?_⟩
  · exact (key r).1 (h (k * r) ⟨(mul_lt_mul_iff_right₀ hk).2 hr.1, mul_le_mul le_rfl hr.2 zero_le zero_le⟩)
  · obtain ⟨r', rfl⟩ : ∃ r', k * r' = r := ⟨r / k, mul_div_cancel₀ r hk.ne'⟩
    exact (key r').2 (h r' ⟨(mul_lt_mul_iff_right₀ hk).1 hr.1, (mul_le_mul_iff_right₀ hk).1 hr.2⟩)

lemma mem_ancFree_scale (hc : 0 < c) (hk : 0 < k) (hz : ∀ t, z' (k * t) = (c : ℝ) • z t) (t : ℝ≥0) :
    k * t ∈ ancFree z' ↔ t ∈ ancFree z := by
  constructor
  · intro h s hs ha
    exact h (k * s) (mul_pos hk hs) ((isAnc_scale hc hk hz s t).2 ha)
  · intro h s hs ha
    obtain ⟨s', rfl⟩ : ∃ s', k * s' = s := ⟨s / k, mul_div_cancel₀ s hk.ne'⟩
    exact h s' (pos_of_mul_pos_right hs zero_le) ((isAnc_scale hc hk hz s' t).1 ha)

lemma isGap_scale (hc : 0 < c) (hk : 0 < k) (hz : ∀ t, z' (k * t) = (c : ℝ) • z t) (a b : ℝ≥0) :
    IsGap (ancFree z') (k * a) (k * b) ↔ IsGap (ancFree z) a b := by
  have m := mem_ancFree_scale hc hk hz
  constructor
  · intro h
    exact ⟨(mul_lt_mul_iff_right₀ hk).1 h.lt, (m a).1 h.left, (m b).1 h.right, fun t ht htF =>
      h.empty (k * t) ⟨(mul_lt_mul_iff_right₀ hk).2 ht.1, (mul_lt_mul_iff_right₀ hk).2 ht.2⟩ ((m t).2 htF)⟩
  · intro h
    refine ⟨(mul_lt_mul_iff_right₀ hk).2 h.lt, (m a).2 h.left, (m b).2 h.right, fun t ht htF => ?_⟩
    obtain ⟨t', rfl⟩ : ∃ t', k * t' = t := ⟨t / k, mul_div_cancel₀ t hk.ne'⟩
    exact h.empty t' ⟨(mul_lt_mul_iff_right₀ hk).1 ht.1, (mul_lt_mul_iff_right₀ hk).1 ht.2⟩ ((m t').1 htF)

lemma gapPath_scale (hc : 0 < c) (hz : ∀ t, z' (c ^ 2 * t) = (c : ℝ) • z t) (hzc : Continuous z)
    (hzc' : Continuous z') (a b : ℝ≥0) :
    gapPath σ ρ z' (c ^ 2 * a) (c ^ 2 * b) = scaleGap c (gapPath σ ρ z a b) := by
  have hk : (c : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hp : ∀ (y : ℝ≥0 → ℝ × ℝ), Continuous y → ∀ a b, Continuous (piece (fun t => whiten σ ρ (y t)) a b) := by
    intro y hy a b
    have hw : Continuous fun t => whiten σ ρ (y t) := continuous_whiten.comp hy
    exact (hw.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  have hlen : c ^ 2 * b - c ^ 2 * a = c ^ 2 * (b - a) := (mul_tsub _ _ _).symm
  refine Prod.ext ?_ hlen
  have e1 : (toC (piece (fun t => whiten σ ρ (z t)) a b) : ℝ≥0 → ℂ) = piece (fun t => whiten σ ρ (z t)) a b := by
    rw [toC, dite_eq_left (hp z hzc a b)]
    rfl
  show toC (piece (fun t => whiten σ ρ (z' t)) (c ^ 2 * a) (c ^ 2 * b)) =
    toC fun t => (c : ℝ) • (gapPath σ ρ z a b).1 (t / c ^ 2)
  congr 1
  funext t
  show _ = (c : ℝ) • (toC (piece (fun t => whiten σ ρ (z t)) a b) : ℝ≥0 → ℂ) (t / c ^ 2)
  rw [e1]
  have hm : c ^ 2 * a + min t (c ^ 2 * b - c ^ 2 * a) = c ^ 2 * (a + min (t / c ^ 2) (b - a)) := by
    rw [hlen, mul_add, mul_min, mul_div_cancel₀ t hk]
  show whiten σ ρ (z' (c ^ 2 * a + min t (c ^ 2 * b - c ^ 2 * a))) - whiten σ ρ (z' (c ^ 2 * a)) =
    (c : ℝ) • (whiten σ ρ (z (a + min (t / c ^ 2) (b - a))) - whiten σ ρ (z a))
  rw [hm, hz, hz, whiten_smul, whiten_smul, smul_sub]

lemma first_scale (hc : 0 < c) (hz : ∀ t, z' (c ^ 2 * t) = (c : ℝ) • z t) (hzc : Continuous z)
    (hzc' : Continuous z') (u : ℝ≥0) (A : Set (C(ℝ≥0, ℂ) × ℝ≥0)) :
    First σ ρ z' (c ^ 2 * u) A ↔ First σ ρ z u (scaleGap c ⁻¹' A) := by
  have hk : 0 < c ^ 2 := pow_pos hc 2
  have hg := isGap_scale hc hk hz
  have hsub : ∀ a b : ℝ≥0, c ^ 2 * u < c ^ 2 * b - c ^ 2 * a ↔ u < b - a := fun a b => by
    rw [← mul_tsub, mul_lt_mul_iff_right₀ hk]
  have hsurj : ∀ x : ℝ≥0, ∃ y, c ^ 2 * y = x := fun x => ⟨x / c ^ 2, mul_div_cancel₀ x hk.ne'⟩
  constructor
  · rintro ⟨a, b, hab, ha, hl, hmin, hA⟩
    obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    refine ⟨a, b, (hg a b).1 hab, pos_of_mul_pos_right ha zero_le, (hsub a b).1 hl, fun x y hxy hx hl' => ?_, ?_⟩
    · exact (mul_le_mul_iff_right₀ hk).1 (hmin _ _ ((hg x y).2 hxy) (mul_pos hk hx) ((hsub x y).2 hl'))
    · show scaleGap c (gapPath σ ρ z a b) ∈ A
      rwa [← gapPath_scale hc hz hzc hzc']
  · rintro ⟨a, b, hab, ha, hl, hmin, hA⟩
    refine ⟨c ^ 2 * a, c ^ 2 * b, (hg a b).2 hab, mul_pos hk ha, (hsub a b).2 hl, fun x y hxy hx hl' => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj x
      obtain ⟨y, rfl⟩ := hsurj y
      exact mul_le_mul le_rfl (hmin _ _ ((hg x y).1 hxy) (pos_of_mul_pos_right hx zero_le) ((hsub x y).1 hl'))
        zero_le zero_le
    · rw [gapPath_scale hc hz hzc hzc']
      exact hA

end scale

end

end MoT.Pf.S02_C8bd
