import IGBlueprint.Lib.N14_2FinReturn
import MoT.Pf.S21_H1b
import MoT.Pf.S21_H2a
import MoT.Pf.S21_H2o

/-!
# 21.H2, part b: the deterministic setting, the charts and the blocks

What holds at one sample and one cut: the walks from the cut, the charts of the blocks with their banks (19.N19.4 at the cut,
`BankChart`), the levels filled by the blocks, the blocks as sets of times (19.N19.3) and 21.H1. Here the facts on the closed
half-plane in a chart and on the order of the blocks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2

open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S21_H1

/-! ### The closed half-plane -/

lemma tendsto_pt_pole {α : Type*} {l : Filter α} {f : α → ℂ} (h : Tendsto (fun x => ‖f x‖) l atTop) :
    Tendsto (fun x => pt (f x)) l (𝓝 pole) := by
  have h1 : Tendsto f l (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 h
  rw [← coclosedCompact_eq_cocompact] at h1
  exact OnePoint.tendsto_coe_infty.comp h1

lemma continuous_realPt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

lemma tendsto_realPt_pole (σ : Side) : Tendsto (fun r => realPt (σ.sign * r)) atTop (𝓝 pole) := by
  refine tendsto_pt_pole (f := fun r => ((σ.sign * r : ℝ) : ℂ)) ?_
  refine tendsto_abs_atTop_atTop.congr fun r => ?_
  have : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, this, one_mul]

lemma realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure H := by
    have h2 : H = {z : ℂ | 0 < z.im} := rfl
    rw [h2, Complex.closure_setOfPred_lt_im]
    simp
  show pt (x : ℂ) ∈ closure half
  exact map_mem_closure (f := pt) (t := half) OnePoint.continuous_coe h1 fun z hz => mem_image_of_mem _ hz

lemma pole_mem_closure_half : pole ∈ closure half :=
  isClosed_closure.mem_of_tendsto (tendsto_realPt_pole .right)
    (Eventually.of_forall fun _ => realPt_mem_closure_half _)

lemma closure_half_cases {w : Sph} (hw : w ∈ closure half) : w ∈ half ∨ w = pole ∨ ∃ x, w = realPt x := by
  induction w using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe z =>
    have h1 : z ∈ closure H := by
      have h2 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H
      rw [h2]
      exact hw
    have h3 : H = {z : ℂ | 0 < z.im} := rfl
    rw [h3, Complex.closure_setOfPred_lt_im] at h1
    have h5 : 0 ≤ z.im := h1
    rcases h5.lt_or_eq with h4 | h4
    · exact Or.inl ⟨z, h4, rfl⟩
    · refine Or.inr (Or.inr ⟨z.re, ?_⟩)
      have : (z.re : ℂ) = z := Complex.ext rfl (by simpa using h4)
      exact (congrArg pt this).symm

lemma image_closure_half {f : SphereMap} {V : Region} (hf : Extended f half V) : f '' closure half = closure V := by
  have hbij := hf.1.2.2.1
  refine Subset.antisymm ?_ (closure_minimal ?_ ?_)
  · rw [← hbij.image_eq]
    exact hf.2.image_closure
  · rw [← hbij.image_eq]
    exact image_mono subset_closure
  · exact (isClosed_closure.isCompact.image_of_continuousOn hf.2).isClosed

lemma exists_side_abs (x : ℝ) : ∃ (σ : Side) (r : ℝ), 0 ≤ r ∧ x = σ.sign * r := by
  rcases le_total 0 x with h | h
  · exact ⟨.right, x, h, by simp [Side.sign]⟩
  · exact ⟨.left, -x, neg_nonneg.2 h, by simp [Side.sign]⟩

lemma exists_chartSide (e σ : Side) : ∃ i, chartSide e i = σ := by
  cases e <;> cases σ
  · exact ⟨.right, rfl⟩
  · exact ⟨.left, rfl⟩
  · exact ⟨.left, rfl⟩
  · exact ⟨.right, rfl⟩

/-! ### The setting at one cut -/

/-- The coordinate of colour `i` of the pair of the curve. -/
abbrev zc (γ : ℝ) (h : PlaneField) (η : Contour) (i : Side) : ℝ → ℝ := fun t => coord i (lengthPair γ h η t)

/-- `V` is a block of the half `e` at `a`. -/
abbrev Blk (η : Contour) (a : ℝ) (e : Side) (V : Region) : Prop := IsComp (onSphere (win (halfImage η a e))) V

/-- The point of the walk of colour `i` from the cut at length `l`. -/
abbrev wk (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (i : Side) (l : ℝ) : ℂ := lengthWalk η.η (zc γ h η i) a l

/-- The total bank length of the side `σ` of the chart of `V`. -/
abbrev tot (γ : ℝ) (h : PlaneField) (F : Region → SphereMap) (σ : Side) (V : Region) : ℝ≥0∞ :=
  bankTotal γ (chg γ hWin (localCoord (F V)) h) σ

/-- The bank length of the side `σ` of the chart of `V` from `0` to `r`. -/
abbrev len (γ : ℝ) (h : PlaneField) (F : Region → SphereMap) (σ : Side) (V : Region) (r : ℝ) : ℝ≥0∞ :=
  bankLen γ (chg γ hWin (localCoord (F V)) h) σ (Ioc 0 r)

structure Setting (γ : ℝ) (h : PlaneField) (η : Contour) (a : ℝ) (e : Side) (F : Region → SphereMap) : Prop where
  conts : Continuous η.η
  zcont : ∀ i, Continuous (zc γ h η i)
  unb : ∀ i, ∀ M T : ℝ, (∃ t, T < t ∧ zc γ h η i t < M) ∧ (∃ t, t < T ∧ zc γ h η i t < M)
  walkc : ∀ i, ContinuousOn (wk γ h η a i) (Ici 0)
  walktop : ∀ i, Tendsto (fun l => ‖wk γ h η a i l‖) atTop atTop
  glue : ∀ i s t, (s, t) ∈ treeRel (zc γ h η i) → η.η s = η.η t
  pass : ∀ i, ∀ᵐ l : ℝ, 0 < l → ∀ (j : Side) (l' : ℝ), 0 ≤ l' → wk γ h η a j l' = wk γ h η a i l → j = i ∧ l' = l
  chart : ∀ V, Blk η a e V → Extended (F V) half V
  bank : ∀ i V, Blk η a e V → BankChart γ h η a e i F V
  fill : ∀ i, ∀ᵐ l : ℝ, 0 < l → ∃ V, Blk η a e V ∧ ∃ r > 0,
    ENNReal.ofReal l = bankBefore γ h η a e F (chartSide e i) V + len γ h F (chartSide e i) V r
  clos : ∀ V, Blk η a e V → ∀ s₁ s₂ : ℝ, 0 < s₁ → pt (η.η (a + e.sign * s₁)) ∈ V → 0 < s₂ →
    pt (η.η (a + e.sign * s₂)) ∈ V → ∀ s ∈ Icc s₁ s₂, pt (η.η (a + e.sign * s)) ∈ closure V
  dense : volume {s : ℝ | 0 < s ∧ ∀ V, Blk η a e V → pt (η.η (a + e.sign * s)) ∉ V} = 0
  same : ∀ i (u v : ℝ), 0 ≤ u → 0 ≤ v → (a + e.sign * u, a + e.sign * v) ∈ treeRel (zc γ h η i) →
    halfSameIn η a e (fun V f => f = F V) u v

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {e : Side} {F : Region → SphereMap}

/-! ### Blocks as sets of times -/

namespace Setting

variable (H : Setting γ h η a e F)
include H

lemma cont_time : Continuous fun u : ℝ => pt (η.η (a + e.sign * u)) :=
  OnePoint.continuous_coe.comp (H.conts.comp (by fun_prop))

omit H in
lemma isOpen_blk {V : Region} (hV : Blk η a e V) : IsOpen V := isOpen_comp (isOpen_interior) hV

omit H in
lemma pole_not_mem {V : Region} (hV : Blk η a e V) : pole ∉ V := by
  obtain ⟨z, hz, rfl⟩ := hV
  intro h1
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ h1
  exact OnePoint.coe_ne_infty w hw

omit H in
lemma disj {V V' : Region} (hV : Blk η a e V) (hV' : Blk η a e V') (hne : V ≠ V') : Disjoint V V' := by
  obtain ⟨z, -, rfl⟩ := hV
  obtain ⟨z', -, rfl⟩ := hV'
  refine disjoint_left.2 fun y hy hy' => hne ?_
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy']

omit H in
lemma times_nonempty {V : Region} (hV : Blk η a e V) : (timesIn η a e V).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hV
  have h1 := mem_connectedComponentIn hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h2 : w ∈ halfImage η a e := interior_subset (s := halfImage η a e) hw
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ e.sign * (t - a) ∧ η.η t = w := by
    cases e
    · obtain ⟨t, ht, e1⟩ := (show w ∈ η.η '' Iic a from h2)
      refine ⟨t, ?_, e1⟩
      have : t ≤ a := ht
      simp only [Side.sign]
      linarith
    · obtain ⟨t, ht, e1⟩ := (show w ∈ η.η '' Ici a from h2)
      refine ⟨t, ?_, e1⟩
      have : a ≤ t := ht
      simp only [Side.sign]
      linarith
  refine ⟨e.sign * (t - a), ht, ?_⟩
  rw [sign_mul_sign, add_sub_cancel]
  exact h1

/-- The positive times in the block. -/
lemma isOpen_pos {V : Region} (hV : Blk η a e V) : IsOpen {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} :=
  isOpen_Ioi.inter ((isOpen_blk hV).preimage H.cont_time)

lemma near_times {V : Region} (hV : Blk η a e V) {u : ℝ} (hu : u ∈ timesIn η a e V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ s < u + δ ∧ pt (η.η (a + e.sign * s)) ∈ V := by
  have h1 := ((isOpen_blk hV).preimage H.cont_time).mem_nhds (show u ∈ _ from hu.2)
  obtain ⟨b, hb, h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨u + 1, by linarith⟩
  have h3 : u < min b (u + δ) := lt_min hb (by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_between h3
  exact ⟨s, hu.1.trans_lt hs1, hs2.trans_le (min_le_right _ _),
    h2 ⟨hs1.le, hs2.trans_le (min_le_left _ _)⟩⟩

lemma pos_nonempty {V : Region} (hV : Blk η a e V) : {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V}.Nonempty := by
  obtain ⟨u, hu⟩ := times_nonempty hV
  obtain ⟨s, h1, -, h2⟩ := H.near_times hV hu one_pos
  exact ⟨s, h1, h2⟩

lemma not_between {V V' : Region} (hV : Blk η a e V) (hV' : Blk η a e V') (hne : V ≠ V') {s₁ s₂ s : ℝ}
    (h1 : 0 < s₁) (h1V : pt (η.η (a + e.sign * s₁)) ∈ V) (h2 : 0 < s₂) (h2V : pt (η.η (a + e.sign * s₂)) ∈ V)
    (hs : s ∈ Icc s₁ s₂) : pt (η.η (a + e.sign * s)) ∉ V' := fun h3 =>
  disjoint_left.1 ((disj hV hV' hne).closure_left (isOpen_blk hV')) (H.clos V hV s₁ s₂ h1 h1V h2 h2V s hs) h3

lemma pos_total {V V' : Region} (hV : Blk η a e V) (hV' : Blk η a e V') (hne : V ≠ V') :
    (∀ u v : ℝ, 0 < u → pt (η.η (a + e.sign * u)) ∈ V' → 0 < v → pt (η.η (a + e.sign * v)) ∈ V → u < v) ∨
      (∀ u v : ℝ, 0 < u → pt (η.η (a + e.sign * u)) ∈ V → 0 < v → pt (η.η (a + e.sign * v)) ∈ V' → u < v) := by
  refine or_iff_not_imp_left.2 fun h1 u v hu huV hv hvV => ?_
  push Not at h1
  obtain ⟨u₁, v₁, hu1, hu1V, hv1, hv1V, hle⟩ := h1
  have hd := disjoint_left.1 (disj hV hV' hne)
  have h11 : v₁ < u₁ := hle.lt_of_ne fun e' => hd hv1V (e' ▸ hu1V)
  by_contra h2
  have h22 : v < u := (not_lt.1 h2).lt_of_ne fun e' => hd huV (e' ▸ hvV)
  have h3 : u < u₁ := by
    rcases le_total v₁ u with h3 | h3
    · exact lt_of_not_ge fun h4 => H.not_between hV hV' hne hv1 hv1V hu huV ⟨h11.le, h4⟩ hu1V
    · exact h3.trans_lt h11
  exact H.not_between hV' hV hne.symm hv hvV hu1 hu1V ⟨h22.le, h3.le⟩ huV

end Setting

end MoT.Pf.S21_H2
