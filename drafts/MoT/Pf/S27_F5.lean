import MoT.LevGood

/-!
# 27.F5: the looptree of a good path (deterministic)

The loop distance is a finite continuous pseudometric, its zero set, the values of all coordinates at the passage times of
the line and of the circles, the isometric line and circles, the proper quotient with its proper contour.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F5

open MoT.Lev

variable {x : ℝ≥0 → ℝ}

/-! ## Infima and left limits -/

theorem bddBelow_image (hx : IsGoodPath x) (s t : ℝ≥0) : BddBelow (x '' Icc s t) :=
  by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_image_of_isCadlag_of_isCompact hx.cadlag (isCompact_Icc (a := s) (b := t)))
  exact ⟨-C, fun y hy => (abs_le.1 (hC y hy)).1⟩

theorem infOn_le (hx : IsGoodPath x) {s t u : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t) : infOn x s t ≤ x u :=
  csInf_le (bddBelow_image hx s t) ⟨u, ⟨hsu, hut⟩, rfl⟩

theorem le_infOn {s t : ℝ≥0} {c : ℝ} (hst : s ≤ t) (h : ∀ u ∈ Icc s t, c ≤ x u) : c ≤ infOn x s t :=
  le_csInf ((nonempty_Icc.2 hst).image x) (forall_mem_image.2 h)

theorem infOn_self (t : ℝ≥0) : infOn x t t = x t := by simp [infOn]

theorem infOn_split (hx : IsGoodPath x) {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    infOn x r t = min (infOn x r s) (infOn x s t) := by
  unfold infOn
  rw [← Icc_union_Icc_eq_Icc hrs hst, image_union]
  exact csInf_union (bddBelow_image hx r s) ((nonempty_Icc.2 hrs).image x) (bddBelow_image hx s t)
    ((nonempty_Icc.2 hst).image x)

theorem tendsto_left (hx : IsGoodPath x) (t : ℝ≥0) : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) :=
  hx.cadlag.tendsto_nhdsLT_leftLim t

theorem leftLim_zero (x : ℝ≥0 → ℝ) : Function.leftLim x 0 = x 0 :=
  leftLim_eq_of_isBot (fun _ => zero_le)

theorem infOn_le_leftLim (hx : IsGoodPath x) {s t u : ℝ≥0} (hsu : s < u) (hut : u ≤ t) :
    infOn x s t ≤ Function.leftLim x u := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsu⟩
  refine ge_of_tendsto (tendsto_left hx u) (eventually_of_mem (Ioo_mem_nhdsLT hsu) fun v hv => ?_)
  exact infOn_le hx hv.1.le (hv.2.le.trans hut)

theorem le_leftLim (hx : IsGoodPath x) {a u : ℝ≥0} {c : ℝ} (hau : a < u) (h : ∀ v ∈ Ico a u, c ≤ x v) :
    c ≤ Function.leftLim x u := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hau⟩
  exact ge_of_tendsto (tendsto_left hx u) (eventually_of_mem (Ioo_mem_nhdsLT hau) fun v hv => h v ⟨hv.1.le, hv.2⟩)

theorem leftLim_le (hx : IsGoodPath x) (t : ℝ≥0) : Function.leftLim x t ≤ x t := by
  have h := hx.up t
  unfold jump at h
  linarith

theorem infOn_zero_le_leftLim (hx : IsGoodPath x) {u t : ℝ≥0} (hut : u ≤ t) : infOn x 0 t ≤ Function.leftLim x u := by
  rcases eq_zero_or_pos u with h | h
  · rw [h, leftLim_zero]
    exact infOn_le hx le_rfl zero_le
  · exact infOn_le_leftLim hx h hut

theorem jump_pos_time {r : ℝ≥0} (hr : r ∈ jumps x) : 0 < r := by
  rcases eq_zero_or_pos r with h | h
  · have h0 : 0 < jump x r := hr
    rw [h, jump, leftLim_zero, sub_self] at h0
    exact absurd h0 (lt_irrefl _)
  · exact h

theorem jump_eq_zero (hx : IsGoodPath x) {t : ℝ≥0} (ht : t ∉ jumps x) : jump x t = 0 :=
  le_antisymm (not_lt.1 ht) (hx.up t)

/-! ## Heights -/

theorem height_of_lt {r t : ℝ≥0} (h : t < r) : height x r t = 0 := ite_eq_left h

theorem height_of_le {r t : ℝ≥0} (h : r ≤ t) : height x r t = max (infOn x r t - Function.leftLim x r) 0 :=
  ite_eq_right (not_lt.2 h)

theorem height_nonneg (x : ℝ≥0 → ℝ) (r t : ℝ≥0) : 0 ≤ height x r t := by
  unfold height
  split_ifs
  exacts [le_rfl, le_max_right _ _]

theorem height_le_jump (hx : IsGoodPath x) (r t : ℝ≥0) : height x r t ≤ jump x r := by
  rcases lt_or_ge t r with h | h
  · rw [height_of_lt h]; exact hx.up r
  · rw [height_of_le h]
    exact max_le (sub_le_sub_right (infOn_le hx le_rfl h) _) (hx.up r)

theorem height_self (hx : IsGoodPath x) (r : ℝ≥0) : height x r r = jump x r := by
  rw [height_of_le le_rfl, infOn_self]
  exact max_eq_left (hx.up r)

theorem height_lt_jump (hx : IsGoodPath x) {r t : ℝ≥0} (hr : r ∈ jumps x) (hrt : r < t) : height x r t < jump x r := by
  have h := hx.fall r hr (t - r) (tsub_pos_of_lt hrt)
  rw [add_tsub_cancel_of_le hrt.le] at h
  rw [height_of_le hrt.le]
  exact max_lt (sub_lt_sub_right h _) hr

/-! ## The distance on a circle -/

theorem circDist_le (l u v : ℝ) : circDist l u v ≤ |u - v| := min_le_left _ _

theorem circDist_nonneg {l u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) : 0 ≤ circDist l u v := by
  have : |u - v| ≤ l := abs_sub_le_iff.2 ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩
  exact le_min (abs_nonneg _) (sub_nonneg.2 this)

theorem circDist_self {l u : ℝ} (hl : 0 ≤ l) : circDist l u u = 0 := by
  simp [circDist, hl]

theorem circDist_comm (l u v : ℝ) : circDist l u v = circDist l v u := by
  unfold circDist
  rw [abs_sub_comm]

theorem circDist_triangle {l u v w : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) (hw : w ∈ Icc 0 l) :
    circDist l u w ≤ circDist l u v + circDist l v w := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  obtain ⟨hw0, hw1⟩ := hw
  unfold circDist
  rcases abs_cases (u - v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (v - w) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (u - w) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h1, h2, h3] <;>
    simp only [min_def] <;> split_ifs <;> linarith

theorem circDist_full {l : ℝ} (hl : 0 ≤ l) : circDist l l 0 = 0 := by
  rw [circDist, sub_zero, abs_of_nonneg hl, sub_self]
  exact min_eq_right hl

theorem circDist_full' {l : ℝ} (hl : 0 ≤ l) : circDist l 0 l = 0 := by
  rw [circDist_comm]
  exact circDist_full hl

theorem circDist_pos {l u : ℝ} (h0 : 0 < u) (h1 : u < l) : 0 < circDist l u 0 := by
  rw [circDist, sub_zero, abs_of_pos h0]
  exact lt_min h0 (sub_pos.2 h1)

theorem circDist_eq_zero {l u v : ℝ} (h : circDist l u v = 0) : u = v ∨ |u - v| = l := by
  unfold circDist at h
  rcases min_choice |u - v| (l - |u - v|) with h' | h' <;> rw [h'] at h
  · exact Or.inl (sub_eq_zero.1 (abs_eq_zero.1 h))
  · exact Or.inr (by linarith)

/-! ## Sums of heights -/

/-- The heights at time `t` of finitely many circles occupy disjoint intervals of levels. -/
theorem sum_height_le (hx : IsGoodPath x) (t : ℝ≥0) (F : Finset ℝ≥0) :
    ∀ c top : ℝ, (∀ r ∈ F, r ≤ t) → (∀ r ∈ F, c ≤ Function.leftLim x r) → c ≤ top → (∀ r ∈ F, infOn x r t ≤ top) →
      ∑ r ∈ F, height x r t ≤ top - c := by
  induction F using Finset.induction_on_min with
  | empty => intro c top _ _ h _; simpa using h
  | insert a F ha ih =>
    intro c top ht hc htop hinf
    have haF : a ∉ F := fun h => lt_irrefl a (ha a h)
    have hat := ht a (Finset.mem_insert_self _ _)
    have htF : ∀ r ∈ F, r ≤ t := fun r hr => ht r (Finset.mem_insert_of_mem hr)
    have hiF : ∀ r ∈ F, infOn x r t ≤ top := fun r hr => hinf r (Finset.mem_insert_of_mem hr)
    rw [Finset.sum_insert haF, height_of_le hat]
    rcases le_or_gt (infOn x a t - Function.leftLim x a) 0 with h | h
    · rw [max_eq_right h, zero_add]
      exact ih c top htF (fun r hr => hc r (Finset.mem_insert_of_mem hr)) htop hiF
    · rw [max_eq_left h.le]
      have h2 := ih (infOn x a t) top htF (fun r hr => infOn_le_leftLim hx (ha r hr) (htF r hr))
        (hinf a (Finset.mem_insert_self _ _)) hiF
      linarith [hc a (Finset.mem_insert_self _ _)]

/-- The same bound for the sum over a set of jumps, given by a predicate. -/
theorem tsum_height_le (hx : IsGoodPath x) (t : ℝ≥0) (p : ℝ≥0 → Prop) [DecidablePred p] (c top : ℝ) (htop : c ≤ top)
    (h : ∀ r ∈ jumps x, p r → r ≤ t → c ≤ Function.leftLim x r ∧ infOn x r t ≤ top) :
    Summable (fun r : jumps x => if p r then height x r t else 0) ∧
      ∑' r : jumps x, (if p r then height x r t else 0) ≤ top - c := by
  have hs : Summable (fun r : jumps x => if p r then height x r t else 0) := by
    refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) (hx.vertical t).summable
    · split_ifs
      exacts [height_nonneg _ _ _, le_rfl]
    · split_ifs
      exacts [le_rfl, height_nonneg _ _ _]
  refine ⟨hs, hs.tsum_le_of_sum_le fun F => ?_⟩
  set G : Finset ℝ≥0 := (F.map (Function.Embedding.subtype _)).filter (fun r => p r ∧ r ≤ t) with hG
  have hmem : ∀ r ∈ G, r ∈ jumps x ∧ p r ∧ r ≤ t := by
    intro r hr
    rw [hG, Finset.mem_filter, Finset.mem_map] at hr
    obtain ⟨⟨q, _, rfl⟩, h2⟩ := hr
    exact ⟨q.2, h2⟩
  have heq : ∑ r ∈ F, (if p r then height x r t else 0) = ∑ r ∈ G, height x r t := by
    rw [hG, Finset.sum_filter, Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (if p r then height x r t else 0) = if p r ∧ (r : ℝ≥0) ≤ t then height x r t else 0
    by_cases hp : p r
    · by_cases hrt : (r : ℝ≥0) ≤ t
      · simp [hp, hrt]
      · simp [hrt, height_of_lt (not_le.1 hrt)]
    · simp [hp]
  rw [heq]
  exact sum_height_le hx t G c top (fun r hr => (hmem r hr).2.2)
    (fun r hr => (h r (hmem r hr).1 (hmem r hr).2.1 (hmem r hr).2.2).1) htop
    (fun r hr => (h r (hmem r hr).1 (hmem r hr).2.1 (hmem r hr).2.2).2)

/-- The circles born up to time `s` carry at a later time `t` the levels up to `inf_[s,t]`. -/
theorem old_sum (hx : IsGoodPath x) {s t : ℝ≥0} (hst : s ≤ t) :
    HasSum (fun r : jumps x => if (r : ℝ≥0) ≤ s then height x r t else 0) (infOn x s t - infOn x 0 t) := by
  have h0 : infOn x 0 t ≤ infOn x s t := by
    rw [infOn_split hx zero_le hst]
    exact min_le_right _ _
  obtain ⟨hso, hle⟩ := tsum_height_le hx t (fun r => r ≤ s) (infOn x 0 t) (infOn x s t) h0 (fun r _ hrs hrt => by
    refine ⟨infOn_zero_le_leftLim hx hrt, ?_⟩
    rw [infOn_split hx hrs hst]
    exact min_le_right _ _)
  obtain ⟨hsn, hle'⟩ := tsum_height_le hx t (fun r => s < r) (infOn x s t) (x t) (infOn_le hx hst le_rfl)
    (fun r _ hsr hrt => ⟨infOn_le_leftLim hx hsr hrt, infOn_le hx hrt le_rfl⟩)
  have hsum : (∑' r : jumps x, if (r : ℝ≥0) ≤ s then height x r t else 0) +
      (∑' r : jumps x, if s < (r : ℝ≥0) then height x r t else 0) = x t - infOn x 0 t := by
    rw [← hso.tsum_add hsn, ← (hx.vertical t).tsum_eq]
    refine tsum_congr fun r => ?_
    rcases le_or_gt (r : ℝ≥0) s with h | h
    · simp [h, not_lt.2 h]
    · simp [h, not_le.2 h]
  have : (∑' r : jumps x, if (r : ℝ≥0) ≤ s then height x r t else 0) = infOn x s t - infOn x 0 t := by
    refine le_antisymm hle ?_
    linarith
  exact this ▸ hso.hasSum

theorem f5_vertical_left {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (t : ℝ≥0) :
    HasSum (fun r : jumps x => if (r : ℝ≥0) < t then height x r t else 0) (Function.leftLim x t - infOn x 0 t) := by
  have h1 : HasSum (fun r : jumps x => if (r : ℝ≥0) = t then height x r t else 0) (jump x t) := by
    by_cases ht : t ∈ jumps x
    · have := hasSum_single (f := fun r : jumps x => if (r : ℝ≥0) = t then height x r t else 0) ⟨t, ht⟩
        (fun r hr => ite_eq_right fun h => hr (Subtype.ext h))
      simpa [height_self hx] using this
    · have : (fun r : jumps x => if (r : ℝ≥0) = t then height x r t else 0) = fun _ => 0 :=
        funext fun r => ite_eq_right fun h => ht (by rw [← h]; exact r.2)
      rw [this, jump_eq_zero hx ht]
      exact hasSum_zero
  have h2 := (hx.vertical t).sub h1
  have hv : x t - infOn x 0 t - jump x t = Function.leftLim x t - infOn x 0 t := by unfold jump; ring
  rw [hv] at h2
  refine h2.congr_fun fun r => ?_
  rcases lt_trichotomy (r : ℝ≥0) t with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [not_lt.2 h.le, h.ne', height_of_lt h]

/-! ## The pseudometric -/

theorem summable_circ (hx : IsGoodPath x) (s t : ℝ≥0) :
    Summable fun r : jumps x => circDist (jump x r) (height x r s) (height x r t) := by
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) ((hx.vertical s).summable.add (hx.vertical t).summable)
  · exact circDist_nonneg ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩ ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩
  · refine (circDist_le _ _ _).trans (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    · linarith [height_nonneg x r t]
    · linarith [height_nonneg x r s]

theorem circ_nonneg (hx : IsGoodPath x) (r s t : ℝ≥0) : 0 ≤ circDist (jump x r) (height x r s) (height x r t) :=
  circDist_nonneg ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩ ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩

theorem isLoopDist (hx : IsGoodPath x) : IsLoopDist (loopDist x) where
  self s := by
    have : (fun r : jumps x => circDist (jump x r) (height x r s) (height x r s)) = fun _ => 0 :=
      funext fun r => circDist_self (hx.up r)
    rw [loopDist, this, tsum_zero, sub_self, abs_zero, add_zero]
  symm s t := by
    unfold loopDist
    rw [abs_sub_comm]
    exact congrArg _ (tsum_congr fun r => circDist_comm _ _ _)
  tri s t u := by
    unfold loopDist
    have h1 := abs_sub_le (lineCoord x s) (lineCoord x t) (lineCoord x u)
    have h2 : ∑' r : jumps x, circDist (jump x r) (height x r s) (height x r u) ≤
        (∑' r : jumps x, circDist (jump x r) (height x r s) (height x r t)) +
          ∑' r : jumps x, circDist (jump x r) (height x r t) (height x r u) := by
      rw [← (summable_circ hx s t).tsum_add (summable_circ hx t u)]
      exact (summable_circ hx s u).tsum_le_tsum (fun r => circDist_triangle
        ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩ ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩
        ⟨height_nonneg _ _ _, height_le_jump hx _ _⟩) ((summable_circ hx s t).add (summable_circ hx t u))
    linarith

theorem loopDist_nonneg (hx : IsGoodPath x) (s t : ℝ≥0) : 0 ≤ loopDist x s t := (isLoopDist hx).nonneg s t

theorem f5_zero {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {s t : ℝ≥0} (hst : s < t) :
    loopDist x s t = 0 ↔ Function.leftLim x s = Function.leftLim x t ∧ Function.leftLim x t = infOn x s t := by
  have hsplit : infOn x 0 t = min (infOn x 0 s) (infOn x s t) := infOn_split hx zero_le hst.le
  have hCn : ∀ r : jumps x, 0 ≤ circDist (jump x r) (height x r s) (height x r t) := fun r => circ_nonneg hx _ _ _
  have hsum := summable_circ hx s t
  constructor
  · intro h
    unfold loopDist at h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (tsum_nonneg hCn)).1 h
    have hline : infOn x 0 s = infOn x 0 t := by
      have := sub_eq_zero.1 (abs_eq_zero.1 h1)
      unfold lineCoord at this
      linarith
    have hz : ∀ r : jumps x, circDist (jump x r) (height x r s) (height x r t) = 0 := by
      have h3 : HasSum (fun r : jumps x => circDist (jump x r) (height x r s) (height x r t)) 0 := h2 ▸ hsum.hasSum
      exact congrFun ((hasSum_zero_iff_of_nonneg hCn).1 h3)
    have hlt : ∀ r : jumps x, (if (r : ℝ≥0) < t then height x r t else 0) =
        (if (r : ℝ≥0) < s then height x r s else 0) ∧
        (if (r : ℝ≥0) ≤ s then height x r t else 0) = (if (r : ℝ≥0) < s then height x r s else 0) := by
      intro r
      rcases lt_trichotomy (r : ℝ≥0) s with h | h | h
      · have e : height x r s = height x r t := by
          rcases circDist_eq_zero (hz r) with e | e
          · exact e
          · have a := height_lt_jump hx r.2 h
            have b := height_lt_jump hx r.2 (h.trans hst)
            have a0 := height_nonneg x r s
            have b0 := height_nonneg x r t
            have : |height x r s - height x r t| < jump x r := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
            exact absurd e this.ne
        simp [h, h.trans hst, h.le, e]
      · have e : height x r t = 0 := by
          have hrt : (r : ℝ≥0) < t := by rw [h]; exact hst
          have hs' : height x r s = jump x r := by rw [← h]; exact height_self hx r
          have b := height_lt_jump hx r.2 hrt
          have b0 := height_nonneg x r t
          rcases circDist_eq_zero (hz r) with e | e
          · rw [hs'] at e; exact absurd e b.ne'
          · rw [hs', abs_of_nonneg (by linarith)] at e
            linarith
        have e' : height x s t = 0 := h ▸ e
        simp [h, e', hst]
      · have hs' : height x r s = 0 := height_of_lt h
        have e : (r : ℝ≥0) < t → height x r t = 0 := by
          intro hrt
          have b := height_lt_jump hx r.2 hrt
          have b0 := height_nonneg x r t
          rcases circDist_eq_zero (hz r) with e | e
          · rw [← e, hs']
          · rw [hs', zero_sub, abs_neg, abs_of_nonneg b0] at e
            exact absurd e b.ne
        refine ⟨?_, ?_⟩
        · rw [ite_eq_right (not_lt.2 h.le)]
          split_ifs with hrt
          exacts [e hrt, rfl]
        · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le)]
    have a1 := (f5_vertical_left hx t).congr_fun fun r => (hlt r).1.symm
    have a2 := (old_sum hx hst.le).congr_fun fun r => (hlt r).2.symm
    have e1 := a1.unique (f5_vertical_left hx s)
    have e2 := a2.unique (f5_vertical_left hx s)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hm⟩
    have hm' : infOn x s t = Function.leftLim x s := by rw [hl]; exact hm.symm
    have hline : infOn x 0 t = infOn x 0 s := by
      rw [hsplit, hm']
      exact min_eq_left (infOn_zero_le_leftLim hx le_rfl)
    have hz : (fun r : jumps x => circDist (jump x r) (height x r s) (height x r t)) = fun _ => 0 := by
      funext r
      rcases lt_trichotomy (r : ℝ≥0) s with h | h | h
      · have e : height x r t = height x r s := by
          rw [height_of_le (h.trans hst).le, height_of_le h.le, infOn_split hx h.le hst.le, hm',
            min_eq_left (infOn_le_leftLim hx h le_rfl)]
        rw [e]
        exact circDist_self (hx.up r)
      · have hrt : (r : ℝ≥0) < t := by rw [h]; exact hst
        have es : height x r s = jump x r := by rw [← h]; exact height_self hx r
        have et : height x r t = 0 := by
          rw [height_of_le hrt.le, h, hm', sub_self, max_self]
        rw [es, et]
        exact circDist_full (hx.up r)
      · have es : height x r s = 0 := height_of_lt h
        rcases lt_trichotomy (r : ℝ≥0) t with hrt | hrt | hrt
        · have et : height x r t = 0 := by
            rw [height_of_le hrt.le]
            refine max_eq_right (sub_nonpos.2 ?_)
            have h1 : infOn x r t ≤ Function.leftLim x t := infOn_le_leftLim hx hrt le_rfl
            have h2 : infOn x s t ≤ Function.leftLim x r := infOn_le_leftLim hx h hrt.le
            linarith
          rw [es, et]
          exact circDist_self (hx.up r)
        · have et : height x r t = jump x r := by rw [← hrt]; exact height_self hx r
          rw [es, et]
          exact circDist_full' (hx.up r)
        · rw [es, height_of_lt hrt]
          exact circDist_self (hx.up r)
    unfold loopDist lineCoord
    rw [hz, tsum_zero, hline, sub_self, abs_zero, add_zero]

/-- The bound `d(s,t) ≤ x_s + x_{t-} - 2 inf_[s,t] x`. -/
theorem loopDist_le (hx : IsGoodPath x) {s t : ℝ≥0} (hst : s < t) :
    loopDist x s t ≤ x s + Function.leftLim x t - 2 * infOn x s t := by
  have hA := old_sum hx (le_refl s)
  rw [infOn_self] at hA
  have hB := old_sum hx hst.le
  have hC := (f5_vertical_left hx t).sub hB
  have hg := (hA.sub hB).add hC
  have hC' : ∀ r : jumps x, circDist (jump x r) (height x r s) (height x r t) ≤
      ((if (r : ℝ≥0) ≤ s then height x r s else 0) - (if (r : ℝ≥0) ≤ s then height x r t else 0)) +
        ((if (r : ℝ≥0) < t then height x r t else 0) - (if (r : ℝ≥0) ≤ s then height x r t else 0)) := by
    intro r
    rcases le_or_gt (r : ℝ≥0) s with h | h
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (h.trans_lt hst), sub_self, add_zero]
      have hmono : height x r t ≤ height x r s := by
        rw [height_of_le h, height_of_le (h.trans hst.le), infOn_split hx h hst.le]
        exact max_le_max (sub_le_sub_right (min_le_left _ _) _) le_rfl
      exact (circDist_le _ _ _).trans (abs_of_nonneg (sub_nonneg.2 hmono)).le
    · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), height_of_lt h, sub_zero, zero_add, sub_zero]
      rcases lt_trichotomy (r : ℝ≥0) t with hrt | hrt | hrt
      · rw [ite_eq_left hrt]
        refine (circDist_le _ _ _).trans ?_
        rw [zero_sub, abs_neg, abs_of_nonneg (height_nonneg _ _ _)]
      · have et : height x r t = jump x r := by rw [← hrt]; exact height_self hx r
        rw [ite_eq_right (not_lt.2 hrt.ge), et, circDist_full' (hx.up r)]
      · rw [ite_eq_right (not_lt.2 hrt.le), height_of_lt hrt, circDist_self (hx.up r)]
  have h1 := (summable_circ hx s t).hasSum
  have h2 := hasSum_le hC' h1 hg
  have hline : |lineCoord x s - lineCoord x t| = infOn x 0 s - infOn x 0 t := by
    have h0 : infOn x 0 t ≤ infOn x 0 s := by
      rw [infOn_split hx zero_le hst.le]
      exact min_le_left _ _
    unfold lineCoord
    rw [abs_of_nonpos (by linarith)]
    ring
  unfold loopDist
  rw [hline]
  linarith

theorem tendsto_loopDist (hx : IsGoodPath x) (s0 : ℝ≥0) : Tendsto (fun s => loopDist x s0 s) (𝓝 s0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : ∀ s, dist (loopDist x s0 s) 0 = loopDist x s0 s := fun s => by
    rw [Real.dist_0_eq_abs, abs_of_nonneg (loopDist_nonneg hx _ _)]
  simp only [hd]
  rw [← nhdsLT_sup_nhdsGE s0, eventually_sup]
  refine ⟨?_, ?_⟩
  · rcases eq_zero_or_pos s0 with h0 | h0
    · have : Iio s0 = ∅ := by
        rw [h0]
        exact eq_empty_of_forall_notMem fun a ha => (show a < 0 from ha).not_ge zero_le
      rw [this, nhdsWithin_empty]
      exact eventually_bot
    have h : ∀ᶠ v in 𝓝[<] s0, |x v - Function.leftLim x s0| < ε / 4 :=
      Metric.tendsto_nhds.1 (tendsto_left hx s0) (ε / 4) (by positivity)
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 h
    refine eventually_of_mem (Ioo_mem_nhdsLT hl) fun s hs => ?_
    rw [(isLoopDist hx).symm]
    have hb := loopDist_le hx hs.2
    have h1 : Function.leftLim x s0 - ε / 4 ≤ infOn x s s0 := by
      refine le_infOn hs.2.le fun v hv => ?_
      rcases hv.2.eq_or_lt with h | h
      · rw [h]; linarith [leftLim_le hx s0]
      · have := abs_lt.1 (show |x v - Function.leftLim x s0| < ε / 4 from hsub ⟨hs.1.trans_le hv.1, h⟩)
        linarith [this.1]
    have h2 := abs_lt.1 (show |x s - Function.leftLim x s0| < ε / 4 from hsub hs)
    linarith [h2.2]
  · have h : ∀ᶠ v in 𝓝[≥] s0, |x v - x s0| < ε / 4 :=
      Metric.tendsto_nhds.1 (continuousWithinAt_Ioi_iff_Ici.1 (hx.cadlag.isRightContinuous s0)) (ε / 4)
        (by positivity)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
    refine eventually_of_mem (Ico_mem_nhdsGE hu) fun s hs => ?_
    rcases hs.1.eq_or_lt with h' | h'
    · rw [← h', (isLoopDist hx).self]; exact hε
    have hb := loopDist_le hx h'
    have h1 : x s0 - ε / 4 ≤ infOn x s0 s := by
      refine le_infOn hs.1 fun v hv => ?_
      have := abs_lt.1 (show |x v - x s0| < ε / 4 from hsub ⟨hv.1, hv.2.trans_lt hs.2⟩)
      linarith [this.1]
    have h2 := abs_lt.1 (show |x s - x s0| < ε / 4 from hsub hs)
    linarith [h2.2, leftLim_le hx s]

theorem continuous_loopDist (hx : IsGoodPath x) : Continuous fun q : ℝ≥0 × ℝ≥0 => loopDist x q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  have h := isLoopDist hx
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun q : ℝ≥0 × ℝ≥0 => loopDist x q0.1 q.1 + loopDist x q0.2 q.2) (𝓝 q0) (𝓝 0) := by
    have := ((tendsto_loopDist hx q0.1).comp (continuous_fst.tendsto q0)).add
      ((tendsto_loopDist hx q0.2).comp (continuous_snd.tendsto q0))
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h1
  rw [Real.dist_eq, abs_sub_le_iff]
  have a := h.tri q.1 q0.1 q.2
  have b := h.tri q0.1 q0.2 q.2
  have c := h.tri q0.1 q.1 q0.2
  have d := h.tri q.1 q.2 q0.2
  rw [h.symm q.1 q0.1] at a
  rw [h.symm q.2 q0.2] at d
  constructor <;> linarith

/-! ## Passage times -/

/-- The first time after `a` at which the path is below the level `c ≤ x_a`. -/
theorem passage (hx : IsGoodPath x) (a : ℝ≥0) (c : ℝ) (hc : c ≤ x a) :
    {t | a ≤ t ∧ x t < c}.Nonempty ∧ a ≤ sInf {t | a ≤ t ∧ x t < c} ∧ x (sInf {t | a ≤ t ∧ x t < c}) = c ∧
      infOn x a (sInf {t | a ≤ t ∧ x t < c}) = c := by
  set S := {t | a ≤ t ∧ x t < c} with hS
  have hne : S.Nonempty := by
    obtain ⟨b, hb⟩ := bddBelow_image hx 0 a
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := not_bddBelow_iff.1 hx.unbdd (min b c)
    refine ⟨v, ?_, hv.trans_le (min_le_right _ _)⟩
    by_contra h
    exact (hv.trans_le (min_le_left _ _)).not_ge (hb ⟨v, ⟨zero_le, (not_le.1 h).le⟩, rfl⟩)
  have hbdd : BddBelow S := OrderBot.bddBelow S
  set τ := sInf S with hτ
  have haτ : a ≤ τ := le_csInf hne fun t ht => ht.1
  have hbefore : ∀ v ∈ Ico a τ, c ≤ x v := fun v hv =>
    not_lt.1 fun h => notMem_of_lt_csInf hv.2 hbdd ⟨hv.1, h⟩
  have hle : x τ ≤ c := by
    by_contra h
    have h' : ∀ᶠ v in 𝓝[≥] τ, c < x v :=
      (continuousWithinAt_Ioi_iff_Ici.1 (hx.cadlag.isRightContinuous τ)).eventually (lt_mem_nhds (not_le.1 h))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h'
    obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hbdd hne).1 (show sInf S < u from hu)
    exact (hsub ⟨csInf_le hbdd hv, hvu⟩ : c < x v).not_gt hv.2
  have hge : c ≤ x τ := by
    rcases haτ.eq_or_lt with h | h
    · rw [← h]; exact hc
    · exact (le_leftLim hx h hbefore).trans (leftLim_le hx τ)
  have heq : x τ = c := le_antisymm hle hge
  refine ⟨hne, haτ, heq, le_antisymm (heq ▸ infOn_le hx haτ le_rfl) (le_infOn haτ fun v hv => ?_)⟩
  rcases hv.2.eq_or_lt with h | h
  · rw [h]; exact hge
  · exact hbefore v ⟨hv.1, h⟩

theorem lineTime_spec (hx : IsGoodPath x) {y : ℝ} (hy : 0 ≤ y) :
    {t | x t < -y}.Nonempty ∧ x (lineTime x y) = -y ∧ infOn x 0 (lineTime x y) = -y := by
  have h := passage hx 0 (-y) (by rw [hx.zero]; linarith)
  have e : {t : ℝ≥0 | 0 ≤ t ∧ x t < -y} = {t | x t < -y} := by
    ext t
    simp
  rw [e] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

theorem f5_at_lineTime {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (y : ℝ) (hy : 0 ≤ y) :
    lineCoord x (lineTime x y) = y ∧ ∀ r ∈ jumps x, height x r (lineTime x y) = 0 := by
  obtain ⟨_, _, h⟩ := lineTime_spec hx hy
  refine ⟨by rw [lineCoord, h, neg_neg], fun r _ => ?_⟩
  rcases lt_or_ge (lineTime x y) r with hr | hr
  · exact height_of_lt hr
  · rw [height_of_le hr]
    refine max_eq_right (sub_nonpos.2 ?_)
    have h1 := infOn_le hx hr (le_refl (lineTime x y))
    have h2 := infOn_zero_le_leftLim hx hr
    rw [h] at h2
    linarith

theorem circleTime_spec (hx : IsGoodPath x) {r : ℝ≥0} {h : ℝ} (hh : h ∈ Icc 0 (jump x r)) :
    {t | r ≤ t ∧ x t < Function.leftLim x r + h}.Nonempty ∧ r ≤ circleTime x r h ∧
      x (circleTime x r h) = Function.leftLim x r + h ∧ infOn x r (circleTime x r h) = Function.leftLim x r + h := by
  have h2 := hh.2
  unfold jump at h2
  exact passage hx r _ (by linarith)

theorem f5_at_circleTime {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {h : ℝ}
    (hh : h ∈ Icc 0 (jump x r)) :
    height x r (circleTime x r h) = h ∧ lineCoord x (circleTime x r h) = lineCoord x r ∧
      (∀ r' ∈ jumps x, r' < r → height x r' (circleTime x r h) = height x r' r) ∧
      ∀ r' ∈ jumps x, r < r' → height x r' (circleTime x r h) = 0 := by
  obtain ⟨_, hrτ, hxτ, hiτ⟩ := circleTime_spec hx hh
  set τ := circleTime x r h with hτ
  have h0 : 0 ≤ h := hh.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [height_of_le hrτ, hiτ, add_sub_cancel_left]
    exact max_eq_left h0
  · have e : infOn x 0 τ = infOn x 0 r := by
      rw [infOn_split hx zero_le hrτ, hiτ]
      have := infOn_zero_le_leftLim hx (le_refl r)
      exact min_eq_left (by linarith)
    rw [lineCoord, lineCoord, e]
  · intro r' _ hr'
    have e : infOn x r' τ = infOn x r' r := by
      rw [infOn_split hx hr'.le hrτ, hiτ]
      have := infOn_le_leftLim hx hr' (le_refl r)
      exact min_eq_left (by linarith)
    rw [height_of_le (hr'.le.trans hrτ), height_of_le hr'.le, e]
  · intro r' _ hr'
    rcases lt_or_ge τ r' with h' | h'
    · exact height_of_lt h'
    · rw [height_of_le h']
      refine max_eq_right (sub_nonpos.2 ?_)
      have h1 := infOn_le hx h' (le_refl τ)
      have h2 := infOn_le_leftLim hx hr' h'
      rw [hiτ] at h2
      linarith

theorem f5_intervals_order {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r r' t : ℝ≥0} (hr : r ∈ jumps x) (hr' : r' ∈ jumps x)
    (hrr' : r < r') (hr't : r' ≤ t) : x t - Function.leftLim x r' ≤ x t - infOn x r t :=
  sub_le_sub_left (infOn_le_leftLim hx hrr' hr't) _

/-! ## The quotient: line, circles, contour -/

theorem dist_contour (hx : IsGoodPath x) (s t : ℝ≥0) : dist (contour x s) (contour x t) = loopDist x s t := by
  exact (SeparationQuotient.dist_mk (α := LoopTime x) s t).trans (ite_eq_left (isLoopDist hx))

theorem line_isom (hx : IsGoodPath x) (y y' : ℝ) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    dist (linePt x y) (linePt x y') = |y - y'| := by
  obtain ⟨h1, h2⟩ := f5_at_lineTime hx y hy
  obtain ⟨h1', h2'⟩ := f5_at_lineTime hx y' hy'
  have hz : (fun r : jumps x => circDist (jump x r) (height x r (lineTime x y)) (height x r (lineTime x y'))) =
      fun _ => 0 := by
    funext r
    rw [h2 r r.2, h2' r r.2]
    exact circDist_self (hx.up r)
  rw [linePt, linePt, dist_contour hx, loopDist, h1, h1', hz, tsum_zero, add_zero]

theorem circle_isom (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {h h' : ℝ} (hh : h ∈ Icc 0 (jump x r))
    (hh' : h' ∈ Icc 0 (jump x r)) : dist (circlePt x r h) (circlePt x r h') = circDist (jump x r) h h' := by
  obtain ⟨a1, a2, a3, a4⟩ := f5_at_circleTime hx hr hh
  obtain ⟨b1, b2, b3, b4⟩ := f5_at_circleTime hx hr hh'
  rw [circlePt, circlePt, dist_contour hx, loopDist, a2, b2, sub_self, abs_zero, zero_add]
  rw [tsum_eq_single (⟨r, hr⟩ : jumps x)]
  · rw [a1, b1]
  · intro r' hr'
    have hne : (r' : ℝ≥0) ≠ r := fun e => hr' (Subtype.ext e)
    rcases lt_or_gt_of_ne hne with c | c
    · rw [a3 r' r'.2 c, b3 r' r'.2 c]
      exact circDist_self (hx.up r')
    · rw [a4 r' r'.2 c, b4 r' r'.2 c]
      exact circDist_self (hx.up r')

theorem contour_continuous (hx : IsGoodPath x) : Continuous (contour x) := by
  refine continuous_iff_continuousAt.2 fun s0 => tendsto_iff_dist_tendsto_zero.2 ?_
  refine (tendsto_loopDist hx s0).congr fun s => ?_
  rw [dist_contour hx, (isLoopDist hx).symm]

/-- A bounded set of the looptree is visited only in a bounded time. -/
theorem contour_preimage_bounded (hx : IsGoodPath x) (t0 : ℝ≥0) (R : ℝ) :
    ∃ T : ℝ≥0, ∀ t, dist (contour x t) (contour x t0) ≤ R → t ≤ T := by
  have hb0 : 0 ≤ lineCoord x t0 := by
    have := infOn_le hx (le_refl (0 : ℝ≥0)) (zero_le : (0 : ℝ≥0) ≤ t0)
    rw [hx.zero] at this
    exact neg_nonneg.2 this
  set y := lineCoord x t0 + |R| + 1 with hy
  have hy0 : 0 ≤ y := by positivity
  refine ⟨lineTime x y, fun t ht => not_lt.1 fun hlt => ?_⟩
  have h1 : y ≤ lineCoord x t := by
    have h2 : infOn x 0 t ≤ infOn x 0 (lineTime x y) := by
      rw [infOn_split hx zero_le hlt.le]
      exact min_le_left _ _
    rw [(lineTime_spec hx hy0).2.2] at h2
    unfold lineCoord
    linarith
  rw [dist_contour hx] at ht
  have h3 : |lineCoord x t - lineCoord x t0| ≤ loopDist x t t0 :=
    le_add_of_nonneg_right (tsum_nonneg fun r : jumps x => circ_nonneg hx _ _ _)
  have h4 := le_abs_self (lineCoord x t - lineCoord x t0)
  linarith [le_abs_self R]

theorem properSpace (hx : IsGoodPath x) : ProperSpace (Looptree x) := by
  refine ⟨fun z R => ?_⟩
  obtain ⟨t0, rfl⟩ : ∃ t0, contour x t0 = z := SeparationQuotient.surjective_mk z
  obtain ⟨T, hT⟩ := contour_preimage_bounded hx t0 R
  refine (isCompact_Icc.image (contour_continuous hx) : IsCompact (contour x '' Icc 0 T)).of_isClosed_subset
    Metric.isClosed_closedBall fun w hw => ?_
  obtain ⟨t, rfl⟩ : ∃ t, contour x t = w := SeparationQuotient.surjective_mk w
  exact ⟨t, ⟨zero_le, hT t hw⟩, rfl⟩

theorem contour_proper (hx : IsGoodPath x) : Tendsto (contour x) (cocompact ℝ≥0) (cocompact (Looptree x)) := by
  rw [hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (contour x 0)
  obtain ⟨T, hT⟩ := contour_preimage_bounded hx 0 R
  refine eventually_of_mem (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).compl_mem_cocompact fun t ht h => ?_
  exact ht ⟨zero_le, hT t (hR h)⟩

/-- **27.F5, with 27.F6(a)**: the looptree of a good path. -/
theorem core {x : ℝ≥0 → ℝ} (h : IsGoodPath x) : IsLooptreeCore x where
  vertical := h.vertical
  finite := summable_circ h
  pseudo := isLoopDist h
  cont := continuous_loopDist h
  zero _ _ hst := f5_zero h hst
  proper := properSpace h
  contour_cont := contour_continuous h
  contour_proper := contour_proper h
  line_passage y hy := ⟨(lineTime_spec h hy).1, (lineTime_spec h hy).2.1⟩
  line_isom := line_isom h
  circle_passage _ _ _ hh := ⟨(circleTime_spec h hh).1, (circleTime_spec h hh).2.2.1⟩
  circle_isom _ hr _ hh _ hh' := circle_isom h hr hh hh'

/-! ## Circles are disjoint -/

/-- Before a jump there is, after any earlier time, a circle which is still in progress. -/
theorem exists_circle_between (hx : IsGoodPath x) {a r : ℝ≥0} (hr : r ∈ jumps x) (har : a < r) :
    ∃ w ∈ jumps x, a < w ∧ w < r ∧ 0 < height x w r := by
  by_contra hno
  have h1 := (f5_vertical_left hx r).sub (old_sum hx har.le)
  have hz : (fun w : jumps x => (if (w : ℝ≥0) < r then height x w r else 0) -
      (if (w : ℝ≥0) ≤ a then height x w r else 0)) = fun _ => 0 := by
    funext w
    rcases le_or_gt (w : ℝ≥0) a with h | h
    · rw [ite_eq_left h, ite_eq_left (h.trans_lt har), sub_self]
    · rw [ite_eq_right (not_le.2 h), sub_zero]
      split_ifs with hwr
      · exact le_antisymm (not_lt.1 fun hp => hno ⟨w, w.2, h, hwr, hp⟩) (height_nonneg _ _ _)
      · rfl
  rw [hz] at h1
  have h2 := h1.unique hasSum_zero
  have h3 := hx.strict r hr a har
  have h4 : infOn x a r ≤ sInf (x '' Ico a r) := by
    refine le_csInf ((nonempty_Ico.2 har).image x) (forall_mem_image.2 fun v hv => ?_)
    exact infOn_le hx hv.1 hv.2.le
  linarith

theorem circlePt_ne (hx : IsGoodPath x) {v r : ℝ≥0} (hv : v ∈ jumps x) (hr : r ∈ jumps x) (hvr : v < r) {u u' : ℝ}
    (hu : u ∈ Icc 0 (jump x r)) (hu' : u' ∈ Icc 0 (jump x v)) : circlePt x r u ≠ circlePt x v u' := by
  intro heq
  obtain ⟨w, hw, hvw, hwr, hpos⟩ := exists_circle_between hx hr hvr
  have h1 := (f5_at_circleTime hx hr hu).2.2.1 w hw hwr
  have h2 := (f5_at_circleTime hx hv hu').2.2.2 w hw hvw
  have h3 : loopDist x (circleTime x r u) (circleTime x v u') = 0 := by
    rw [← dist_contour hx]
    exact dist_eq_zero.2 heq
  have h4 : circDist (jump x w) (height x w (circleTime x r u)) (height x w (circleTime x v u')) ≤
      loopDist x (circleTime x r u) (circleTime x v u') := by
    refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    exact (summable_circ hx _ _).le_tsum (⟨w, hw⟩ : jumps x) fun _ _ => circ_nonneg hx _ _ _
  rw [h1, h2, h3] at h4
  exact h4.not_gt (circDist_pos hpos (height_lt_jump hx hw hwr))

theorem disjoint {x : ℝ≥0 → ℝ} (h : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) {u : ℝ} (hu : u ∈ Icc 0 (jump x r)) :
    (∀ r' ∈ jumps x, r' ≠ r → ∀ u' ∈ Icc 0 (jump x r'), circlePt x r u ≠ circlePt x r' u') ∧
    ∀ y, 0 ≤ y → circlePt x r u ≠ linePt x y := by
  refine ⟨fun r' hr' hne u' hu' => ?_, fun y hy heq => ?_⟩
  · rcases lt_or_gt_of_ne hne with c | c
    · exact circlePt_ne h hr' hr c hu hu'
    · exact (circlePt_ne h hr hr' c hu' hu).symm
  · obtain ⟨w, hw, _, hwr, hpos⟩ := exists_circle_between h hr (jump_pos_time hr)
    have h1 := (f5_at_circleTime h hr hu).2.2.1 w hw hwr
    have h2 := (f5_at_lineTime h y hy).2 w hw
    have h3 : loopDist x (circleTime x r u) (lineTime x y) = 0 := by
      rw [← dist_contour h]
      exact dist_eq_zero.2 heq
    have h4 : circDist (jump x w) (height x w (circleTime x r u)) (height x w (lineTime x y)) ≤
        loopDist x (circleTime x r u) (lineTime x y) := by
      refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      exact (summable_circ h _ _).le_tsum (⟨w, hw⟩ : jumps x) fun _ _ => circ_nonneg h _ _ _
    rw [h1, h2, h3] at h4
    exact h4.not_gt (circDist_pos hpos (height_lt_jump h hw hwr))

end MoT.Pf.S27_F5
