import MoT.S33P3BI
import MoT.S33P2

/-!
# 33.P3b, part J: one good chain and the independent forest

`GC`: the good chains. `layout`: over a good chain the forest satisfies `Lay` almost surely (33.P2). `side_fixed`: so the list by disconnection is the
concatenation of the backward segments; `law_fixed`: its law is that of the concatenation of independent forward segments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip MoT.Sk33 MoT.S33P1 MoT.Anc For

variable {γ : ℝ} {e : Side} {c : RawChain HField}

/-- The glued length and the perimeter of a bead, as measurable functions. -/
def glA (γ : ℝ) (e : Side) (g : HField) : ℝ := (nb γ e.opp g).toReal
def glL (γ : ℝ) (g : HField) : ℝ := (nb γ .left g + nb γ .right g).toReal

theorem measurable_glA (γ : ℝ) (e : Side) : Measurable (glA γ e) := (measurable_nb γ e.opp).ennreal_toReal
theorem measurable_glL (γ : ℝ) : Measurable (glL γ) := ((measurable_nb γ .left).add (measurable_nb γ .right)).ennreal_toReal

theorem glA_eq {g : HField} (h : Nice γ g) : glA γ e g = bankA γ e g := by rw [glA, nb_eq h, bankA]
theorem glL_eq {g : HField} (h : Nice γ g) : glL γ g = perim γ g := by
  rw [glL, ← perim_eq h, ENNReal.toReal_ofReal (by rw [perim]; exact ENNReal.toReal_nonneg)]

/-- The good chains: 33.P1b, positive labels, summable perimeters. -/
structure GC (γ : ℝ) (e : Side) (c : RawChain HField) : Prop where
  good : GoodF γ e c
  ext : GoodExt γ e c
  label : ∀ i, (c i).isSome → 0 < lab c i
  sum : ∀ T : ℝ, (∑' j, if (c j).isSome ∧ lab c j ≤ T then nb γ .left (fieldAt c j) + nb γ .right (fieldAt c j) else 0) < ⊤

/-- The occupied entries. -/
abbrev Ix (c : RawChain HField) : Type := {i // (c i).isSome}

/-- The glued interval of the bead `i` is `(stL i, stL i + glA i)`. -/
def stL (γ : ℝ) (e : Side) (c : RawChain HField) (i : ℕ) : ℝ := gluedEnd γ e c i - glA γ e (fieldAt c i)

namespace GC

theorem bank (h : GC γ e c) (i : Ix c) : 0 < bankTotal γ (fieldAt c i) e.opp ∧ bankTotal γ (fieldAt c i) e.opp < ⊤ := (h.ext.bead i i.2).banks e.opp

theorem glA_pos (h : GC γ e c) (i : Ix c) : 0 < glA γ e (fieldAt c i) := by
  rw [glA_eq (h.good.nice i i.2)]
  exact ENNReal.toReal_pos (h.bank i).1.ne' (h.bank i).2.ne

theorem prefix_lt (h : GC γ e c) (i : Ix c) : prefixLen γ c e.opp i < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (h.sum (lab c i))
  by_cases h1 : (c j).isSome ∧ lab c j < lab c i
  · have h2 := h.good.nice j h1.1
    rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.le⟩, ← nb_eq h2]
    cases e
    · exact le_add_self
    · exact le_self_add
  · rw [ite_eq_right h1]; exact zero_le

theorem stL_eq (h : GC γ e c) (i : Ix c) : stL γ e c i = (prefixLen γ c e.opp i).toReal := by
  rw [stL, gluedEnd_eq, endLen, ENNReal.toReal_add (h.prefix_lt i).ne (h.bank i).2.ne, glA_eq (h.good.nice i i.2), bankA, add_sub_cancel_right]

theorem stL_add (i : ℕ) : stL γ e c i + glA γ e (fieldAt c i) = gluedEnd γ e c i := sub_add_cancel _ _

theorem order (h : GC γ e c) (i j : Ix c) (hij : lab c i < lab c j) : stL γ e c i + glA γ e (fieldAt c i) ≤ stL γ e c j := by
  rw [stL_add, h.stL_eq, gluedEnd_eq]
  refine ENNReal.toReal_mono (h.prefix_lt j).ne ?_
  have e1 : bankTotal γ (fieldAt c i) e.opp = ∑' k, if k = (i : ℕ) then bankTotal γ (fieldAt c k) e.opp else 0 :=
    (tsum_ite_eq (i : ℕ) fun k => bankTotal γ (fieldAt c k) e.opp).symm
  rw [endLen, e1, prefixLen, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h1 : (c k).isSome ∧ lab c k < lab c i
  · have h2 : k ≠ (i : ℕ) := fun h2 => by rw [h2] at h1; exact lt_irrefl _ h1.2
    rw [ite_eq_left h1, ite_eq_right h2, add_zero, ite_eq_left ⟨h1.1, h1.2.trans hij⟩]
  · rw [ite_eq_right h1, zero_add]
    by_cases h2 : k = (i : ℕ)
    · have h3 : (c k).isSome ∧ lab c k < lab c j := by rw [h2]; exact ⟨i.2, hij⟩
      rw [ite_eq_left h2, ite_eq_left h3]
    · rw [ite_eq_right h2]; exact zero_le

theorem disj (h : GC γ e c) (i j : Ix c) (hij : i ≠ j) : Disjoint (Ioo (stL γ e c i) (stL γ e c i + glA γ e (fieldAt c i)))
    (Ioo (stL γ e c j) (stL γ e c j + glA γ e (fieldAt c j))) := by
  rw [disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_trichotomy (lab c i) (lab c j) with h5 | h5 | h5
  · exact absurd (h2.trans_le (h.order i j h5)) (not_lt.2 h3.le)
  · exact hij (Subtype.ext (h.ext.labels i j i.2 j.2 h5))
  · exact absurd (h4.trans_le (h.order j i h5)) (not_lt.2 h1.le)

end GC

/-- **The path over a good chain**: 33.P2. -/
theorem layout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hX : IsPosStable p 1 X P) (h : GC γ e c) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, Lay (path X ω) (fun i : Ix c => (κ * lab c i).toNNReal) (fun i => stL γ e c i) fun i => glA γ e (fieldAt c i) := by
  let l' : ℕ → ℝ := fun i => if (c i).isSome then stL γ e c i else 0
  let u' : ℕ → ℝ := fun i => if (c i).isSome then gluedEnd γ e c i else 0
  set l : ℕ → Ω → ℝ := fun i _ => if (c i).isSome then stL γ e c i else 0 with hl
  set u : ℕ → Ω → ℝ := fun i _ => if (c i).isSome then gluedEnd γ e c i else 0 with hu
  have hlu : ∀ i ω, 0 ≤ l i ω ∧ l i ω ≤ u i ω := fun i ω => by
    by_cases hi : (c i).isSome
    · simp only [hl, hu, ite_eq_left hi]
      refine ⟨by rw [h.stL_eq ⟨i, hi⟩]; exact ENNReal.toReal_nonneg, ?_⟩
      rw [← GC.stL_add (γ := γ) (e := e) i]
      exact le_add_of_nonneg_right (h.glA_pos ⟨i, hi⟩).le
    · simp only [hl, hu, ite_eq_right hi]
      exact ⟨le_rfl, le_rfl⟩
  have key := S33P2.n33_P2 hp hX l u (measurable_const (a := fun n => (l' n, u' n))).aemeasurable (indepFun_const_left (fun n => (l' n, u' n)) _) (.of_forall fun ω i => hlu i ω) (.of_forall fun ω i j hij => ?_)
    (.of_forall fun ω => ?_)
  · filter_upwards [key, MoT.S27F4.ae_isGoodPath hp one_pos hX] with ω ⟨h1, h2, _, _⟩ hg
    refine ⟨hg, fun i => ?_, h.glA_pos, fun i j hij => ?_, fun i j hij => ?_, fun r hr => ?_, fun y hy => ?_⟩
    · have := (hlu i ω).1
      simpa only [hl, ite_eq_left i.2] using this
    · have h3 := (Real.toNNReal_eq_toNNReal_iff (mul_pos hκ (h.label i i.2)).le (mul_pos hκ (h.label j j.2)).le).1 hij
      exact Subtype.ext (h.ext.labels i j i.2 j.2 (mul_left_cancel₀ hκ.ne' h3))
    · have h3 := (Real.toNNReal_lt_toNNReal_iff_of_nonneg (mul_pos hκ (h.label i i.2)).le).1 hij
      exact h.order i j (lt_of_mul_lt_mul_left h3 hκ.le)
    · obtain ⟨n, h3, h4, h5⟩ := h1 r hr
      by_cases hn : (c n).isSome
      · simp only [hl, hu, ite_eq_left hn] at h4 h5
        exact ⟨⟨n, hn⟩, h4, by rw [GC.stL_add]; exact h5⟩
      · simp only [hl, hu, ite_eq_right hn] at h3
        exact absurd (h3.1.trans h3.2) (lt_irrefl _)
    · have h3 := h2 y hy
      have hs : Function.support (fun n => (lineTime (path X ω) (min (u n ω) y) : ℝ) - lineTime (path X ω) (min (l n ω) y)) ⊆ {n | (c n).isSome} := by
        intro n hn
        by_contra hc
        refine hn ?_
        have hc' : ¬ (c n).isSome := hc
        simp only [hl, hu, ite_eq_right hc', sub_self]
      have h4 := (hasSum_subtype_iff_of_support_subset hs).2 h3
      refine h4.congr_fun fun i => ?_
      have hi : (c (i : ℕ)).isSome := i.2
      simp only [hl, hu, Function.comp_apply, ite_eq_left hi, GC.stL_add]
  · by_cases hi : (c i).isSome
    · by_cases hj : (c j).isSome
      · simp only [hl, hu, ite_eq_left hi, ite_eq_left hj]
        have := h.disj ⟨i, hi⟩ ⟨j, hj⟩ fun hh => hij (congrArg Subtype.val hh)
        simpa only [GC.stL_add] using this
      · simp only [hl, hu, ite_eq_right hj, Ioo_self]
        exact disjoint_empty _
    · simp only [hl, hu, ite_eq_right hi, Ioo_self]
      exact empty_disjoint _
  · refine measure_mono_null ?_ h.ext.null
    refine sdiff_subset_sdiff_right (iUnion₂_subset fun i hi => ?_)
    have hi' : (c i).isSome := hi
    refine subset_iUnion_of_subset i ?_
    simp only [hl, hu, ite_eq_left hi', stL, glA_eq (h.good.nice i hi'), subset_rfl]

/-- The points of a chain with segments `z`; the labels are scaled by `κ`. -/
def pts (γ κ : ℝ) (c : RawChain HField) (z : Ix c → Seg (RDisk γ)) : Measure (Pnt (RDisk γ)) :=
  Measure.sum fun i : Ix c => Measure.dirac ((κ * lab c i).toNNReal, glL γ (fieldAt c i), RDisk.mk γ (fieldAt c i), z i)

theorem measurable_pts (γ κ : ℝ) (c : RawChain HField) : Measurable (pts γ κ c) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [pts, Measure.sum_apply _ hA]
  exact Measurable.tsum fun i => (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply i)))))

/-- The blocks are finite. -/
theorem GC.block (h : GC γ e c) {κ : ℝ} (hκ : 0 < κ) (z : Ix c → Seg (RDisk γ)) (k : ℕ) : pts γ κ c z (block0 (RDisk γ) k) ≠ ⊤ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (k : ℝ) + 1)) (h.sum (k / κ))
  have e1 : (∑' j, if (c j).isSome ∧ lab c j ≤ k / κ then nb γ .left (fieldAt c j) + nb γ .right (fieldAt c j) else 0) =
      ∑' i : Ix c, if (c (i : ℕ)).isSome ∧ lab c i ≤ k / κ then nb γ .left (fieldAt c i) + nb γ .right (fieldAt c i) else 0 :=
    (tsum_subtype_eq_of_support_subset (s := {n | (c n).isSome}) fun n hn => by
      by_contra hc
      exact hn (ite_eq_right fun h2 : (c n).isSome ∧ lab c n ≤ k / κ => hc h2.1)).symm
  refine (lt_of_le_of_lt ?_ h1).ne
  rw [pts, Measure.sum_apply _ (measurableSet_block0 k), e1, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hi : (c (i : ℕ)).isSome := i.2
  rw [Measure.dirac_apply' _ (measurableSet_block0 k)]
  by_cases h2 : ((κ * lab c i).toNNReal, glL γ (fieldAt c i), RDisk.mk γ (fieldAt c i), z i) ∈ block0 (RDisk γ) k
  · rw [indicator_of_mem h2, Pi.one_apply]
    have h3 : 0 < glL γ (fieldAt c i) := by
      have h4 := h.good.nice i hi
      have h5 := (h.ext.bead i hi).banks
      rw [glL, nb_eq h4, nb_eq h4]
      exact ENNReal.toReal_pos (add_pos_of_pos_of_nonneg (h5 .left).1 zero_le).ne' (ENNReal.add_lt_top.2 ⟨(h5 .left).2, (h5 .right).2⟩).ne
    rcases h2 with ⟨h4, h5⟩ | h4
    · have h6 : lab c i ≤ k / κ := by
        rw [le_div_iff₀ hκ, mul_comm]
        have : ((κ * lab c i).toNNReal : ℝ) ≤ k := by exact_mod_cast h4
        rwa [Real.coe_toNNReal _ (mul_pos hκ (h.label i hi)).le] at this
      rw [ite_eq_left ⟨hi, h6⟩]
      have h7 : ENNReal.ofReal (glL γ (fieldAt c i)) ≤ nb γ .left (fieldAt c i) + nb γ .right (fieldAt c i) := ENNReal.ofReal_toReal_le
      refine le_trans ?_ (mul_le_mul_right h7 _)
      rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 1 / ((k : ℝ) + 1) < glL γ (fieldAt c i) := h5
      rw [div_lt_iff₀ hk] at h8
      linarith
    · exact absurd h3 (not_lt.2 h4)
  · rw [indicator_of_notMem h2]; exact zero_le

end MoT.S33P3B
