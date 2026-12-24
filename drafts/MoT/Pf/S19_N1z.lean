import MoT.Pf.S19_ConeBeads
import MoT.Pf.S19_N1f
import MoT.Pf.S19_N1o
import MoT.Pf.S19_N1q
import MoT.Pf.S19_N1w
import MoT.Pf.S18_N4
import MoT.Pf.S18_N6a
import MoT.Pf.S17_N17_3
import MoT.Anc_15_4
import MoT.Anc_15_text
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N32_1FinBr
import IGBlueprint.Lib.N32_3FinSi
import IGBlueprint.Lib.N32_3FinCl

/-!
# 19.N19.1, part z: the pieces of each half, and the two theorems of the node

**The order.**  The two walls of the root are the two flow line rays from `0`.  Their logarithms are
two proper lines, repeated by the deck translations, which alternate and never run along each other.
The closed half plane of the chart of a piece lifts into the closed strip between two neighbouring
lines: its two banks run along the two lines, and its opening is a point where the lines meet.  Two
ordered lines visit their common points in the same order.  Hence the pieces of a half come in the
same order on both walls (`n19_1_order`, `sameOrder`).

**The theorems.**  `n19_1_pieces` is proved.  `n19_1_law` is proved from one named premise,
`PairBeads`: node 16.C2 for the two root walks.  It also uses the statement of Theorem 15.4 and of
its kernel form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc MoT.Anc MoT.S19 IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr seeds good_ctr past_eq future_eq)
open IGBlueprint.Lib.N34_3
open MoT.Pf.S19_N19_2 MoT.Pf.S19_N1o MoT.Pf.S19_N1q

/-- Two families of lines which alternate, each obtained from one line by the deck translations, and
such that no line of one family runs along a line of the other. -/
structure Rows (F G : ℤ → ℝ → ℂ) : Prop where
  pF : ∀ n, ProperLine (F n)
  pG : ∀ n, ProperLine (G n)
  tF : ∀ n t, F n t = F 0 t + (n : ℂ) * (2 * π * Complex.I)
  tG : ∀ n t, G n t = G 0 t + (n : ℂ) * (2 * π * Complex.I)
  FG : ∀ n, downSet (F n) ⊆ downSet (G n)
  GF : ∀ n, downSet (G n) ⊆ downSet (F (n + 1))
  nrF : ∀ m n p q, p < q → ¬ F m '' Icc p q ⊆ range (G n)
  nrG : ∀ m n p q, p < q → ¬ G m '' Icc p q ⊆ range (F n)

/-- A wall: a curve from `0` which, on a parameter `c`, is the exponential of the line `L`. -/
structure LiftOf (X : Curve) (L : ℝ → ℂ) (c : ℝ → ℝ) : Prop where
  mono : StrictMono c
  range_eq : range c = Ioo 0 1
  run : ∀ s, X.run (c s) = pt (Complex.exp (L s))
  zero : X.run 0 = pt 0

section Band

variable {F G : ℤ → ℝ → ℂ} {X Y : Curve} {cX cY : ℝ → ℝ}

lemma not_down_of_closure_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (upSet f)) :
    z ∉ downSet f := (IGBlueprint.Lib.N29_5Fin.mem_closure_upSet hf).1 h

/-- Two points of two ordered lines of the first band are met in the same order. -/
lemma Rows.order (R : Rows F G) {s s' r r' : ℝ} (h : F 0 s = G 0 r) (h' : F 0 s' = G 0 r') :
    s < s' ↔ r < r' := by
  have hF := R.pF 0
  have hG := R.pG 0
  have hb : IGBlueprint.Lib.N29_5Fin.Below (F 0) (G 0) :=
    ⟨R.FG 0, IGBlueprint.Lib.N29_11Fin.up_sub hF hG (R.FG 0)⟩
  obtain ⟨a, ha, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s
  obtain ⟨a', ha', rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s'
  obtain ⟨b, hb1, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r
  obtain ⟨b', hb', rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r'
  have key := IGBlueprint.Lib.N29_5Fin.contact_lt_iff hF hG hb (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self hb1) (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb')
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha, IGBlueprint.Lib.N29_5Fin.lineArc_mid hb1, h])
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha', IGBlueprint.Lib.N29_5Fin.lineArc_mid hb', h'])
  have hm := IGBlueprint.Lib.N29_5Fin.lt_strictMono
  rw [hm.lt_iff_lt ha ha', hm.lt_iff_lt hb1 hb']
  exact key

/-- A bank of a chart: it follows the line `L` up to one deck translation, and the lift has a limit at
the opening. -/
lemma bank {L Λx : ℝ → ℂ} {c u : ℝ → ℝ} {a b : ℝ} {sA : ℝ} (hL : Continuous L)
    (hc : StrictMono c) (hrc : range c = Ioo 0 1) (huc : ContinuousOn u (Ioi 0))
    (hum : StrictMonoOn u (Ioi 0)) (hui : u '' Ioi 0 = Ioo a b) (ha : 0 < a) (hb : b ≤ 1)
    (hab : a < b) (hsA : c sA = a) (hΛ : ContinuousOn Λx (Ici 0))
    (hexp : ∀ x > 0, ∀ s, c s = u x → Complex.exp (Λx x) = Complex.exp (L s)) :
    ∃ (m : ℤ) (s : ℝ → ℝ), (∀ x > 0, c (s x) = u x ∧ Λx x = L (s x) + (m : ℂ) * (2 * π * Complex.I)) ∧
      StrictMonoOn s (Ioi 0) ∧ ContinuousOn s (Ioi 0) ∧
      Λx 0 = L sA + (m : ℂ) * (2 * π * Complex.I) := by
  -- the clock as an order isomorphism onto the open unit interval
  have hmem : ∀ t, c t ∈ Ioo (0 : ℝ) 1 := fun t => hrc ▸ mem_range_self t
  have hsurj : Function.Surjective fun t => (⟨c t, hmem t⟩ : Ioo (0 : ℝ) 1) := by
    rintro ⟨q, hq⟩
    rw [← hrc] at hq
    obtain ⟨t, ht⟩ := hq
    exact ⟨t, Subtype.ext ht⟩
  set E : ℝ ≃o Ioo (0 : ℝ) 1 :=
    StrictMono.orderIsoOfSurjective (fun t => ⟨c t, hmem t⟩) (fun _ _ h => hc h) hsurj with hE
  have hEc : ∀ t, (E t : ℝ) = c t := fun t => rfl
  have hu1 : ∀ x > 0, u x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 : u x ∈ Ioo a b := hui ▸ mem_image_of_mem u hx
    exact ⟨ha.trans h1.1, h1.2.trans_le hb⟩
  set s : ℝ → ℝ := fun x => if h : u x ∈ Ioo (0 : ℝ) 1 then E.symm ⟨u x, h⟩ else 0 with hs
  have hsE : ∀ x (h : u x ∈ Ioo (0 : ℝ) 1), s x = E.symm ⟨u x, h⟩ := fun x h => by
    simp only [hs]
    exact dif_pos h
  have hs1 : ∀ x > 0, c (s x) = u x := fun x hx => by
    rw [hsE x (hu1 x hx), ← hEc, E.apply_symm_apply]
  have hsm : StrictMonoOn s (Ioi 0) := fun x hx y hy hxy => by
    rw [← hc.lt_iff_lt, hs1 x hx, hs1 y hy]
    exact hum hx hy hxy
  have hsc : ContinuousOn s (Ioi 0) := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun x : Ioi (0 : ℝ) => (⟨u x.1, hu1 x.1 x.2⟩ : Ioo (0 : ℝ) 1) :=
      (continuousOn_iff_continuous_restrict.1 huc).subtype_mk _
    exact (E.symm.continuous.comp h1).congr fun x => (hsE x.1 (hu1 x.1 x.2)).symm
  -- the difference of the two logarithms is constant
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  have hA : Continuous fun x : Ioi (0 : ℝ) => Λx x.1 :=
    continuousOn_iff_continuous_restrict.1 (hΛ.mono Ioi_subset_Ici_self)
  have hB : Continuous fun x : Ioi (0 : ℝ) => L (s x.1) :=
    hL.comp (continuousOn_iff_continuous_restrict.1 hsc)
  have h1x : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  have hconst := IGBlueprint.Lib.N27_3.sub_const_of_exp_eq hA hB
    (fun x => hexp x.1 x.2 _ (hs1 x.1 x.2)) ⟨1, h1x⟩
  have he : Complex.exp (Λx 1 - L (s 1)) = 1 := by
    rw [Complex.exp_sub, hexp 1 h1x _ (hs1 1 h1x), div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
  have hΛs : ∀ x > 0, Λx x = L (s x) + (m : ℂ) * (2 * π * Complex.I) := fun x hx => by
    rw [← hm]
    exact hconst ⟨x, hx⟩
  refine ⟨m, s, fun x hx => ⟨hs1 x hx, hΛs x hx⟩, hsm, hsc, ?_⟩
  -- the limit at the opening
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_order.2 ⟨fun q hq => ?_, fun q hq => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h1 : u x ∈ Ioo a b := hui ▸ mem_image_of_mem u hx
      exact hq.trans h1.1
    · obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hq hab)
      have hv : v ∈ u '' Ioi 0 := by
        rw [hui]
        exact ⟨hv1, hv2.trans_le (min_le_right _ _)⟩
      obtain ⟨x₁, hx₁, rfl⟩ := hv
      filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.1 hx₁)] with x hx
      exact (hum hx.1 hx₁ hx.2).trans (hv2.trans_le (min_le_left _ _))
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans_le hb⟩
  have hsa : E.symm ⟨a, haI⟩ = sA := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext hsA.symm
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝 sA) := by
    have h1 : Tendsto (fun x => E.symm (if h : u x ∈ Ioo (0 : ℝ) 1 then ⟨u x, h⟩ else ⟨a, haI⟩))
        (𝓝[>] 0) (𝓝 (E.symm ⟨a, haI⟩)) := by
      refine (E.symm.continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
      refine hu0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [dif_pos (hu1 x hx)]
    rw [hsa] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [dif_pos (hu1 x hx), hsE x (hu1 x hx)]
  have h1 : Tendsto Λx (𝓝[>] 0) (𝓝 (Λx 0)) :=
    ((hΛ 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  have h2 : Tendsto Λx (𝓝[>] 0) (𝓝 (L sA + (m : ℂ) * (2 * π * Complex.I))) := by
    refine (((hL.tendsto _).comp hs0).add_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hΛs x hx).symm
  exact tendsto_nhds_unique h1 h2

/-- The closed upper half plane. -/
abbrev Upper : Type := {w : ℂ | 0 ≤ w.im}

lemma sign_side {sX sY : Side} (hs : sX ≠ sY) {x : ℝ} (hx : x ≠ 0) :
    (∃ y > 0, sX.sign * y = x) ∨ ∃ y > 0, sY.sign * y = x := by
  have key : ∀ s : Side, 0 < s.sign * x → ∃ y > 0, s.sign * y = x := fun s h =>
    ⟨s.sign * x, h, by cases s <;> simp [Side.sign]⟩
  have h2 : 0 < sX.sign * x ∨ 0 < sY.sign * x := by
    cases sX <;> cases sY <;> first
      | exact absurd rfl hs
      | (simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff]
         first | exact lt_or_gt_of_ne hx | exact (lt_or_gt_of_ne hx).symm)
  exact h2.imp (key sX) (key sY)

/-- **The opening of a piece is a point where the two lines of its band meet.** -/
theorem Rows.contact (R : Rows F G) (hX : LiftOf X (F 0) cX) (hY : LiftOf Y (G 0) cY) (p : Piece)
    {sX sY : Side} (hs : sX ≠ sY)
    (rX : RunsAlong p.F sX X (p.a sX) (p.b sX) (p.u sX))
    (rY : RunsAlong p.F sY Y (p.a sY) (p.b sY) (p.u sY))
    (cX' : ChordChart p.F p.U (X.run (p.a sX)) (X.run (p.b sX)))
    (_ : ChordChart p.F p.U (Y.run (p.a sY)) (Y.run (p.b sY)))
    (hoff : ∀ q ∈ p.U, ∃ z : ℂ, q = pt z ∧ z ≠ 0 ∧ (∀ s, Complex.exp (F 0 s) ≠ z) ∧
      ∀ s, Complex.exp (G 0 s) ≠ z)
    (hmeet : ∃ a₀ ∈ upSet (F 0) ∩ downSet (G 0), pt (Complex.exp a₀) ∈ p.U)
    (haX : 0 < p.a sX) (haY : 0 < p.a sY) :
    ∃ s r, F 0 s = G 0 r ∧ cX s = p.a sX ∧ cY r = p.a sY := by
  obtain ⟨-, abX, bX1, ucX, umX, uiX, vX⟩ := rX
  obtain ⟨-, abY, bY1, ucY, umY, uiY, vY⟩ := rY
  have aI : ∀ {c : ℝ → ℝ} {a b : ℝ}, range c = Ioo 0 1 → 0 < a → a < b → b ≤ 1 → ∃ s, c s = a :=
    fun {c a b} hr h1 h2 h3 => by
      have h4 : a ∈ range c := hr ▸ ⟨h1, h2.trans_le h3⟩
      exact h4
  obtain ⟨sA, hsA⟩ := aI hX.range_eq haX abX bX1
  obtain ⟨rA, hrA⟩ := aI hY.range_eq haY abY bY1
  refine ⟨sA, rA, ?_, hsA, hrA⟩
  have hrun : ∀ {Z : Curve} {L : ℝ → ℂ} {c : ℝ → ℝ} {a b : ℝ} {u : ℝ → ℝ}, LiftOf Z L c → 0 < a →
      b ≤ 1 → u '' Ioi 0 = Ioo a b → ∀ x > 0, ∃ s, c s = u x ∧ Z.run (u x) = pt (Complex.exp (L s)) :=
    fun {Z L c a b u} hZ h1 h3 h4 x hx => by
      have h5 : u x ∈ Ioo a b := h4 ▸ mem_image_of_mem u hx
      have h6 : u x ∈ range c := hZ.range_eq ▸ ⟨h1.trans h5.1, h5.2.trans_le h3⟩
      obtain ⟨s, hs⟩ := h6
      exact ⟨s, hs, by rw [← hs, hZ.run]⟩
  -- the chart does not meet `0` or `∞` on the closed half plane
  have hval : ∀ w : Upper, ∃ z : ℂ, z ≠ 0 ∧ p.F (pt w.1) = pt z := by
    intro w
    rcases (show (0 : ℝ) ≤ w.1.im from w.2).lt_or_eq with him | him
    · have h1 : pt w.1 ∈ half := mem_image_of_mem pt him
      obtain ⟨z, hz, hz0, -⟩ := hoff _ (cX'.1.1.2.2.1.mapsTo h1)
      exact ⟨z, hz0, hz⟩
    · have hw : w.1 = (w.1.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      rcases eq_or_ne w.1.re 0 with h0 | h0
      · refine ⟨Complex.exp (F 0 sA), Complex.exp_ne_zero _, ?_⟩
        rw [hw, h0, Complex.ofReal_zero, cX'.2.1, ← hsA, hX.run]
      · rcases sign_side hs h0 with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
        · obtain ⟨s, -, h1⟩ := hrun hX haX bX1 uiX y hy
          refine ⟨Complex.exp (F 0 s), Complex.exp_ne_zero _, ?_⟩
          have h2 := vX y hy
          rw [he] at h2
          rw [hw, ← h1]
          exact h2
        · obtain ⟨s, -, h1⟩ := hrun hY haY bY1 uiY y hy
          refine ⟨Complex.exp (G 0 s), Complex.exp_ne_zero _, ?_⟩
          have h2 := vY y hy
          rw [he] at h2
          rw [hw, ← h1]
          exact h2
  set Φ : Upper → ℂ := fun w => value (p.F (pt w.1)) with hΦ
  have hΦv : ∀ w : Upper, p.F (pt w.1) = pt (Φ w) ∧ Φ w ≠ 0 := fun w => by
    obtain ⟨z, hz0, hz⟩ := hval w
    have h1 : Φ w = z := by rw [hΦ]; show value (p.F (pt w.1)) = z; rw [hz]; rfl
    rw [h1]
    exact ⟨hz, hz0⟩
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun w : Upper => p.F (pt w.1) :=
      cX'.1.2.comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val)
        fun w => IGBlueprint.Lib.N14_1.mem_closure_half_of_im w.2
    refine continuous_iff_continuousAt.2 fun w => ?_
    have h2 : ContinuousAt value (p.F (pt w.1)) := by
      rw [(hΦv w).1]
      exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact ContinuousAt.comp (g := value) (f := fun w : Upper => p.F (pt w.1)) h2 h1.continuousAt
  -- its logarithm
  have hconv : Convex ℝ {w : ℂ | 0 ≤ w.im} := convex_halfSpace_im_ge 0
  have : ContractibleSpace Upper := hconv.contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace Upper := hconv.locallyPathConnectedSpace
  obtain ⟨Λ₁, hΛ₁⟩ := IGBlueprint.Lib.N27_3.exists_log_lift (⟨Φ, hΦc⟩ : C(Upper, ℂ)) fun w => (hΦv w).2
  have hΛ₁' : ∀ w, Complex.exp (Λ₁ w) = Φ w := hΛ₁
  obtain ⟨a₀, ha₀, haU⟩ := hmeet
  obtain ⟨q, hq, hqa⟩ := cX'.1.1.2.2.1.surjOn haU
  obtain ⟨w₀, hw₀, rfl⟩ := hq
  have hw₀' : 0 < w₀.im := hw₀
  set wo : Upper := ⟨w₀, hw₀'.le⟩ with hwo
  have h0 : Complex.exp (Λ₁ wo) = Complex.exp a₀ := by
    rw [hΛ₁']
    exact OnePoint.coe_injective ((hΦv wo).1.symm.trans hqa)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  set Λ : Upper → ℂ := fun w => Λ₁ w - (n : ℂ) * (2 * π * Complex.I) with hΛd
  have hΛc : Continuous Λ := Λ₁.continuous.sub continuous_const
  have hΛe : ∀ w, Complex.exp (Λ w) = Φ w := fun w => by
    rw [hΛd]
    show Complex.exp (Λ₁ w - (n : ℂ) * (2 * π * Complex.I)) = Φ w
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hΛ₁']
  have hΛ0 : Λ wo = a₀ := by
    rw [hΛd]
    show Λ₁ wo - (n : ℂ) * (2 * π * Complex.I) = a₀
    rw [hn]; ring
  -- the open half plane stays in the band
  set O : Set Upper := {w | 0 < w.1.im} with hO
  have hOc : IsPreconnected O := by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    have h1 : (Subtype.val : Upper → ℂ) '' O = {w : ℂ | 0 < w.im} := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw; exact ⟨⟨w, le_of_lt (show 0 < w.im from hw)⟩, hw, rfl⟩
    rw [h1]
    exact (convex_halfSpace_im_gt 0).isPreconnected
  have hOU : ∀ w ∈ O, (∀ s, Λ w ≠ F 0 s) ∧ ∀ s, Λ w ≠ G 0 s := fun w hw => by
    have h1 : pt w.1 ∈ half := mem_image_of_mem pt hw
    obtain ⟨z, hz, -, hzF, hzG⟩ := hoff _ (cX'.1.1.2.2.1.mapsTo h1)
    have h2 : Φ w = z := OnePoint.coe_injective ((hΦv w).1.symm.trans hz)
    exact ⟨fun s h => hzF s (by rw [← h, hΛe, h2]), fun s h => hzG s (by rw [← h, hΛe, h2])⟩
  have hside : ∀ f : ℝ → ℂ, ProperLine f → (∀ w ∈ O, ∀ s, Λ w ≠ f s) →
      (a₀ ∈ upSet f → ∀ w ∈ O, Λ w ∈ upSet f) ∧ (a₀ ∈ downSet f → ∀ w ∈ O, Λ w ∈ downSet f) := by
    intro f hf hoffw
    obtain ⟨uo, dO, dis, cov, -, -, -, -⟩ := hf.sides
    have hsub : Λ '' O ⊆ upSet f ∪ downSet f := by
      rintro _ ⟨w, hw, rfl⟩
      rw [cov]
      rintro ⟨s, h⟩
      exact hoffw w hw s h.symm
    have hco := hOc.image Λ hΛc.continuousOn
    have hmem : a₀ ∈ Λ '' O := ⟨wo, hw₀', hΛ0⟩
    refine ⟨fun ha w hw => ?_, fun ha w hw => ?_⟩
    · exact hco.subset_left_of_subset_union uo dO dis hsub ⟨a₀, hmem, ha⟩ ⟨w, hw, rfl⟩
    · exact hco.subset_left_of_subset_union dO uo dis.symm (union_comm (upSet f) _ ▸ hsub)
        ⟨a₀, hmem, ha⟩ ⟨w, hw, rfl⟩
  have hOF : ∀ w ∈ O, Λ w ∈ upSet (F 0) := (hside _ (R.pF 0) fun w hw => (hOU w hw).1).1 ha₀.1
  have hOG : ∀ w ∈ O, Λ w ∈ downSet (G 0) := (hside _ (R.pG 0) fun w hw => (hOU w hw).2).2 ha₀.2
  have hcl : ∀ w : Upper, w ∈ closure O := by
    intro w
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have him : 0 < (w.1 + ((ε / 2 : ℝ) : ℂ) * Complex.I).im := by
      have h1 : 0 ≤ w.1.im := w.2
      simp; linarith
    refine ⟨⟨_, him.le⟩, him, ?_⟩
    rw [Subtype.dist_eq, dist_self_add_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hclU : ∀ w, Λ w ∈ closure (upSet (F 0)) ∧ Λ w ∈ closure (downSet (G 0)) := fun w =>
    ⟨map_mem_closure hΛc (hcl w) hOF, map_mem_closure hΛc (hcl w) hOG⟩
  have hnd : ∀ w, Λ w ∉ downSet (F 0) := fun w => not_down_of_closure_up (R.pF 0) (hclU w).1
  have hnu : ∀ w, Λ w ∉ upSet (G 0) := fun w =>
    (IGBlueprint.Lib.N29_5Fin.mem_closure_downSet (R.pG 0)).1 (hclU w).2
  -- the order of the lines
  have hdF : Monotone fun m => downSet (F m) :=
    monotone_int_of_le_succ fun m => (R.FG m).trans (R.GF m)
  have hdG : Monotone fun m => downSet (G m) :=
    monotone_int_of_le_succ fun m => (R.GF m).trans (R.FG (m + 1))
  have hupF : ∀ {m m'}, m ≤ m' → upSet (F m') ⊆ upSet (F m) := fun h =>
    IGBlueprint.Lib.N29_11Fin.up_sub (R.pF _) (R.pF _) (hdF h)
  have hupG : ∀ {m m'}, m ≤ m' → upSet (G m') ⊆ upSet (G m) := fun h =>
    IGBlueprint.Lib.N29_11Fin.up_sub (R.pG _) (R.pG _) (hdG h)
  have hupFG : ∀ m, upSet (G m) ⊆ upSet (F m) := fun m =>
    IGBlueprint.Lib.N29_11Fin.up_sub (R.pF _) (R.pG _) (R.FG m)
  have hupGF : ∀ m, upSet (F (m + 1)) ⊆ upSet (G m) := fun m =>
    IGBlueprint.Lib.N29_11Fin.up_sub (R.pG _) (R.pF _) (R.GF m)
  have on_line : ∀ f : ℝ → ℂ, ProperLine f → ∀ z, z ∉ upSet f → z ∉ downSet f → z ∈ range f := by
    intro f hf z h1 h2
    by_contra h3
    obtain ⟨-, -, -, cov, -, -, -, -⟩ := hf.sides
    have h4 : z ∈ upSet f ∪ downSet f := by rw [cov]; exact h3
    exact h4.elim h1 h2
  have off_line : ∀ f : ℝ → ℂ, ProperLine f → ∀ t, f t ∉ upSet f ∧ f t ∉ downSet f := by
    intro f hf t
    obtain ⟨-, -, -, cov, -, -, -, -⟩ := hf.sides
    have h1 : f t ∉ upSet f ∪ downSet f := by rw [cov]; exact not_not_intro (mem_range_self t)
    exact ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
  -- the banks
  have hg : ∀ s : Side, ∃ g : ℝ → Upper, ContinuousOn g (Ici 0) ∧
      (∀ x ≥ 0, (g x).1 = ((s.sign * x : ℝ) : ℂ)) := by
    intro s
    refine ⟨fun x => ⟨((s.sign * x : ℝ) : ℂ), by simp⟩, ?_, fun x _ => rfl⟩
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).subtype_mk
      _).continuousOn
  obtain ⟨gX, gXc, gXv⟩ := hg sX
  obtain ⟨gY, gYc, gYv⟩ := hg sY
  have hg0 : gX 0 = gY 0 := Subtype.ext (by rw [gXv 0 le_rfl, gYv 0 le_rfl]; simp)
  have hbank : ∀ {Z : Curve} {L : ℝ → ℂ} {c : ℝ → ℝ}, LiftOf Z L c → ProperLine L → ∀ (s : Side)
      (g : ℝ → Upper), (∀ x ≥ 0, (g x).1 = ((s.sign * x : ℝ) : ℂ)) → ∀ (u : ℝ → ℝ),
      (∀ x > 0, p.F (realPt (s.sign * x)) = Z.run (u x)) → ∀ x > 0, ∀ t, c t = u x →
      Complex.exp (Λ (g x)) = Complex.exp (L t) := by
    intro Z L c hZ _ s g gv u v x hx t ht
    rw [hΛe]
    refine OnePoint.coe_injective ((hΦv (g x)).1.symm.trans ?_)
    rw [gv x hx.le]
    refine (v x hx).trans ?_
    rw [← ht, hZ.run]
    rfl
  obtain ⟨m, sf, hm, smX, scX, lim⟩ := bank (Λx := fun x => Λ (gX x)) (R.pF 0).cont hX.mono
    hX.range_eq ucX umX uiX haX bX1 abX hsA (hΛc.comp_continuousOn gXc)
    (hbank hX (R.pF 0) sX gX gXv _ vX)
  obtain ⟨l, sg, hl, smY, scY, lim'⟩ := bank (Λx := fun x => Λ (gY x)) (R.pG 0).cont hY.mono
    hY.range_eq ucY umY uiY haY bY1 abY hrA (hΛc.comp_continuousOn gYc)
    (hbank hY (R.pG 0) sY gY gYv _ vY)
  have along : ∀ (s : ℝ → ℝ), StrictMonoOn s (Ioi 0) → ContinuousOn s (Ioi 0) → ∀ (f f' : ℝ → ℂ),
      (∀ x > 0, f (s x) ∈ range f') → s 1 < s 2 ∧ f '' Icc (s 1) (s 2) ⊆ range f' := by
    intro s sm sc f f' h
    have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
    have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 two_pos
    refine ⟨sm h1 h2 one_lt_two, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le one_pos hx.1
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc one_le_two (sc.mono hsub) ht
    exact h x (hsub hx)
  have hm0 : m = 0 := by
    by_contra hne
    have hz : ∀ x > 0, Λ (gX x) = F m (sf x) := fun x hx => by rw [R.tF]; exact (hm x hx).2
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : ∀ x > 0, F m (sf x) ∈ range (G (-1)) := fun x hx => by
        refine on_line _ (R.pG _) _ (fun hu => ?_) fun hd => ?_
        · exact (off_line _ (R.pF m) (sf x)).1 (hupF (by omega : m ≤ -1) (hupFG (-1) hu))
        · have h2 := R.GF (-1) hd
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, ← hz x hx] at h2
          exact hnd _ h2
      obtain ⟨h2, h3⟩ := along sf smX scX _ _ h1
      exact R.nrF _ _ _ _ h2 h3
    · have h1 : ∀ x > 0, F m (sf x) ∈ range (G 0) := fun x hx => by
        refine on_line _ (R.pG _) _ (hz x hx ▸ hnu _) fun hd => ?_
        exact (off_line _ (R.pF m) (sf x)).2 (hdF (by omega : (1 : ℤ) ≤ m) (R.GF 0 hd))
      obtain ⟨h2, h3⟩ := along sf smX scX _ _ h1
      exact R.nrF _ _ _ _ h2 h3
  have hl0 : l = 0 := by
    by_contra hne
    have hz : ∀ x > 0, Λ (gY x) = G l (sg x) := fun x hx => by rw [R.tG]; exact (hl x hx).2
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : ∀ x > 0, G l (sg x) ∈ range (F 0) := fun x hx => by
        refine on_line _ (R.pF _) _ (fun hu => ?_) (hz x hx ▸ hnd _)
        have h2 : upSet (F 0) ⊆ upSet (G (-1)) := by
          have h3 := hupGF (-1)
          rwa [show (-1 : ℤ) + 1 = 0 by norm_num] at h3
        exact (off_line _ (R.pG l) (sg x)).1 (hupG (by omega : l ≤ -1) (h2 hu))
      obtain ⟨h2, h3⟩ := along sg smY scY _ _ h1
      exact R.nrG _ _ _ _ h2 h3
    · have h1 : ∀ x > 0, G l (sg x) ∈ range (F 1) := fun x hx => by
        refine on_line _ (R.pF _) _ (fun hu => ?_) fun hd => ?_
        · have h2 := hupGF 0 hu
          rw [← hz x hx] at h2
          exact hnu _ h2
        · have h2 : downSet (F 1) ⊆ downSet (G l) := (R.FG 1).trans (hdG (by omega : (1 : ℤ) ≤ l))
          exact (off_line _ (R.pG l) (sg x)).2 (h2 hd)
      obtain ⟨h2, h3⟩ := along sg smY scY _ _ h1
      exact R.nrG _ _ _ _ h2 h3
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at lim
  rw [hl0, Int.cast_zero, zero_mul, add_zero] at lim'
  rw [← lim, ← lim', hg0]

/-- **The pieces of one band come in the same order on the two walls.** -/
theorem Rows.pieces (R : Rows F G) (hX : LiftOf X (F 0) cX) (hY : LiftOf Y (G 0) cY) (p p' : Piece)
    {sX sY : Side} (hs : sX ≠ sY)
    (hp : ∀ q ∈ [p, p'], RunsAlong q.F sX X (q.a sX) (q.b sX) (q.u sX) ∧
      RunsAlong q.F sY Y (q.a sY) (q.b sY) (q.u sY) ∧
      ChordChart q.F q.U (X.run (q.a sX)) (X.run (q.b sX)) ∧
      ChordChart q.F q.U (Y.run (q.a sY)) (Y.run (q.b sY)) ∧
      (∀ z ∈ q.U, ∃ w : ℂ, z = pt w ∧ w ≠ 0 ∧ (∀ s, Complex.exp (F 0 s) ≠ w) ∧
        ∀ s, Complex.exp (G 0 s) ≠ w) ∧
      ∃ a₀ ∈ upSet (F 0) ∩ downSet (G 0), pt (Complex.exp a₀) ∈ q.U) :
    p.a sX < p'.a sX ↔ p.a sY < p'.a sY := by
  have opening : ∀ q ∈ [p, p'], 0 ≤ q.a sX ∧ 0 ≤ q.a sY ∧ (q.a sX = 0 ↔ q.a sY = 0) := by
    intro q hq
    obtain ⟨rX, rY, cx, cy, -, -⟩ := hp q hq
    refine ⟨rX.1, rY.1, ?_⟩
    have he : X.run (q.a sX) = Y.run (q.a sY) := cx.2.1.symm.trans cy.2.1
    have nz : ∀ {Z : Curve} {L : ℝ → ℂ} {c : ℝ → ℝ}, LiftOf Z L c → ∀ a, 0 < a → a < 1 →
        Z.run a ≠ pt 0 := fun {Z L c} hZ a h1 h2 h => by
      have h3 : a ∈ range c := hZ.range_eq ▸ ⟨h1, h2⟩
      obtain ⟨s, rfl⟩ := h3
      rw [hZ.run] at h
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h)
    constructor
    · intro h
      rcases rY.1.lt_or_eq with h1 | h1
      · rw [h, hX.zero] at he
        exact absurd he.symm (nz hY _ h1 (rY.2.1.trans_le rY.2.2.1))
      · exact h1.symm
    · intro h
      rcases rX.1.lt_or_eq with h1 | h1
      · rw [h, hY.zero] at he
        exact absurd he (nz hX _ h1 (rX.2.1.trans_le rX.2.2.1))
      · exact h1.symm
  obtain ⟨x0, y0, i0⟩ := opening p (by simp)
  obtain ⟨x1, y1, i1⟩ := opening p' (by simp)
  have pos : ∀ q ∈ [p, p'], 0 < q.a sX → ∃ s r, F 0 s = G 0 r ∧ cX s = q.a sX ∧ cY r = q.a sY := by
    intro q hq h
    obtain ⟨rX, rY, cx, cy, hoff, hmeet⟩ := hp q hq
    have h' : 0 < q.a sY := by
      obtain ⟨-, yy, ii⟩ := opening q hq
      exact yy.lt_of_ne fun h2 => h.ne' (ii.2 h2.symm)
    exact R.contact hX hY q hs rX rY cx cy hoff hmeet h h'
  rcases x1.lt_or_eq with h1 | h1
  · have h1' : 0 < p'.a sY := y1.lt_of_ne fun h => h1.ne' (i1.2 h.symm)
    rcases x0.lt_or_eq with h2 | h2
    · obtain ⟨s, r, e, es, er⟩ := pos p (by simp) h2
      obtain ⟨s', r', e', es', er'⟩ := pos p' (by simp) h1
      rw [← es, ← er, ← es', ← er', hX.mono.lt_iff_lt, hY.mono.lt_iff_lt]
      exact R.order e e'
    · have h3 : p.a sY = 0 := i0.1 h2.symm
      rw [← h2, h3]
      exact ⟨fun _ => h1', fun _ => h1⟩
  · have h3 : p'.a sY = 0 := i1.1 h1.symm
    rw [← h1, h3]
    exact ⟨fun h => absurd h (not_lt.2 x0), fun h => absurd h (not_lt.2 y0)⟩

end Band

/-! ### The two walls of the root -/

lemma line_shift (E : PlaneRay) (i n : ℤ) (t : ℝ) :
    line E (n + i) t = line E i t + (n : ℂ) * (2 * π * Complex.I) := by
  rw [add_comm n i, line_add]
  unfold fullTurn
  push_cast
  ring

lemma liftOf_cv {E : PlaneRay} (hE : IGBlueprint.Lib.N28_4Fin.Nice E) (hr : Ridge (pos E 0) 0) (i : ℤ) :
    LiftOf (crv (pos E 0) 0) (line E i) (ck hr) where
  mono := ck_strictMono hr
  range_eq := by
    ext q
    exact ⟨by rintro ⟨s, rfl⟩; exact ck_mem hr s, fun hq => exists_ck hr hq⟩
  run s := by
    have h1 := congrFun (prj_line hE i 0) s
    rw [run_ck hr, ← h1]
    show pt (Complex.exp (line E i s) + 0) = _
    rw [add_zero]
  zero := run_zero hr

/-- **The half `s` of the curve is the closure of the exponential of the strip between two lines
which carry its two walls.** -/
lemma band {k : ℝ} {e e' : ℂ → PlaneRay} {c : Contour} (W : World k e e' (seeds 0))
    (Fu : Full e e' (seeds 0) c c.through) (s : Side) :
    ∃ (F G : ℤ → ℝ → ℂ) (cX cY : ℝ → ℝ), Rows F G ∧
      LiftOf (s.select (cv e 0) (cv e' 0)) (F 0) cX ∧
      LiftOf (s.select (cv e' 0) (cv e 0)) (G 0) cY ∧
      halfImage c 0 s = closure ((fun a => Complex.exp a + 0) '' (upSet (F 0) ∩ downSet (G 0))) := by
  have h0 : (0 : ℂ) ∈ seeds 0 := mem_insert _ _
  have hS : Dense (seeds (0 : ℂ)) := dense_dy.mono (subset_insert _ _)
  obtain ⟨d, hd⟩ := W.alt 0 h0
  have nE := W.nL 0 h0
  have nE' := W.nR 0 h0
  have nr : ∀ (m i : ℤ) (p q : ℝ), p < q → ¬ line (e 0) m '' Icc p q ⊆ range (line (e' 0) i) :=
    fun m => W.sw.noRun h0 h0 _ (properLine nE m).cont (prj_line nE m 0)
  have nr' : ∀ (m i : ℤ) (p q : ℝ), p < q → ¬ line (e' 0) m '' Icc p q ⊆ range (line (e 0) i) :=
    fun m => W.noRun h0 h0 _ (properLine nE' m).cont (prj_line nE' m 0)
  cases s
  · refine ⟨fun n => line (e 0) n, fun n => line (e' 0) (n + 1 - d), _, _, ?_,
      liftOf_cv nE (W.ridge h0) 0, liftOf_cv nE' (W.sw.ridge h0) (0 + 1 - d), ?_⟩
    · exact
        { pF := fun n => properLine nE n
          pG := fun n => properLine nE' _
          tF := fun n t => by
            have h := line_shift (e 0) 0 n t
            rwa [add_zero] at h
          tG := fun n t => by
            rw [show n + 1 - d = n + (0 + 1 - d) by ring]
            exact line_shift _ _ _ _
          FG := fun n => by
            have h := (hd (n - d)).2
            rwa [sub_add_cancel, show n - d + 1 = n + 1 - d by ring] at h
          GF := fun n => by
            have h := (hd (n + 1 - d)).1
            rwa [sub_add_cancel] at h
          nrF := fun m n p q h => nr _ _ _ _ h
          nrG := fun m n p q h => nr' _ _ _ _ h }
    · have h := past_eq W hS Fu h0 hd
      rw [Fu.zero] at h
      exact h
  · refine ⟨fun n => line (e' 0) (n + 1 - d), fun n => line (e 0) (n + 1), _, _, ?_,
      liftOf_cv nE' (W.sw.ridge h0) (0 + 1 - d), liftOf_cv nE (W.ridge h0) (0 + 1), ?_⟩
    · exact
        { pF := fun n => properLine nE' _
          pG := fun n => properLine nE _
          tF := fun n t => by
            rw [show n + 1 - d = n + (0 + 1 - d) by ring]
            exact line_shift _ _ _ _
          tG := fun n t => line_shift _ _ _ _
          FG := fun n => by
            have h := (hd (n + 1 - d)).1
            rwa [sub_add_cancel] at h
          GF := fun n => by
            have h := (hd (n + 1 - d)).2
            rwa [sub_add_cancel, show n + 1 - d + 1 = n + 1 + 1 - d by ring] at h
          nrF := fun m n p q h => nr' _ _ _ _ h
          nrG := fun m n p q h => nr _ _ _ _ h }
    · have h := future_eq W hS Fu h0 hd
      rw [Fu.zero] at h
      exact h

lemma isCompact_wall (C : Curve) : IsCompact C.trace :=
  isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run C)

/-- What the order needs of a piece of a half. -/
lemma piece_facts {F G : ℤ → ℝ → ℂ} {cX cY : ℝ → ℝ} (A : Side → Curve)
    (hX : LiftOf (A .right) (F 0) cX) (hY : LiftOf (A .left) (G 0) cY) {H : Set ℂ}
    (hH : H = closure ((fun a => Complex.exp a + 0) '' (upSet (F 0) ∩ downSet (G 0))))
    (q : Piece) (hq : IsPiece planeRegion A q) (hU : IsComp (onSphere (win H)) q.U) :
    RunsAlong q.F .right (A .right) (q.a .right) (q.b .right) (q.u .right) ∧
      RunsAlong q.F .left (A .left) (q.a .left) (q.b .left) (q.u .left) ∧
      ChordChart q.F q.U ((A .right).run (q.a .right)) ((A .right).run (q.b .right)) ∧
      ChordChart q.F q.U ((A .left).run (q.a .left)) ((A .left).run (q.b .left)) ∧
      (∀ z ∈ q.U, ∃ w : ℂ, z = pt w ∧ w ≠ 0 ∧ (∀ s, Complex.exp (F 0 s) ≠ w) ∧
        ∀ s, Complex.exp (G 0 s) ≠ w) ∧
      ∃ a₀ ∈ upSet (F 0) ∩ downSet (G 0), pt (Complex.exp a₀) ∈ q.U := by
  refine ⟨(hq.2 .right).2, (hq.2 .left).2, (hq.2 .right).1, (hq.2 .left).1, ?_, ?_⟩
  · intro z hz
    obtain ⟨z₀, -, hz₀⟩ := hq.1
    rw [hz₀] at hz
    have h1 := connectedComponentIn_subset _ _ hz
    have h2 : z ∉ (A .left).trace ∪ (A .right).trace := h1.2
    obtain ⟨w, -, rfl⟩ := h1.1
    have hI : ∀ {c : ℝ → ℝ}, range c = Ioo 0 1 → ∀ s, c s ∈ unitInterval := fun {c} hc s => by
      have h3 : c s ∈ Ioo (0 : ℝ) 1 := hc ▸ mem_range_self s
      exact Ioo_subset_Icc_self h3
    refine ⟨w, rfl, fun h => ?_, fun s h => ?_, fun s h => ?_⟩
    · exact h2 (Or.inr ⟨0, unitInterval.zero_mem, by rw [hX.zero, h]⟩)
    · exact h2 (Or.inr ⟨cX s, hI hX.range_eq s, by rw [hX.run, h]⟩)
    · exact h2 (Or.inl ⟨cY s, hI hY.range_eq s, by rw [hY.run, h]⟩)
  · have hop : IsOpen q.U := by
      obtain ⟨z₀, -, hz₀⟩ := hq.1
      rw [hz₀]
      refine IsOpen.connectedComponentIn (IsOpen.sdiff ?_ ?_)
      · exact OnePoint.isOpen_image_coe.2 isOpen_univ
      · exact ((isCompact_wall _).union (isCompact_wall _)).isClosed
    obtain ⟨z₁, hz₁, hz₁U⟩ := hU
    have hne : z₁ ∈ q.U := hz₁U ▸ mem_connectedComponentIn hz₁
    have hsub : q.U ⊆ onSphere (win H) := hz₁U ▸ connectedComponentIn_subset _ _
    obtain ⟨w, -, rfl⟩ := hsub hne
    have hV : IsOpen (pt ⁻¹' q.U) := hop.preimage OnePoint.continuous_coe
    have hVH : pt ⁻¹' q.U ⊆ H := fun v hv => by
      obtain ⟨v', hv', h⟩ := hsub hv
      rw [← OnePoint.coe_injective h]
      exact interior_subset hv'
    have h3 : w ∈ closure ((fun a => Complex.exp a + 0) '' (upSet (F 0) ∩ downSet (G 0))) :=
      hH ▸ hVH hne
    obtain ⟨v, hvV, a, ha, hav⟩ := mem_closure_iff.1 h3 _ hV hne
    refine ⟨a, ha, ?_⟩
    simp only [add_zero] at hav
    rw [hav]
    exact hvV

/-- The pieces of the half `s` come in the same order on its two walls. -/
lemma order_of_world {k : ℝ} {e e' : ℂ → PlaneRay} {c : Contour} (W : World k e e' (seeds 0))
    (Fu : Full e e' (seeds 0) c c.through) (s : Side) (A : Side → Curve)
    (hr : A .right = s.select (cv e 0) (cv e' 0)) (hl : A .left = s.select (cv e' 0) (cv e 0))
    (p p' : Piece)
    (hp : ∀ q ∈ [p, p'], IsPiece planeRegion A q ∧ IsComp (onSphere (win (halfImage c 0 s))) q.U) :
    p.a .left < p'.a .left ↔ p.a .right < p'.a .right := by
  obtain ⟨F, G, cX, cY, R, hX, hY, hH⟩ := band W Fu s
  rw [← hr] at hX
  rw [← hl] at hY
  exact (R.pieces hX hY p p' (sX := .right) (sY := .left) (by simp) fun q hq =>
    piece_facts A hX hY hH q (hp q hq).1 (hp q hq).2).symm

/-- The two walls from `0` of the curve of a standard field, and its two halves. -/
lemma root_world {k : ℝ} (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), ∃ e e' : ℂ → PlaneRay,
    World k e e' (seeds 0) ∧ Full e e' (seeds 0) (ctr k g) (ctr k g).through ∧
      (ctr k g).atArea ∧ (ctr k g).centered ∧ walk k (ctr k g) 0 .left = cv e 0 ∧
      walk k (ctr k g) 0 .right = cv e' 0 := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hw := fun i : Side => MoT.Pf.S18_N6.walk_read hk hF 0 i
    (fun h => ((ray F (colourAngle i) 0 h).addIndex 0).sequence) (Eventually.of_forall fun _ => ⟨0, rfl⟩)
  filter_upwards [good_ctr hk hF 0, ctr_ae hk, hw .left, hw .right] with g hg hc hl hr
  have h0 : (0 : ℂ) ∈ seeds 0 := mem_insert _ _
  have ht : (ctr k g).through 0 = 0 := hc.2
  refine ⟨_, _, hg.1, hg.2, hc.1, hc.2, ?_, ?_⟩
  · change walk k (ctr k g) ((ctr k g).through 0) .left = _ at hl
    rw [ht] at hl
    exact hl.trans ((hg.1.nL 0 h0).limitPath 0 0)
  · change walk k (ctr k g) ((ctr k g).through 0) .right = _ at hr
    rw [ht] at hr
    exact hr.trans ((hg.1.nR 0 h0).limitPath 0 0)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The curve in quantum time is an increasing change of time of the given curve. -/
lemma clock_change (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  obtain ⟨-, -, -, -, -, τ, -, h0, he⟩ := hx
  exact ⟨τ, h0, he⟩

lemma root_pieceCharts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : PieceCharts γ P h ξ :=
  pieceCharts_of γ hγ P h ξ hC (rootGood γ hγ P h ξ hC) (rootClock γ hγ P h ξ hC)
    (clock_change γ hγ P h ξ hC)

/-- The two walls of the root and its two halves, in the world of the rays from `0`. -/
lemma root_data (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∃ (c : Contour) (e e' : ℂ → PlaneRay), World (γ ^ 2) e e' (seeds 0) ∧
      Full e e' (seeds 0) c c.through ∧
      walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 .left = cv e 0 ∧
      walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 .right = cv e' 0 ∧
      ∀ s, halfImage (quantumCurve γ (h x) (ξ x)) 0 s = halfImage c 0 s := by
  have hk := flowing_sq hγ
  set k := γ ^ 2 with hkk
  obtain ⟨g, hg, hglaw, hξg⟩ := exists_field hk (P := P) (ξ := ξ) hC.curve
  have h1 := root_world hk
  rw [← hglaw] at h1
  filter_upwards [ae_of_ae_map hg h1, hξg, clock_change γ hγ P h ξ hC] with x h2 hx ht
  obtain ⟨e, e', W, Fu, ha, hz, hl, hr⟩ := h2
  obtain ⟨τ, hτ0, hτ⟩ := ht
  set η := quantumCurve γ (h x) (ξ x) with hη
  have hηξ : η = retime (ξ x) τ.symm := by
    have h1 : ξ x = retime η τ := hτ
    rw [h1]
    cases η with | mk f =>
    exact congrArg Contour.mk (funext fun t => by simp [retime])
  have hsymm : τ.symm 0 = 0 := by rw [← hτ0, τ.symm_apply_apply, hτ0]
  have harea : (ξ x).areaTime := hx ▸ ha.2.2
  have hwalk : walk k η 0 = walk k (ctr k (g x)) 0 := by
    funext i
    rw [hηξ, walk_retime k harea τ.symm 0 i, hsymm, ← hx]
  refine ⟨_, e, e', W, Fu, by rw [hwalk, hl], by rw [hwalk, hr], fun s => ?_⟩
  rw [hηξ, halfImage_retime _ _ hsymm, ← hx]

/-- **19.N19.1: the pieces of each half come in the same order on both walls.** -/
theorem sameOrder (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : SameOrder γ P h ξ := by
  filter_upwards [root_pieceCharts γ hγ P h ξ hC, root_data γ hγ P h ξ hC] with x ha hx
  obtain ⟨c, e, e', W, Fu, hl, hr, hh⟩ := hx
  intro η q s d hd m m' hm hm' hlt
  have hrun : ∀ m, (d.out m).isSome → IsPiece planeRegion (halfWalls s q.2) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h', c, hr, hp, -⟩ := hd.1 m l' g hg'
    simp only [RawChain.single] at hr
    split_ifs at hr
    have h3 : q.2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
    rw [h3]
    exact hp
  have hcomp : ∀ m, (d.out m).isSome → IsComp (onSphere (win (halfImage c 0 s))) (d.piece m).U := by
    intro m hm
    rw [← hh s]
    exact (ha s (d.piece m).U).2 ⟨d.piece m, hrun m hm, rfl⟩
  have hw : halfWalls s q.2 .right = s.select (cv e 0) (cv e' 0) ∧
      halfWalls s q.2 .left = s.select (cv e' 0) (cv e 0) := by
    cases s
    · exact ⟨hl, hr⟩
    · exact ⟨hr, hl⟩
  refine (order_of_world W Fu s _ hw.1 hw.2 (d.piece m) (d.piece m') fun p hp => ?_).1 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [⟨hrun m hm, hcomp m hm⟩, ⟨hrun m' hm', hcomp m' hm'⟩]

/-- **N19.1, the order of the pieces.** In each half, two components whose pieces begin in one order on the left wall
begin in the same order on the right wall. -/
theorem n19_1_order (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x); let q := rootWalls γ (h x) η
      ∀ (e : Side) (p p' : Piece), IsPiece planeRegion (halfWalls e q.2) p → IsPiece planeRegion (halfWalls e q.2) p' →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
        p.U ≠ p'.U → p.a .left < p'.a .left → p.a .right < p'.a .right := by
  filter_upwards [root_data γ hγ P h ξ hC] with x hx
  obtain ⟨c, e, e', W, Fu, hl, hr, hh⟩ := hx
  intro η q s p p' hp hp' hc hc' _ hlt
  have hw : halfWalls s q.2 .right = s.select (cv e 0) (cv e' 0) ∧
      halfWalls s q.2 .left = s.select (cv e' 0) (cv e 0) := by
    cases s
    · exact ⟨hl, hr⟩
    · exact ⟨hr, hl⟩
  rw [hh s] at hc hc'
  refine (order_of_world W Fu s _ hw.1 hw.2 p p' fun q' hq' => ?_).1 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  exacts [⟨hp, hc⟩, ⟨hp', hc'⟩]


/-! ### The two theorems of the node -/

/-- A component of the complement of two walls is open. -/
lemma isOpen_wallComp {A : Side → Curve} {U : Set Sph}
    (h : IsComp (planeRegion \ ((A .left).trace ∪ (A .right).trace)) U) : IsOpen U := by
  obtain ⟨z, -, rfl⟩ := h
  refine IsOpen.connectedComponentIn (IsOpen.sdiff ?_ ?_)
  · exact OnePoint.isOpen_image_coe.2 isOpen_univ
  · exact ((isCompact_wall _).union (isCompact_wall _)).isClosed

/-- Every half can be listed: its pieces lie in countably many components. -/
lemma exists_halfCut (γ : ℝ) (q : Dec ⊤ 2) (e : Side) : ∃ d, IsHalfCut γ q e d := by
  set A := halfWalls e q.2 with hA
  set 𝒰 : Set (Set Sph) := {U | ∃ p, IsPiece planeRegion A p ∧ p.U = U} with h𝒰
  have hcomp : ∀ U ∈ 𝒰, IsComp (planeRegion \ ((A .left).trace ∪ (A .right).trace)) U := by
    rintro U ⟨p, hp, rfl⟩
    exact hp.1
  have hsub : ∀ U ∈ 𝒰, U ⊆ range pt := fun U hU z hz => by
    obtain ⟨z₀, -, h⟩ := hcomp U hU
    rw [h] at hz
    obtain ⟨w, -, hw⟩ := (connectedComponentIn_subset _ _ hz).1
    exact ⟨w, hw⟩
  have hcount : 𝒰.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun U : Set Sph => pt ⁻¹' U) ?_
      (fun U hU => (isOpen_wallComp (hcomp U hU)).preimage OnePoint.continuous_coe) fun U hU => ?_
    · intro U hU U' hU' hne
      refine disjoint_left.2 fun w hw hw' => hne ?_
      obtain ⟨z, -, h⟩ := hcomp U hU
      obtain ⟨z', -, h'⟩ := hcomp U' hU'
      change pt w ∈ U at hw
      change pt w ∈ U' at hw'
      rw [h] at hw
      rw [h'] at hw'
      rw [h, h', connectedComponentIn_eq hw, connectedComponentIn_eq hw']
    · obtain ⟨z, hz, h⟩ := hcomp U hU
      have h1 : z ∈ U := h ▸ mem_connectedComponentIn hz
      obtain ⟨w, hw⟩ := hsub U hU h1
      exact ⟨w, show pt w ∈ U from hw ▸ h1⟩
  have := hcount.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat 𝒰
  choose pc hpc hpcU using fun U : 𝒰 => U.2
  set P : ℕ → Piece := fun m => if h : ∃ U, f U = m then pc h.choose else default with hPd
  have hP : ∀ U, P (f U) = pc U := fun U => by
    have h : ∃ U', f U' = f U := ⟨U, rfl⟩
    simp only [hPd, dif_pos h]
    rw [hf h.choose_spec]
  set o : RawChain HField := fun m => if ∃ U, f U = m then
    some ((P m).a .left, chg γ hWin (localCoord (P m).F) q.1) else none with ho
  have hsome : ∀ m, (o m).isSome → ∃ U, f U = m := fun m hm => by
    by_contra h
    simp only [ho, if_neg h, Option.isSome_none, Bool.false_eq_true] at hm
  have hlab : ∀ m, (∃ U, f U = m) → lab o m = (P m).a .left := fun m hm => by
    simp only [lab, ho, if_pos hm, Option.map_some, Option.getD_some]
  refine ⟨⟨fun _ => 0, P, o⟩, ?_, ?_, ?_, ?_⟩
  · intro m l' g hg
    change o m = some (l', g) at hg
    obtain ⟨U, rfl⟩ := hsome m (by rw [hg]; rfl)
    have h : ∃ U', f U' = f U := ⟨U, rfl⟩
    simp only [ho, if_pos h, Option.some.injEq, Prod.mk.injEq] at hg
    refine ⟨0, q.1, q.2, rfl, ?_, hg.2.symm⟩
    show IsPiece planeRegion A (P (f U))
    rw [hP]
    exact hpc U
  · intro m m' hm hm' _ hU
    obtain ⟨U, rfl⟩ := hsome m hm
    obtain ⟨U', rfl⟩ := hsome m' hm'
    change (P (f U)).U = (P (f U')).U at hU
    rw [hP, hP, hpcU, hpcU] at hU
    rw [Subtype.ext hU]
  · intro i l h' c hr p hp
    simp only [RawChain.single] at hr
    split_ifs at hr with hi
    have hc : q.2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
    have hU : p.U ∈ 𝒰 := ⟨p, by rw [hA, hc]; exact hp, rfl⟩
    have h : ∃ U', f U' = f ⟨p.U, hU⟩ := ⟨_, rfl⟩
    refine ⟨f ⟨p.U, hU⟩, ?_, hi.symm, ?_⟩
    · show (o (f ⟨p.U, hU⟩)).isSome
      simp only [ho, if_pos h, Option.isSome_some]
    · show (P (f ⟨p.U, hU⟩)).U = p.U
      rw [hP, hpcU]
  · intro m m' hm hm'
    show lab o m < lab o m' ↔ _ ∨ ((0 : ℕ) = 0 ∧ (P m).a .left < (P m').a .left)
    rw [hlab m (hsome m hm), hlab m' (hsome m' hm')]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (lt_irrefl _)) And.right⟩

/-- The facts on the pieces of the two halves. -/
lemma root_pieceFacts (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : PieceFacts γ P h ξ := by
  have hgood := rootGood γ hγ P h ξ hC
  have hA := root_pieceCharts γ hγ P h ξ hC
  have hedge : ∀ᵐ x ∂P, ∀ (i j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ),
      ShoreChart (walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 i) j F J u →
        EdgeRule γ hWin J (chg γ hWin (localCoord F) (h x)) := by
    filter_upwards [MoT.Pf.S18_N4.n18_4_edge γ hγ P h ξ hC (fun _ => 0) (fun _ => 0)] with x hx
    intro i j F J u hs
    exact hx.1 0 (Or.inr ⟨0, rfl⟩) i j F J u hs
  exact pieceFacts_of γ P h ξ hgood hA (wallShores_of γ P h ξ hgood hedge)
    (wallOrder_of γ P h ξ hgood (sameOrder γ hγ P h ξ hC) (fullLength γ hγ P h ξ hC hA))

/-- **N19.1, the pieces.** Every component of the complement of the two walls lies in exactly one half. The pieces of a half
are exactly the components of its interior, and the lengths of the walls are the bank lengths of the pieces. -/
theorem n19_1_pieces (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let q := rootWalls γ (h x) η
      (∀ U, IsComp (planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace)) U →
        ∃! e : Side, IsComp (onSphere (win (halfImage η 0 e))) U) ∧
      ∀ e : Side, (∃ d, IsHalfCut γ q e d) ∧ ∀ d, IsHalfCut γ q e d →
        (∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
        (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
        ∀ s m, (d.out m).isSome →
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
            prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  filter_upwards [rootGood γ hγ P h ξ hC, rootClock γ hγ P h ξ hC, root_pieceFacts γ hγ P h ξ hC]
    with x hg hcl hf
  intro η q
  obtain ⟨S, h0, hG⟩ := hg
  obtain ⟨hm, hp, hs⟩ := hcl
  refine ⟨fun U hU => ?_, fun e => ⟨exists_halfCut γ q e, hf e⟩⟩
  have hdiff : planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace) = pt '' (MoT.Sfc.cut η 0)ᶜ := diff_walks hG h0
  rw [hdiff] at hU
  exact existsUnique_half hm hp hs hU

/-- Theorem 15.4 at the two weights `2 - k/2`. -/
lemma thm154 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : Thm154 γ := by
  have hw : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  exact ⟨(MoT.Anc.anc_15_4 γ _ _ hγ hw hw).1,
    fun P _ X c h1 h2 => (MoT.Anc.anc_15_text_kernel γ _ _ hγ hw hw P X c h1 h2).1⟩

/-- **N19.1, the law**, from node 16.C2 for the two root walks (`PairBeads`). -/
theorem n19_1_law (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (hpair : MoT.Pf.S19_ConeBeads.PairBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) :
    let q := fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))
    HasLawOn P (fun x => (halfChain γ .left (q x), halfChain γ .right (q x)))
      ((wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2))) :=
  n19_1_law_of γ P h ξ hC (rootGood γ hγ P h ξ hC) (MoT.Pf.S19_ConeBeads.coneBeads γ P h ξ hpair)
    (thm154 γ hγ)

end MoT.Pf.S19_N1
