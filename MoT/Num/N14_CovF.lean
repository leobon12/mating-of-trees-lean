import MoT.Num.N14_CovB
import MoT.Num.N14_Pin
import MoT.Num.N14_Weyl
import MoT.S03S2A
import MoT.S03A2MA
import MoT.Anc3Test

/-! # Tools for the covariance: the two Gaussian series, the pinned kernel, the rule of the length -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric ComplexConjugate
open scoped NNReal ENNReal Real Classical

namespace MoT.N14.Cov

open MoT MoT.Anc MoT.Sk15 MoT.S03F1 MoT.S03S2 MoT.N14
open QuantumZipper (foldedCircle)
open Lib.N21_2Fin (IsPush exists_push)

/-! ## Two series whose covariances differ by a symmetric double series -/

theorem series_data {a' ρ c0 C : ℝ} (hρ : 0 < ρ) (b : ℕ × ℕ → ℝ)
    (hb : ∀ p, |b p| ≤ C * (2 * ρ)⁻¹ ^ (p.1 + p.2)) :
    ∃ (a1 : ℕ × ℕ → ℝ) (v1 : ℕ × ℕ → ℂ → ℝ) (a2 : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) (v2 : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℂ → ℝ),
      Bounded a1 v1 ∧ Bounded a2 v2 ∧ ∀ z ∈ closedBall (a' : ℂ) ρ, ∀ w ∈ closedBall (a' : ℂ) ρ,
        cov v1 z w - cov v2 z w = c0 -
          ((∑' p : ℕ × ℕ, b p * ((z - (a' : ℂ)) ^ p.1).re * ((w - (a' : ℂ)) ^ p.2).re) +
            ∑' p : ℕ × ℕ, b p * ((w - (a' : ℂ)) ^ p.1).re * ((z - (a' : ℂ)) ^ p.2).re) := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hb 0)
    simpa using h
  set β : ℕ × ℕ → ℝ := fun p => -2 * b p * ρ ^ (p.1 + p.2) + (if p = 0 then c0 else 0) with hβ
  set ret : ℂ → ℂ := fun z => (a' : ℂ) + (z - a') / ((max 1 (‖z - (a' : ℂ)‖ / ρ) : ℝ) : ℂ) with hret
  set u : ℕ → ℂ → ℝ := fun m z => ((ret z - (a' : ℂ)) ^ m).re / ρ ^ m with hu
  set q : ℕ × ℕ → ℝ := fun p => Real.sqrt (|β p| / 2) with hq
  set s : ℕ × ℕ → ℝ := fun p => if 0 ≤ β p then 1 else -1 with hs
  have hmax : ∀ z : ℂ, (0 : ℝ) < max 1 (‖z - (a' : ℂ)‖ / ρ) := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hretc : Continuous ret := by
    refine continuous_const.add ((continuous_id.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_const.max ((continuous_id.sub continuous_const).norm.div_const _)))
      fun z => ?_)
    exact Complex.ofReal_ne_zero.2 (hmax z).ne'
  have hretn : ∀ z, ‖ret z - (a' : ℂ)‖ ≤ ρ := by
    intro z
    have e : ret z - (a' : ℂ) = (z - a') / ((max 1 (‖z - (a' : ℂ)‖ / ρ) : ℝ) : ℂ) := by
      rw [hret]; ring
    rw [e, norm_div, Complex.norm_of_nonneg (hmax z).le, div_le_iff₀ (hmax z)]
    have h := le_max_right 1 (‖z - (a' : ℂ)‖ / ρ)
    rw [div_le_iff₀ hρ] at h
    linarith
  have hrete : ∀ z ∈ closedBall (a' : ℂ) ρ, ret z = z := by
    intro z hz
    have h : ‖z - (a' : ℂ)‖ / ρ ≤ 1 := by
      rw [div_le_one hρ]
      exact mem_closedBall_iff_norm.1 hz
    rw [hret]
    simp [max_eq_left h]
  have huc : ∀ m, Continuous (u m) := fun m =>
    (Complex.continuous_re.comp ((hretc.sub continuous_const).pow m)).div_const _
  have hu1 : ∀ m z, |u m z| ≤ 1 := by
    intro m z
    have hρm : 0 < ρ ^ m := pow_pos hρ m
    rw [hu]
    dsimp only
    rw [abs_div, abs_of_pos hρm, div_le_one hρm]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hretn z) m
  have hq0 : ∀ p, 0 ≤ q p := fun p => Real.sqrt_nonneg _
  have hs1 : ∀ p, |s p| = 1 := fun p => by
    rw [hs]
    dsimp only
    split_ifs <;> simp
  have hbρ : ∀ p : ℕ × ℕ, |b p| * ρ ^ (p.1 + p.2) ≤ C * (1 / 2) ^ (p.1 + p.2) := by
    intro p
    refine (mul_le_mul_of_nonneg_right (hb p) (pow_nonneg hρ.le _)).trans (le_of_eq ?_)
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hqs : Summable q := by
    set r : ℝ := Real.sqrt (1 / 2) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hr1 : r < 1 := by
      rw [hr, Real.sqrt_lt' one_pos]
      norm_num
    have hg := summable_geometric_of_lt_one hr0 hr1
    have h1 : Summable fun p : ℕ × ℕ => Real.sqrt C * (r ^ p.1 * r ^ p.2) :=
      (hg.mul_of_nonneg hg (fun _ => pow_nonneg hr0 _) (fun _ => pow_nonneg hr0 _)).mul_left _
    have h2 : Summable fun p : ℕ × ℕ => if p = 0 then Real.sqrt (|c0| / 2) else 0 :=
      (hasSum_ite_eq (0 : ℕ × ℕ) _).summable
    refine Summable.of_nonneg_of_le hq0 (fun p => ?_) (h1.add h2)
    set A : ℝ := Real.sqrt C * (r ^ p.1 * r ^ p.2) with hA
    set B : ℝ := if p = 0 then Real.sqrt (|c0| / 2) else 0 with hB
    have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
    have hB0 : 0 ≤ B := by
      rw [hB]
      split_ifs
      · exact Real.sqrt_nonneg _
      · exact le_rfl
    have hA2 : A ^ 2 = C * (1 / 2) ^ (p.1 + p.2) := by
      rw [hA, mul_pow, Real.sq_sqrt hC, ← pow_add, ← pow_mul, mul_comm (p.1 + p.2), pow_mul, hr2]
    have hB2 : B ^ 2 = |if p = 0 then c0 else 0| / 2 := by
      rw [hB]
      split_ifs
      · exact Real.sq_sqrt (by positivity)
      · simp
    have h3 : |β p| / 2 ≤ A ^ 2 + B ^ 2 := by
      have h4 : |β p| ≤ 2 * (|b p| * ρ ^ (p.1 + p.2)) + |if p = 0 then c0 else 0| := by
        rw [hβ]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (pow_nonneg hρ.le _), mul_assoc]
      rw [hA2, hB2]
      linarith [hbρ p]
    show Real.sqrt (|β p| / 2) ≤ A + B
    rw [Real.sqrt_le_left (add_nonneg hA0 hB0)]
    nlinarith [mul_nonneg hA0 hB0]
  set v1 : ℕ × ℕ → ℂ → ℝ := fun p z => q p * (u p.1 z + s p * u p.2 z) with hv1
  set w1 : ℕ × ℕ → ℂ → ℝ := fun p z => q p * u p.1 z with hw1
  set w2 : ℕ × ℕ → ℂ → ℝ := fun p z => q p * u p.2 z with hw2
  have hB1 : Bounded (fun p => 2 * q p) v1 := by
    refine ⟨fun p => continuous_const.mul ((huc _).add (continuous_const.mul (huc _))), fun p z => ?_,
      hqs.mul_left 2⟩
    rw [hv1]
    dsimp only
    rw [abs_mul, abs_of_nonneg (hq0 p), mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (hq0 p)
    rw [abs_mul, hs1, one_mul]
    linarith [hu1 p.1 z, hu1 p.2 z]
  have hw : ∀ (p : ℕ × ℕ) m z, |q p * u m z| ≤ q p := fun p m z => by
    rw [abs_mul, abs_of_nonneg (hq0 p)]
    exact mul_le_of_le_one_right (hq0 p) (hu1 m z)
  have hB2 : Bounded (Sum.elim q q) (Sum.elim w1 w2) := by
    refine ⟨fun i => ?_, fun i z => ?_, Summable.sum (f := Sum.elim q q) hqs hqs⟩
    · rcases i with p | p
      · exact continuous_const.mul (huc _)
      · exact continuous_const.mul (huc _)
    · rcases i with p | p
      · exact hw p p.1 z
      · exact hw p p.2 z
  refine ⟨_, _, _, _, hB1, hB2, fun z hz w hw' => ?_⟩
  -- the difference of the covariances
  have hprod : ∀ (f g : ℕ × ℕ → ℝ), (∀ p, |f p| ≤ q p) → (∀ p, |g p| ≤ q p) → Summable fun p => f p * g p := by
    intro f g hf hg
    refine Summable.of_norm_bounded (summable_sq_of_abs hqs.abs) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hf p) (hg p) (abs_nonneg _) (hq0 p)
  have s11 := hprod (fun p => w1 p z) (fun p => w1 p w) (fun p => hw p p.1 z) (fun p => hw p p.1 w)
  have s22 := hprod (fun p => w2 p z) (fun p => w2 p w) (fun p => hw p p.2 z) (fun p => hw p p.2 w)
  have s12 := hprod (fun p => w1 p z) (fun p => w2 p w) (fun p => hw p p.1 z) (fun p => hw p p.2 w)
  have s21 := hprod (fun p => w2 p z) (fun p => w1 p w) (fun p => hw p p.2 z) (fun p => hw p p.1 w)
  have hqq : ∀ p, q p * q p = |β p| / 2 := fun p => Real.mul_self_sqrt (by positivity)
  have hsβ : ∀ p, |β p| * s p = β p ∧ s p * s p = 1 := by
    intro p
    rw [hs]
    dsimp only
    split_ifs with h
    · exact ⟨by rw [abs_of_nonneg h, mul_one], one_mul 1⟩
    · exact ⟨by rw [abs_of_neg (not_le.1 h)]; ring, by norm_num⟩
  set T : ℂ → ℂ → ℕ × ℕ → ℝ := fun z w p => β p * u p.1 z * u p.2 w with hT
  have hTs : ∀ (z w : ℂ), z ∈ closedBall (a' : ℂ) ρ → w ∈ closedBall (a' : ℂ) ρ →
      HasSum (T z w) (c0 - 2 * ∑' p : ℕ × ℕ, b p * ((z - (a' : ℂ)) ^ p.1).re * ((w - (a' : ℂ)) ^ p.2).re) := by
    intro z w hz hw
    set S : ℕ × ℕ → ℝ := fun p => b p * ((z - (a' : ℂ)) ^ p.1).re * ((w - (a' : ℂ)) ^ p.2).re with hS
    have hbd : ∀ (y : ℂ) (m : ℕ), y ∈ closedBall (a' : ℂ) ρ → |((y - (a' : ℂ)) ^ m).re| ≤ ρ ^ m := by
      intro y m hy
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hy) m
    have hSs : Summable S := by
      have hg := summable_geometric_two
      refine Summable.of_norm_bounded ((hg.mul_of_nonneg hg (fun _ => by positivity)
        (fun _ => by positivity)).mul_left C) fun p => ?_
      rw [Real.norm_eq_abs, hS]
      dsimp only
      rw [abs_mul, abs_mul, ← pow_add, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hbd z p.1 hz) (hbd w p.2 hw) (abs_nonneg _)
        (pow_nonneg hρ.le _)) (abs_nonneg _)).trans ?_
      rw [← pow_add]
      exact hbρ p
    have h := (hSs.hasSum.mul_left (-2)).add (hasSum_ite_eq (0 : ℕ × ℕ) c0)
    have e : (-2) * (∑' p, S p) + c0 = c0 - 2 * ∑' p, S p := by ring
    rw [e] at h
    refine h.congr_fun fun p => ?_
    have huz : ρ ^ p.1 * u p.1 z = ((z - (a' : ℂ)) ^ p.1).re := by
      rw [hu]
      dsimp only
      rw [hrete z hz, mul_div_cancel₀ _ (pow_pos hρ _).ne']
    have huw : ρ ^ p.2 * u p.2 w = ((w - (a' : ℂ)) ^ p.2).re := by
      rw [hu]
      dsimp only
      rw [hrete w hw, mul_div_cancel₀ _ (pow_pos hρ _).ne']
    have h0 : (if p = 0 then c0 else 0) * u p.1 z * u p.2 w = if p = 0 then c0 else 0 := by
      split_ifs with hp
      · rw [hp]
        simp [hu]
      · simp
    show β p * u p.1 z * u p.2 w = -2 * S p + if p = 0 then c0 else 0
    rw [hβ, hS]
    dsimp only
    rw [add_mul, add_mul, h0, ← huz, ← huw, pow_add]
    ring
  have c1 : cov v1 z w = (∑' p, (w1 p z * w1 p w + w2 p z * w2 p w)) + ∑' p, (T z w p / 2 + T w z p / 2) := by
    unfold cov
    rw [← Summable.tsum_add (s11.add s22) (((hTs z w hz hw').summable.div_const 2).add
      ((hTs w z hw' hz).summable.div_const 2))]
    refine tsum_congr fun p => ?_
    obtain ⟨h1, h2⟩ := hsβ p
    rw [hv1, hw1, hw2, hT]
    dsimp only
    linear_combination (s p * (u p.1 z * u p.2 w + u p.2 z * u p.1 w) +
        (s p * s p - 1) * (u p.2 z * u p.2 w)) * hqq p +
      (|β p| / 2 * (u p.2 z * u p.2 w)) * h2 + ((u p.1 z * u p.2 w + u p.2 z * u p.1 w) / 2) * h1
  have c2 : cov (Sum.elim w1 w2) z w = ∑' p, (w1 p z * w1 p w + w2 p z * w2 p w) := by
    unfold cov
    rw [Summable.tsum_sum (by exact s11) (by exact s22), Summable.tsum_add s11 s22]
    rfl
  rw [c1, c2, add_sub_cancel_left, Summable.tsum_add ((hTs z w hz hw').summable.div_const 2)
    ((hTs w z hw' hz).summable.div_const 2), tsum_div_const, tsum_div_const,
    (hTs z w hz hw').tsum_eq, (hTs w z hw' hz).tsum_eq]
  ring

theorem continuous_cov {ι : Type} [Countable ι] {a : ι → ℝ} {v : ι → ℂ → ℝ} (h : Bounded a v) :
    Continuous fun p : ℂ × ℂ => cov v p.1 p.2 := by
  have ha : Summable fun i => |a i| := h.sum.abs
  unfold cov
  refine continuous_tsum (fun i => ((h.cont i).comp continuous_fst).mul ((h.cont i).comp continuous_snd))
    (summable_sq_of_abs ha) fun i p => ?_
  rw [norm_mul, sq, Real.norm_eq_abs]
  exact mul_le_mul (h.le i _) (h.le i _) (abs_nonneg _) (h.nonneg i)

/-! ## The kernel pinned on the semicircle of radius `R`, inside that circle -/

theorem pot_fold {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    pot kerH (foldedCircle 0 R) z = -(2 * Real.log R) := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  have e : ∀ y : ℂ, pot kerC (foldedCircle 0 R) y = pot kerC semi (y / R) - Real.log R := by
    intro y
    unfold pot
    rw [foldedCircle_scale hR, integral_map hm.aemeasurable (meas_kerC y).aestronglyMeasurable,
      integral_congr_ae (kerC_scale hR y), integral_sub (int_semi _) (integrable_const _), integral_const]
    simp
  have es : star z / (R : ℂ) = star (z / R) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
  have h0 : pot kerH semi (z / R) = 0 := by
    rw [pot_kerH_semi]
    have h1 : ‖z / (R : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_of_nonneg hR.le, div_le_one hR]
      exact hz
    rw [(Real.posLog_eq_zero_iff _).2 (by rwa [abs_norm]), mul_zero, neg_zero]
  rw [pot_kerH int_semi] at h0
  rw [pot_kerH (isPin_foldedCircle hR).int, e, e, es]
  linarith

theorem pinKer_fold {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    pinKer kerH (foldedCircle 0 R) z w = kerH z w + 2 * Real.log R := by
  have hm : Measurable fun w : ℂ => (R : ℂ) * w := measurable_const_mul _
  haveI := (isPin_foldedCircle hR).prob
  have hi : ∫ u, pot kerH (foldedCircle 0 R) u ∂foldedCircle 0 R = -(2 * Real.log R) := by
    have h : ∀ᵐ u ∂foldedCircle 0 R, ‖u‖ ≤ R := by
      rw [foldedCircle_scale hR]
      refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 ?_
      filter_upwards [semi_norm] with x hx
      rw [norm_mul, Complex.norm_of_nonneg hR.le, hx, mul_one]
    rw [integral_congr_ae (g := fun _ => -(2 * Real.log R)) (h.mono fun u hu => pot_fold hR hu), integral_const]
    simp
  unfold pinKer
  rw [pot_fold hR hz, pot_fold hR hw, hi]
  ring

/-! ## The rule of the length -/

theorem chg_id (γ : ℝ) (U : Window) (h : Fld U) : chg γ U id h = h := by
  refine fext fun φ => ?_
  obtain ⟨k, hk, -⟩ := exists_push (V := U) (U := U) differentiableOn_id (injOn_id _) (mapsTo_id _) φ
  have e : k = φ := by
    refine DFunLike.coe_injective (funext fun z => ?_)
    by_cases hz : z ∈ points U
    · have h1 := hk.val z hz
      simpa using h1
    · rw [hk.off z (by simpa using hz), S03F1.test_off φ hz]
  unfold chg
  rw [hk.apply differentiableOn_id (injOn_id _) (mapsTo_id _) ((conf_id U).corr_cont γ), e]
  have h0 : ∀ z, corr γ (id : ℂ → ℂ) z = 0 := fun z => by simp [corr]
  simp [h0]

theorem qLen_add {γ : ℝ} {h : HField} (hr : EdgeRule γ hWin {0}ᶜ h) {u : ℂ → ℝ} (hu : Continuous u)
    {B : Set ℝ} (hB : B ⊆ {0}ᶜ) (hBm : MeasurableSet B) :
    qLen γ (h + regular hWin u) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂qLen γ h := by
  have hc : EdgeChart id hWin hWin {0}ᶜ {0}ᶜ id :=
    ⟨conf_id hWin, flatEdge_half isOpen_compl_singleton, fun x hx => ⟨hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have h1 := (hr u hu.continuousOn hWin id {0}ᶜ id hc).2.2 B hB hBm
  rw [chg_id, edgeLen_half, edgeLen_half, image_id] at h1
  exact h1

theorem gaps_countable (E : Set ℝ) : {g : ℝ × ℝ | RealGap E g.1 g.2}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun g : ℝ × ℝ => Ioo g.1 g.2) ?_
    (fun _ _ => isOpen_Ioo) (fun g hg => nonempty_Ioo.2 hg.2.1)
  rintro g ⟨h0, hlt, hl, hr, hd⟩ g' ⟨h0', hlt', hl', hr', hd'⟩ hne
  refine disjoint_left.2 fun t ht ht' => hne ?_
  have key : ∀ {l r l' r' : ℝ}, 0 ≤ l → (l' = 0 ∨ l' ∈ E) → r ∈ E → r' ∈ E → Disjoint (Ioo l r) E →
      Disjoint (Ioo l' r') E → t ∈ Ioo l r → t ∈ Ioo l' r' → l' ≤ l ∧ r' ≤ r := by
    intro l r l' r' h0 hl' hr hr' hd hd' ht ht'
    constructor
    · by_contra h
      push Not at h
      have hE : l' ∈ E := hl'.resolve_left (ne_of_gt (lt_of_le_of_lt h0 h))
      exact disjoint_left.1 hd ⟨h, ht'.1.trans ht.2⟩ hE
    · by_contra h
      push Not at h
      exact disjoint_left.1 hd' ⟨ht'.1.trans ht.2, h⟩ hr
  have a := key h0 hl' hr hr' hd hd' ht ht'
  have b := key h0' hl hr' hr hd' hd ht' ht
  exact Prod.ext (le_antisymm b.1 a.1) (le_antisymm b.2 a.2)

end MoT.N14.Cov
