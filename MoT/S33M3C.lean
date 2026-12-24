import MoT.S33M3B
import MoT.Pf.S27_F1c

/-!
# 33.M3, part C: regularity of the path of a record is a Borel property
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C

theorem reg_of_unif {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} {T : ℝ≥0} (hF : ∀ n, IsCadlag (F n))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ t < T, |F n t - f t| < ε) : Reg f T := by
  intro a ha
  constructor
  · rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := hu (ε / 3) (by positivity)
    have h2 := Metric.tendsto_nhds.1 ((hF n).isRightContinuous a) (ε / 3) (by positivity)
    have h3 : ∀ᶠ x in 𝓝[>] a, x < T := nhdsWithin_le_nhds (gt_mem_nhds ha)
    filter_upwards [h2, h3] with x hx hx1
    have e1 := hn x hx1
    have e2 := hn a ha
    rw [Real.dist_eq] at hx ⊢
    rw [abs_lt] at e1 e2 hx ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hx.1, hx.2]
  · rcases eq_or_ne (𝓝[<] a) ⊥ with h0 | h0
    · exact ⟨f a, h0 ▸ tendsto_bot⟩
    have : (𝓝[<] a).NeBot := ⟨h0⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨n, hn⟩ := hu (ε / 4) (by positivity)
    obtain ⟨l, hl⟩ := (hF n).tendsto_nhdsLT a
    have h2 := Metric.tendsto_nhds.1 hl (ε / 8) (by positivity)
    have h3 : ∀ᶠ x in 𝓝[<] a, x < T := eventually_nhdsWithin_of_forall fun x hx => lt_trans (α := ℝ≥0) hx ha
    refine ⟨f '' {x | dist (F n x) l < ε / 8 ∧ x < T}, image_mem_map (h2.and h3), ?_⟩
    rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩ _ ⟨y, ⟨hy, hya⟩, rfl⟩
    have e1 := hn x hxa
    have e2 := hn y hya
    rw [Real.dist_eq] at hx hy ⊢
    rw [abs_lt] at e1 e2 hx hy ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hx.1, hx.2, hy.1, hy.2]

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p : ℝ}

/-- The compensated sums converge uniformly up to each time before the end; said with countably many times. -/
def Ur (p : ℝ) (ρ : Rcd 𝓓) : Prop :=
  (∀ n, ∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂nu ρ ≠ ⊤) ∧
    ∀ i k : ℕ, q i < ρ.1 → ∃ m, ∀ n, m ≤ n → ∀ j, q j ≤ q i → |Sn 1 p (nu ρ) n (q j) - pth p ρ (q j)| ≤ 1 / ((k : ℝ) + 1)

theorem measurableSet_Ur (p : ℝ) : MeasurableSet {ρ : Rcd 𝓓 | Ur p ρ} := by
  have h1 : ∀ n j, Measurable fun ρ : Rcd 𝓓 => |Sn 1 p (nu ρ) n (q j) - pth p ρ (q j)| := fun n j =>
    (((measurable_Sn 1 p n (q j)).comp measurable_nu).sub ((measurable_pi_apply (q j)).comp (measurable_pth p))).abs
  have h2 : MeasurableSet {ρ : Rcd 𝓓 | ∀ n, ∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂nu ρ ≠ ⊤} := by
    rw [show {ρ : Rcd 𝓓 | ∀ n, ∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂nu ρ ≠ ⊤} =
      ⋂ n, {ρ | ∫⁻ x in univ ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂nu ρ ≠ ⊤} from ofPred_forall _]
    exact .iInter fun n => ((measurable_setLInt (MeasurableSet.univ.prod measurableSet_Ioi)).comp measurable_nu)
      (measurableSet_singleton ⊤).compl
  have h3 : MeasurableSet {ρ : Rcd 𝓓 | ∀ i k : ℕ, q i < ρ.1 → ∃ m, ∀ n, m ≤ n → ∀ j, q j ≤ q i →
      |Sn 1 p (nu ρ) n (q j) - pth p ρ (q j)| ≤ 1 / ((k : ℝ) + 1)} := by
    have e : {ρ : Rcd 𝓓 | ∀ i k : ℕ, q i < ρ.1 → ∃ m, ∀ n, m ≤ n → ∀ j, q j ≤ q i →
        |Sn 1 p (nu ρ) n (q j) - pth p ρ (q j)| ≤ 1 / ((k : ℝ) + 1)} =
      ⋂ (i : ℕ) (k : ℕ), ({ρ | q i < ρ.1}ᶜ ∪ ⋃ m, ⋂ (n : ℕ) (_ : m ≤ n) (j : ℕ) (_ : q j ≤ q i),
        {ρ | |Sn 1 p (nu ρ) n (q j) - pth p ρ (q j)| ≤ 1 / ((k : ℝ) + 1)}) := by
      ext ρ
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq, imp_iff_not_or]
    rw [e]
    refine .iInter fun i => .iInter fun k => (measurableSet_lt measurable_const measurable_fst).compl.union
      (.iUnion fun m => .iInter fun n => .iInter fun _ => .iInter fun j => .iInter fun _ => measurableSet_le (h1 n j) measurable_const)
  exact h2.inter h3

/-- Such a path is regular before the end. -/
theorem Ur.reg {ρ : Rcd 𝓓} (h : Ur p ρ) : Reg (pth p ρ) ρ.1 := by
  have hfin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂nu ρ ≠ ⊤ := fun n t =>
    ne_top_of_le_ne_top (h.1 n) (lintegral_mono_set (prod_mono (subset_univ _) le_rfl))
  have hc : ∀ n, IsCadlag fun t => Sn 1 p (nu ρ) n t := fun n => cadlag_Sn hfin n
  intro s hs
  obtain ⟨i, hi1, hi2⟩ := exists_q hs
  refine reg_of_unif hc (fun ε hε => ?_) s hi1
  have key : ∀ k : ℕ, ∃ m, ∀ n, m ≤ n → ∀ n', m ≤ n' → ∀ t < q i,
      |Sn 1 p (nu ρ) n t - Sn 1 p (nu ρ) n' t| ≤ 2 * (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨m, hm⟩ := h.2 i k hi2
    refine ⟨m, fun n hn n' hn' t ht => ?_⟩
    by_contra hcon
    have h1 : ContinuousWithinAt (fun u => |Sn 1 p (nu ρ) n u - Sn 1 p (nu ρ) n' u|) (Ioi t) t :=
      (((hc n).isRightContinuous t).sub ((hc n').isRightContinuous t)).abs
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h1.tendsto.eventually (lt_mem_nhds (not_le.1 hcon)))
    obtain ⟨j, hj1, hj2⟩ := exists_q (lt_min hb ht)
    have h2 := hb' ⟨hj1, hj2.trans_le (min_le_left _ _)⟩
    have h3 := hm n hn j (hj2.trans_le (min_le_right _ _)).le
    have h4 := hm n' hn' j (hj2.trans_le (min_le_right _ _)).le
    rw [mem_ofPred_eq] at h2
    rw [abs_le] at h3 h4
    refine absurd h2 (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hk : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 2 * (1 / ((k : ℝ) + 1)) < δ := fun δ hδ => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
    exact ⟨k, by linarith⟩
  have hlim : ∀ t < q i, Tendsto (fun n => Sn 1 p (nu ρ) n t) atTop (𝓝 (pth p ρ t)) := fun t ht => by
    have : CauchySeq fun n => Sn 1 p (nu ρ) n t := Metric.cauchySeq_iff.2 fun δ hδ => by
      obtain ⟨k, hk⟩ := hk δ hδ
      obtain ⟨m, hm⟩ := key k
      exact ⟨m, fun n hn n' hn' => (hm n hn n' hn' t ht).trans_lt hk⟩
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete this)
  obtain ⟨k, hk⟩ := hk ε hε
  obtain ⟨m, hm⟩ := key k
  refine ⟨m, fun t ht => lt_of_le_of_lt ?_ hk⟩
  exact le_of_tendsto (tendsto_const_nhds.sub (hlim t ht)).abs
    (by filter_upwards [eventually_ge_atTop m] with n hn using hm m le_rfl n hn t ht)

end MoT.S33M3
