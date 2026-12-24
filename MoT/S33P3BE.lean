import MoT.S33P3BC
import MoT.S33P3BD
import MoT.LevGood

/-!
# 33.P3b, part E: the law of the record of a stopped path

`ae_at`: for fixed `a > 0` almost every path of the stable process passes the level `a` exactly (`At`). `record_law`: the list of the stopped path with
fresh independent marks, listed by decreasing size as in (ladder), has the law of the forward record of `[0,a]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The path reaches `-a` for the first time at `τ_a`. -/
theorem hit_eq {x : ℝ≥0 → ℝ} {a : ℝ} (ha : 0 < a) (hg : IsGoodPath x) (hv : x (lineTime x a) = -a)
    (hl : Function.leftLim x (lineTime x a) = -a) (hs : ∀ s, contour x s = linePt x a → s = lineTime x a) :
    sInf {t | a - -x t ≤ 0} = lineTime x a := by
  set L := sInf {t | a - -x t ≤ 0} with hL
  have hmem : lineTime x a ∈ {t | a - -x t ≤ 0} := by rw [mem_ofPred_eq, hv]; linarith
  have hle : L ≤ lineTime x a := csInf_le (OrderBot.bddBelow _) hmem
  refine hle.eq_or_lt.resolve_right fun hlt => ?_
  have hbefore : ∀ t < L, -a < x t := fun t ht => by
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow {t | a - -x t ≤ 0}) (show a - -x t ≤ 0 by linarith)) (not_le.2 ht)
  have hafter : ∀ t < lineTime x a, -a ≤ x t := fun t ht => by
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow {t | x t < -a}) (not_le.1 h)) (not_le.2 ht)
  have hxL : x L = -a := by
    refine le_antisymm ?_ (hafter L hlt)
    by_contra h
    have h1 : ∀ᶠ y in 𝓝[>] L, -a < x y := (hg.cadlag.1 L).tendsto (Ioi_mem_nhds (not_le.1 h))
    obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show L < L + 1 from lt_add_one L)).1 h1
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩ (show sInf {t | a - -x t ≤ 0} < b from hb)
    have ht' : x t ≤ -a := by have : a - -x t ≤ 0 := ht; linarith
    rcases (csInf_le (OrderBot.bddBelow _) ht : L ≤ t).eq_or_lt with h3 | h3
    · exact h (by rw [← h3] at ht'; exact ht')
    · exact absurd (h2 ⟨h3, htb⟩ : -a < x t) (not_lt.2 ht')
  have hL0 : 0 < L := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, hg.zero] at hxL; linarith
  have hxl : Function.leftLim x L = -a := by
    have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hL0⟩
    refine le_antisymm ?_ (ge_of_tendsto (hg.cadlag.tendsto_nhdsLT_leftLim L) ?_)
    · have := hg.up L
      rw [jump, hxL] at this; linarith
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hbefore t ht).le
  have hinf : infOn x L (lineTime x a) = -a := by
    refine IsLeast.csInf_eq ⟨⟨L, ⟨le_rfl, hle⟩, hxL⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hv]
    · exact hafter t h
  have h0 : loopDist x L (lineTime x a) = 0 := (hg.core.zero _ _ hlt).2 ⟨by rw [hxl, hl], by rw [hl, hinf]⟩
  refine hlt.ne (hs L ?_)
  refine SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 ?_)
  show (if IsLoopDist (loopDist x) then loopDist x L (lineTime x a) else 0) = 0
  rw [h0, ite_self]

theorem ae_at (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {a : ℝ} (ha : 0 < a) : ∀ᵐ ω ∂P, At (path X ω) a := by
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX, MoT.Pf.S27_F3.f3_passages hp hX, MoT.Lev.line_single hp hX ha, MoT.Pf.S27_F3.f3_both_signs hp hX, ae_infinite hp hX,
    ae_distinct hp hX] with ω h1 h2 h3 h4 h5 h6
  obtain ⟨-, h7, h8⟩ := h2 a ha.le
  have hpos : 0 < lineTime (path X ω) a := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, h1.zero] at h7; linarith
  refine ⟨h1.cadlag, hit_eq ha h1 h7 h8 h3, h8, h7, ?_, hpos, ?_, h6⟩
  · refine le_antisymm (le_of_forall_gt fun c hc => ?_) zero_le
    obtain ⟨d, hd, hdc⟩ := exists_between hc
    obtain ⟨t, ht, hxt⟩ := (h4 d hd).1
    exact ((csInf_le (OrderBot.bddBelow {t | path X ω t < -0}) (show path X ω t < -0 by rw [neg_zero]; exact hxt)).trans ht).trans_lt hdc
  · obtain ⟨d, hd, hdc⟩ := exists_between hpos
    exact (h5 d hd).mono fun r hr => ⟨hr.1, (show r ≤ d from hr.2).trans_lt hdc⟩

variable {𝓓 S : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S]

/-- **The record with fresh marks has the law of the forward record.** -/
theorem record_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    {D : ℝ≥0 → Ω → 𝓓} (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) {a : ℝ} (ha : 0 < a) {g : Seg S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ Dk, g (sgC φ (code (stopped a (path X ω))) Dk)
        ∂Measure.infinitePi (fun k => K (jump (stopped a (path X ω)) (rankJump (stopped a (path X ω)) k))) ∂P =
      ∫⁻ ω, g (dn φ (fwdRec (path X ω) (path D ω) 0 a)) ∂P := by
  have hat := ae_at hp hX ha
  have hT : ∀ k, Measurable fun x : ℝ≥0 → ℝ => timeC k (cA a x) := fun k => (measurable_timeC k).comp (measurable_cA a)
  have hz : ∀ k, Measurable fun x : ℝ≥0 → ℝ => (sizeC k (cA a x)).toReal := fun k => ((measurable_sizeC k).comp (measurable_cA a)).ennreal_toReal
  have key := marks_family hXm hD.1 K hD.2 hT hz ?_ ?_ ?_ (F := fun y => g (sgC φ (cA a y.1) y.2))
    (hg.comp ((measurable_sgC hφ).comp (((measurable_cA a).comp measurable_fst).prodMk measurable_snd)))
  · refine Eq.trans (lintegral_congr_ae ?_) (key.symm.trans (lintegral_congr_ae ?_))
    · filter_upwards [hat] with ω h
      have e : (fun k => K (jump (stopped a (path X ω)) (rankJump (stopped a (path X ω)) k))) = fun k => K (sizeC k (cA a (path X ω))).toReal := by
        funext k
        obtain ⟨-, -, h3, h4⟩ := h.ranks k
        rw [h.jump_V, ite_eq_left (show _ < _ from h4.2), h3]
      simp only [e, h.code_V]
    · filter_upwards [hat] with ω h
      exact congrArg g (h.seg_eq hφ (path D ω))
  · filter_upwards [hat] with ω h k
    obtain ⟨-, h2, -, h4⟩ := h.ranks k
    rw [← h2]; exact h4.1
  · filter_upwards [hat] with ω h k k' hk
    refine h.bij.2.1 (mem_univ k) (mem_univ k') ?_
    rw [(h.ranks k).2.1, (h.ranks k').2.1]; exact hk
  · filter_upwards [hat] with ω h k
    obtain ⟨-, h2, h3, -⟩ := h.ranks k
    rw [← h2, h3]

end MoT.S33P3B
