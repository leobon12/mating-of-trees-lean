import MoT.S35S1D
import MoT.S35S1E

/-!
# 35.S1, part H: the path is one measurable function of its marked falls; shift and independence
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35 MoT.Pf.S27_F1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {𝓓 : Type} [MeasurableSpace 𝓓]

/-- The left limit at `t`, along one sequence. -/
def ll (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limsup (fun n : ℕ => f (t - ((n : ℝ≥0) + 1)⁻¹)) atTop

theorem ll_eq {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0} (ht : 0 < t) : ll f t = Function.leftLim f t := by
  refine Tendsto.limsup_eq ((tl hf t).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩))
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
    simpa using (tendsto_const_nhds (x := t)).sub h1
  · exact tsub_lt_self ht (by positivity)

theorem measurable_restr {S' : Type*} [MeasurableSpace S'] {A : Set S'} (hA : MeasurableSet A) :
    Measurable fun ν : Measure S' => ν.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hA)

/-- The path after zero, from the list. -/
def Rp (p : ℝ) (ν : Measure (ℝ × ℝ × 𝓓)) (t : ℝ≥0) : ℝ := -Phi 1 p ((ν.restrict {q | 0 < q.1}).map af) t

/-- The path before zero, read backwards, from the list. -/
def Rm (p : ℝ) (ν : Measure (ℝ × ℝ × 𝓓)) (t : ℝ≥0) : ℝ :=
  if t = 0 then 0 else ll (Phi 1 p ((ν.restrict {q | q.1 < 0}).map bf)) t

/-- The path, from the list. -/
def Rd (p : ℝ) (ν : Measure (ℝ × ℝ × 𝓓)) (t : ℝ) : ℝ := if 0 ≤ t then Rp p ν t.toNNReal else Rm p ν (-t).toNNReal

theorem measurable_Rp (p : ℝ) : Measurable (Rp (𝓓 := 𝓓) p) :=
  measurable_pi_iff.2 fun t => ((measurable_Phi 1 p t).comp
    ((Measure.measurable_map _ measurable_af).comp (measurable_restr (measurableSet_after 0)))).neg

theorem measurable_Rm (p : ℝ) : Measurable (Rm (𝓓 := 𝓓) p) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases ht : t = 0
  · simp only [Rm, ite_eq_left ht]
    exact measurable_const
  · simp only [Rm, ite_eq_right ht]
    exact Measurable.limsup fun n => (measurable_Phi 1 p _).comp
      ((Measure.measurable_map _ measurable_bf).comp (measurable_restr (measurableSet_before 0)))

theorem measurable_Rd (p : ℝ) : Measurable (Rd (𝓓 := 𝓓) p) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases ht : 0 ≤ t
  · simp only [Rd, ite_eq_left ht]
    have h : Measurable fun ν : Measure (ℝ × ℝ × 𝓓) => Rp p ν t.toNNReal := (measurable_pi_iff.1 (measurable_Rp p)) _
    exact h
  · simp only [Rd, ite_eq_right ht]
    have h : Measurable fun ν : Measure (ℝ × ℝ × 𝓓) => Rm p ν (-t).toNNReal := (measurable_pi_iff.1 (measurable_Rm p)) _
    exact h

theorem Rp_restrict (p : ℝ) (ν : Measure (ℝ × ℝ × 𝓓)) : Rp p (ν.restrict {q | 0 < q.1}) = Rp p ν := by
  funext t
  rw [Rp, Rp, Measure.restrict_restrict (measurableSet_after 0), inter_self]

theorem Rm_restrict (p : ℝ) (ν : Measure (ℝ × ℝ × 𝓓)) : Rm p (ν.restrict {q | q.1 ≤ 0}) = Rm p ν := by
  funext t
  rw [Rm, Rm, Measure.restrict_restrict (measurableSet_before 0),
    show ({q : ℝ × ℝ × 𝓓 | q.1 < 0} ∩ {q | q.1 ≤ 0}) = {q | q.1 < 0} from inter_eq_left.2 fun q (hq : q.1 < 0) => hq.le]

variable [IsProbabilityMeasure P] {S : Ω → ℝ → ℝ}

/-- **The path is read from the list of its falls.** -/
theorem recover (hp : 1 < p ∧ p < 2) (h : TwoStable p S P) :
    ∀ᵐ ω ∂P, ∀ m : ℝ → 𝓓, (∀ t : ℝ≥0, S ω t = Rp p (fallList (S ω) m) t) ∧ ∀ t : ℝ≥0, S ω (-(t : ℝ)) = Rm p (fallList (S ω) m) t := by
  obtain ⟨N, -, -, h1⟩ := stable_jumps h.zp_stable hp one_pos
  obtain ⟨N', -, -, h2⟩ := stable_jumps h.zm_stable hp one_pos
  filter_upwards [h1, h2, h.levy.cadlag, h.levy.zero] with ω h1 h2 hc h0 m
  have hc' : IsCadlag (S ω) := hc
  have e1 : zp (S ω) = fun t => Phi 1 p (N ω) t := h1.2.2.1
  have e2 : zm (S ω) = fun t => Phi 1 p (N' ω) t := h2.2.2.1
  have e3 : N ω = markMeasure (jumps (zp (S ω))) (jump (zp (S ω))) := h1.2.2.2
  have e4 : N' ω = markMeasure (jumps (zm (S ω))) (jump (zm (S ω))) := h2.2.2.2
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [Rp, jumps_zp hc', ← e3, ← congrFun e1 t, zp, neg_neg]
  · rw [Rm]
    split_ifs with ht
    · rw [ht]
      simpa using h0
    · have ht' : 0 < t := pos_of_ne_zero ht
      rw [jumps_zm hc', ← e4, ← leftLim_zm hc' ht', ← ll_eq (zm_cadlag hc') ht', e2]

theorem recover' (hp : 1 < p ∧ p < 2) (h : TwoStable p S P) : ∀ᵐ ω ∂P, ∀ m : ℝ → 𝓓, S ω = Rd p (fallList (S ω) m) := by
  filter_upwards [recover (𝓓 := 𝓓) hp h] with ω h1 m
  funext t
  rw [Rd]
  split_ifs with ht
  · rw [← (h1 m).1, Real.coe_toNNReal _ ht]
  · rw [← (h1 m).2, Real.coe_toNNReal _ (neg_nonneg.2 (not_le.1 ht).le), neg_neg]

variable {M : Ω → ℝ → 𝓓} {I : Measure (ℝ × ℝ × 𝓓)} [SigmaFinite I]

omit [IsProbabilityMeasure P] [SigmaFinite I] in
/-- The list of the shifted process. -/
theorem list_shift (h : TwoStable p S P) (u : ℝ) :
    ∀ᵐ ω ∂P, (fallList (S ω) (M ω)).map (tr u) = fallList (fun t => S ω (u + t) - S ω u) fun t => M ω (u + t) := by
  filter_upwards [h.levy.cadlag] with ω hc
  exact (fallList_shift (w := S ω) hc (M ω) u).symm

/-- **The shifted marked process has the same law.** -/
theorem identDistrib_shifted (hp : 1 < p ∧ p < 2) (h : TwoStable p S P) (hI : ∀ u, I.map (tr u) = I)
    (hN : IsPoisson (fun ω => fallList (S ω) (M ω)) I P) (hNm : AEMeasurable (fun ω => fallList (S ω) (M ω)) P) (u : ℝ) :
    IdentDistrib (fun ω => shifted u (S ω) (M ω)) (fun ω => (S ω, fallList (S ω) (M ω))) P P := by
  have hm : Measurable fun ν : Measure (ℝ × ℝ × 𝓓) => (Rd p ν, ν) := (measurable_Rd p).prodMk measurable_id
  have hNm' : AEMeasurable (fun ω => (fallList (S ω) (M ω)).map (tr u)) P :=
    (Measure.measurable_map _ (measurable_tr u)).comp_aemeasurable hNm
  have hN' : IsPoisson (fun ω => (fallList (S ω) (M ω)).map (tr u)) I P := hI u ▸ MoT.POIA.isPoisson_map hN (measurable_tr u)
  have h1 := (MoT.POIA.identDistrib hN' hN hNm' hNm).comp hm
  have e1 : (fun ω => (Rd p ((fallList (S ω) (M ω)).map (tr u)), (fallList (S ω) (M ω)).map (tr u)))
      =ᵐ[P] fun ω => shifted u (S ω) (M ω) := by
    filter_upwards [list_shift (M := M) h u, recover' (𝓓 := 𝓓) hp (h.shift u)] with ω h2 h3
    rw [h2, ← h3]
    rfl
  have e2 : (fun ω => (Rd p (fallList (S ω) (M ω)), fallList (S ω) (M ω))) =ᵐ[P] fun ω => (S ω, fallList (S ω) (M ω)) := by
    filter_upwards [recover' (𝓓 := 𝓓) hp h] with ω h3
    rw [← h3]
  exact (IdentDistrib.of_ae_eq (hm.comp_aemeasurable hNm') e1).symm.trans (h1.trans (IdentDistrib.of_ae_eq (hm.comp_aemeasurable hNm) e2))

omit [IsProbabilityMeasure P] [SigmaFinite I] in
theorem restrict_tr (ν : Measure (ℝ × ℝ × 𝓓)) (u : ℝ) {A B : Set (ℝ × ℝ × 𝓓)} (hA : MeasurableSet A) (h : tr u ⁻¹' A = B) :
    ((ν.map (tr u)).restrict A).map (tr (-u)) = ν.restrict B := by
  rw [Measure.restrict_map (measurable_tr u) hA, h, Measure.map_map (measurable_tr (-u)) (measurable_tr u)]
  have : tr (𝓓 := 𝓓) (-u) ∘ tr u = id := by
    funext q
    simp [tr]
  rw [this, Measure.map_id]

/-- **What comes after `u` and what comes before are independent**, with the marks. -/
theorem indep_after_before (hp : 1 < p ∧ p < 2) (h : TwoStable p S P) (hI : ∀ u, I.map (tr u) = I)
    (hN : IsPoisson (fun ω => fallList (S ω) (M ω)) I P) (hNm : AEMeasurable (fun ω => fallList (S ω) (M ω)) P) (u : ℝ) :
    IndepFun (fun ω => ((fun t : ℝ≥0 => S ω (u + t) - S ω u), (fallList (S ω) (M ω)).restrict {q | u < q.1}))
      (fun ω => ((fun t : ℝ≥0 => S ω (u - t) - S ω u), (fallList (S ω) (M ω)).restrict {q | q.1 ≤ u})) P := by
  have hNm' : AEMeasurable (fun ω => (fallList (S ω) (M ω)).map (tr u)) P :=
    (Measure.measurable_map _ (measurable_tr u)).comp_aemeasurable hNm
  have hN' : IsPoisson (fun ω => (fallList (S ω) (M ω)).map (tr u)) I P := hI u ▸ MoT.POIA.isPoisson_map hN (measurable_tr u)
  have hd : Disjoint {q : ℝ × ℝ × 𝓓 | 0 < q.1} {q | q.1 ≤ 0} :=
    disjoint_left.2 fun q (h1 : 0 < q.1) (h2 : q.1 ≤ 0) => not_lt.2 h2 h1
  have h1 := (MoT.POIA.indepFun_restrict hN' hNm' (measurableSet_after 0) (measurableSet_upto 0) hd).comp
    ((measurable_Rp p).prodMk (Measure.measurable_map _ (measurable_tr (-u))))
    ((measurable_Rm p).prodMk (Measure.measurable_map _ (measurable_tr (-u))))
  refine h1.congr ?_ ?_
  · filter_upwards [list_shift (M := M) h u, recover (𝓓 := 𝓓) hp (h.shift u)] with ω h2 h3
    refine Prod.ext ?_ (restrict_tr _ u (measurableSet_after 0) (by ext q; simp [tr]))
    show Rp p (((fallList (S ω) (M ω)).map (tr u)).restrict _) = _
    rw [Rp_restrict, h2]
    exact funext fun t => ((h3 _).1 t).symm
  · filter_upwards [list_shift (M := M) h u, recover (𝓓 := 𝓓) hp (h.shift u)] with ω h2 h3
    refine Prod.ext ?_ (restrict_tr _ u (measurableSet_upto 0) (by ext q; simp [tr]))
    show Rm p (((fallList (S ω) (M ω)).map (tr u)).restrict _) = _
    rw [Rm_restrict, h2]
    refine funext fun t => ((h3 _).2 t).symm.trans ?_
    show S ω (u + -(t : ℝ)) - S ω u = _
    rw [← sub_eq_add_neg]

end MoT.S35S1
