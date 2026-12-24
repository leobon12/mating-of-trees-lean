import MoT.S33P3BE

/-!
# 33.P3b, part F: the forward record of `[0,a]` as one measurable function of `a` and the sample

`exists_seg`: a measurable `Z (a, ω)` which for each `a > 0` is almost surely the forward record of `[0,a]` (marks mapped by `φ`), and whose list has almost
surely finitely many entries of each size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

/-- The part of a list before the time `t`, measurable in the time and the list. -/
theorem measurable_before {T : Type*} [MeasurableSpace T] :
    Measurable fun y : ℝ≥0 × Measure (ℝ≥0 × T) => y.2.restrict {q | q.1 < y.1} := by
  have hlt : ∀ t : ℝ≥0, MeasurableSet {q : ℝ≥0 × T | q.1 < t} := fun t => measurableSet_lt measurable_fst measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun y : ℝ≥0 × Measure (ℝ≥0 × T) => (y.2.restrict {q | q.1 < y.1}) A) =
      fun y => ⨆ n, if q n < y.1 then y.2 (A ∩ {p | p.1 < q n}) else 0 := by
    funext y
    rw [Measure.restrict_apply hA]
    apply le_antisymm
    · have hU : A ∩ {p : ℝ≥0 × T | p.1 < y.1} = ⋃ n, if q n < y.1 then A ∩ {p | p.1 < q n} else ∅ := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨n, hn1, hn2⟩ := exists_q h2
          exact ⟨n, by rw [ite_eq_left hn2]; exact ⟨h1, hn1⟩⟩
        · rintro ⟨n, hn⟩
          split_ifs at hn with h
          · exact ⟨hn.1, lt_trans hn.2 h⟩
          · exact absurd hn (notMem_empty p)
      rw [hU, Directed.measure_iUnion]
      · refine iSup_mono fun n => ?_
        split_ifs with h
        · exact le_rfl
        · simp
      · intro i j
        by_cases hi : q i < y.1
        · by_cases hj : q j < y.1
          · rcases le_total (q i) (q j) with h | h
            · refine ⟨j, ?_, le_rfl⟩
              simp only [ite_eq_left hi, ite_eq_left hj]
              exact fun p hp => ⟨hp.1, lt_of_lt_of_le hp.2 h⟩
            · refine ⟨i, le_rfl, ?_⟩
              simp only [ite_eq_left hi, ite_eq_left hj]
              exact fun p hp => ⟨hp.1, lt_of_lt_of_le hp.2 h⟩
          · exact ⟨i, le_rfl, by simp only [ite_eq_right hj]; exact empty_subset _⟩
        · exact ⟨j, by simp only [ite_eq_right hi]; exact empty_subset _, le_rfl⟩
    · refine iSup_le fun n => ?_
      split_ifs with h
      · exact measure_mono fun p hp => ⟨hp.1, lt_trans hp.2 h⟩
      · exact zero_le
  rw [e]
  refine Measurable.iSup fun n => Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (Measure.measurable_coe (hA.inter (hlt (q n)))).comp measurable_snd

variable {𝓓 S : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S] {x : ℝ≥0 → ℝ} {a : ℝ}

/-- The record of `[0,a]` from the path and the list of all its marked jumps. -/
def segM (φ : 𝓓 → S) (y : ℝ × (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓)) : Seg S :=
  dn φ (hitC y.1 y.2.1, y.2.2.restrict {q | q.1 < hitC y.1 y.2.1})

theorem measurable_segM {φ : 𝓓 → S} (hφ : Measurable φ) : Measurable (segM φ) := by
  have h : Measurable fun y : ℝ × (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) => hitC y.1 y.2.1 :=
    measurable_hitC.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_dn hφ).comp (h.prodMk (measurable_before.comp (h.prodMk (measurable_snd.comp measurable_snd))))

theorem At.segM_eq (h : At x a) (φ : 𝓓 → S) (D : ℝ≥0 → 𝓓) :
    segM φ (a, x, markMeasure (jumps x) fun r => (jump x r, D r)) = dn φ (fwdRec x D 0 a) := by
  rw [segM, h.fwd, hitC_eq h.cadlag]
  refine congrArg (dn φ) (Prod.ext rfl ?_)
  have hlt : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | q.1 < lineTime x a} := measurableSet_lt measurable_fst measurable_const
  refine Measure.ext fun A hA => ?_
  simp only
  rw [Measure.restrict_apply hA, markMeasure, Measure.sum_apply _ (hA.inter hlt), Measure.sum_apply _ hA]
  rw [tsum_subtype (jumps x) fun r => Measure.dirac (r, jump x r, D r) (A ∩ {q : ℝ≥0 × ℝ × 𝓓 | q.1 < lineTime x a}),
    tsum_subtype (jumps x ∩ Iio (lineTime x a)) fun r => Measure.dirac (r, jump x r, D r) A]
  refine tsum_congr fun r => ?_
  by_cases h1 : r ∈ jumps x
  · by_cases h2 : r < lineTime x a
    · rw [indicator_of_mem h1, indicator_of_mem (show r ∈ jumps x ∩ Iio _ from ⟨h1, h2⟩), Measure.dirac_apply' _ hA,
        Measure.dirac_apply' _ (hA.inter hlt)]
      by_cases h3 : (r, jump x r, D r) ∈ A
      · rw [indicator_of_mem h3, indicator_of_mem (show (r, jump x r, D r) ∈ A ∩ {q : ℝ≥0 × ℝ × 𝓓 | q.1 < lineTime x a} from ⟨h3, h2⟩)]
      · rw [indicator_of_notMem h3, indicator_of_notMem fun hn => h3 hn.1]
    · rw [indicator_of_mem h1, indicator_of_notMem (show r ∉ jumps x ∩ Iio _ from fun hn => h2 hn.2), Measure.dirac_apply' _ (hA.inter hlt),
        indicator_of_notMem fun hn => h2 hn.2]
  · rw [indicator_of_notMem h1, indicator_of_notMem (show r ∉ jumps x ∩ Iio _ from fun hn => h1 hn.1)]

/-- A list of jumps of a regular path in bounded time has finitely many entries of each size. -/
theorem lfin_jumps (hx : IsCadlag x) {J : Set ℝ≥0} (hJ : J ⊆ jumps x) {T : ℝ≥0} (hT : ∀ r ∈ J, r ≤ T) (t : ℝ≥0 → ℝ≥0) (D : ℝ≥0 → S) :
    LFin (Measure.sum fun r : J => Measure.dirac (t r, jump x r, D r)) := by
  intro n
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hfin : {r | r ∈ J ∧ 1 / ((n : ℝ) + 1) < jump x r}.Finite :=
    (Pf.S27_F1.finite_jumps hx hn T).subset fun r hr => ⟨hT r hr.1, hr.2.trans_le (le_abs_self _)⟩
  rw [Measure.sum_apply _ (measurableSet_cell0 n), tsum_subtype J fun r => Measure.dirac (t r, jump x r, D r) (cell0 S n),
    tsum_eq_sum (s := hfin.toFinset) fun r hr => ?_]
  · refine (ENNReal.sum_lt_top.2 fun r _ => lt_of_le_of_lt ?_ ENNReal.one_lt_top).ne
    refine (indicator_le_self' (fun _ _ => zero_le) r).trans ?_
    exact prob_le_one
  · by_cases h1 : r ∈ J
    · rw [indicator_of_mem h1, Measure.dirac_apply' _ (measurableSet_cell0 n), indicator_of_notMem]
      rintro (h2 | h2)
      · exact hr (hfin.mem_toFinset.2 ⟨h1, h2⟩)
      · exact absurd (show 0 < jump x r from hJ h1) (not_lt.2 h2)
    · rw [indicator_of_notMem h1]

/-- A list after a change of the marks. -/
theorem dn_sum {ι : Type*} (φ : 𝓓 → S) (hφ : Measurable φ) (T : ℝ≥0) (f : ι → ℝ≥0) (g : ι → ℝ) (D : ι → 𝓓) :
    dn φ (T, Measure.sum fun i => Measure.dirac (f i, g i, D i)) = (T, Measure.sum fun i => Measure.dirac (f i, g i, φ (D i))) := by
  have hm : Measurable (Prod.map id (Prod.map id φ) : ℝ≥0 × ℝ × 𝓓 → ℝ≥0 × ℝ × S) := measurable_id.prodMap (measurable_id.prodMap hφ)
  refine Prod.ext rfl ?_
  simp only [dn]
  rw [Measure.map_sum hm.aemeasurable]
  exact congrArg _ (funext fun i => Measure.map_dirac' hm _)

theorem At.lfin (h : At x a) {φ : 𝓓 → S} (hφ : Measurable φ) (D : ℝ≥0 → 𝓓) : LFin (dn φ (fwdRec x D 0 a)).2 := by
  rw [h.fwd, dn_sum φ hφ]
  exact lfin_jumps h.cadlag inter_subset_left (T := lineTime x a) (fun r hr => le_of_lt hr.2) (fun r => r) fun r => φ (D r)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} [StandardBorelSpace 𝓓]

/-- **The forward record as one measurable function.** -/
theorem exists_seg (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    {D : ℝ≥0 → Ω → 𝓓} (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) :
    ∃ Z : ℝ × Ω → Seg S, Measurable Z ∧ ∀ a : ℝ, 0 < a → ∀ᵐ ω ∂P, Z (a, ω) = dn φ (fwdRec (path X ω) (path D ω) 0 a) ∧ LFin (Z (a, ω)).2 := by
  have hpois := Pf.S27_F1.f1_marked_poisson hp hX hD
  have hae := POIA.aemeasurable hpois
  have hxm : Measurable (path X) := measurable_pi_iff.2 hXm
  refine ⟨fun y => segM φ (y.1, path X y.2, hae.mk _ y.2), (measurable_segM hφ).comp
    (measurable_fst.prodMk ((hxm.comp measurable_snd).prodMk (hae.measurable_mk.comp measurable_snd))), fun a ha => ?_⟩
  filter_upwards [ae_at hp hX ha, hae.ae_eq_mk] with ω h1 h2
  have e : segM φ (a, path X ω, hae.mk _ ω) = dn φ (fwdRec (path X ω) (path D ω) 0 a) := by
    rw [← h2]; exact h1.segM_eq φ (path D ω)
  exact ⟨e, e ▸ h1.lfin hφ _⟩

end MoT.S33P3B
