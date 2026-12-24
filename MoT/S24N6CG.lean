import MoT.S24N6CF
import MoT.Pf.S02_B3c

/-!
# 24.N6b1, part G: from the sample to the prefix formula

`exists_std`: almost surely the tag lies in one bead, the data are measurable up to null sets, and the integrals of functions of the data against
`e^{-X} Y 𝔘 ⊗ du` are the left side of `Pf.S24_N6a.chain_prefix_tilt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a MoT.Pf.S27_G1

/-- Lebesgue measure on `[0,1]`. -/
def uni : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uni := ⟨by simp [uni]⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
  {Z : ℝ≥0 → Ω → ℝ × ℝ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {r : Ω → Lst}

/-- `N` is a null set, and off it everything holds, with a Borel list `r'`. -/
structure Std (γ : ℝ) (P : Measure Ω) (F : Ω → Set ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (r r' : Ω → Lst) (N : Set Ω) : Prop where
  meas : MeasurableSet N
  null : P N = 0
  adapted : ∀ t, Measurable (ℓ t)
  list : Measurable r'
  clock : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω)
  lists : ∀ ω ∉ N, Lists γ (path ℓ ω) (path Z ω) (r ω)
  eq : ∀ ω ∉ N, r ω = r' ω
  pos : ∀ᵐ x ∂P.prod leb, 0 < bankY Z (x.1, invR (path ℓ x.1) x.2)

/-- The inverse of the clock, `0` on `N`. -/
def tim (ℓ : ℝ≥0 → Ω → ℝ≥0) (N : Set Ω) (x : Ω × ℝ≥0) : ℝ≥0 := if x.1 ∈ N then 0 else invR (path ℓ x.1) x.2
/-- The clock, `0` on `N`. -/
def clk (ℓ : ℝ≥0 → Ω → ℝ≥0) (N : Set Ω) (x : Ω × ℝ≥0) : ℝ≥0 := if x.1 ∈ N then 0 else ℓ x.2 x.1

/-- From (sample, label, uniform variable) to (sample, time, uniform variable). -/
def toT (ℓ : ℝ≥0 → Ω → ℝ≥0) (N : Set Ω) (x : (Ω × ℝ≥0) × ℝ) : (Ω × ℝ≥0) × ℝ := ((x.1.1, tim ℓ N x.1), x.2)
/-- From (sample, time, uniform variable) to (list, label, uniform variable). -/
def toS (ℓ : ℝ≥0 → Ω → ℝ≥0) (N : Set Ω) (r' : Ω → Lst) (q : (Ω × ℝ≥0) × ℝ) : (Lst × ℝ≥0) × ℝ := ((r' q.1.1, clk ℓ N q.1), q.2)

theorem measurable_tim' {N : Set Ω} (hN : MeasurableSet N) (ha : ∀ t, Measurable (ℓ t)) (hc : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω)) :
    Measurable (tim ℓ N) := measurable_of_Iio fun s => by
  have hN' : MeasurableSet {q : Ω × ℝ≥0 | q.1 ∈ N} := measurable_fst hN
  have hs : MeasurableSet {q : Ω × ℝ≥0 | q.2 < ℓ s q.1} := measurableSet_lt measurable_snd ((ha s).comp measurable_fst)
  rcases eq_or_ne s 0 with rfl | h0
  · convert MeasurableSet.empty; ext q; simp
  · have e : tim ℓ N ⁻¹' Iio s = {q | q.1 ∈ N} ∪ ({q | q.1 ∈ N}ᶜ ∩ {q | q.2 < ℓ s q.1}) := by
      ext q
      by_cases h : q.1 ∈ N
      · simp [tim, h, pos_iff_ne_zero.2 h0]
      · simp only [tim, h, ite_false, mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and, false_or]
        rw [← not_le, le_invR_iff (hc _ h), not_le]; rfl
    rw [e]; exact hN'.union (hN'.compl.inter hs)

theorem measurableSet_hits (γ : ℝ) : MeasurableSet {y : (Lst × ℝ≥0) × ℝ | ∃ n, y ∈ hit γ n} := by
  have e : {y : (Lst × ℝ≥0) × ℝ | ∃ n, y ∈ hit γ n} = ⋃ n, hit γ n := by ext; simp
  rw [e]; exact .iUnion fun n => measurableSet_hit γ n

namespace Std

variable {r' : Ω → Lst} {N : Set Ω} (H : Std γ P F Z ℓ r r' N)
include H

omit [IsProbabilityMeasure P] in
theorem measurable_tim : Measurable (tim ℓ N) := measurable_tim' H.meas H.adapted H.clock

omit [IsProbabilityMeasure P] in
theorem measurable_clk : Measurable (clk ℓ N) := by
  let ℓ' : ℝ≥0 → Ω → ℝ≥0 := fun t ω => if ω ∈ N then 0 else ℓ t ω
  have h1 : ∀ ω, Continuous fun t => ℓ' t ω := fun ω => by
    by_cases h : ω ∈ N
    · simp only [ℓ', h, ite_true]; exact continuous_const
    · simp only [ℓ', h, ite_false]; exact (H.clock ω h).cont
  have h2 : ∀ t, Measurable (ℓ' t) := fun t => Measurable.ite H.meas measurable_const (H.adapted t)
  exact (measurable_uncurry_of_continuous_of_measurable (u := ℓ') h1 h2).comp measurable_swap

omit [IsProbabilityMeasure P] in
theorem measurable_toT : Measurable (toT ℓ N) := (measurable_fst.fst.prodMk (H.measurable_tim.comp measurable_fst)).prodMk measurable_snd

omit [IsProbabilityMeasure P] in
theorem measurable_toS : Measurable (toS ℓ N r') :=
  ((H.list.comp measurable_fst.fst).prodMk (H.measurable_clk.comp measurable_fst)).prodMk measurable_snd

omit [IsProbabilityMeasure P] in
theorem ae_not : ∀ᵐ x ∂P.prod leb, x.1 ∉ N := Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 H.null)

omit [IsProbabilityMeasure P] in
theorem recPot_eq : recPot P ℓ = (P.prod leb).map fun x => (x.1, tim ℓ N x) := by
  refine Measure.map_congr ?_
  filter_upwards [H.ae_not] with x hx
  simp [tim, hx]

/-- `𝔘 ⊗ du` is the image of `P ⊗ dv ⊗ du`. -/
theorem map_toT : ((P.prod leb).prod uni).map (toT ℓ N) = (recPot P ℓ).prod uni := by
  have h := Measure.map_prod_map (P.prod leb) uni (measurable_fst.prodMk H.measurable_tim) measurable_id
  rw [Measure.map_id, ← H.recPot_eq] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
/-- The label comes back. -/
theorem toS_toT {x : (Ω × ℝ≥0) × ℝ} (hx : x.1.1 ∉ N) : toS ℓ N r' (toT ℓ N x) = ((r' x.1.1, x.1.2), x.2) := by
  simp only [toS, toT, clk, tim, hx, ite_false]
  exact Prod.ext (Prod.ext rfl (clock_invR (H.clock _ hx) _)) rfl

theorem ae_good : ∀ᵐ x ∂P.prod leb, x.1 ∉ N ∧ (∀ m, lab (r x.1) m ≠ x.2) ∧ 0 < (tot γ .right (r x.1) x.2).toReal := by
  have h1 : ∀ m, ∀ᵐ x ∂P.prod leb, lab (r' x.1) m ≠ x.2 := fun m => by
    have hS : MeasurableSet {x : Ω × ℝ≥0 | lab (r' x.1) m = x.2} :=
      measurableSet_eq_fun ((measurable_lab m).comp (H.list.comp measurable_fst)) measurable_snd.coe_nnreal_real
    refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null (μ := P) (ν := leb) hS).2 (.of_forall fun ω => ?_))
    refine measure_mono_null (fun t ht => ?_) (Pf.S02_B3.leb_singleton (lab (r' ω) m).toNNReal)
    have h : lab (r' ω) m = t := ht
    simp [h]
  filter_upwards [H.ae_not, ae_all_iff.2 h1, H.pos] with x hx h2 h3
  refine ⟨hx, H.eq _ hx ▸ h2, ?_⟩
  rw [tot_toReal (H.lists _ hx) x.2 .right]; exact h3

/-- Almost surely the tag lies in a bead. -/
theorem ae_hits : ∀ᵐ x ∂(P.prod leb).prod uni, x.1.1 ∉ N ∧ ∃ n, ((r' x.1.1, x.1.2), x.2) ∈ hit γ n := by
  have hm : Measurable fun x : (Ω × ℝ≥0) × ℝ => ((r' x.1.1, x.1.2), x.2) := ((H.list.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hS : MeasurableSet {x : (Ω × ℝ≥0) × ℝ | x.1.1 ∉ N ∧ ∃ n, ((r' x.1.1, x.1.2), x.2) ∈ hit γ n} :=
    (measurable_fst.fst H.meas).compl.inter (hm (measurableSet_hits γ))
  refine (Measure.measure_prod_null hS.compl).2 ?_
  filter_upwards [H.ae_good] with x hx
  have L := H.lists _ hx.1
  have h := ae_hit (lab_inj L) hx.2.1 (tot_ne_top L x.2 .right) hx.2.2
  refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h)
  intro h'
  exact hu ⟨hx.1, H.eq _ hx.1 ▸ h'⟩

/-- The same after the passage to the times. -/
theorem ae_tag : ∀ᵐ q ∂(recPot P ℓ).prod uni, q.1.1 ∉ N ∧ q.1.2 = invR (path ℓ q.1.1) (clk ℓ N q.1) ∧ ∃ n, toS ℓ N r' q ∈ hit γ n := by
  have m1 : Measurable fun q : (Ω × ℝ≥0) × ℝ => tim ℓ N (q.1.1, clk ℓ N q.1) :=
    H.measurable_tim.comp (measurable_fst.fst.prodMk (H.measurable_clk.comp measurable_fst))
  have hS : MeasurableSet {q : (Ω × ℝ≥0) × ℝ | q.1.1 ∉ N ∧ q.1.2 = tim ℓ N (q.1.1, clk ℓ N q.1) ∧ ∃ n, toS ℓ N r' q ∈ hit γ n} :=
    (measurable_fst.fst H.meas).compl.inter ((measurableSet_eq_fun measurable_fst.snd m1).inter (H.measurable_toS (measurableSet_hits γ)))
  have h : ∀ᵐ q ∂(recPot P ℓ).prod uni, q.1.1 ∉ N ∧ q.1.2 = tim ℓ N (q.1.1, clk ℓ N q.1) ∧ ∃ n, toS ℓ N r' q ∈ hit γ n := by
    rw [← H.map_toT, ae_map_iff H.measurable_toT.aemeasurable hS]
    filter_upwards [H.ae_hits] with x hx
    have e : toS ℓ N r' (toT ℓ N x) = ((r' x.1.1, x.1.2), x.2) := H.toS_toT hx.1
    have e2 : clk ℓ N (toT ℓ N x).1 = x.1.2 := congrArg (fun y : (Lst × ℝ≥0) × ℝ => y.1.2) e
    refine ⟨hx.1, ?_, by rw [e]; exact hx.2⟩
    rw [e2]; rfl
  filter_upwards [h] with q hq
  refine ⟨hq.1, ?_, hq.2.2⟩
  have h2 := hq.2.1
  simpa only [tim, hq.1, ite_false] using h2

end Std

end MoT.S24N6C
