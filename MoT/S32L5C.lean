import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevLadderDef

/-!
# 32.L5, part C: the path until it first hits zero is a.e. measurable

The first time `≤ 0` of a cadlag process is a.e. measurable, by Lusin's theorem on projections.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev

/-- The value at `t` of a cadlag path, read from its values at the dyadic times. -/
def readAt (q : (ℕ × ℕ → ℝ) × ℝ≥0) : ℝ := limsup (fun n : ℕ => q.1 (n, ⌈q.2 * 2 ^ n⌉₊)) atTop

theorem measurable_readAt : Measurable readAt := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun p : (ℕ × ℕ → ℝ) × ℕ => p.1 (n, p.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (n, k)
  exact h1.comp (measurable_fst.prodMk (measurable_snd.mul_const _).nat_ceil)

theorem readAt_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    readAt (fun p => x ((p.2 : ℝ≥0) / 2 ^ p.1), t) = x t := by
  have hge : ∀ n : ℕ, t ≤ (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n := fun n => (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
  have hle : ∀ n : ℕ, (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n ≤ t + (1 / 2) ^ n := fun n => by
    rw [div_le_iff₀ (by positivity), add_mul, ← mul_pow]
    norm_num
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h0 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
  have hlim : Tendsto (fun n : ℕ => (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n) atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hge hle, .of_forall hge⟩
  exact (((continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous t)).tendsto).comp hlim).limsup_eq

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

theorem aemeasurable_hit (hX : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) :
    AEMeasurable (fun ω => sInf {t | X t ω ≤ 0}) P := by
  let Z : Ω → ℕ × ℕ → ℝ := fun ω p => X ((p.2 : ℝ≥0) / 2 ^ p.1) ω
  have hZ : AEMeasurable Z P := (measurable_pi_iff.2 fun p => hX _).aemeasurable
  have hR : ∀ᵐ ω ∂P, ∀ t, readAt (Z ω, t) = X t ω := by
    filter_upwards [hc] with ω h t using readAt_eq h t
  have hE : ∀ S : Set ℝ≥0, MeasurableSet S → NullMeasurableSet {ω | ∃ t, t ∈ S ∧ X t ω ≤ 0} P := fun S hS => by
    have hm : MeasurableSet {q : (ℕ × ℕ → ℝ) × ℝ≥0 | q.2 ∈ S ∧ readAt q ≤ 0} :=
      (measurable_snd hS).inter (measurableSet_le measurable_readAt measurable_const)
    refine (InteractingSLE.nullMeasurableSet_preimage_setOf_exists hZ hm).congr ?_
    filter_upwards [hR] with ω h
    refine propext (exists_congr fun t => ?_)
    show (t ∈ S ∧ readAt (Z ω, t) ≤ 0) ↔ _
    rw [h t]
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Iio (α := ℝ≥0) (δ := NullMeasurableSpace Ω P) fun s => ?_
  show NullMeasurableSet {ω | sInf {t | X t ω ≤ 0} < s} P
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have e : {ω | sInf {t | X t ω ≤ 0} < s} = {ω | ∃ t, t ∈ Iio s ∧ X t ω ≤ 0} ∪ {ω | ∃ t, t ∈ univ ∧ X t ω ≤ 0}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_univ, true_and, mem_Iio]
    constructor
    · intro h
      by_cases hne : ∃ t, X t ω ≤ 0
      · obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt hne h
        exact Or.inl ⟨t, hts, ht⟩
      · exact Or.inr hne
    · rintro (⟨t, hts, ht⟩ | h)
      · exact (csInf_le (OrderBot.bddBelow {t | X t ω ≤ 0}) ht).trans_lt hts
      · have : {t | X t ω ≤ 0} = ∅ := eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩
        rw [this, NNReal.sInf_empty]
        exact pos_iff_ne_zero.2 hs
  rw [e]
  exact (hE _ measurableSet_Iio).union (hE _ .univ).compl

theorem aemeasurable_untilZero (hX : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) :
    AEMeasurable (fun ω => untilZero fun t => X t ω) P := by
  have h := aemeasurable_hit hX hc
  refine ⟨fun ω s => if s < h.mk _ ω then X s ω else 0,
    measurable_pi_iff.2 fun s => Measurable.ite (measurableSet_lt measurable_const h.measurable_mk) (hX s) measurable_const, ?_⟩
  filter_upwards [h.ae_eq_mk] with ω hω
  funext s
  simp only [untilZero, hω]

end MoT.S32L5
