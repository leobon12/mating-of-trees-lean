import MoT.POIAF
import MoT.LevLadderDef
import MoT.S32L6CDef

/-!
# 32.L6c, part F: the concatenation is a measurable function of the coded point measure
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.POIA

section Integ
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {B : ℕ → Set S} (hB : ∀ i, MeasurableSet (B i))

/-- The integral of `u` against `n`, cut along the sets `B i`: measurable in `n`, and correct if all `n (B i)` are finite. -/
def integ (n : Measure S) (u : S → ℝ≥0∞) : ℝ≥0∞ := ∑' i, n (B i) * ∫⁻ x, u x ∂nrm (B i) (hB i) n

theorem measurable_integ {N : X → Measure S} (hN : Measurable N) {F : X × S → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x => integ hB (N x) fun s => F (x, s) := by
  refine Measurable.tsum fun i => ((Measure.measurable_coe (hB i)).comp hN).mul ?_
  have h := Measurable.lintegral_kernel_prod_right' (κ := (nrm (B i) (hB i)).comap N hN) hF
  exact h

theorem integ_eq (hd : Pairwise (Function.onFun Disjoint B)) (hU : ⋃ i, B i = univ) {n : Measure S} (hn : ∀ i, n (B i) ≠ ⊤)
    (u : S → ℝ≥0∞) : integ hB n u = ∫⁻ x, u x ∂n := by
  simp only [integ, lintegral_nrm (hB _) (hn _)]
  rw [← lintegral_iUnion hB hd, hU, Measure.restrict_univ]

end Integ

variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The coded points: label, `a`, `d`, code of `V`, final mark, marks. -/
abbrev Pt (𝓓 : Type*) : Type _ := ℝ≥0 × ℝ × ℝ × (ℕ → ℝ) × 𝓓 × (ℕ → 𝓓)

/-- The code of a labelled record. -/
def enc (x : ℝ≥0 × Rec 𝓓) : Pt 𝓓 := (x.1, x.2.1, x.2.2.1, code x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

theorem measurable_enc : Measurable (enc : ℝ≥0 × Rec 𝓓 → Pt 𝓓) := by
  have := measurable_code
  unfold enc
  fun_prop

section Psi
variable {B : ℕ → Set (Pt 𝓓)} (hB : ∀ i, MeasurableSet (B i))

/-- The starting time of the excursion `v`. -/
def startC (n : Measure (Pt 𝓓)) (v : ℝ≥0) : ℝ≥0 :=
  (integ hB n fun s => if s.1 < v then (lifeC s.2.2.2.1 : ℝ≥0∞) else 0).toNNReal

theorem measurable_startC : Measurable fun x : Measure (Pt 𝓓) × ℝ≥0 => startC hB x.1 x.2 := by
  refine ENNReal.measurable_toNNReal.comp ?_
  refine measurable_integ hB measurable_fst (F := fun z : (Measure (Pt 𝓓) × ℝ≥0) × Pt 𝓓 =>
    if z.2.1 < z.1.2 then (lifeC z.2.2.2.2.1 : ℝ≥0∞) else 0) ?_
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  exact measurable_coe_nnreal_ennreal.comp (measurable_lifeC.comp (by fun_prop))

/-- The final jump of a record, in the concatenation. -/
def last (n : Measure (Pt 𝓓)) (s : Pt 𝓓) : ℝ≥0 × ℝ × 𝓓 × Bool :=
  (startC hB n s.1 + lifeC s.2.2.2.1, s.2.1 + s.2.2.1, s.2.2.2.2.1, true)

/-- The jump number `k` of a record, in the concatenation. -/
def inner (k : ℕ) (n : Measure (Pt 𝓓)) (s : Pt 𝓓) : ℝ≥0 × ℝ × 𝓓 × Bool :=
  (startC hB n s.1 + (lifeC s.2.2.2.1 - timeC k s.2.2.2.1), (sizeC k s.2.2.2.1).toReal, s.2.2.2.2.2 k, false)

theorem measurable_last : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => last hB x.1 x.2 := by
  have h1 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => startC hB x.1 x.2.1 :=
    (measurable_startC hB).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => lifeC x.2.2.2.2.1 := measurable_lifeC.comp (by fun_prop)
  unfold last
  fun_prop

theorem measurable_inner (k : ℕ) : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => inner hB k x.1 x.2 := by
  have h1 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => startC hB x.1 x.2.1 :=
    (measurable_startC hB).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => lifeC x.2.2.2.2.1 := measurable_lifeC.comp (by fun_prop)
  have h3 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => timeC k x.2.2.2.2.1 := (measurable_timeC k).comp (by fun_prop)
  have h4 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => (sizeC k x.2.2.2.2.1).toReal :=
    ((measurable_sizeC k).comp (by fun_prop)).ennreal_toReal
  have h5 : Measurable fun x : Measure (Pt 𝓓) × Pt 𝓓 => x.2.2.2.2.2.2 k := by fun_prop
  exact (h1.add (h2.sub h3)).prodMk (h4.prodMk (h5.prodMk measurable_const))

/-- The records whose path has a jump number `k`. -/
def ranked (k : ℕ) : Set (Pt 𝓓) := {s | HasRank k s.2.2.2.1}

theorem measurableSet_ranked (k : ℕ) : MeasurableSet (ranked k : Set (Pt 𝓓)) :=
  (show Measurable fun s : Pt 𝓓 => s.2.2.2.1 by fun_prop) (measurableSet_hasRank k)

/-- **The concatenation as a function of the coded point measure.** -/
def psi (n : Measure (Pt 𝓓)) : Measure (ℝ≥0 × ℝ × 𝓓 × Bool) :=
  Measure.sum (fun i => n (B i) • (nrm (B i) (hB i) n).map (last hB n)) +
  Measure.sum fun k => Measure.sum fun i => n (B i) • ((nrm (B i) (hB i) n).restrict (ranked k)).map (inner hB k n)

theorem psi_apply (n : Measure (Pt 𝓓)) {A : Set (ℝ≥0 × ℝ × 𝓓 × Bool)} (hA : MeasurableSet A) : psi hB n A =
    integ hB n (fun s => A.indicator 1 (last hB n s)) +
      ∑' k, integ hB n fun s => if s ∈ ranked k then A.indicator 1 (inner hB k n s) else 0 := by
  have m1 : Measurable (last hB n) := (measurable_last hB).comp measurable_prodMk_left
  have m2 : ∀ k, Measurable (inner hB k n) := fun k => (measurable_inner hB k).comp measurable_prodMk_left
  simp only [psi, Measure.add_apply, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul, integ]
  congr 1
  · refine tsum_congr fun i => ?_
    rw [Measure.map_apply m1 hA, ← lintegral_indicator_one (m1 hA)]
    rfl
  · refine tsum_congr fun k => tsum_congr fun i => ?_
    rw [Measure.map_apply (m2 k) hA, Measure.restrict_apply (m2 k hA), ← lintegral_indicator_one ((m2 k hA).inter (measurableSet_ranked k))]
    congr 1
    refine lintegral_congr fun s => ?_
    by_cases h1 : s ∈ ranked k <;> by_cases h2 : inner hB k n s ∈ A <;> simp [indicator, h1, h2]

theorem measurable_psi : Measurable (psi hB) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [psi_apply hB _ hA]
  have h1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)) := measurable_one.indicator hA
  refine Measurable.add ?_ (Measurable.tsum fun k => ?_)
  · exact measurable_integ hB measurable_id (F := fun x : Measure (Pt 𝓓) × Pt 𝓓 => A.indicator 1 (last hB x.1 x.2))
      (h1.comp (measurable_last hB))
  · exact measurable_integ hB measurable_id
      (F := fun x : Measure (Pt 𝓓) × Pt 𝓓 => if x.2 ∈ ranked k then A.indicator 1 (inner hB k x.1 x.2) else 0)
      (Measurable.ite (measurable_snd (measurableSet_ranked k)) (h1.comp (measurable_inner hB k)) measurable_const)

theorem lintegral_enc {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓} {u : Pt 𝓓 → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ s, u s ∂(markMeasure J r).map enc = ∑' v : J, u (enc (v.1, r v)) := by
  rw [lintegral_map hu measurable_enc, markMeasure, lintegral_sum_measure]
  exact tsum_congr fun v => lintegral_dirac' _ (hu.comp measurable_enc)

end Psi

end MoT.S32L6C
