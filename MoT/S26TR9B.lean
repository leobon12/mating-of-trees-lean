import MoT.Sk26Exp
import MoT.S24N6DB
import MoT.Pf.S02_Gap

/-!
# 26.Tr9, part B: the experiments

* `tag_facts`: the tagged interval on one path.
* `expLaw_prod`: the law of the experiment is a product; `expLaw_ae`: what is almost sure for the sample is almost sure for the experiment.
* `Same`, `expLaw_congr`, `tagOpen_congr`, ...: only the paths count, so that a good version of the process may be taken.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Lev MoT.Sk24 MoT.Sk26
open MoT.S24N6D (recPot_fst tagLaw_ac good_time)

/-! ## One path -/

/-- The interval of a label of a gap, closed before the record time `T`: it is a gap, both coordinates are at most `0` at its beginning, and at its end
at least what they are at `T`. -/
theorem tag_facts {z : ℝ≥0 → ℝ × ℝ} (h0 : z 0 = 0) {l : ℝ≥0 → ℝ≥0} (hc : IsClock (simMin z) l) {s T : ℝ≥0} (hs : s ∈ gapLabels l)
    (hT : T ∈ simMin z) (hle : invR l s ≤ T) :
    IsGap (simMin z) (invL l s) (invR l s) ∧ ((z (invL l s)).1 ≤ 0 ∧ (z (invL l s)).2 ≤ 0) ∧
      (z T).1 ≤ (z (invR l s)).1 ∧ (z T).2 ≤ (z (invR l s)).2 := by
  have hz : (0 : ℝ≥0) ∈ simMin z := fun s hs => by rw [nonpos_iff_eq_zero.1 hs]; exact ⟨le_rfl, le_rfl⟩
  have hg : IsGap (simMin z) (invL l s) (invR l s) :=
    (Pf.S02_Gap.isGap_iff hc hz _ _).2 (by rw [S32L6C.clock_inv hc]; exact ⟨hs, rfl, rfl⟩)
  have h1 := hg.left 0 zero_le
  rw [h0] at h1
  exact ⟨hg, h1, hT _ hle⟩

/-! ## The law of the experiment -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ ℓ' : ℝ≥0 → Ω → ℝ≥0} {Z Z' : ℝ≥0 → Ω → ℝ × ℝ}

theorem expLaw_ac (R : ℝ) : expLaw P ℓ Z R ≪ tagExp P ℓ Z := cond_absolutelyContinuous

theorem expLaw_prod [SFinite (tagLaw P ℓ Z)] (R : ℝ) :
    expLaw P ℓ Z R = (cond (tagLaw P ℓ Z) (longSide Z R)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  have e : {q : Exper Ω | R < bankY Z q.1} = longSide Z R ×ˢ univ := by ext q; simp [longSide]
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by simp
  rw [expLaw, tagExp, e, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, h1, mul_one, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.prod_smul_left]

/-- Events of the prefix. -/
theorem expLaw_fst [SFinite (tagLaw P ℓ Z)] (R : ℝ) (A : Set (Ω × ℝ≥0)) :
    expLaw P ℓ Z R {q | q.1 ∈ A} = cond (tagLaw P ℓ Z) (longSide Z R) A := by
  have e : {q : Exper Ω | q.1 ∈ A} = A ×ˢ univ := by ext q; simp
  rw [expLaw_prod, e, Measure.prod_prod]
  simp

theorem expLaw_map_fst [SFinite (tagLaw P ℓ Z)] (R : ℝ) : (expLaw P ℓ Z R).map Prod.fst = cond (tagLaw P ℓ Z) (longSide Z R) := by
  rw [expLaw_prod, Measure.map_fst_prod]
  simp

theorem tagExp_recPot {p : Ω × ℝ≥0 → Prop} (h : ∀ᵐ q ∂recPot P ℓ, p q) : ∀ᵐ q ∂tagExp P ℓ Z, p q.1 :=
  Measure.quasiMeasurePreserving_fst.ae (tagLaw_ac.ae_le h)

/-- What is almost sure for the sample is almost sure for the experiment. -/
theorem expLaw_ae (hℓ : IsLocalTime 𝓕 F X β ℓ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) (R : ℝ) : ∀ᵐ q ∂expLaw P ℓ Z R, p q.1.1 :=
  (expLaw_ac R).ae_le (tagExp_recPot (recPot_fst hℓ h))

/-- The record time is in the closed set. -/
theorem time_mem (hℓ : IsLocalTime 𝓕 F X β ℓ P) : ∀ᵐ q ∂tagExp P ℓ Z, q.1.2 ∈ F q.1.1 := by
  refine tagExp_recPot (p := fun q => q.2 ∈ F q.1) ?_
  filter_upwards [good_time hℓ, recPot_fst hℓ hℓ.clock] with q h1 h2
  exact h1.1 ▸ S32LM.invR_mem h2 _

/-! ## Only the paths count -/

/-- The clock and the process have the same paths in both versions, at the sample `x`. -/
def Same (ℓ ℓ' : ℝ≥0 → Ω → ℝ≥0) (Z Z' : ℝ≥0 → Ω → ℝ × ℝ) (x : Ω) : Prop := path ℓ x = path ℓ' x ∧ path Z x = path Z' x

omit mΩ in
theorem bankY_congr {q : Ω × ℝ≥0} (h : path Z q.1 = path Z' q.1) : bankY Z q = bankY Z' q := by
  show -(path Z q.1 q.2).2 = -(path Z' q.1 q.2).2
  rw [h]

omit mΩ in
theorem bankX_congr {q : Ω × ℝ≥0} (h : path Z q.1 = path Z' q.1) : bankX Z q = bankX Z' q := by
  show -(path Z q.1 q.2).1 = -(path Z' q.1 q.2).1
  rw [h]

omit mΩ in
theorem tagLab_congr {q : Exper Ω} (h : Same ℓ ℓ' Z Z' q.1.1) : tagLab ℓ Z q = tagLab ℓ' Z' q := by
  show sInf {s | q.2 * -(path Z q.1.1 q.1.2).2 ≤ -(path Z q.1.1 (invR (path ℓ q.1.1) s)).2} =
    sInf {s | q.2 * -(path Z' q.1.1 q.1.2).2 ≤ -(path Z' q.1.1 (invR (path ℓ' q.1.1) s)).2}
  rw [h.1, h.2]

omit mΩ in
theorem tagOpen_congr {q : Exper Ω} (h : Same ℓ ℓ' Z Z' q.1.1) : tagOpen ℓ Z q = tagOpen ℓ' Z' q := by
  rw [tagOpen, tagOpen, tagLab_congr h, h.1]

omit mΩ in
theorem tagClose_congr {q : Exper Ω} (h : Same ℓ ℓ' Z Z' q.1.1) : tagClose ℓ Z q = tagClose ℓ' Z' q := by
  rw [tagClose, tagClose, tagLab_congr h, h.1]

omit mΩ in
theorem tagY_congr {q : Exper Ω} (h : Same ℓ ℓ' Z Z' q.1.1) : tagY ℓ Z q = tagY ℓ' Z' q := by
  rw [tagY, tagY, tagOpen_congr h, tagClose_congr h]
  show (path Z q.1.1 _).2 - (path Z q.1.1 _).2 = (path Z' q.1.1 _).2 - (path Z' q.1.1 _).2
  rw [h.2]

omit mΩ in
theorem expPath_congr {q : Exper Ω} (h : path Z q.1.1 = path Z' q.1.1) (R : ℝ≥0) : expPath Z R q = expPath Z' R q := by
  funext u
  show (R : ℝ)⁻¹ • (path Z q.1.1 _ - path Z q.1.1 _).swap = (R : ℝ)⁻¹ • (path Z' q.1.1 _ - path Z' q.1.1 _).swap
  rw [h]

theorem recPot_congr (h : ∀ᵐ x ∂P, path ℓ x = path ℓ' x) : recPot P ℓ = recPot P ℓ' := by
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  rw [hq]

/-- The law of the experiment is the same for both versions. -/
theorem expLaw_congr (hℓ : IsLocalTime 𝓕 F X β ℓ P) (h : ∀ᵐ x ∂P, Same ℓ ℓ' Z Z' x) (R : ℝ) : expLaw P ℓ' Z' R = expLaw P ℓ Z R := by
  have h1 : recPot P ℓ' = recPot P ℓ := (recPot_congr (h.mono fun _ h => h.1)).symm
  have h2 := recPot_fst hℓ (h.mono fun _ h => h.2)
  have h3 : tagLaw P ℓ' Z' = tagLaw P ℓ Z := by
    unfold tagLaw
    rw [h1, withDensity_congr_ae (g := fun q => tilt 0 (Z q.2 q.1))]
    filter_upwards [h2] with q hq
    show tilt 0 (path Z' q.1 q.2) = tilt 0 (path Z q.1 q.2)
    rw [hq]
  have h4 : tagExp P ℓ' Z' = tagExp P ℓ Z := by rw [tagExp, tagExp, h3]
  have h5 : ({q | R < bankY Z' q.1} : Set (Exper Ω)) =ᵐ[tagExp P ℓ Z] {q | R < bankY Z q.1} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [tagExp_recPot h2] with q hq
    show R < bankY Z' q.1 ↔ R < bankY Z q.1
    rw [bankY_congr hq]
  rw [expLaw, expLaw, h4, ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr h5, Measure.restrict_congr_set h5]

end MoT.S26TR9
