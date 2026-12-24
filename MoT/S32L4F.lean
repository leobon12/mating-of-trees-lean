import MoT.S32L4C

/-!
# 32.L4, part F: the occupation of the running supremum

At an independent exponential time `t` of rate `q` the pair (level `a = S_t`, path up to the level) has the "law"
`λ da E[e^{-qτ_a}; ·]`. Both sides are finite measures on (level, `ω`); they agree on the sets `(b,∞) × A`, where `A` is in the past of a
time `s` at which the level `b` is not yet reached. These sets are stable under intersection, and (level, path up to the level) is
measurable for the σ-algebra which they generate. So no cutting of the levels and no continuity is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {q l : ℝ}

/-- `∫_b^∞ λ e^{-λ(a-c)} da = e^{-λ(b-c)}`. -/
theorem lintegral_level (hl : 0 < l) (b c : ℝ) :
    ∫⁻ a in Ioi b, ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((a - c) * l))) = ENNReal.ofReal (Real.exp (-((b - c) * l))) := by
  have h1 : ∀ a : ℝ, ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((a - c) * l))) =
      ENNReal.ofReal (l * Real.exp (c * l) * Real.exp (-l * a)) := fun a => by
    rw [← ENNReal.ofReal_mul hl.le, mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp only [h1]
  have hi : IntegrableOn (fun x : ℝ => l * Real.exp (c * l) * Real.exp (-l * x)) (Ioi b) :=
    (integrableOn_exp_mul_Ioi (by linarith : -l < 0) b).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith) b]
  congr 1
  rw [show -((b - c) * l) = c * l + -l * b by ring, Real.exp_add]
  field_simp

/-- The events: level above `b`, and an event of the past of a time `s` at which `b` is not reached. -/
def Ev (𝓕 : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) : Set (Set (ℝ × Ω)) :=
  {B | ∃ (b : ℝ) (s : ℝ≥0) (A : Set Ω), 0 ≤ b ∧ MeasurableSet[𝓕 s] A ∧ (∀ ω ∈ A, supOn (path Y ω) s < b) ∧ B = Ioi b ×ˢ A}

theorem isPiSystem_Ev : IsPiSystem (Ev 𝓕 Y) := by
  rintro _ ⟨b, s, A, hb, hA, h, rfl⟩ _ ⟨b', s', A', hb', hA', h', rfl⟩ -
  refine ⟨max b b', max s s', A ∩ A', hb.trans (le_max_left _ _),
    (𝓕.mono (le_max_left s s') _ hA).inter (𝓕.mono (le_max_right s s') _ hA'), fun ω hω => ?_, ?_⟩
  · rcases le_total s s' with hs | hs
    · rw [max_eq_right hs]; exact (h' ω hω.2).trans_le (le_max_right _ _)
    · rw [max_eq_left hs]; exact (h ω hω.1).trans_le (le_max_left _ _)
  · rw [prod_inter_prod, Ioi_inter_Ioi]

theorem Ev_le : MeasurableSpace.generateFrom (Ev 𝓕 Y) ≤ (inferInstance : MeasurableSpace (ℝ × Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨b, s, A, -, hA, -, rfl⟩
  exact measurableSet_Ioi.prod (𝓕.le s A hA)

theorem adapted_supOn (hc : ∀ ω, IsCadlag (path Y ω)) (ha : ∀ t, Measurable[𝓕 t] (Y t)) (s : ℝ≥0) :
    Measurable[𝓕 s] fun ω => supOn (path Y ω) s := by
  simp only [supOn_eq (hc _)]
  exact @Measurable.iSup ℝ Ω _ _ _ (𝓕 s) _ _ _ _ _ _ fun r : Q01 =>
    (ha (s * (r : ℚ≥0))).mono (𝓕.mono (mul_le_of_le_one_right zero_le r.2)) le_rfl

theorem aux_Ioi {β : Type*} [MeasurableSpace β] {f : β → ℝ} (hf : ∀ c, MeasurableSet (f ⁻¹' Ioi c)) : Measurable f :=
  measurable_of_Ioi hf

theorem aux_sub {β : Type*} [MeasurableSpace β] {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x - g x := hf.sub hg

theorem aux_ite {β : Type*} [MeasurableSpace β] {p : β → Prop} {f : β → ℝ} (hp : MeasurableSet {x | p x}) (hf : Measurable f) :
    Measurable fun x => if p x then f x else 0 := Measurable.ite hp hf measurable_const

/-- The level is measurable for the generated σ-algebra. -/
theorem meas_level (hg : ∀ ω, Good (path Y ω)) : Measurable[MeasurableSpace.generateFrom (Ev 𝓕 Y)] fun r : ℝ × Ω => max r.1 0 := by
  refine @aux_Ioi _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ fun c => ?_
  rcases lt_or_ge c 0 with hc | hc
  · have : (fun r : ℝ × Ω => max r.1 0) ⁻¹' Ioi c = univ := eq_univ_of_forall fun r => hc.trans_le (le_max_right _ _)
    rw [this]
    exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y))
  · have : (fun r : ℝ × Ω => max r.1 0) ⁻¹' Ioi c = ⋃ n : ℕ, Ioi (c + 1 / ((n : ℝ) + 1)) ×ˢ (univ : Set Ω) := by
      ext ⟨a, ω⟩
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_prod, mem_univ, and_true, lt_max_iff, not_lt.2 hc, or_false]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [this]
    refine @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ fun n => ?_
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine MeasurableSpace.measurableSet_generateFrom ⟨_, 0, univ, by linarith, @MeasurableSet.univ _ (𝓕 0), fun ω _ => ?_, rfl⟩
    refine (supOn_le fun u hu => ?_).trans_lt (show (0 : ℝ) < _ by linarith)
    rw [le_antisymm hu zero_le, (hg ω).zero]

/-- An event of the past of `s`, while the level is not reached. -/
theorem meas_before (hg : ∀ ω, Good (path Y ω)) (ha : ∀ t, Measurable[𝓕 t] (Y t)) (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    MeasurableSet[MeasurableSpace.generateFrom (Ev 𝓕 Y)] {r : ℝ × Ω | supOn (path Y r.2) s < r.1 ∧ r.2 ∈ A} := by
  have : {r : ℝ × Ω | supOn (path Y r.2) s < r.1 ∧ r.2 ∈ A} =
      ⋃ c : ℚ≥0, Ioi ((c : ℝ≥0) : ℝ) ×ˢ ({ω | supOn (path Y ω) s < ((c : ℝ≥0) : ℝ)} ∩ A) := by
    ext ⟨a, ω⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ supOn (path Y ω) s := by
        have := le_supOn (hg ω).cad (u := 0) (s := s) zero_le
        rwa [(hg ω).zero] at this
      obtain ⟨c, hc1, hc2⟩ := exists_nnrat_btwn (a := ⟨supOn (path Y ω) s, h0⟩) (b := ⟨a, h0.trans h1.le⟩) h1
      exact ⟨c, hc2, hc1, h2⟩
    · rintro ⟨c, h1, h2, h3⟩
      exact ⟨h2.trans h1, h3⟩
  rw [this]
  refine @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ fun c => ?_
  refine MeasurableSpace.measurableSet_generateFrom ⟨_, s, _, NNReal.coe_nonneg _, ?_, fun ω hω => hω.1, rfl⟩
  exact @MeasurableSet.inter _ (𝓕 s) _ _ (adapted_supOn (fun ω => (hg ω).cad) ha s measurableSet_Iio) hA

/-- The path up to the level is measurable for the generated σ-algebra. -/
theorem meas_cut_Ev (hg : ∀ ω, Good (path Y ω)) (ha : ∀ t, Measurable[𝓕 t] (Y t)) :
    Measurable[MeasurableSpace.generateFrom (Ev 𝓕 Y)] fun r : ℝ × Ω => cut (path Y r.2) r.1 := by
  refine @measurable_pi_iff _ _ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ |>.2 fun s => ?_
  have hS : MeasurableSet[MeasurableSpace.generateFrom (Ev 𝓕 Y)] {r : ℝ × Ω | supOn (path Y r.2) s < r.1} := by
    have := meas_before (𝓕 := 𝓕) hg ha s (@MeasurableSet.univ _ (𝓕 s))
    simpa only [mem_univ, and_true] using this
  have hv : Measurable[MeasurableSpace.generateFrom (Ev 𝓕 Y)] fun r : ℝ × Ω => if supOn (path Y r.2) s < r.1 then Y s r.2 else 0 := by
    intro B hB
    have : (fun r : ℝ × Ω => if supOn (path Y r.2) s < r.1 then Y s r.2 else 0) ⁻¹' B =
        {r : ℝ × Ω | supOn (path Y r.2) s < r.1 ∧ r.2 ∈ Y s ⁻¹' B} ∪ ({r : ℝ × Ω | supOn (path Y r.2) s < r.1}ᶜ ∩ {_r | (0 : ℝ) ∈ B}) := by
      ext r
      by_cases h : supOn (path Y r.2) s < r.1 <;> simp [h]
    rw [this]
    exact @MeasurableSet.union _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ (meas_before hg ha s (ha s hB))
      (@MeasurableSet.inter _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ hS.compl
        (@MeasurableSet.const _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _))
  have he : (fun r : ℝ × Ω => cut (path Y r.2) r.1 s) =
      fun r => if supOn (path Y r.2) s < r.1 then max r.1 0 - (if supOn (path Y r.2) s < r.1 then Y s r.2 else 0) else 0 := by
    funext r
    by_cases h : supOn (path Y r.2) s < r.1
    · have h0 : 0 ≤ supOn (path Y r.2) s := by
        have := le_supOn (hg r.2).cad (u := 0) (s := s) zero_le
        rwa [(hg r.2).zero] at this
      simp only [cut, h, ite_true, max_eq_left (h0.trans h.le)]
      rfl
    · simp only [cut, h, ite_false]
  rw [he]
  have hd : Measurable[MeasurableSpace.generateFrom (Ev 𝓕 Y)] fun r : ℝ × Ω =>
      max r.1 0 - (if supOn (path Y r.2) s < r.1 then Y s r.2 else 0) :=
    @aux_sub _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ (meas_level hg) hv
  exact @aux_ite _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ hS hd

end MoT.S32L4
