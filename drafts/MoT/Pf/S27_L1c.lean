import MoT.ForBase
import MoT.Pf.S27_L1a
import MoT.Pf.S27_L1b

/-!
The perimeter of a half plane field, the enlargement of a disk to a given perimeter and the attachment
of the disks to the jumps are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For

theorem cut_mono (x : ℝ) : Monotone fun n => cut n x := by
  intro a b hab
  have h : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  unfold cut
  refine max_le_max le_rfl (min_le_min le_rfl (min_le_min ?_ (by linarith)))
  have := mul_le_mul_of_nonneg_right (by linarith : 2 * ((a : ℝ) + 1) ≤ 2 * ((b : ℝ) + 1)) (abs_nonneg x)
  linarith

theorem cut_zero (n : ℕ) : cut n 0 = 0 := by
  unfold cut
  rw [abs_zero, mul_zero]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)))

theorem measurable_qLen_ray (γ : ℝ) (s : Side) : Measurable fun h => qLen γ h s.ray := by
  have hσ : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  set w : ℕ → ℝ → ℝ := fun n x => cut n (max (s.sign * x) 0) with hw
  have hsupp : ∀ n, tsupport (w n) ⊆ {x | (2 * ((n : ℝ) + 1))⁻¹ ≤ |x| ∧ |x| ≤ (n : ℝ) + 2} := by
    intro n
    refine closure_minimal (fun x hx => ?_)
      ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const))
    have h := cut_ne (show cut n (max (s.sign * x) 0) ≠ 0 from hx)
    have h0 : 0 < s.sign * x := by
      by_contra h0
      exact hx (show cut n (max (s.sign * x) 0) = 0 by rw [max_eq_right (not_lt.1 h0), cut_zero])
    have e : |max (s.sign * x) 0| = |x| := by
      rw [max_eq_left h0.le, abs_mul, hσ, one_mul]
    rwa [e] at h
  have hwc : ∀ n, Continuous (w n) := fun n =>
    (continuous_cut n).comp ((continuous_const.mul continuous_id).max continuous_const)
  have hray : MeasurableSet s.ray :=
    measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_const_mul s.sign)
  refine measurable_qLen_of_approx γ hray (fun x hx h0 => ?_) w hwc (fun n => ?_) (fun n x hx h0 => ?_)
    (fun n x => cut_nonneg _ _) (fun x => cut_mono _) (fun x => ?_)
  · have : 0 < s.sign * x := hx
    rw [mem_singleton_iff] at h0
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · exact (isCompact_Icc (a := -((n : ℝ) + 2)) (b := (n : ℝ) + 2)).of_isClosed_subset
      (isClosed_tsupport _) fun x hx => abs_le.1 (hsupp n hx).2
  · rw [mem_singleton_iff] at h0
    have := (hsupp n hx).1
    rw [h0, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  · by_cases hx : x ∈ s.ray
    · rw [indicator_of_mem hx, Pi.one_apply]
      have h0 : 0 < s.sign * x := hx
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_one.2 (cut_le_one _ _)) ?_
      obtain ⟨N, hN⟩ := eventually_cut h0.ne'
      refine le_iSup_of_le N (le_of_eq ?_)
      show 1 = ENNReal.ofReal (cut N (max (s.sign * x) 0))
      rw [max_eq_left h0.le, hN N le_rfl, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]
      have h0 : s.sign * x ≤ 0 := not_lt.1 hx
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      show ENNReal.ofReal (cut n (max (s.sign * x) 0)) ≤ 0
      rw [max_eq_right h0, cut_zero, ENNReal.ofReal_zero]

theorem measurable_bankTotal (γ : ℝ) (s : Side) : Measurable fun h => bankTotal γ h s := by
  simp only [bankTotal_eq]
  exact measurable_qLen_ray γ s

theorem measurable_perimeter (γ : ℝ) : Measurable (perimeter γ) :=
  ((measurable_bankTotal γ .left).add (measurable_bankTotal γ .right)).ennreal_toReal

theorem measurable_shift : Measurable fun p : ℝ × HField => shift p.2 p.1 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun p : ℝ × HField => shift p.2 p.1 φ) = fun p => p.2 φ + p.1 * ∫ z, φ z := by
    funext p
    show p.2 φ + regular hWin (fun _ => p.1) φ = _
    rw [IGBlueprint.Lib.N25_2.regular_apply (continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet) φ,
      integral_const_mul]
  rw [e]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (measurable_fst.mul_const _)

theorem measurable_resize (γ : ℝ) : Measurable fun p : ℝ × HField => resize γ p.1 p.2 :=
  measurable_shift.comp
    ((measurable_const.mul (Real.measurable_log.comp
      (measurable_fst.div ((measurable_perimeter γ).comp measurable_snd)))).prodMk measurable_snd)

theorem measurableEmbedding_some {X : Type} [MeasurableSpace X] : MeasurableEmbedding (some : X → Option X) :=
  ⟨Option.some_injective X, measurable_some, fun _ hA => measurableSet_some hA⟩

/-- A measurable change of an occupied entry which depends on a parameter. -/
theorem measurable_option_map₂ {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {g : X → Z → Y} (hg : Measurable fun p : X × Z => g p.1 p.2) :
    Measurable fun p : Option X × Z => p.1.map fun x => g x p.2 := by
  refine measurable_generateFrom ?_
  rintro B (rfl | ⟨A, hA, rfl⟩)
  · have : (fun p : Option X × Z => p.1.map fun x => g x p.2) ⁻¹' {none} = Prod.fst ⁻¹' {none} := by
      ext ⟨o, z⟩; cases o <;> simp
    rw [this]
    exact measurable_fst (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  · have : (fun p : Option X × Z => p.1.map fun x => g x p.2) ⁻¹' (some '' A) =
        Prod.map some id '' ((fun p : X × Z => g p.1 p.2) ⁻¹' A) := by
      ext ⟨o, z⟩
      cases o with
      | none =>
        constructor
        · rintro ⟨y, _, h⟩; exact (Option.some_ne_none y h).elim
        · rintro ⟨q, _, h⟩; exact (Option.some_ne_none q.1 (congrArg Prod.fst h)).elim
      | some x =>
        constructor
        · rintro ⟨y, hy, h⟩
          refine ⟨(x, z), ?_, rfl⟩
          show g x z ∈ A
          have h' : y = g x z := Option.some.inj h
          rw [← h']
          exact hy
        · rintro ⟨q, hq, h⟩
          have h1 : q.1 = x := Option.some.inj (congrArg Prod.fst h)
          have h2 : q.2 = z := congrArg Prod.snd h
          exact ⟨g x z, by rw [← h1, ← h2]; exact hq, rfl⟩
    rw [this]
    exact (measurableEmbedding_some.prodMap MeasurableEmbedding.id).measurableSet_image.2 (hg hA)

theorem measurable_attachDisk (γ : ℝ) : Measurable (attachDisk γ) := by
  refine measurable_pi_iff.2 fun n => ?_
  have hg : Measurable fun p : (ℝ × ℝ) × HField => (p.1.1, p.1.2, resize γ p.1.2 p.2) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_resize γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hp : Measurable fun q : RawChain ℝ × (ℕ → HField) => (q.1 n, q.2 n) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  exact (measurable_option_map₂ (g := fun (j : ℝ × ℝ) (h : HField) => (j.1, j.2, resize γ j.2 h)) hg).comp hp

end MoT.Pf.S27_L1
