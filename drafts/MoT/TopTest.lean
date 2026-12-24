import MoT.TopStatements
import QuantumZipper.Proofs.Probability.BMExistence
import BrownianMotion.Gaussian.BrownianMotion
import Mathlib.Analysis.Normed.Module.Ball.Action

/-!
# Tests of the statements of Section 1 (not used by the proofs)

* `exists_independent_excursions`: the hypotheses of 1.2, 1.3, 1.6, 1.7 can be met, for every `T`.
* `excursion_zero_left`, `excursion_zero_right`: an excursion is `0` at both ends.
* `bot_test`: for the equality relation all hypotheses and both sides of 1.8 hold.
* `equator_test`: collapsing a great circle meets the hypotheses of 1.8, and its class separates: the
  criterion on the right is not automatic.
* `tent_test`: for the (dependent) pair `x = y =` tent the first clause of 1.2 fails: the almost sure
  statement has content, and independence is used.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace MoT.Top

section Excursions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X : ℝ → Ω → ℝ}

/-- The norm of a bridge made from three independent Brownian motions is an excursion. -/
theorem isBrownianExcursion_bridgeNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin 3 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hI : iIndepFun (fun i ω t => B i t ω) P) : IsBrownianExcursion T (bridgeNorm T B) P where
  continuousOn := by
    filter_upwards [ae_all_iff.2 fun i => (hB i).cont] with ω hω
    refine Continuous.continuousOn ?_
    unfold bridgeNorm
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).norm
    exact ((hω i).comp continuous_real_toNNReal).sub ((continuous_id.div_const T).mul continuous_const)
  law := by
    refine ⟨Ω, inferInstance, P, B, hB, hI, fun I => IdentDistrib.refl ?_⟩
    refine AEMeasurable.of_eval fun t => ?_
    unfold bridgeNorm
    refine AEMeasurable.norm ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
    exact ((hB i).toIsPreBrownianReal.aemeasurable _).sub
      (((hB i).toIsPreBrownianReal.aemeasurable _).const_mul _)

/-- Six independent Brownian motions with measurable coordinates. -/
theorem exists_six_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (B : Fin 2 × Fin 3 → ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ i, IsBrownianReal (B i) P) ∧
      (∀ i t, Measurable (B i t)) ∧ iIndepFun (fun i ω t => B i t ω) P := by
  obtain ⟨B₀, hB₀⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  set W := hB₀.toIsPreBrownianReal.mk with hW
  have hm : ∀ t, Measurable (W t) := hB₀.toIsPreBrownianReal.measurable_mk
  have hWb : IsBrownianReal W LQGDimension.ExistAsm.stdP :=
    { hB₀.toIsPreBrownianReal.congr fun t => (hB₀.toIsPreBrownianReal.mk_ae_eq t).symm with
      cont := .of_forall hB₀.toIsPreBrownianReal.continuous_mk }
  let P : Measure (Fin 2 × Fin 3 → ℕ → ℝ) := Measure.pi fun _ => LQGDimension.ExistAsm.stdP
  refine ⟨_, inferInstance, P, fun i t ω => W t (ω i), inferInstance, fun i => ?_,
    fun i t => (hm t).comp (measurable_pi_apply i), ?_⟩
  · have hmp := measurePreserving_eval (fun _ : Fin 2 × Fin 3 => LQGDimension.ExistAsm.stdP) i
    refine { hasLaw := fun I => ?_, cont := .of_forall fun ω => ?_ }
    · exact (hWb.hasLaw I).comp hmp.hasLaw
    · exact hB₀.toIsPreBrownianReal.continuous_mk _
  · exact iIndepFun_pi (X := fun _ ω t => W t ω) fun _ =>
      (Measurable.of_eval fun t => hm t).aemeasurable

/-- **The hypotheses of 1.2 and 1.3 can be met.** -/
theorem exists_independent_excursions (T : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (X Y : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧ IsBrownianExcursion T X P ∧
      IsBrownianExcursion T Y P ∧ IndepOn T X Y P := by
  obtain ⟨Ω, _, P, B, hP, hB, hm, hI⟩ := exists_six_brownian
  refine ⟨Ω, inferInstance, P, bridgeNorm T fun i => B (0, i), bridgeNorm T fun i => B (1, i), hP,
    isBrownianExcursion_bridgeNorm (fun i => hB _) (hI.precomp fun i j h => (Prod.ext_iff.1 h).2),
    isBrownianExcursion_bridgeNorm (fun i => hB _) (hI.precomp fun i j h => (Prod.ext_iff.1 h).2), ?_⟩
  have key := hI.indepFun_finset (Finset.univ.filter fun p => p.1 = 0)
    (Finset.univ.filter fun p => p.1 = 1) (by
      rw [Finset.disjoint_filter]; intro p _ h; simp [h])
    (fun i => Measurable.of_eval fun t => hm i t)
  let g (k : Fin 2) (z : {p : Fin 2 × Fin 3 // p ∈ Finset.univ.filter fun p => p.1 = k} → ℝ≥0 → ℝ)
      (t : Icc (0 : ℝ) T) : ℝ :=
    ‖(WithLp.toLp 2 fun i => z ⟨(k, i), by simp⟩ t.1.toNNReal
      - t.1 / T * z ⟨(k, i), by simp⟩ T.toNNReal : EuclideanSpace ℝ (Fin 3))‖
  have hg : ∀ k, Measurable (g k) := fun k => by
    refine Measurable.of_eval fun t => ?_
    refine Measurable.norm ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i => ?_))
    fun_prop
  exact key.comp (hg 0) (hg 1)

/-- The value of an excursion at one time has the law of the norm of the bridge. -/
theorem excursion_ae_eq_zero {t : ℝ} (ht : t ∈ Icc 0 T) (hX : IsBrownianExcursion T X P)
    (h0 : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : Fin 3 → ℝ≥0 → Ω' → ℝ),
      (∀ i, IsBrownianReal (B i) P') → ∀ᵐ ω ∂P', bridgeNorm T B t ω = 0) :
    ∀ᵐ ω ∂P, X t ω = 0 := by
  obtain ⟨Ω', _, P', B, hB, -, hlaw⟩ := hX.law
  have h1 := (hlaw {⟨t, ht⟩}).comp (measurable_pi_apply ⟨⟨t, ht⟩, by simp⟩)
  exact h1.symm.ae_snd (p := fun z : ℝ => z = 0) (measurableSet_singleton (0 : ℝ)) (h0 Ω' _ P' B hB)

theorem excursion_zero_left (hT : 0 < T) (hX : IsBrownianExcursion T X P) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  refine excursion_ae_eq_zero ⟨le_rfl, hT.le⟩ hX fun Ω' _ P' B hB => ?_
  filter_upwards [ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h
  rw [bridgeNorm, norm_eq_zero]
  ext i
  simp [h i]

theorem excursion_zero_right (hT : 0 < T) (hX : IsBrownianExcursion T X P) :
    ∀ᵐ ω ∂P, X T ω = 0 := by
  refine excursion_ae_eq_zero ⟨hT.le, le_rfl⟩ hX fun Ω' _ P' B hB => .of_forall fun ω => ?_
  rw [bridgeNorm, norm_eq_zero]
  ext i
  simp [hT.ne']

end Excursions

/-- Equality on the sphere: hypotheses and both sides of 1.8 hold. -/
theorem bot_test : IsClosed {p : S2 × S2 | (⊥ : Setoid S2) p.1 p.2} ∧
    (∀ a, IsConnected {b | (⊥ : Setoid S2) a b}) ∧ (∀ a, {b | (⊥ : Setoid S2) a b} ≠ univ) ∧
    IsTopSphere (Quotient (⊥ : Setoid S2)) := by
  have hs : ∀ a : S2, {b | (⊥ : Setoid S2) a b} = {a} := fun a => by
    ext b; exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  refine ⟨isClosed_diagonal, fun a => hs a ▸ isConnected_singleton, fun a h => ?_, ⟨?_⟩⟩
  · rw [hs] at h
    have h1 : (-a : S2) ∈ ({a} : Set S2) := h ▸ mem_univ _
    exact ne_neg_of_mem_unit_sphere ℝ a (mem_singleton_iff.1 h1).symm
  · let e : S2 ≃ Quotient (⊥ : Setoid S2) :=
      Equiv.ofBijective (Quotient.mk _) ⟨fun a b h => Quotient.exact h, Quotient.mk_surjective⟩
    exact (e.toHomeomorphOfIsInducing ⟨by
      refine le_antisymm (continuous_quotient_mk').le_induced fun U hU => ?_
      refine ⟨Quotient.mk _ '' U, ?_, e.injective.preimage_image U⟩
      change IsOpen (Quotient.mk _ ⁻¹' (Quotient.mk _ '' U))
      exact (e.injective.preimage_image U).symm ▸ hU⟩).symm

/-- The relation collapsing the equator `{z = 0}` to one point. -/
def equatorSetoid : Setoid S2 where
  r a b := a = b ∨ (a.1 2 = 0 ∧ b.1 2 = 0)
  iseqv := ⟨fun _ => .inl rfl, fun h => h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩, by
    rintro a b c (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr ⟨h.1, h'.2⟩]⟩

/-- Collapsing a great circle: the hypotheses of 1.8 hold, and that class separates the sphere. -/
theorem equator_test : IsClosed {p : S2 × S2 | equatorSetoid p.1 p.2} ∧
    (∀ a, IsConnected {b | equatorSetoid a b}) ∧ (∀ a, {b | equatorSetoid a b} ≠ univ) ∧
    ∃ a, ¬ IsConnected {b | equatorSetoid a b}ᶜ := by
  have hc : Continuous fun a : S2 => a.1 2 := by fun_prop
  let e (i : Fin 3) : S2 := ⟨EuclideanSpace.single i 1, by simp⟩
  have he0 : (e 0).1 2 = 0 := by simp [e]
  have he2 : (e 2).1 2 = 1 := by simp [e]
  have hE : ∀ a : S2, a.1 2 = 0 → {b | equatorSetoid a b} = {b | b.1 2 = 0} := fun a ha => by
    ext b
    exact ⟨fun h => h.elim (fun h => h ▸ ha) fun h => h.2, fun h => .inr ⟨ha, h⟩⟩
  have hN : ∀ a : S2, a.1 2 ≠ 0 → {b | equatorSetoid a b} = {a} := fun a ha => by
    ext b
    exact ⟨fun h => h.elim (fun h => h.symm) fun h => absurd h.1 ha, fun h => .inl (Eq.symm h)⟩
  have hcirc : IsConnected {b : S2 | b.1 2 = 0} := by
    have h1 : IsConnected (Metric.sphere (0 : ℂ) 1) :=
      isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one
    have hnorm : ∀ w : Metric.sphere (0 : ℂ) 1,
        (!₂[w.1.re, w.1.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => by
      have hw := mem_sphere_zero_iff_norm.1 w.2
      have h2 := Complex.sq_norm w.1
      rw [hw, Complex.normSq_apply] at h2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three]
      nlinarith
    let g : Metric.sphere (0 : ℂ) 1 → S2 := fun w => ⟨!₂[w.1.re, w.1.im, 0], hnorm w⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val
      · exact continuous_const
    have : ConnectedSpace (Metric.sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 h1
    have hr : range g = {b : S2 | b.1 2 = 0} := by
      ext b
      constructor
      · rintro ⟨w, rfl⟩; simp [g]
      · intro hb
        have hb0 : b.1 2 = 0 := hb
        have hb1 := mem_sphere_zero_iff_norm.1 b.2
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hb1
        simp only [Fin.sum_univ_three, hb0, Real.norm_eq_abs, sq_abs] at hb1
        refine ⟨⟨⟨b.1 0, b.1 1⟩, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
            Complex.normSq_apply]
          nlinarith
        · refine Subtype.ext ?_
          ext i
          fin_cases i
          · rfl
          · rfl
          · exact hb0.symm
    exact hr ▸ isConnected_range hg
  refine ⟨?_, fun a => ?_, fun a h => ?_, e 0, fun h => ?_⟩
  · exact isClosed_diagonal.union ((isClosed_eq (hc.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hc.comp continuous_snd) continuous_const))
  · by_cases ha : a.1 2 = 0
    · exact (hE a ha) ▸ hcirc
    · exact (hN a ha) ▸ isConnected_singleton
  · by_cases ha : a.1 2 = 0
    · have : e 2 ∈ {b : S2 | b.1 2 = 0} := hE a ha ▸ h ▸ mem_univ _
      have h3 : (e 2).1 2 = 0 := this
      rw [he2] at h3; exact one_ne_zero h3
    · have : e 0 ∈ ({a} : Set S2) := hN a ha ▸ h ▸ mem_univ _
      exact ha (mem_singleton_iff.1 this ▸ he0)
  · rw [hE _ he0] at h
    obtain ⟨z, hz, hz1, hz2⟩ := h.isPreconnected {b | b.1 2 < 0} {b | 0 < b.1 2}
      (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
      (fun b hb => lt_or_gt_of_ne hb) ⟨-e 2, by simp [he2], by simp [he2]⟩
      ⟨e 2, by simp [he2], by simp [he2]⟩
    exact lt_asymm (show z.1 2 < 0 from hz1) hz2

/-- The tent of height `1/2` on `[0,1]`. -/
def tent (t : ℝ) : ℝ := min t (1 - t)

/-- For the dependent pair `x = y = tent` the vertical at `1/4` has both ends on nondegenerate
horizontal segments. -/
theorem tent_test : ∃ t ∈ Ioo (0 : ℝ) 1,
    (∃ a b h, a < b ∧ LowerHoriz 1 tent a b h ∧ (t, tent t) ∈ hseg a b h) ∧
    (∃ a b h, a < b ∧ UpperHoriz 1 tent 2 a b h ∧ (t, 2 - tent t) ∈ hseg a b h) := by
  have h4 : tent (1 / 4) = 1 / 4 := by unfold tent; norm_num
  have hu : ∀ u ∈ Icc (1 / 4 : ℝ) (3 / 4), 1 / 4 ≤ tent u := fun u hu =>
    le_min hu.1 (by linarith [hu.2])
  refine ⟨1 / 4, by norm_num, ⟨1 / 4, 3 / 4, 1 / 4, by norm_num, ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, hu⟩, ?_⟩, ⟨1 / 4, 3 / 4, 2 - 1 / 4, by norm_num, ⟨by norm_num, by norm_num,
    by norm_num, by norm_num, fun u h => by linarith [hu u h]⟩, ?_⟩⟩
  · rw [h4]; exact ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  · rw [h4]; exact ⟨⟨le_rfl, by norm_num⟩, rfl⟩

#print axioms exists_independent_excursions
#print axioms equator_test
#print axioms bot_test

end MoT.Top
