/- Tools for the record of an interval as a function of the increments: the records do not change
under a conformal change of the plane, and a space-filling curve is determined by the integrals of a
countable family of bump functions over its past sets. -/
import MoT.Pf.S23_T1
import MoT.Sec23Records
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open MoT.Sec23

namespace MoT.Pf.S23_T8a

/-! ### The records under a conformal change of the plane -/

theorem isChart_image (f : ℂ ≃ₜ ℂ) (hf : Differentiable ℂ f) {U : Set ℂ} {x y : ℂ} {φ : ℂ → ℂ}
    (h : IsChart U x y φ) : IsChart (f '' U) (f x) (f y) (f ∘ φ) := by
  obtain ⟨hd, hi, him, h0, s, hs0, hs1, hs⟩ := h
  refine ⟨hf.comp_differentiableOn hd, f.injective.comp_injOn hi, ?_, congrArg f h0, s, hs0, hs1,
    congrArg f hs⟩
  rw [image_comp, him]

theorem recValue_image (f : ℂ ≃ₜ ℂ) (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f.symm)
    (U : Set ℂ) (x y z : ℂ) : recValue (f '' U) (f x) (f y) (f z) = recValue U x y z := by
  by_cases h : z ∈ U ∧ ∃ φ, IsChart U x y φ
  · obtain ⟨hz, φ, hφ⟩ := h
    have hφ' := isChart_image f hf hφ
    have hz' : ∃ w ∈ ball (0 : ℂ) 1, φ w = z := by rw [← hφ.2.2.1] at hz; exact hz
    rw [recValue_of_chart hφ hz, recValue_of_chart hφ' (mem_image_of_mem f hz),
      OnePoint.coe_eq_coe]
    have hz'' : ∃ w ∈ ball (0 : ℂ) 1, (f ∘ φ) w = f z :=
      hz'.imp fun w hw => ⟨hw.1, congrArg f hw.2⟩
    refine hφ'.2.1 (Function.invFunOn_mem hz'') (Function.invFunOn_mem hz') ?_
    rw [Function.invFunOn_eq hz'', Function.comp_apply, Function.invFunOn_eq hz']
  · have h' : ¬(f z ∈ f '' U ∧ ∃ φ, IsChart (f '' U) (f x) (f y) φ) := by
      rintro ⟨hz, φ, hφ⟩
      refine h ⟨f.injective.mem_set_image.1 hz, f.symm ∘ φ, ?_⟩
      have := isChart_image f.symm hf' hφ
      simpa only [image_image, f.symm_apply_apply, image_id'] using this
    unfold recValue
    rw [dif_neg h, dif_neg h']

theorem intervalRec_image {ι : Type*} (q : ι → ℝ) (a b : ℝ) (f : ℂ ≃ₜ ℂ)
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f.symm) (η : ℝ → ℂ) :
    intervalRec q a b (f ∘ η) = intervalRec q a b η := by
  funext k
  unfold intervalRec
  refine if_congr Iff.rfl ?_ rfl
  have hI : interior ((f ∘ η) '' Icc a b) = f '' interior (η '' Icc a b) := by
    rw [image_comp, f.image_interior]
  have hC : connectedComponentIn (interior ((f ∘ η) '' Icc a b)) (f (η (q k.1))) =
      f '' connectedComponentIn (interior (η '' Icc a b)) (η (q k.1)) := by
    rw [hI]
    by_cases hx : η (q k.1) ∈ interior (η '' Icc a b)
    · exact (f.image_connectedComponentIn hx).symm
    · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty
        (fun h => hx (f.injective.mem_set_image.1 h)), image_empty]
  simp only [Function.comp_apply] at hC ⊢
  rw [hC, recValue_image f hf hf']

/-! ### The increments of a smaller interval -/

theorem incr_incr {c u v d : ℝ} (h1 : c ≤ u) (h2 : u ≤ v) (h3 : v ≤ d) (z : C(ℝ, ℝ × ℝ)) :
    incr u v (incr c d z) = incr u v z := by
  have key : ∀ x, u ≤ x → x ≤ v → max c (min x d) = x := fun x hx hx' => by
    rw [min_eq_left (hx'.trans h3), max_eq_right (h1.trans hx)]
  ext1 t
  show (z (max c (min (max u (min t v)) d)) - z c) - (z (max c (min u d)) - z c) =
    z (max u (min t v)) - z u
  rw [key _ (le_max_left _ _) (max_le h2 (min_le_right _ _)), key u le_rfl h2,
    sub_sub_sub_cancel_right]

/-! ### A space-filling curve is determined by its past sets -/

/-- A countable family of bump functions. -/
def bump (k : ℕ × ℕ) : ContDiffBump (TopologicalSpace.denseSeq ℂ k.1) :=
  ⟨1 / (2 * (k.2 + 1)), 1 / (k.2 + 1), by positivity, by
    have h : (0 : ℝ) < (k.2 : ℝ) + 1 := by positivity
    exact one_div_lt_one_div_of_lt h (by linarith)⟩

/-- Some bump of the family is supported in a given nonempty open set. -/
theorem exists_bump {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ k, Function.support (bump k) ⊆ O := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w hn0
  refine ⟨(m, n), fun z hz => hball ?_⟩
  rw [ContDiffBump.support_eq, mem_ball] at hz
  change dist z (TopologicalSpace.denseSeq ℂ m) < 1 / ((n : ℝ) + 1) at hz
  rw [mem_ball]
  have := dist_triangle_right z w (TopologicalSpace.denseSeq ℂ m)
  linarith

/-- The integral of the `k`th bump over the image of `(-∞, s]`. -/
def pastInt (k : ℕ × ℕ) (s : ℝ) (γ : ℝ → ℂ) : ℝ := ∫ z in γ '' Iic s, bump k z

theorem subset_of_pastInt {S S' : Set ℂ} (hS : S ⊆ closure (interior S)) (hS' : IsClosed S')
    (h : ∀ k, ∫ z in S, bump k z = ∫ z in S', bump k z) : S ⊆ S' := by
  intro z hz
  by_contra hz'
  obtain ⟨w, hwc, hwi⟩ := mem_closure_iff.1 (hS hz) _ hS'.isOpen_compl hz'
  obtain ⟨k, hk⟩ := exists_bump (hS'.isOpen_compl.inter isOpen_interior) ⟨w, hwc, hwi⟩
  have h1 : ∫ z in S, bump k z = ∫ z, bump k z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Function.notMem_support.1 fun hs => hx (interior_subset (hk hs).2)
  have h2 : ∫ z in S', bump k z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      Function.notMem_support.1 fun hs => (hk hs).1 hx
  have h3 : 0 < ∫ z, bump k z := (bump k).integral_pos
  have := h k
  rw [h1, h2] at this
  exact h3.ne' this

/-- What is asked of the curve: proper, continuous, every interval image is the closure of its
interior, past and future at different times have no common area. -/
structure Filling (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  proper : Tendsto γ (cocompact ℝ) (cocompact ℂ)
  solid : ∀ u v, u < v → γ '' Icc u v = closure (interior (γ '' Icc u v))
  cut : ∀ u v, u < v → volume (γ '' Iic u ∩ γ '' Ici v) = 0

/-- The properties are those of the image under a differentiable homeomorphism of the plane. -/
theorem Filling.image {γ : ℝ → ℂ} (h : Filling γ) (f : ℂ ≃ₜ ℂ) (hf : Differentiable ℝ f) :
    Filling (f ∘ γ) where
  cont := f.continuous.comp h.cont
  proper := (f.map_cocompact ▸ tendsto_map).comp h.proper
  solid u v huv := by
    rw [image_comp, ← f.image_interior, ← f.image_closure, ← h.solid u v huv]
  cut u v huv := by
    rw [image_comp, image_comp, ← image_inter f.injective]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn
      (h.cut u v huv)

theorem Filling.isClosed_past {γ : ℝ → ℂ} (h : Filling γ) (t : ℝ) : IsClosed (γ '' Iic t) :=
  (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, h.proper⟩).isClosedMap _ isClosed_Iic

theorem Filling.past_subset {γ : ℝ → ℂ} (h : Filling γ) (t : ℝ) :
    γ '' Iic t ⊆ closure (interior (γ '' Iic t)) := by
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s - 1 < t := (sub_one_lt s).trans_le hs
  have h1 : γ s ∈ closure (interior (γ '' Icc (s - 1) t)) :=
    h.solid _ _ hs' ▸ mem_image_of_mem γ ⟨(sub_one_lt s).le, hs⟩
  exact closure_mono (interior_mono (image_mono Icc_subset_Iic_self)) h1

/-- The common points of the past and the future at one time have no area. -/
theorem Filling.cut_self {γ : ℝ → ℂ} (h : Filling γ) (u : ℝ) :
    volume (γ '' Iic u ∩ γ '' Ici u) = 0 := by
  have hsub : γ '' Iic u ∩ γ '' Ici u ⊆
      {γ u} ∪ ⋃ n : ℕ, γ '' Iic u ∩ γ '' Ici (u + 1 / (n + 1)) := by
    rintro z ⟨hz, s, hs, rfl⟩
    rcases (show u ≤ s from hs).eq_or_lt with h' | h'
    · exact Or.inl (h' ▸ rfl)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h')
    exact Or.inr (mem_iUnion.2 ⟨n, hz, s, show u + 1 / (n + 1) ≤ s by linarith, rfl⟩)
  refine measure_mono_null hsub (measure_union_null (measure_singleton _)
    (measure_iUnion_null fun n => h.cut _ _ ?_))
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem Filling.interval_subset {γ γ' : ℝ → ℂ} (h : Filling γ) (h' : Filling γ') {u v : ℝ}
    (huv : u < v) (hu : γ '' Iic u = γ' '' Iic u) (hv : γ '' Iic v = γ' '' Iic v) :
    γ '' Icc u v ⊆ γ' '' Icc u v := by
  set O := interior (γ '' Icc u v) with hO
  have hcl : IsClosed (γ' '' Icc u v) := (isCompact_Icc.image h'.cont).isClosed
  have h1 : O ∩ (γ '' Iic u)ᶜ ⊆ γ' '' Icc u v := by
    rintro z ⟨hz, hzu⟩
    have hzv : z ∈ γ' '' Iic v := hv ▸ image_mono Icc_subset_Iic_self (interior_subset hz)
    obtain ⟨s, hs, rfl⟩ := hzv
    refine ⟨s, ⟨le_of_not_ge fun hsu => hzu ?_, hs⟩, rfl⟩
    rw [hu]
    exact mem_image_of_mem _ hsu
  have h2 : O ⊆ closure (O ∩ (γ '' Iic u)ᶜ) := by
    intro z hz
    refine mem_closure_iff.2 fun W hW hzW => ?_
    by_contra hne
    have hsub : W ∩ O ⊆ γ '' Iic u ∩ γ '' Ici u := fun w hw =>
      ⟨by_contra fun hwu => hne ⟨w, hw.1, hw.2, hwu⟩,
        image_mono Icc_subset_Ici_self (interior_subset hw.2)⟩
    have h0 : volume (W ∩ O) = 0 := measure_mono_null hsub (h.cut_self u)
    exact ((hW.inter isOpen_interior).measure_pos volume ⟨z, hzW, hz⟩).ne' h0
  rw [h.solid u v huv, ← hO]
  exact closure_minimal (h2.trans (closure_minimal h1 hcl)) hcl

/-- Two such curves with the same integrals of all bumps over all rational past sets are equal. -/
theorem Filling.eq_of_pastInt {γ γ' : ℝ → ℂ} (h : Filling γ) (h' : Filling γ')
    (he : ∀ k (s : ℚ), pastInt k s γ = pastInt k s γ') : γ = γ' := by
  have hpast : ∀ s : ℚ, γ '' Iic (s : ℝ) = γ' '' Iic (s : ℝ) := fun s =>
    Subset.antisymm
      (subset_of_pastInt (h.past_subset _) (h'.isClosed_past _) fun k => he k s)
      (subset_of_pastInt (h'.past_subset _) (h.isClosed_past _) fun k => (he k s).symm)
  funext t
  refine (eq_of_forall_dist_le fun ε hε => ?_).symm
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 h'.cont t ε hε
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (sub_lt_self t hδ)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have huv : (u : ℝ) < v := hu2.trans hv1
  obtain ⟨s, hs, hst⟩ := h.interval_subset h' huv (hpast u) (hpast v)
    (mem_image_of_mem γ (show t ∈ Icc (u : ℝ) v from ⟨hu2.le, hv1.le⟩))
  have : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  rw [← hst, dist_comm]
  exact (hd s this).le

/-! ### Measurability in the path -/

theorem measurableSet_past (s : ℝ) :
    MeasurableSet {p : C(ℝ, ℂ) × ℂ | p.2 ∈ p.1 '' Iic s} := by
  have : {p : C(ℝ, ℂ) × ℂ | p.2 ∈ p.1 '' Iic s} =
      ⋃ n : ℕ, {p | p.2 ∈ p.1 '' Icc (s - n) s} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (s - t)
      exact ⟨n, t, ⟨by linarith, ht⟩, h⟩
    · rintro ⟨n, t, ht, h⟩
      exact ⟨t, ht.2, h⟩
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (MoT.Pf.S23_T1.isClosed_mem_image continuous_snd continuous_fst _ _).measurableSet

theorem measurable_pastInt (k : ℕ × ℕ) (s : ℝ) :
    Measurable fun γ : C(ℝ, ℂ) => pastInt k s γ := by
  have h : Measurable ({p : C(ℝ, ℂ) × ℂ | p.2 ∈ p.1 '' Iic s}.indicator fun p => bump k p.2) :=
    ((bump k).continuous.measurable.comp measurable_snd).indicator (measurableSet_past s)
  have e : (fun γ : C(ℝ, ℂ) => pastInt k s γ) = fun γ =>
      ∫ z, {p : C(ℝ, ℂ) × ℂ | p.2 ∈ p.1 '' Iic s}.indicator (fun p => bump k p.2) (γ, z) := by
    funext γ
    have hm : MeasurableSet (γ '' Iic s) := (measurableSet_past s).preimage measurable_prodMk_left
    rw [pastInt, ← integral_indicator hm]
    rfl
  rw [e]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_pastInt_le (k : ℕ × ℕ) (s : ℝ) (γ : ℝ → ℂ) :
    |pastInt k s γ| ≤ ∫ z, bump k z := by
  rw [pastInt, abs_of_nonneg (integral_nonneg fun _ => (bump k).nonneg)]
  exact setIntegral_le_integral (bump k).integrable (ae_of_all _ fun _ => (bump k).nonneg)

theorem measurable_diam (u v : ℝ) :
    Measurable fun γ : C(ℝ, ℂ) => Metric.diam (γ '' Icc u v) := by
  have h : LowerSemicontinuous fun γ : C(ℝ, ℂ) => Metric.ediam (γ '' Icc u v) := by
    have e : (fun γ : C(ℝ, ℂ) => Metric.ediam (γ '' Icc u v)) =
        fun γ => ⨆ s ∈ Icc u v, ⨆ t ∈ Icc u v, edist (γ s) (γ t) := by
      funext γ
      refine le_antisymm (Metric.ediam_le ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht =>
        Metric.edist_le_ediam_of_mem (mem_image_of_mem _ hs) (mem_image_of_mem _ ht))
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact le_iSup₂_of_le s hs (le_iSup₂ (f := fun t _ => edist (γ s) (γ t)) t ht)
    rw [e]
    refine lowerSemicontinuous_biSup fun s _ => lowerSemicontinuous_biSup fun t _ => ?_
    exact ((continuous_eval_const s).edist (continuous_eval_const t)).lowerSemicontinuous
  exact h.measurable.ennreal_toReal

end MoT.Pf.S23_T8a
