import MoT.Pf.S19_N1a
import MoT.SfcConeDef

/-!
# 19.N19.1, part b: the root walks and the two halves

The conditions of Lemma 18.1 at the time `0` give that the two root walks are separated in the sense of
part a. A curve parametrized by a measure of the plane fills two sides of the time `0` whose interiors
do not meet the other side; so each component of the complement of the cut is a component of the
interior of exactly one half.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc

/-- The two root walks, in either order, are separated. -/
lemma separated_walks {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S)
    (h0 : (0 : ℝ) ∈ S) (σ : Side → Side) (hσ : ∀ s, σ s.opp = (σ s).opp) :
    Separated (fun s => walk (γ ^ 2) c 0 (σ s)) := by
  have key : ∀ (i : Side) (a b : ℝ), a < b → 0 ≤ a → b ≤ 1 → ∀ T : Set ℝ,
      wallLen γ h (walk (γ ^ 2) c 0 i) T = 0 → ¬ Ioo a b ⊆ T := by
    intro i a b hab ha hb T hT hsub
    have hpos := (hG.common 0 h0 i).2.2.1 a b ha hab hb
    exact hpos.ne' (measure_mono_null hsub hT)
  refine ⟨fun s a b ha hab hb H => ?_, fun s a b ha hab hb H => ?_⟩
  · refine key (σ s) a b hab ha hb _ (hG.simple 0 h0 (σ s)) fun t ht => ?_
    exact ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, H t ht⟩
  · refine key (σ s) a b hab ha hb _ (hG.other 0 h0 0 h0 (σ s)) fun t ht => ?_
    refine ⟨⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩, ?_⟩
    have := H t ht
    rwa [hσ] at this

/-- The image of a closed set of times under a proper curve is closed. -/
lemma isClosed_image_of_proper {c : Contour} (hp : c.proper) {A : Set ℝ} (hA : IsClosed A) :
    IsClosed (c.η '' A) := by
  have ht : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
    intro l hl
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 hl
  have : IsProperMap c.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hp.1, ?_⟩
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨ht _ hp.2.1, ht _ hp.2.2⟩
  exact this.isClosedMap A hA

/-- Past and future of a curve parametrized by a measure overlap in a null set. -/
lemma measure_cut_eq_zero {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hc : Continuous c.η) :
    μ (c.η '' Iic 0 ∩ c.η '' Ici 0) = 0 := by
  have hn : ∀ n : ℕ, μ (c.interval (-n) 0 ∩ c.interval 0 n) = 0 := by
    intro n
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn0 : -(n : ℝ) ≤ 0 := neg_nonpos.2 h0
    have hmeas : MeasurableSet (c.interval 0 n) := (isCompact_Icc.image hc).measurableSet
    have hu : c.interval (-n) 0 ∪ c.interval 0 n = c.interval (-n) n := by
      simp only [Contour.interval, ← image_union, Icc_union_Icc_eq_Icc hn0 h0]
    have e := measure_union_add_inter (μ := μ) (c.interval (-n) 0) hmeas
    rw [hu, hm _ _ (hn0.trans h0), hm _ _ hn0, hm _ _ h0, ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (n : ℝ) - -(n : ℝ) = (0 - -(n : ℝ)) + ((n : ℝ) - 0) by ring] at e
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.trans (add_zero _).symm)
  refine measure_mono_null ?_ (measure_iUnion_null hn)
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
  obtain ⟨n, hn'⟩ := exists_nat_ge (max (-s) t)
  refine mem_iUnion.2 ⟨n, ⟨s, ⟨?_, hs⟩, rfl⟩, ⟨t, ⟨ht, (le_max_right _ _).trans hn'⟩, hts⟩⟩
  linarith [le_max_left (-s) t]

/-- The interior of one side does not meet the other side. -/
lemma not_mem_interior {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c)
    {F G : Set ℂ} (hFG : μ (F ∩ G) = 0) {s d : ℝ} (hd : d ≠ 0)
    (hG : ∀ u ∈ uIcc s (s + d), c.η u ∈ G) (hsmall : ∀ u ∈ uIcc s (s + d), c.η u ∈ interior F) : False := by
  have hsub : c.η '' uIcc s (s + d) ⊆ F ∩ G := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨interior_subset (hsmall u hu), hG u hu⟩
  have h0 := measure_mono_null hsub hFG
  have h1 : μ (c.interval (min s (s + d)) (max s (s + d))) = 0 := h0
  rw [hm _ _ min_le_max, ENNReal.ofReal_eq_zero, max_sub_min_eq_abs, add_sub_cancel_left] at h1
  exact hd (abs_nonpos_iff.1 h1)

lemma disjoint_interior_past {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hc : Continuous c.η)
    (e : Side) : Disjoint (interior (halfImage c 0 e)) (halfImage c 0 e.opp) := by
  have h0 := measure_cut_eq_zero hm hc
  have key : ∀ (F G I : Set ℝ) (d : ℝ → ℝ), μ (c.η '' F ∩ c.η '' G) = 0 →
      (∀ s ∈ G, ∀ ε > 0, ∃ d : ℝ, d ≠ 0 ∧ |d| < ε ∧ uIcc s (s + d) ⊆ G) →
      Disjoint (interior (c.η '' F)) (c.η '' G) := by
    intro F G _ _ hFG hG
    rw [disjoint_left]
    rintro z hz ⟨s, hs, rfl⟩
    have hmem : c.η ⁻¹' interior (c.η '' F) ∈ 𝓝 s := hc.continuousAt (isOpen_interior.mem_nhds hz)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    obtain ⟨d, hd, hdε, hsub⟩ := hG s hs ε hε
    refine not_mem_interior hm hFG hd (fun u hu => mem_image_of_mem _ (hsub hu)) fun u hu => hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have := abs_sub_left_of_mem_uIcc hu
    rw [add_sub_cancel_left] at this
    exact this.trans_lt hdε
  cases e
  · refine key (Iic 0) (Ici 0) ∅ id h0 fun s hs ε hε => ⟨ε / 2, (half_pos hε).ne', ?_, ?_⟩
    · rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · rw [uIcc_of_le (by linarith)]
      exact fun u hu => (show (0 : ℝ) ≤ s from hs).trans hu.1
  · refine key (Ici 0) (Iic 0) ∅ id (by rwa [inter_comm]) fun s hs ε hε =>
      ⟨-(ε / 2), neg_ne_zero.2 (half_pos hε).ne', ?_, ?_⟩
    · rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · rw [uIcc_of_ge (by linarith)]
      exact fun u hu => hu.2.trans (show s ≤ (0 : ℝ) from hs)

/-- A component of a set in the plane is a component of its image on the sphere. -/
lemma isComp_image_pt {A U : Set ℂ} : IsComp (pt '' A) (pt '' U) ↔ IsComp A U := by
  have hpt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have key : ∀ (B : Set ℂ), ∀ z ∈ B, connectedComponentIn (pt '' B) (pt z) = pt '' connectedComponentIn B z := by
    intro B z hz
    apply Subset.antisymm
    · have hsub : connectedComponentIn (pt '' B) (pt z) ⊆ range pt :=
        (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' B) (pt z)) := by
        rw [← hpt.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
        exact isPreconnected_connectedComponentIn
      have hle : pt ⁻¹' connectedComponentIn (pt '' B) (pt z) ⊆ connectedComponentIn B z := by
        refine hpre.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hz)) ?_
        intro w hw
        exact hpt.injective.mem_set_image.1 (connectedComponentIn_subset _ _ hw)
      intro p hp
      obtain ⟨w, rfl⟩ := hsub hp
      exact mem_image_of_mem _ (hle hp)
    · exact (isPreconnected_connectedComponentIn.image _ hpt.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hU⟩
    rw [key A z hz] at hU
    exact ⟨z, hz, hpt.injective.image_injective hU⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt z, mem_image_of_mem _ hz, (key A z hz).symm⟩

/-- Each component of the complement of the cut is a component of the interior of exactly one half. -/
lemma existsUnique_half {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (hp : c.proper)
    (hs : Function.Surjective c.η) {U : Set Sph} (hU : IsComp (pt '' (MoT.Sfc.cut c 0)ᶜ) U) :
    ∃! e : Side, IsComp (onSphere (win (halfImage c 0 e))) U := by
  have hc := hp.1
  have hF : ∀ e : Side, IsClosed (halfImage c 0 e) := by
    intro e
    cases e
    exacts [isClosed_image_of_proper hp isClosed_Iic, isClosed_image_of_proper hp isClosed_Ici]
  have hcover : ∀ z, z ∈ halfImage c 0 .left ∨ z ∈ halfImage c 0 .right := by
    intro z
    obtain ⟨t, rfl⟩ := hs z
    rcases le_total t 0 with ht | ht
    exacts [Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩]
  have hcut : ∀ e : Side, MoT.Sfc.cut c 0 = halfImage c 0 e ∩ halfImage c 0 e.opp := by
    intro e
    cases e
    exacts [rfl, inter_comm _ _]
  have hon : ∀ e : Side, onSphere (win (halfImage c 0 e)) = pt '' interior (halfImage c 0 e) := fun _ => rfl
  have hin : ∀ e : Side, interior (halfImage c 0 e) ⊆ (MoT.Sfc.cut c 0)ᶜ := by
    intro e z hz h
    rw [hcut e] at h
    exact (disjoint_left.1 (disjoint_interior_past hm hc e) hz) h.2
  -- the component in the plane
  obtain ⟨_, ⟨z, hz, rfl⟩, hU'⟩ := id hU
  have hUV : U = pt '' connectedComponentIn (MoT.Sfc.cut c 0)ᶜ z := by
    have h1 : IsComp (pt '' (MoT.Sfc.cut c 0)ᶜ) (pt '' connectedComponentIn (MoT.Sfc.cut c 0)ᶜ z) :=
      isComp_image_pt.2 ⟨z, hz, rfl⟩
    obtain ⟨w, _, hw⟩ := h1
    have hmem : pt z ∈ connectedComponentIn (pt '' (MoT.Sfc.cut c 0)ᶜ) w :=
      hw ▸ mem_image_of_mem _ (mem_connectedComponentIn hz)
    rw [hU', hw, connectedComponentIn_eq hmem]
  set V := connectedComponentIn (MoT.Sfc.cut c 0)ᶜ z with hV
  have hVsub : V ⊆ (MoT.Sfc.cut c 0)ᶜ := connectedComponentIn_subset _ _
  have hzV : z ∈ V := mem_connectedComponentIn hz
  have hopen : IsOpen V := by
    refine IsOpen.connectedComponentIn ?_
    exact ((hF .left).inter (hF .right)).isOpen_compl
  have hside : ∃ e : Side, V ⊆ halfImage c 0 e := by
    have hdisj : V ∩ (halfImage c 0 .left ∩ halfImage c 0 .right) = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => hVsub hw.1 ?_
      exact hw.2
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1
        (show IsPreconnected V from isPreconnected_connectedComponentIn))
        _ _ (hF .left) (hF .right) (fun w _ => hcover w) hdisj with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨e, he⟩ := hside
  have heint : V ⊆ interior (halfImage c 0 e) := interior_maximal he hopen
  have hcomp : IsComp (interior (halfImage c 0 e)) V := by
    refine ⟨z, heint hzV, Subset.antisymm ?_ ?_⟩
    · exact (show IsPreconnected V from isPreconnected_connectedComponentIn).subset_connectedComponentIn hzV heint
    · exact connectedComponentIn_mono z (hin e)
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · change IsComp (onSphere (win (halfImage c 0 e))) U
    rw [hon, hUV]
    exact isComp_image_pt.2 hcomp
  · have h' : pt z ∈ pt '' interior (halfImage c 0 e') := by
      obtain ⟨w, hw, hUw⟩ := he'
      rw [hon] at hUw
      have : pt z ∈ U := hUV ▸ mem_image_of_mem _ hzV
      rw [hUw] at this
      exact connectedComponentIn_subset _ _ this
    have h'' : z ∈ interior (halfImage c 0 e') :=
      (show Function.Injective pt from OnePoint.coe_injective).mem_set_image.1 h'
    by_contra hne
    have : e' = e.opp := by
      cases e <;> cases e' <;> first | rfl | exact absurd rfl hne
    subst this
    exact disjoint_left.1 (disjoint_interior_past hm hc e) (heint hzV) (interior_subset h'')

/-- The complement of the two root walks in the plane is the complement of the cut. -/
lemma diff_walks {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S)
    (h0 : (0 : ℝ) ∈ S) :
    planeRegion \ ((walk (γ ^ 2) c 0 .left).trace ∪ (walk (γ ^ 2) c 0 .right).trace)
      = pt '' (MoT.Sfc.cut c 0)ᶜ := by
  rw [hG.frontier 0 h0]
  unfold planeRegion Curve.finiteTrace
  rw [← preimage_union, image_univ]
  ext p
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_range_self _, hz⟩

end MoT.Pf.S19_N1
