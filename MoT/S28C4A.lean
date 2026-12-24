import MoT.S28C2
import MoT.S13FD

/-!
# Piece 28.C4, part A: the two walls are the two rays of a fan

* `second_unique`: the law of a second wall is determined by the first wall, the law in one component, and independence.
* `pair_law`: if both side weights are positive, the pair of walls of a counterflow line has the law of the fan of the weights `W₁, w, W₂`
  (text 42-general.tex, lines 94 to 97: "This is exactly the order of the two cuts of (eq:fan)").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1
open IGBlueprint.Lib.N5_3 (AllDisks allRepresentative all_rep_info allBranchRead allBranchRead_injective countable_all_disks)

attribute [local instance] LQGMetric.standardBorelSpace_distOn N56_3Fin.borel_curve

variable {k a b : ℝ} {s : Side} {c : Curve}

/-- The branches in all components have the product law. -/
theorem reads_product (hc : c.Simple ∧ halfChord c) {μ : Measure Curve} (h : SecondWall k a b s c μ) :
    AEMeasurable (allBranchRead (c := c) s) μ ∧ μ.map (allBranchRead (c := c) s) =
      Measure.infinitePi fun i : AllDisks c => if (allRepresentative i).side = s then adjLaw k a b else Measure.dirac default := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have := countable_all_disks hc
  have hl : ∀ i : AllDisks c, HasLawOn μ (fun y => allBranchRead s y i)
      (if (allRepresentative i).side = s then adjLaw k a b else Measure.dirac default) := fun i => by
    by_cases hs : (allRepresentative i).side = s
    · simp only [allBranchRead, hs, ite_true]; exact h3 _ (all_rep_info i).1 hs
    · simp only [allBranchRead, hs, ite_false]
      exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  have hI : iIndepFun (fun (i : AllDisks c) y => allBranchRead s y i) μ := by
    -- first the active components
    let J := {i : AllDisks c // (allRepresentative i).side = s}
    have hJ : iIndepFun (fun (i : J) y => (allRepresentative i.1).branch y) μ := by
      rw [iIndepFun_iff_finset]
      intro S
      have e := (S.equivFin).symm
      have h' := h4 S.card (fun j => allRepresentative (e j).1.1) (fun j => ⟨(all_rep_info _).1, (e j).1.2⟩) fun i j hij =>
        e.injective (Subtype.ext (Subtype.ext (Subtype.ext (by
          have := (all_rep_info (e i).1.1).2.symm.trans (Eq.trans hij (all_rep_info (e j).1.1).2)
          exact this))))
      exact iIndepFun.of_precomp (g := e) e.surjective h'
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hJ ⊢
    intro S A hA
    -- the constant ones
    let S₁ : Finset J := S.subtype fun i => (allRepresentative i).side = s
    have h5 := hJ S₁ (sets := fun i => A i.1) fun i hi => hA _ (Finset.mem_subtype.1 hi)
    by_cases hd : ∀ i ∈ S, (allRepresentative i).side ≠ s → (default : Curve) ∈ A i
    · have e1 : (⋂ i ∈ S, (fun y => allBranchRead s y i) ⁻¹' A i) = ⋂ i ∈ S₁, (fun y => (allRepresentative i.1).branch y) ⁻¹' A i.1 := by
        ext y
        simp only [mem_iInter, mem_preimage]
        refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
        · have := h i.1 (Finset.mem_subtype.1 hi)
          simpa only [allBranchRead, i.2, ite_true] using this
        · by_cases hs : (allRepresentative i).side = s
          · simpa only [allBranchRead, hs, ite_true] using h ⟨i, hs⟩ (Finset.mem_subtype.2 hi)
          · simpa only [allBranchRead, hs, ite_false] using hd i hi hs
      rw [e1, h5, ← Finset.prod_filter_mul_prod_filter_not S fun i => (allRepresentative i).side = s]
      have e2 : ∏ i ∈ S with ¬ (allRepresentative i).side = s, μ ((fun y => allBranchRead s y i) ⁻¹' A i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
          have : (fun y => allBranchRead s y i) ⁻¹' A i = univ := eq_univ_of_forall fun y => by
            show allBranchRead s y i ∈ A i
            simpa only [allBranchRead, hi2, ite_false] using hd i hi1 hi2
          rw [this, measure_univ]
      rw [e2, mul_one, ← Finset.prod_subtype_eq_prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      ext y
      simp only [mem_preimage, allBranchRead, i.2, ite_true]
    · push Not at hd
      obtain ⟨i, hi, hs, hn⟩ := hd
      have e0 : (fun y => allBranchRead s y i) ⁻¹' A i = ∅ := eq_empty_of_forall_notMem fun y hy => hn (by
        have : allBranchRead s y i ∈ A i := hy
        simpa only [allBranchRead, hs, ite_false] using this)
      rw [Finset.prod_eq_zero hi (by rw [e0, measure_empty])]
      refine measure_mono_null (iInter₂_subset i hi) ?_
      rw [e0, measure_empty]
  refine ⟨aemeasurable_pi_iff.2 fun i => (hl i).1, ?_⟩
  rw [show allBranchRead (c := c) s = fun y i => allBranchRead s y i from rfl, hI.map_fun_eq_infinitePi_map₀' fun i => (hl i).1]
  congr 1
  funext i
  exact (hl i).2

/-- **The law of the second wall is unique.** -/
theorem second_unique (hc : c.Simple ∧ halfChord c) {μ ν : Measure Curve} (hμ : SecondWall k a b s c μ) (hν : SecondWall k a b s c ν) :
    μ = ν := by
  have := countable_all_disks hc
  have := hμ.1; have := hν.1
  obtain ⟨m1, l1⟩ := reads_product hc hμ
  obtain ⟨m2, l2⟩ := reads_product hc hν
  have hm : AEMeasurable (allBranchRead (c := c) s) (μ + ν) := m1.add_measure m2
  -- a Borel set of full measure on which the reading is a Borel injection
  have h1 : ∀ᵐ y ∂(μ + ν), Pasted c y s ∧ allBranchRead (c := c) s y = hm.mk _ y :=
    (ae_add_measure_iff.2 ⟨hμ.2.1, hν.2.1⟩).and hm.ae_eq_mk
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hD : ∀ y ∈ Nᶜ, Pasted c y s ∧ allBranchRead (c := c) s y = hm.mk _ y := fun y hy => by
    by_contra h; exact hy (hN h)
  have hinj : InjOn (hm.mk (allBranchRead (c := c) s)) Nᶜ := fun y hy z hz e =>
    allBranchRead_injective hc.1 (hD y hy).1 (hD z hz).1 (by rw [(hD y hy).2, (hD z hz).2, e])
  have hn : μ N = 0 ∧ ν N = 0 := by
    rw [Measure.add_apply, add_eq_zero] at hN0; exact hN0
  have key : ∀ κ : Measure Curve, κ N = 0 → κ ≪ μ + ν → ∀ B, MeasurableSet B →
      κ B = κ.map (allBranchRead (c := c) s) (hm.mk (allBranchRead (c := c) s) '' (B ∩ Nᶜ)) := fun κ h0 hac B hB => by
    have hI := (hB.inter hNm.compl).image_of_measurable_injOn hm.measurable_mk (hinj.mono inter_subset_right)
    rw [Measure.map_congr (hac.ae_le hm.ae_eq_mk), Measure.map_apply hm.measurable_mk hI]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [compl_mem_ae_iff.2 h0] with y hy
    refine ⟨fun h => ⟨y, ⟨h, hy⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, e⟩
    rw [← hinj hz.2 hy e]; exact hz.1
  refine Measure.ext fun B hB => ?_
  rw [key μ hn.1 (Measure.le_add_right le_rfl).absolutelyContinuous B hB,
    key ν hn.2 (Measure.le_add_left le_rfl).absolutelyContinuous B hB, l1, l2]

/-- Two pairs with the same first law and the same kind of second law. -/
theorem pair_unique {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {F G : Ω → Curve} {F' G' : Ω' → Curve} (h : Conditional P F G (SecondWall k a b s))
    (h' : Conditional P' F' G' (SecondWall k a b s)) (e : P.map F = P'.map F') (hF : ∀ᵐ c ∂P.map F, c.Simple ∧ halfChord c) :
    P.map (fun ω => (F ω, G ω)) = P'.map (fun ω => (F' ω, G' ω)) := by
  obtain ⟨K, hK, hR⟩ := h
  obtain ⟨K', hK', hR'⟩ := h'
  obtain ⟨κ, m1, e1, l1⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨κ', m2, e2, l2⟩ := N1_1.map_pair_eq_compProd hK'
  rw [l1, l2, ← e]
  refine Measure.compProd_congr ?_
  rw [← e] at e2 hR'
  filter_upwards [e1, e2, hR, hR', hF] with c h1 h2 h3 h4 h5
  rw [h1, h2]
  exact second_unique h5 h3 h4

/-- **Two rays of a fan**: given the first one the second one is a second wall on its right. -/
theorem fan_second {γ T x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) (hx : x ∈ Ioo 0 T) (hxy : y < x) :
    Conditional (fanData γ T).law (S13F.ray γ T y) (S13F.ray γ T x) (SecondWall (γ ^ 2) (x - y - 2) (T - x - 2) .right) := by
  have := S13F.prob_fan hγ T
  have hm := S13F.measurable_ray hγ hx
  have h0 := S13F.given_base (T := T) hγ hy
  let e : {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} := ⟨(), hxy⟩
  have hs : ∀ i : Unit, (fun _ : Unit => x) i ∈ Ioo 0 T := fun _ => hx
  refine ⟨fun c => (S13F.base γ T y c).map (S13F.ray γ T x), ⟨h0.1, hm.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩, ?_⟩
  · exact (Measure.measurable_map _ hm).comp_aemeasurable h0.2.2.1
  · exact ae_of_all _ fun c => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  · have h1 := h0.2.2.2.2 A (S13F.ray γ T x ⁻¹' B) hA (hm hB)
    simp only [Measure.map_apply hm hB]
    exact h1
  · filter_upwards [S13F.base_given (x := fun _ : Unit => x) hγ hy hs] with c hc
    have h1 := S13F.curves_of_field hγ hs hc .right
    have hR := S13F.measurable_sideRays (y := y) hγ hs .right
    set ν := (S13F.base γ T y c).map (S13F.sideRays γ T y (fun _ : Unit => x) .right) with hν
    have he : Measurable fun r : {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} → Curve => r e := measurable_pi_apply e
    have e1 : (S13F.base γ T y c).map (S13F.ray γ T x) = ν.map fun r => r e := by
      rw [hν, Measure.map_map he hR]; rfl
    rw [e1]
    have := h1.prob
    -- readings of the one ray are readings of the family
    have back : ∀ {Y : Type} {_ : MeasurableSpace Y} (g : Curve → Y), AEMeasurable (fun r => g (r e)) ν → AEMeasurable g (ν.map fun r => r e) := by
      intro Y _ g hg
      have : Unique {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} := ⟨⟨e⟩, fun i => Subtype.ext rfl⟩
      let E := MeasurableEquiv.funUnique {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} Curve
      have hE : (fun r : {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} → Curve => r e) = E := by
        funext r; exact congrArg r (Subsingleton.elim _ _)
      rw [hE, E.measurableEmbedding.aemeasurable_map_iff, ← hE]; exact hg
    have hbr : ∀ p : Pocket, p.ofChord c → p.side = .right → HasLawOn (ν.map fun r => r e) p.branch (adjLaw (γ ^ 2) (x - y - 2) (T - x - 2)) := by
      intro p hp hs'
      have h2 := h1.pocket p hp hs'
      have hsub : x - y ∈ Ioo 0 (T - y) := ⟨by linarith, by linarith [hx.2]⟩
      have h3 : AEMeasurable (fun r => p.branch (r e)) ν := (aemeasurable_pi_iff.1 h2.1) e
      refine ⟨back _ h3, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable (back _ h3) he.aemeasurable]
      have h4 := congrArg (Measure.map fun r => r e) h2.2
      rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable h2.1] at h4
      refine Eq.trans h4 ?_
      have h5 := (S13F.ray_law hγ hsub).2
      rw [show T - y - (x - y) - 2 = T - x - 2 by ring] at h5
      rw [← h5]
      have h6 : Measurable fun (h : HField) (i : {i : Unit // S13F.Beyond .right y ((fun _ => x) i)}) => S13F.ray γ (T - y) (x - y) h :=
        measurable_pi_iff.2 fun i => S13F.measurable_ray hγ hsub
      exact Measure.map_map he h6
    refine ⟨(Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance, ?_, hbr, fun n p hp hinj => ?_⟩
    · have h2 : ∀ᵐ r ∂ν, Pasted c (r e) .right := h1.pasted.mono fun r hr => hr e
      have : Unique {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} := ⟨⟨e⟩, fun i => Subtype.ext rfl⟩
      let E := MeasurableEquiv.funUnique {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} Curve
      have hE : (fun r : {i : Unit // S13F.Beyond .right y ((fun _ => x) i)} → Curve => r e) = E := by
        funext r; exact congrArg r (Subsingleton.elim _ _)
      have e3 : ν.map (fun r => r e) = ν.map E := congrArg (fun g => ν.map g) hE
      rw [e3]
      exact E.measurableEmbedding.ae_map_iff.2 h2
    · have h2 := (h1.across n p hp hinj).comp (fun _ r => r e) fun _ => he
      exact S13F.indep_factor (g := fun i r => (p i).branch (r e)) he (fun i => (hbr _ (hp i).1 (hp i).2).1) h2 fun i => .rfl

/-- **The pair of walls is a fan** if both side weights are positive. -/
theorem pair_law {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂)
    [IsProbabilityMeasure (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)] (h1 : 0 < sideW γ ρ₁) (h2 : 0 < sideW γ ρ₂) (hw : 0 < midW γ) :
    (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map bothWalls =
      (fanData γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)).law.map fun h =>
        (S13F.ray γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) (sideW γ ρ₁) h,
          S13F.ray γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) (sideW γ ρ₁ + midW γ) h) := by
  set T := sideW γ ρ₁ + midW γ + sideW γ ρ₂ with hT
  have := S13F.prob_fan hγ T
  obtain ⟨a1, -, a3, -⟩ := S28C2.walls_outward γ ρ₁ ρ₂ hγ h₁ h₂
  have hy : sideW γ ρ₁ ∈ Ioo 0 T := ⟨h1, by rw [hT]; linarith⟩
  have hx : sideW γ ρ₁ + midW γ ∈ Ioo 0 T := ⟨by linarith, by rw [hT]; linarith⟩
  have h3 := fan_second hγ hy hx (by linarith)
  rw [show sideW γ ρ₁ + midW γ - sideW γ ρ₁ - 2 = midW γ - 2 by ring,
    show T - (sideW γ ρ₁ + midW γ) - 2 = sideW γ ρ₂ - 2 by rw [hT]; ring] at h3
  have h4 := (S13F.ray_law hγ hy).2
  rw [show T - sideW γ ρ₁ - 2 = midW γ + sideW γ ρ₂ - 2 by rw [hT]; ring] at h4
  refine pair_unique (a3 h1 h2).1 h3 ((a1 h1).2.trans h4.symm) ?_
  refine (ae_map_iff (a1 h1).1 N5_3.measurable_simple_halfChord).2 ?_
  exact (S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).1.mono fun c hc => ⟨(hc.isWall .left).2.1, (hc.isWall .left).1⟩

end MoT.S28C4
