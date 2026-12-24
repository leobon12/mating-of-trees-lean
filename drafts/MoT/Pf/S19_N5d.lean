import MoT.SfcSides
import MoT.SfcCurve
import MoT.SrfGroup
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 19.N19.5, helper: the deterministic facts about the blocks of a half

1. `blocks_fill`: blocks visited one after the other, in the order of their labels, and filling all but a null set of
   times. The block `i` begins at the sum `S` of the lengths of the earlier time sets, its times lie in
   `(S, S + length)` and fill it up to a null set.
2. `area_filled`: if the clock is the area, the part of the block filled up to the time `v` has area equal to the length of
   the set of its times up to `v`.
3. `isBlock_mulDec`, `isHalf_mulDec`: a block and a half stay one after dilating each chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5d
open MoT MoT.Sfc

theorem blocks_fill {ι : Type} [Countable ι] (l : ι → ℝ) (I : ι → Set ℝ)
    (hopen : ∀ i, IsOpen (I i)) (hpos : ∀ i, I i ⊆ Ioi 0) (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hord : ∀ i j, l i < l j → ∀ s ∈ I i, ∀ s' ∈ I j, s < s')
    (hlab : ∀ i j, i ≠ j → (I i).Nonempty → (I j).Nonempty → l i ≠ l j)
    (hnull : volume (Ioi (0 : ℝ) \ ⋃ i, I i) = 0) (i : ι) :
    let S : ℝ≥0∞ := ∑' j, if l j < l i then volume (I j) else 0
    (∀ v ∈ I i, S ≠ ⊤ ∧ S.toReal < v ∧ ENNReal.ofReal v < S + volume (I i) ∧
        v = S.toReal + (volume (I i ∩ Ioc 0 v)).toReal) ∧
      volume ({w : ℝ | S < ENNReal.ofReal w ∧ ENNReal.ofReal w < S + volume (I i)} \ I i) = 0 := by
  intro S
  set U : Set ℝ := ⋃ j : {j // l j < l i}, I j with hUdef
  set N : Set ℝ := Ioi (0 : ℝ) \ ⋃ k, I k with hNdef
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun j => (hopen j).measurableSet
  have hUS : volume U = S := by
    have hpw : Pairwise (Function.onFun Disjoint fun j : {j // l j < l i} => I j.1) :=
      fun j k hjk => hdisj j.1 k.1 fun h => hjk (Subtype.ext h)
    have hsum : volume U = ∑' j : {j // l j < l i}, volume (I j.1) :=
      measure_iUnion hpw fun j => (hopen j.1).measurableSet
    rw [hsum]
    refine (tsum_subtype {j | l j < l i} fun j => volume (I j)).trans (tsum_congr fun j => ?_)
    rw [Set.indicator_apply]
    rfl
  have hmemU : ∀ s ∈ U, ∃ k, l k < l i ∧ s ∈ I k := fun s hs => by
    obtain ⟨⟨k, hk⟩, hsk⟩ := mem_iUnion.1 hs
    exact ⟨k, hk, hsk⟩
  have hUmk : ∀ k, l k < l i → ∀ s ∈ I k, s ∈ U := fun k hk s hs => mem_iUnion.2 ⟨⟨k, hk⟩, hs⟩
  have hNU : ∀ A : Set ℝ, ∀ B : Set ℝ, A ⊆ B ∪ N → volume A ≤ volume B := fun A B h =>
    calc volume A ≤ volume (B ∪ N) := measure_mono h
      _ ≤ volume B + volume N := measure_union_le _ _
      _ = volume B := by rw [hnull, add_zero]
  refine ⟨fun v hv => ?_, ?_⟩
  · have hv0 : 0 < v := hpos i hv
    set J : Set ℝ := I i ∩ Ioc 0 v with hJdef
    have hJm : MeasurableSet J := (hopen i).measurableSet.inter measurableSet_Ioc
    have hUv : U ⊆ Ioc 0 v := fun s hs => by
      obtain ⟨k, hk, hsk⟩ := hmemU s hs
      exact ⟨hpos k hsk, (hord k i hk s hsk v hv).le⟩
    have hUJ : Disjoint U J := disjoint_left.2 fun s hs hsJ => by
      obtain ⟨k, hk, hsk⟩ := hmemU s hs
      exact disjoint_left.1 (hdisj k i fun h => (h ▸ hk).false) hsk hsJ.1
    have hsplit : Ioc 0 v ⊆ (U ∪ J) ∪ N := by
      intro s hs
      by_cases h : s ∈ ⋃ k, I k
      · obtain ⟨k, hsk⟩ := mem_iUnion.1 h
        refine Or.inl ?_
        by_cases hki : k = i
        · exact Or.inr ⟨hki ▸ hsk, hs⟩
        rcases lt_or_gt_of_ne (hlab k i hki ⟨s, hsk⟩ ⟨v, hv⟩) with hlt | hgt
        · exact Or.inl (hUmk k hlt s hsk)
        · exact absurd (hord i k hgt v hv s hsk) (not_lt.2 hs.2)
      · exact Or.inr ⟨hs.1, h⟩
    have heq : ENNReal.ofReal v = S + volume J := by
      have h1 : volume (Ioc (0 : ℝ) v) = volume (U ∪ J) :=
        le_antisymm (hNU _ _ hsplit) (measure_mono (union_subset hUv fun s hs => hs.2))
      rw [measure_union hUJ hJm, hUS, Real.volume_Ioc, sub_zero] at h1
      exact h1
    have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heq ▸ le_self_add)
    have hJt : volume J ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heq ▸ le_add_self)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen i) v hv
    set δ : ℝ := min (ε / 2) v with hδdef
    have hδ : 0 < δ := lt_min (half_pos hε) hv0
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδv : δ ≤ v := min_le_right _ _
    have hnear : ∀ s, v - δ < s → s < v + ε → s ∈ I i := fun s h1 h2 => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hJpos : 0 < volume J := by
      have hsub : Ioc (v - δ) v ⊆ J := fun s hs =>
        ⟨hnear s hs.1 (by linarith [hs.2]), by linarith [hs.1], hs.2⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioc, ENNReal.ofReal_pos]
      linarith
    have hJlt : volume J < volume (I i) := by
      have hd : Disjoint J (Ioo v (v + ε)) := disjoint_left.2 fun s hs hs' => not_lt.2 hs.2.2 hs'.1
      have hsub : J ∪ Ioo v (v + ε) ⊆ I i :=
        union_subset (fun s hs => hs.1) fun s hs => hnear s (by linarith [hs.1]) hs.2
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [measure_union hd measurableSet_Ioo, Real.volume_Ioo]
      exact ENNReal.lt_add_right hJt (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)
    refine ⟨hS, ?_, ?_, ?_⟩
    · rw [← ENNReal.lt_ofReal_iff_toReal_lt hS, heq]
      exact ENNReal.lt_add_right hS hJpos.ne'
    · rw [heq]
      exact ENNReal.add_lt_add_left hS hJlt
    · have := congrArg ENNReal.toReal heq
      rwa [ENNReal.toReal_ofReal hv0.le, ENNReal.toReal_add hS hJt] at this
  · refine measure_mono_null (t := N) ?_ hnull
    rintro w ⟨⟨hw1, hw2⟩, hwi⟩
    have hw0 : 0 < w := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hw1)
    refine ⟨hw0, fun h => ?_⟩
    obtain ⟨j, hwj⟩ := mem_iUnion.1 h
    have hji : j ≠ i := fun h => hwi (h ▸ hwj)
    have hne : (I i).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he, measure_empty, add_zero] at hw2
      exact lt_asymm hw1 hw2
    rcases lt_or_gt_of_ne (hlab j i hji ⟨w, hwj⟩ hne) with hlt | hgt
    · have hsub : Ioc 0 w ⊆ U ∪ N := by
        intro s hs
        by_cases h : s ∈ ⋃ k, I k
        · obtain ⟨k, hsk⟩ := mem_iUnion.1 h
          refine Or.inl (hUmk k ?_ s hsk)
          by_cases hkj : k = j
          · exact hkj ▸ hlt
          rcases lt_or_gt_of_ne (hlab k j hkj ⟨s, hsk⟩ ⟨w, hwj⟩) with h1 | h1
          · exact h1.trans hlt
          · exact absurd (hord j k h1 w hwj s hsk) (not_lt.2 hs.2)
        · exact Or.inr ⟨hs.1, h⟩
      have := hNU _ _ hsub
      rw [hUS, Real.volume_Ioc, sub_zero] at this
      exact absurd hw1 (not_lt.2 this)
    · have hd : Disjoint U (I i) := disjoint_left.2 fun s hs hsi => by
        obtain ⟨k, hk, hsk⟩ := hmemU s hs
        exact disjoint_left.1 (hdisj k i fun h => (h ▸ hk).false) hsk hsi
      have hsub : U ∪ I i ⊆ Ioc 0 w := by
        refine union_subset (fun s hs => ?_) fun s hs => ⟨hpos i hs, (hord i j hgt s hs w hwj).le⟩
        obtain ⟨k, hk, hsk⟩ := hmemU s hs
        exact ⟨hpos k hsk, (hord k j (hk.trans hgt) s hsk w hwj).le⟩
      have := measure_mono (μ := volume) hsub
      rw [measure_union hd (hopen i).measurableSet, hUS, Real.volume_Ioc, sub_zero] at this
      exact absurd hw2 (not_lt.2 this)

theorem area_filled {μ : Measure ℂ} {c : Contour} (hm : MeasureTime μ c) (a : ℝ) (e : Side)
    {ι : Type} [Countable ι] (V : ι → Set Sph) (I : ι → Set ℝ)
    (hI : ∀ i, I i = {s : ℝ | 0 < s ∧ pt (c.η (a + e.sign * s)) ∈ V i})
    (hopen : ∀ i, IsOpen (I i)) (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hnull : volume (Ioi (0 : ℝ) \ ⋃ i, I i) = 0) (i : ι) (v : ℝ) :
    μ (pt ⁻¹' V i ∩ (fun s => c.η (a + e.sign * s)) '' Icc 0 v) = volume (I i ∩ Ioc 0 v) := by
  set g : ℝ → ℂ := fun s => c.η (a + e.sign * s) with hg
  rcases lt_or_ge v 0 with hv | hv
  · rw [Icc_eq_empty (not_le.2 hv), image_empty, inter_empty, measure_empty,
      Ioc_eq_empty (not_lt.2 hv.le), inter_empty, measure_empty]
  have himg : ∀ p q : ℝ, p ≤ q → μ (g '' Icc p q) = ENNReal.ofReal (q - p) := by
    intro p q hpq
    have hsign : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
    rcases hsign with h | h
    · have h1 : g '' Icc p q = c.interval (a - q) (a - p) := by
        have : g = c.η ∘ fun s => a - s := by
          funext s
          simp [hg, h, sub_eq_add_neg]
        rw [this, image_comp, image_const_sub_Icc]
        rfl
      rw [h1, hm _ _ (by linarith)]
      congr 1
      ring
    · have h1 : g '' Icc p q = c.interval (a + p) (a + q) := by
        have : g = c.η ∘ fun s => a + s := by
          funext s
          simp [hg, h]
        rw [this, image_comp, image_const_add_Icc]
        rfl
      rw [h1, hm _ _ (by linarith)]
      congr 1
      ring
  have hle : ∀ J : Set ℝ, μ (g '' J) ≤ volume J := by
    intro J
    have h : OuterMeasure.comap g μ.toOuterMeasure ≤ StieltjesFunction.id.outer := by
      rw [StieltjesFunction.outer]
      refine OuterMeasure.le_ofFunction.2 fun s => ?_
      rw [StieltjesFunction.length_eq]
      refine le_iInf fun p => le_iInf fun q => le_iInf fun hs => ?_
      have hs' : s ⊆ Ioc p q := fun x hx => hs ⟨hx, fun hb => not_isBot x hb⟩
      rw [OuterMeasure.comap_apply]
      rcases le_or_gt p q with hpq | hpq
      · exact (measure_mono (image_mono (hs'.trans Ioc_subset_Icc_self))).trans (himg p q hpq).le
      · have : s = ∅ := subset_empty_iff.1 (hs'.trans (Ioc_eq_empty (not_lt.2 hpq.le)).subset)
        simp [this]
    have h' := h J
    rw [OuterMeasure.comap_apply] at h'
    rw [Real.volume_eq_stieltjes_id, StieltjesFunction.measure]
    exact h'
  set J : Set ℝ := I i ∩ Ioc 0 v with hJdef
  have hJm : MeasurableSet J := (hopen i).measurableSet.inter measurableSet_Ioc
  have hJI : J ⊆ Icc 0 v := fun s hs => Ioc_subset_Icc_self hs.2
  have h1 : g '' J ⊆ pt ⁻¹' V i ∩ g '' Icc 0 v := by
    rintro _ ⟨s, hs, rfl⟩
    have h := hs.1
    rw [hI] at h
    exact ⟨h.2, s, hJI hs, rfl⟩
  have h2 : pt ⁻¹' V i ∩ g '' Icc 0 v ⊆ g '' J ∪ g '' Icc 0 0 := by
    rintro _ ⟨hx, s, hs, rfl⟩
    rcases hs.1.lt_or_eq with h | h
    · refine Or.inl ⟨s, ⟨?_, h, hs.2⟩, rfl⟩
      rw [hI]
      exact ⟨h, hx⟩
    · exact Or.inr ⟨s, ⟨h.le, h.ge⟩, rfl⟩
  have h0 : μ (g '' Icc 0 0) = 0 := by rw [himg 0 0 le_rfl, sub_self, ENNReal.ofReal_zero]
  have hA : μ (pt ⁻¹' V i ∩ g '' Icc 0 v) = μ (g '' J) := by
    refine le_antisymm ?_ (measure_mono h1)
    calc _ ≤ μ (g '' J ∪ g '' Icc 0 0) := measure_mono h2
      _ ≤ μ (g '' J) + μ (g '' Icc 0 0) := measure_union_le _ _
      _ = μ (g '' J) := by rw [h0, add_zero]
  rw [hA]
  refine le_antisymm (hle J) ?_
  have hsum : volume J + volume (Icc 0 v \ J) = ENNReal.ofReal v := by
    have := measure_inter_add_sdiff (μ := volume) (Icc (0 : ℝ) v) hJm
    rwa [inter_eq_right.2 hJI, Real.volume_Icc, sub_zero] at this
  have hfin : volume (Icc 0 v \ J) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum ▸ le_add_self)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  rw [hsum]
  calc ENNReal.ofReal v = μ (g '' Icc 0 v) := by rw [himg 0 v hv, sub_zero]
    _ ≤ μ (g '' J ∪ g '' (Icc 0 v \ J)) := by
        rw [← image_union, union_sdiff_cancel hJI]
    _ ≤ μ (g '' J) + μ (g '' (Icc 0 v \ J)) := measure_union_le _ _
    _ ≤ μ (g '' J) + volume (Icc 0 v \ J) := by gcongr; exact hle _

theorem isBlock_mulDec {γ : ℝ} {h : PlaneField} {A : Curve} {V : Region} (hpole : pole ∉ V) {p : Dec hWin 1}
    (hp : IsBlock γ h A V p) {t : ℝ} (ht : 0 < t) : IsBlock γ h A V (mulDec γ (t : ℂ) p) := by
  obtain ⟨f, x, y, hf, h1, h2, h3, h4, h5⟩ := hp
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have htc : (t : ℂ)⁻¹ = ((t⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv t).symm
  set m : SphereMap := atInfinity (mulChart (t : ℂ)) with hmdef
  set n : SphereMap := atInfinity (mulChart (t : ℂ)⁻¹) with hndef
  have hmc : Continuous m := continuous_mulSph ht0
  have hnc : Continuous n := continuous_mulSph (inv_ne_zero ht0)
  have hmn : m ∘ n = id := by rw [hmdef, hndef, mulSph_comp, mul_inv_cancel₀ ht0, mulSph_one]
  have hnm : n ∘ m = id := by rw [hmdef, hndef, mulSph_comp, inv_mul_cancel₀ ht0, mulSph_one]
  have hhalf : ∀ s : ℝ, 0 < s → MapsTo (atInfinity (mulChart (s : ℂ))) half half := by
    intro s hs
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(s : ℂ) * z, ?_, rfl⟩
    show (0 : ℝ) < ((s : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hs hz
  have hm1 : MapsTo m half half := hhalf t ht
  have hn1 : MapsTo n half half := by
    rw [hndef, htc]
    exact hhalf _ (inv_pos.2 ht)
  have hmC : MapsTo m (closure half) (closure half) := hm1.closure hmc
  have hnC : MapsTo n (closure half) (closure half) := hn1.closure hnc
  have hbij : BijOn m half half :=
    InvOn.bijOn ⟨fun z _ => congrFun hnm z, fun z _ => congrFun hmn z⟩ hm1 hn1
  have hK : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
  have hf' : ChordChart (f ∘ m) V x y := by
    refine ⟨⟨⟨hf.1.1.1, hf.1.1.2.1, hf.1.1.2.2.1.comp hbij, hf.1.1.2.2.2.1.comp hmc.continuousOn hm1,
      fun z hz hne => ?_⟩, hf.1.2.comp hmc.continuousOn hmC⟩,
      (show f (pt ((t : ℂ) * 0)) = x by rw [mul_zero]; exact hf.2.1), hf.2.2⟩
    have hz' : pt ((t : ℂ) * z) ∈ half := hm1 hz
    have hd : DifferentiableAt ℂ (localCoord f) ((t : ℂ) * z) := hf.1.1.2.2.2.2 _ hz' hne
    exact hd.comp z (differentiableAt_id.const_mul (t : ℂ))
  have hcc := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hf
  have hc : Conf (localCoord f) hWin ⊤ := ⟨hcc.1, hcc.2.2.1, fun _ _ => mem_univ _⟩
  set b : Curve := p.2 0 with hbdef
  have hbt : ContinuousOn n b.trace := hnc.continuousOn
  refine ⟨f ∘ m, x, y, hf', ?_, ?_, ?_, ?_, ?_⟩
  · show chg γ hWin (mulChart (t : ℂ)) p.1 = chg γ hWin (localCoord (f ∘ m)) h
    rw [h1, chg_comp γ hc (conf_mul_half ht)]
    rfl
  · show (b.map n).start = pt 0
    rw [IGBlueprint.Lib.N62_6Fin.start_map' hbt, h2]
    show pt ((t : ℂ)⁻¹ * 0) = pt 0
    rw [mul_zero]
  · show (b.map n).finish = pole
    rw [IGBlueprint.Lib.N62_6Fin.finish_map' hbt, h3]
    rfl
  · show (b.map n).trace = closure half
    rw [IGBlueprint.Lib.N62_6Fin.trace_map' hbt, h4]
    refine Subset.antisymm (mapsTo_iff_image_subset.1 hnC) fun z hz => ?_
    exact ⟨m z, hmC hz, congrFun hnm z⟩
  · show (b.map n).map (f ∘ m) = A.inBlock V
    rw [IGBlueprint.Lib.N17_2Chart.map_map hK hK h4.subset hnc.continuousOn hnC
      (hf.1.2.comp hmc.continuousOn hmC)]
    have : (f ∘ m) ∘ n = f := by rw [Function.comp_assoc, hmn, Function.comp_id]
    rw [this, h5]

theorem isHalf_mulDec {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)}
    (hr : IsHalf γ h c a e r) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    IsHalf γ h c a e (fun n => (r n).map fun q => (q.1, mulDec γ (t n : ℂ) q.2)) := by
  obtain ⟨V, h1, h2⟩ := hr
  have hsome : ∀ k, ((r k).map fun q => (q.1, mulDec γ (t k : ℂ) q.2)).isSome = (r k).isSome :=
    fun k => Option.isSome_map ..
  refine ⟨V, fun k lab p hk => ?_, fun W hW => ?_⟩
  · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨hcomp, hl, hblock⟩ := h1 k q.1 q.2 (by rw [hq])
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
    refine ⟨hcomp, hl, isBlock_mulDec ?_ hblock (ht k)⟩
    intro hpole
    obtain ⟨z, hz, hVz⟩ := hcomp
    rw [hVz] at hpole
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hpole
    exact OnePoint.coe_ne_infty w hw
  · simp only [hsome]
    exact h2 W hW

end MoT.Pf.S19_N5d
