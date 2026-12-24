import MoT.Pf.S19_Scalb
import MoT.Pf.S17_N7
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_N7a
import MoT.Pf.S18_main

/-!
# 19.N19.7, scaling of the increments

`n19_7_scale`: the pair of increments over the time `c ^ 2` has the law of `c` times the pair over the time `1`.

The text: "Scaling: `h + b`". Adding `b = 2 log c / γ` to the field multiplies the quantum clock by `c ^ 2` and the lengths by
`c`, and the law of the field is that of `h` up to a similarity. The proof:

* in the pair space of the field and the curve, the increments from a typical time `s` are unchanged by a similarity applied to
  the field and undone on the curve, and the curve has the same law after it;
* hence the probability, over the curve, that the increments lie in a set is a function of the field unchanged by almost every
  similarity, at `h` and at `h + b`. It is not known to be measurable off the law of `h`: the two sets of rerooted fields on
  which it is above and below a level are analytic and disjoint, so a Borel set separates them (`law_shift`);
* `map_shift_eq` then gives the same integral at `h` and at `h + b`, and stationarity moves the time `s` to `0`.

This is a REDUCTION: `#print axioms` shows `sorryAx` through these statements, which are not yet proved:
`MoT.Sfc.prop19_1`, `MoT.Sfc.lemma18_1`, `MoT.Sfc.quantum_clock`, `MoT.Sfc.item1_10`, `MoT.Sfc.curveLaw_balls`,
`MoT.cone_shift`, `MoT.ae_wedge_area_length`, `MoT.exists_latC`, `MoT.S19.n19_3_blocks`, `MoT.S19.n19_5_reading`,
and `anc_3_1`, `anc_3_text_fields`, `anc_4_text_level`, `anc_4_text_decay`, `anc_5_text_spaces` in `MoT.Anc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Pf.S19_Scal

open IGBlueprint.Lib MoT.Pf.S17_N7 MoT.Pf.S19_N7

/-! ## The separation step -/

/-- The similarity of the plane applied to a field. -/
def act (γ : ℝ) (a : ℂ) (g : PlaneField) : PlaneField := chg γ ⊤ (mulChart (nz a)) g

theorem measurable_act (γ : ℝ) : Measurable fun p : ℂ × PlaneField => act γ p.1 p.2 := measurable_chg_mul γ

theorem act_of {γ : ℝ} {a : ℂ} (ha : a ≠ 0) (g : PlaneField) : act γ a g = chg γ ⊤ (mulChart a) g := by
  unfold act
  rw [nz_of ha]

/-- `G` is read at many similar copies of `y` by `G1 y`, at many similar copies of `y + b` by `G2 y`: then `G1` and `G2` have
the same law. Nothing is asked of the measurability of `G`. -/
theorem law_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (b : ℝ) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    (G G1 G2 : PlaneField → ℝ≥0∞) (m1 : Measurable G1) (m2 : Measurable G2)
    (E : Set (ℂ × PlaneField)) (mE : MeasurableSet E)
    (h1 : ∀ a y, (a, y) ∈ E → G (act γ a y) = G1 y)
    (h2 : ∀ a y, (a, y) ∈ E → G (act γ a (shift y b)) = G2 y)
    (hfull : ∀ᵐ y ∂coneField γ (4 - γ ^ 2), ∀ᵐ a : ℂ, (a, y) ∈ E) :
    (coneField γ (4 - γ ^ 2)).map G1 = (coneField γ (4 - γ ^ 2)).map G2 := by
  set H := coneField γ (4 - γ ^ 2) with hH
  haveI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨τ, hbor, hpol⟩ := StandardBorelSpace.polish (α := PlaneField)
  letI := τ
  haveI := hbor
  haveI := hpol
  have msh : Measurable fun g : PlaneField => shift g b := Lib.N25_2.measurable_add_fld _
  have huniv : H.map G1 univ = H.map G2 univ := by
    rw [Measure.map_apply m1 MeasurableSet.univ, Measure.map_apply m2 MeasurableSet.univ, preimage_univ, preimage_univ]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  suffices key : H.map G1 (Ioi t) = H.map G2 (Ioi t) by
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), huniv, key]
  rw [Measure.map_apply m1 measurableSet_Ioi, Measure.map_apply m2 measurableSet_Ioi]
  have m0 : Measurable fun p : ℂ × PlaneField => act γ p.1 p.2 := measurable_act γ
  have mb : Measurable fun p : ℂ × PlaneField => act γ p.1 (shift p.2 b) :=
    m0.comp (measurable_fst.prodMk (msh.comp measurable_snd))
  have an : ∀ (S : Set ℝ≥0∞), MeasurableSet S → AnalyticSet
      ((fun p : ℂ × PlaneField => act γ p.1 p.2) '' (E ∩ (fun p => G1 p.2) ⁻¹' S) ∪
        (fun p : ℂ × PlaneField => act γ p.1 (shift p.2 b)) '' (E ∩ (fun p => G2 p.2) ⁻¹' S)) := fun S hS => by
    have a1 := (mE.inter ((m1.comp measurable_snd) hS)).analyticSet_image m0
    have a2 := (mE.inter ((m2.comp measurable_snd) hS)).analyticSet_image mb
    rw [union_eq_iUnion]
    exact AnalyticSet.iUnion fun i => by cases i <;> assumption
  have val : ∀ (S : Set ℝ≥0∞), ∀ x ∈ (fun p : ℂ × PlaneField => act γ p.1 p.2) '' (E ∩ (fun p => G1 p.2) ⁻¹' S) ∪
      (fun p : ℂ × PlaneField => act γ p.1 (shift p.2 b)) '' (E ∩ (fun p => G2 p.2) ⁻¹' S), G x ∈ S := by
    rintro S x (⟨p, ⟨hp, hS⟩, rfl⟩ | ⟨p, ⟨hp, hS⟩, rfl⟩)
    · show G (act γ p.1 p.2) ∈ S
      rw [h1 _ _ hp]
      exact hS
    · show G (act γ p.1 (shift p.2 b)) ∈ S
      rw [h2 _ _ hp]
      exact hS
  obtain ⟨B, hsub, hdis, hB⟩ := (an (Ioi t) measurableSet_Ioi).measurablySeparable (an (Iic t) measurableSet_Iic)
    (disjoint_left.2 fun x hx hx' => not_lt.2 (show G x ≤ t from val (Iic t) x hx') (show t < G x from val (Ioi t) x hx))
  -- the fields with many similar copies in `B`
  set V : PlaneField → Set ℂ := fun y => {a | a ≠ 0 ∧ chg γ ⊤ (mulChart a) y ∈ B} with hV
  set A : Set PlaneField := {y | volume (V y) ≠ 0} with hA
  have mA : MeasurableSet A := by
    set S : Set (PlaneField × ℂ) := {p | p.2 ≠ 0 ∧ act γ p.2 p.1 ∈ B} with hS
    have mS : MeasurableSet S :=
      (measurable_snd (measurableSet_singleton (0 : ℂ))).compl.inter ((m0.comp measurable_swap) hB)
    have e : A = (fun y => volume (Prod.mk y ⁻¹' S)) ⁻¹' {0}ᶜ := by
      ext y
      have : V y = Prod.mk y ⁻¹' S := by
        ext a
        by_cases ha : a = 0
        · simp [hV, hS, ha]
        · simp [hV, hS, ha, act_of ha]
      simp [hA, this]
    rw [e]
    exact measurable_measure_prodMk_left mS (measurableSet_singleton 0).compl
  have invA : ∀ (c : ℂ), c ≠ 0 → ∀ y, (chg γ ⊤ (mulChart c) y : PlaneField) ∈ A ↔ y ∈ A := by
    intro c hc y
    have e : V (chg γ ⊤ (mulChart c) y) = mulChart c ⁻¹' V y := by
      ext a
      by_cases ha : a = 0
      · simp [hV, ha, mulChart]
      · simp only [hV, mem_setOf_eq, mem_preimage]
        rw [chg_chg γ ha hc]
        simp [mulChart, ha, hc]
    simp only [hA, mem_setOf_eq, e, ne_eq, volume_preimage_mul hc]
  set F : PlaneField → ℝ≥0∞ := A.indicator 1 with hF
  have mF : Measurable F := measurable_one.indicator mA
  have inv : ∀ y : PlaneField, ∀ c : ℂ, c ≠ 0 → F (chg γ ⊤ (mulChart c) y) = F y := fun y c hc => by
    simp only [hF, indicator_apply, Pi.one_apply, invA c hc y]
  have key := map_shift_eq hγ b F mF (ae_of_all _ inv) (ae_of_all _ fun y => inv (shift y b))
  have key' := congrArg (fun μ : Measure ℝ≥0∞ => μ {1}) key
  have pre : ∀ f : PlaneField → PlaneField, (fun y => F (f y)) ⁻¹' {1} = f ⁻¹' A := fun f => by
    ext y
    by_cases h : f y ∈ A <;> simp [hF, h]
  have mFs : Measurable fun y => F (shift y b) := mF.comp msh
  have mem : ∀ (y z : PlaneField) (v : ℝ≥0∞), (∀ᵐ a : ℂ, (a, y) ∈ E) →
      (∀ a, (a, y) ∈ E → G (act γ a z) = v) →
      (∀ a, (a, y) ∈ E → t < v → act γ a z ∈ B) →
      (∀ a, (a, y) ∈ E → v ≤ t → act γ a z ∉ B) → (z ∈ A ↔ t < v) := by
    intro y z v hy _ hin hout
    by_cases ht : t < v
    · refine iff_of_true ?_ ht
      intro h0
      have : ∀ᵐ a : ℂ, False := by
        filter_upwards [hy, Measure.ae_ne volume (0 : ℂ), measure_eq_zero_iff_ae_notMem.1 h0] with a ha ha0 hn
        exact hn ⟨ha0, act_of (γ := γ) ha0 z ▸ hin a ha ht⟩
      exact this.exists.elim fun _ h => h
    · refine iff_of_false (fun h => h ?_) ht
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hy] with a ha hmem
      exact hout a ha (not_lt.1 ht) (act_of (γ := γ) hmem.1 z ▸ hmem.2)
  have e1 : H (G1 ⁻¹' Ioi t) = H A := by
    refine measure_congr ?_
    filter_upwards [hfull] with y hy
    refine propext (mem y y (G1 y) hy (fun a ha => h1 a y ha) (fun a ha ht => ?_) (fun a ha ht hmem => ?_)).symm
    · exact hsub (Or.inl ⟨(a, y), ⟨ha, ht⟩, rfl⟩)
    · exact disjoint_left.1 hdis (Or.inl ⟨(a, y), ⟨ha, ht⟩, rfl⟩) hmem
  have e2 : H (G2 ⁻¹' Ioi t) = H ((fun y => shift y b) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hfull] with y hy
    refine propext (mem y (shift y b) (G2 y) hy (fun a ha => h2 a y ha) (fun a ha ht => ?_) (fun a ha ht hmem => ?_)).symm
    · exact hsub (Or.inr ⟨(a, y), ⟨ha, ht⟩, rfl⟩)
    · exact disjoint_left.1 hdis (Or.inr ⟨(a, y), ⟨ha, ht⟩, rfl⟩) hmem
  rw [e1, e2]
  rw [Measure.map_apply mFs (measurableSet_singleton 1), Measure.map_apply mF (measurableSet_singleton 1),
    pre fun y => shift y b] at key'
  have := pre id
  simp only [id_eq, preimage_id_eq] at this
  rw [show F ⁻¹' {1} = A from this] at key'
  exact key'.symm

/-! ## The pathwise identities -/

theorem moves_shift {γ : ℝ} {g : PlaneField} (hg : Moves γ g) (b : ℝ) : Moves γ (shift g b) := by
  intro a ha b' B hB
  have hsum : shift (shift g b) b' = shift g (b + b') := Lib.N21_2.shift_shift _ _ _
  have hone : ∀ (v : ℝ) (S : Set ℂ), MeasurableSet S → planeArea γ (shift g v) S =
      ENNReal.ofReal (Real.exp (γ * v)) * planeArea γ g S := fun v S hS => by
    have h := hg 1 one_ne_zero v S hS
    have e : mulChart (1 : ℂ) = id := funext fun z => one_mul z
    rwa [e, chg_id, image_id] at h
  have hmB : MeasurableSet (mulChart a '' B) := by
    have e : mulChart a '' B = mulChart a⁻¹ ⁻¹' B := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        show a⁻¹ * (a * w) ∈ B
        rwa [inv_mul_cancel_left₀ ha]
      · exact fun h => ⟨_, h, mul_inv_cancel_left₀ ha z⟩
    rw [e]
    exact (measurable_const_mul _) hB
  rw [hsum, hg a ha (b + b') B hB, hone b _ hmB, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

theorem dil_dil {a : ℂ} (ha : a ≠ 0) (c : Contour) : dil a (dil a⁻¹ c) = c := by
  unfold dil retime dilate
  cases c with | mk η =>
  congr 1
  funext t
  simp only [Function.comp, inv_inv]
  rw [inv_mul_cancel_left₀ ha, map_inv₀, inv_mul_cancel_left₀ (Complex.normSq_pos.2 ha).ne']

/-- The facts on the walks at the two times `u < v` which the identities use. -/
structure Two (γ : ℝ) (y : PlaneField) (η : Contour) (u v : ℝ) : Prop where
  ne : u ≠ v
  single : ∀ r, r = u ∨ r = v → η.η ⁻¹' {η.η r} = {r}
  ends : ∀ r, r = u ∨ r = v → ∀ i, (walk (γ ^ 2) η r i).start = pt (η.η r) ∧ (walk (γ ^ 2) η r i).finish = pole
  merge : ∀ i, IsLeast ((walk (γ ^ 2) η v i).tailPairs (walk (γ ^ 2) η u i))
    ((walk (γ ^ 2) η v i).merger (walk (γ ^ 2) η u i))
  common : ∀ r, r = u ∨ r = v → ∀ i,
    IsCommonLength γ y (walk (γ ^ 2) η r i) (wallLen γ y (walk (γ ^ 2) η r i))

theorem two_of_good {γ : ℝ} {y : PlaneField} {η : Contour} {S : Set ℝ} (H : GoodWalks γ y η S) {u v : ℝ} (hu : u ∈ S)
    (hv : v ∈ S) (huv : u ≠ v) : Two γ y η u v := by
  have mem : ∀ r, r = u ∨ r = v → r ∈ S := fun r hr => by
    rcases hr with rfl | rfl
    exacts [hu, hv]
  exact ⟨huv, fun r hr => H.single r (mem r hr), fun r hr i => ⟨(H.ends r (mem r hr) i).1, (H.ends r (mem r hr) i).2.1⟩,
    fun i => H.merge v hv u hu huv.symm i, fun r hr i => (H.common r (mem r hr) i).1⟩

/-- The increments of the field moved by `a`, along walks which are the walks at `u` and `v` moved by `a⁻¹`. -/
theorem incr_moved {γ : ℝ} {y w : PlaneField} {η κ : Contour} {u v u' v' : ℝ} {a : ℂ} (ha : a ≠ 0)
    (T : Two γ y η u v) (hu : ∀ i, walk (γ ^ 2) κ u' i = (walk (γ ^ 2) η u i).map (atInfinity (mulChart a⁻¹)))
    (hv : ∀ i, walk (γ ^ 2) κ v' i = (walk (γ ^ 2) η v i).map (atInfinity (mulChart a⁻¹)))
    (cw : ∀ r, r = u ∨ r = v → ∀ i,
      IsCommonLength γ w (walk (γ ^ 2) η r i) (wallLen γ w (walk (γ ^ 2) η r i))) (i : Side) :
    increment γ (chg γ ⊤ (mulChart a) w) κ i u' v' = netLen γ w (walk (γ ^ 2) η v i) (walk (γ ^ 2) η u i) := by
  have eu := T.ends u (Or.inl rfl) i
  have ev := T.ends v (Or.inr rfl) i
  have ns : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  unfold increment
  rw [hu i, hv i]
  refine netLen_dil ha ev.2 eu.2 ?_ ?_ ?_ (T.merge i) (cw v (Or.inr rfl) i) (cw u (Or.inl rfl) i)
  · rw [ev.1, ev.2]
    exact ns _
  · rw [eu.1, eu.2]
    exact ns _
  · rw [ev.1, eu.1]
    intro h
    have h' : η.η v = η.η u := OnePoint.coe_injective h
    have : v ∈ η.η ⁻¹' {η.η u} := h'
    rw [T.single u (Or.inl rfl), mem_singleton_iff] at this
    exact T.ne this.symm

theorem Dx_dil {γ : ℝ} {y : PlaneField} {ξ : Contour} (hm : Moves γ y) (hg : Good γ y ξ) (hξ : ξ.areaTime)
    {u v : ℝ} (T : Two γ y (quantumCurve γ y ξ) u v) {a : ℂ} (ha : a ≠ 0)
    (hcov : ∀ r, r = u ∨ r = v → (a, rootAt ((qc γ y ξ).η r) ξ) ∈ covSet γ) :
    D γ (chg γ ⊤ (mulChart a) y) (quantumCurve γ (chg γ ⊤ (mulChart a) y) (dil a ξ)) u v =
      D γ y (quantumCurve γ y ξ) u v := by
  have hd := (good_dil hm hg ha).2
  have hq := qc_good hg
  obtain ⟨hp, τ, hτ⟩ := hg
  have hη : quantumCurve γ y ξ = retime ξ τ.symm := quantumCurve_eq τ hτ
  have key : ∀ r, r = u ∨ r = v → ∀ i, walk (γ ^ 2) (dilate a⁻¹ (quantumCurve γ y ξ)) r i =
      (walk (γ ^ 2) (quantumCurve γ y ξ) r i).map (atInfinity (mulChart a⁻¹)) := fun r hr i => by
    have h1 : ξ.η ⁻¹' {ξ.η (τ.symm r)} = {τ.symm r} := by
      have s := T.single r hr
      rw [hη] at s
      ext x
      have : τ x ∈ (retime ξ τ.symm).η ⁻¹' {(retime ξ τ.symm).η r} ↔ x ∈ ξ.η ⁻¹' {ξ.η (τ.symm r)} := by
        simp [retime]
      rw [← this, s, mem_singleton_iff, mem_singleton_iff, ← τ.symm.injective.eq_iff, τ.symm_apply_apply]
    have h2 : rootAt ((qc γ y ξ).η r) ξ = reroot ξ (τ.symm r) := by
      rw [hq, hη]
      exact rootAt_eq hp h1
    have h3 := hcov r hr
    rw [h2, cov_iff ha (show Continuous fun s => ξ.η (τ.symm r + s) - ξ.η (τ.symm r) from
      (hp.1.comp (continuous_const.add continuous_id)).sub continuous_const)] at h3
    rw [hη]
    exact walk_dil ha hξ τ.symm r h3 i
  rw [hd]
  refine coord_ext fun i => ?_
  rw [coord_D, coord_D]
  exact incr_moved ha T (key u (Or.inl rfl)) (key v (Or.inr rfl)) T.common i

/-- The same for `h + b`: the increments over `[u', v']` are those of `h` over `[u' / c², v' / c²]`, times `c`. -/
theorem Dx_shift_dil {γ b c : ℝ} (hc : 0 < c) (hb1 : Real.exp (γ / 2 * b) = c) (hb2 : Real.exp (-γ * b) = (c ^ 2)⁻¹)
    {y : PlaneField} {ξ : Contour} (hm : Moves γ y) (hg : Good γ y ξ) (hξ : ξ.areaTime) {u v u' v' : ℝ}
    (hu' : (c ^ 2)⁻¹ * u' = u) (hv' : (c ^ 2)⁻¹ * v' = v) (T : Two γ y (quantumCurve γ y ξ) u v) {a : ℂ} (ha : a ≠ 0)
    (hcov : ∀ r, r = u ∨ r = v → (a, rootAt ((qc γ y ξ).η r) ξ) ∈ covSet γ) :
    D γ (chg γ ⊤ (mulChart a) (shift y b)) (quantumCurve γ (chg γ ⊤ (mulChart a) (shift y b)) (dil a ξ)) u' v' =
      c • D γ y (quantumCurve γ y ξ) u v := by
  obtain ⟨hg', hq'⟩ := good_shift hm hg b
  have hd := (good_dil (moves_shift hm b) hg' ha).2
  have hq := qc_good hg
  obtain ⟨hp, τ, hτ⟩ := hg
  have hη : quantumCurve γ y ξ = retime ξ τ.symm := quantumCurve_eq τ hτ
  have hc2 : (0 : ℝ) < (c ^ 2)⁻¹ := by positivity
  set sg : ℝ ≃o ℝ := (OrderIso.mulLeft₀ _ hc2).trans τ.symm with hsg
  have hsgr : ∀ r, sg r = τ.symm ((c ^ 2)⁻¹ * r) := fun r => rfl
  have hη' : quantumCurve γ (shift y b) ξ = retime ξ sg := by
    rw [hq', hη, hb2]
    rfl
  have key : ∀ r r', (r = u ∨ r = v) → (c ^ 2)⁻¹ * r' = r → ∀ i,
      walk (γ ^ 2) (dilate a⁻¹ (quantumCurve γ (shift y b) ξ)) r' i =
        (walk (γ ^ 2) (quantumCurve γ y ξ) r i).map (atInfinity (mulChart a⁻¹)) := fun r r' hr hrr i => by
    have h1 : ξ.η ⁻¹' {ξ.η (τ.symm r)} = {τ.symm r} := by
      have s := T.single r hr
      rw [hη] at s
      ext x
      have : τ x ∈ (retime ξ τ.symm).η ⁻¹' {(retime ξ τ.symm).η r} ↔ x ∈ ξ.η ⁻¹' {ξ.η (τ.symm r)} := by
        simp [retime]
      rw [← this, s, mem_singleton_iff, mem_singleton_iff, ← τ.symm.injective.eq_iff, τ.symm_apply_apply]
    have h2 : rootAt ((qc γ y ξ).η r) ξ = reroot ξ (τ.symm r) := by
      rw [hq, hη]
      exact rootAt_eq hp h1
    have h3 := hcov r hr
    rw [h2, cov_iff ha (show Continuous fun s => ξ.η (τ.symm r + s) - ξ.η (τ.symm r) from
      (hp.1.comp (continuous_const.add continuous_id)).sub continuous_const)] at h3
    have h4 : sg r' = τ.symm r := by rw [hsgr, hrr]
    rw [hη', walk_dil ha hξ sg r' (h4 ▸ h3) i, walk_retime (γ ^ 2) hξ sg r' i, h4, hη, walk_retime (γ ^ 2) hξ τ.symm r i]
  have cw : ∀ r, r = u ∨ r = v → ∀ i, IsCommonLength γ (shift y b) (walk (γ ^ 2) (quantumCurve γ y ξ) r i)
      (wallLen γ (shift y b) (walk (γ ^ 2) (quantumCurve γ y ξ) r i)) := fun r hr i => by
    have h := isCommonLength_shift (b := b) (T.ends r hr i).2 (T.common r hr i)
    rw [wallLen_eq h]
    exact h
  rw [hd]
  refine coord_ext fun i => ?_
  have e : coord i (c • D γ y (quantumCurve γ y ξ) u v) = c * increment γ y (quantumCurve γ y ξ) i u v := by
    cases i <;> rfl
  rw [coord_D, e, incr_moved ha T (key u u' (Or.inl rfl) hu') (key v v' (Or.inr rfl) hv') cw i,
    netLen_shift (T.ends v (Or.inr rfl) i).2 (T.ends u (Or.inl rfl) i).2 (T.common v (Or.inr rfl) i)
      (T.common u (Or.inl rfl) i), hb1]
  rfl

/-! ## A typical time -/

variable {γ : ℝ}

/-- For almost every field and curve, the curve rerooted at the point visited at the quantum time `r` is typical, for almost
every `r`. -/
theorem ae_typical (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)]
    (hQ : Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd) :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ r : ℝ,
      Typ γ (rootAt ((qc γ p.1 p.2).η r) p.2) := by
  set H := coneField γ (4 - γ ^ 2) with hH
  set L := curveLaw γ with hL
  have mW : MeasurableSet {q : (PlaneField × Contour) × ℝ | Typ γ (rootAt ((qc γ q.1.1 q.1.2).η q.2) q.1.2)} := by
    have m1 : Measurable fun q : (PlaneField × Contour) × ℝ => (qc γ q.1.1 q.1.2).η q.2 :=
      measurable_qc_eval hγ (fun q : (PlaneField × Contour) × ℝ => q.1.1) (fun q => q.1.2)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (fun q => q.2) measurable_snd
    exact (measurable_rootAt.comp (m1.prodMk (measurable_snd.comp measurable_fst))) (measurableSet_typ hγ)
  have h1 : ∀ᵐ p ∂H.prod L, Good γ p.1 p.2 ∧ planeArea γ p.1 = volume.map (quantumCurve γ p.1 p.2).η := by
    filter_upwards [ae_good hγ hQ, MoT.Pf.S17_N17_3.n17_3_area γ hγ _ _ _ hQ] with p a b
    exact ⟨a, b.1⟩
  have key : ∀ᵐ g ∂H, ∀ᵐ ξ ∂L, ∀ᵐ r : ℝ, Typ γ (rootAt ((qc γ g ξ).η r) ξ) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with g hg
    set μ := planeArea γ g with hμ
    have hs : SFinite μ := by
      obtain ⟨ξ0, h0⟩ := hg.exists
      rw [h0.2]
      infer_instance
    set V : Set (ℂ × Contour) := {q | Typ γ (rootAt q.1 q.2)} with hV
    have mV : MeasurableSet V := measurable_rootAt (measurableSet_typ hγ)
    have hz : ∀ z : ℂ, ∀ᵐ ξ ∂L, (z, ξ) ∈ V := fun z => by
      have mk := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
      have ht : ∀ᵐ ξ ∂L, Typ γ (reroot ξ (ξ.through z)) :=
        ae_of_ae_map (p := fun c => Typ γ c) mk.1 (by rw [mk.2]; exact ae_typ hγ)
      filter_upwards [ht, MoT.Pf.S17_N1.n17_1_once γ hγ z, curveLaw_good hγ] with ξ a b c
      have hz : ξ.η (ξ.through z) = z := by
        have : ξ.through z ∈ ξ.η ⁻¹' {z} := by rw [b]; rfl
        exact this
      have e : rootAt z ξ = reroot ξ (ξ.through z) := by
        conv_lhs => rw [← hz]
        refine rootAt_eq c.1.1 ?_
        rw [hz]
        exact b
      show Typ γ (rootAt z ξ)
      rw [e]
      exact a
    have h2 : ∀ᵐ ξ ∂L, ∀ᵐ z ∂μ, (z, ξ) ∈ V :=
      (Measure.ae_ae_comm (μ := μ) (ν := L) (p := fun z ξ => (z, ξ) ∈ V) mV).1 (ae_of_all _ hz)
    filter_upwards [h2, hg] with ξ a b
    have hc : Continuous (quantumCurve γ g ξ).η := by
      obtain ⟨hp, τ, hτ⟩ := b.1
      rw [quantumCurve_eq τ hτ]
      exact hp.1.comp τ.symm.continuous
    rw [b.2] at a
    rw [qc_good b.1]
    exact ae_of_ae_map hc.aemeasurable a
  refine (Measure.ae_prod_iff_ae_ae ?_).2 key
  have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) mW.compl
  exact this (measurableSet_singleton 0)

theorem qmp_div {k : ℝ} (hk : k ≠ 0) : Measure.QuasiMeasurePreserving (fun x : ℝ => k * x) volume volume := by
  refine ⟨measurable_const_mul _, ?_⟩
  rw [Real.map_volume_mul_left hk]
  exact Measure.smul_absolutelyContinuous

/-! ## The scaling -/

/-- **Scaling of the increments.** -/
theorem n19_7_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (c : ℝ) (hc : 0 < c) :
    let D := fun (t : ℝ) x =>
      let η := quantumCurve γ (h x) (ξ x)
      ((increment γ (h x) η .left 0 t, increment γ (h x) η .right 0 t) : ℝ × ℝ)
    IdentDistrib (D (c ^ 2)) (fun x => c • D 1 x) P P := by
  intro _
  show IdentDistrib (Dx γ h ξ 0 (c ^ 2)) (fun x => c • Dx γ h ξ 0 1 x) P P
  have := hC.prob
  set H := coneField γ (4 - γ ^ 2) with hH
  set L := curveLaw γ with hL
  haveI hHp : IsProbabilityMeasure H := by
    rw [hH, ← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 hC.prob
  haveI hLp : IsProbabilityMeasure L := by
    rw [hL, ← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 hC.prob
  have hQ : Coupled γ (H.prod L) Prod.fst Prod.snd :=
    ⟨inferInstance, ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩,
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩,
      indepFun_prod measurable_id measurable_id⟩
  set b : ℝ := 2 * Real.log c / γ with hb
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hb1 : Real.exp (γ / 2 * b) = c := by
    have : γ / 2 * b = Real.log c := by
      rw [hb]
      field_simp
    rw [this, Real.exp_log hc]
  have hb2 : Real.exp (-γ * b) = (c ^ 2)⁻¹ := by
    have : -γ * b = -(γ / 2 * b + γ / 2 * b) := by ring
    rw [this, Real.exp_neg, Real.exp_add, hb1, sq]
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  have hc2' : (c ^ 2)⁻¹ ≠ (0 : ℝ) := inv_ne_zero hc2.ne'
  -- a time `s` typical together with `s + c²`, `s / c²`, `s / c² + 1`
  have typ := ae_typical hγ hQ
  have mW : MeasurableSet {q : (PlaneField × Contour) × ℝ | Typ γ (rootAt ((qc γ q.1.1 q.1.2).η q.2) q.1.2)} := by
    have m1 : Measurable fun q : (PlaneField × Contour) × ℝ => (qc γ q.1.1 q.1.2).η q.2 :=
      measurable_qc_eval hγ (fun q : (PlaneField × Contour) × ℝ => q.1.1) (fun q => q.1.2)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (fun q => q.2) measurable_snd
    exact (measurable_rootAt.comp (m1.prodMk (measurable_snd.comp measurable_fst))) (measurableSet_typ hγ)
  have typ' : ∀ᵐ r : ℝ, ∀ᵐ p ∂H.prod L, Typ γ (rootAt ((qc γ p.1 p.2).η r) p.2) :=
    (Measure.ae_ae_comm (μ := H.prod L) (ν := volume)
      (p := fun p r => Typ γ (rootAt ((qc γ p.1 p.2).η r) p.2)) mW).1 typ
  have q1 : Measure.QuasiMeasurePreserving (fun x : ℝ => x + c ^ 2) volume volume :=
    (measurePreserving_add_right volume (c ^ 2)).quasiMeasurePreserving
  have q2 := qmp_div hc2'
  have q3 : Measure.QuasiMeasurePreserving (fun x : ℝ => (c ^ 2)⁻¹ * x + 1) volume volume :=
    ((measurePreserving_add_right volume (1 : ℝ)).quasiMeasurePreserving).comp q2
  obtain ⟨s, s1, s2, s3, s4⟩ := (typ'.and ((q1.ae typ').and ((q2.ae typ').and (q3.ae typ')))).exists
  set u : ℝ := (c ^ 2)⁻¹ * s with hu
  have hv : (c ^ 2)⁻¹ * (s + c ^ 2) = u + 1 := by
    rw [mul_add, inv_mul_cancel₀ hc2.ne']
  -- the walks at the four times
  set T : ℕ → ℝ := fun n => if n = 0 then s else if n = 1 then s + c ^ 2 else if n = 2 then u else u + 1 with hT
  have good : ∀ᵐ p ∂H.prod L, Two γ p.1 (quantumCurve γ p.1 p.2) s (s + c ^ 2) ∧
      Two γ p.1 (quantumCurve γ p.1 p.2) u (u + 1) := by
    have h18 := (MoT.Pf.S18_main.lemma18_1 γ hγ _ _ _ hQ (fun _ => 0) T 0).1
    filter_upwards [h18] with p hp
    obtain ⟨w, hw⟩ := hp.exists
    have mem : ∀ n, T n ∈ markTimes (quantumCurve γ p.1 p.2) (fun _ => 0) ∪ range T ∪ range w := fun n =>
      Or.inl (Or.inr ⟨n, rfl⟩)
    exact ⟨two_of_good hw (mem 0) (mem 1) (by simp [hT, hc2.ne']), two_of_good hw (mem 2) (mem 3) (by simp [hT])⟩
  have m1 := aemeasurable_Dx hγ hQ s (s + c ^ 2)
  have m2 : AEMeasurable (fun p => c • Dx γ Prod.fst Prod.snd u (u + 1) p) (H.prod L) :=
    (aemeasurable_Dx hγ hQ u (u + 1)).const_smul c
  set D1 := m1.mk _ with hD1
  set D2 := m2.mk _ with hD2
  -- everything that is used of a field and a curve
  have all : ∀ᵐ p ∂H.prod L, (D1 p = Dx γ Prod.fst Prod.snd s (s + c ^ 2) p ∧
      D2 p = c • Dx γ Prod.fst Prod.snd u (u + 1) p) ∧ (Good γ p.1 p.2 ∧ p.2.areaTime ∧ Moves γ p.1) ∧
      (Two γ p.1 (quantumCurve γ p.1 p.2) s (s + c ^ 2) ∧ Two γ p.1 (quantumCurve γ p.1 p.2) u (u + 1)) ∧
      (Typ γ (rootAt ((qc γ p.1 p.2).η s) p.2) ∧ Typ γ (rootAt ((qc γ p.1 p.2).η (s + c ^ 2)) p.2) ∧
        Typ γ (rootAt ((qc γ p.1 p.2).η u) p.2) ∧ Typ γ (rootAt ((qc γ p.1 p.2).η (u + 1)) p.2)) := by
    have e1 := m1.ae_eq_mk
    have e2 := m2.ae_eq_mk
    have ha : ∀ᵐ p ∂H.prod L, p.2.areaTime ∧ Moves γ p.1 := by
      have a1 : ∀ᵐ p ∂H.prod L, p.2.atArea ∧ p.2.centered :=
        Measure.quasiMeasurePreserving_snd.ae (curveLaw_good hγ)
      have a2 : ∀ᵐ p ∂H.prod L, Moves γ p.1 := Measure.quasiMeasurePreserving_fst.ae (ae_moves hγ)
      filter_upwards [a1, a2] with p b1 b2
      exact ⟨b1.1.2.2, b2⟩
    filter_upwards [e1, e2, ae_good hγ hQ, ha, good, s1, s2, s3, s4] with p a1 a2 a3 a4 a5 b1 b2 b3 b4
    exact ⟨⟨a1.symm, a2.symm⟩, ⟨a3, a4.1, a4.2⟩, a5, b1, b2, b3, b4⟩
  have allg := Measure.ae_ae_of_ae_prod all
  set Z : Set PlaneField := toMeasurable H {g | ¬ ∀ᵐ x ∂L, (D1 (g, x) = Dx γ Prod.fst Prod.snd s (s + c ^ 2) (g, x) ∧
      D2 (g, x) = c • Dx γ Prod.fst Prod.snd u (u + 1) (g, x)) ∧ (Good γ g x ∧ x.areaTime ∧ Moves γ g) ∧
      (Two γ g (quantumCurve γ g x) s (s + c ^ 2) ∧ Two γ g (quantumCurve γ g x) u (u + 1)) ∧
      (Typ γ (rootAt ((qc γ g x).η s) x) ∧ Typ γ (rootAt ((qc γ g x).η (s + c ^ 2)) x) ∧
        Typ γ (rootAt ((qc γ g x).η u) x) ∧ Typ γ (rootAt ((qc γ g x).η (u + 1)) x))} with hZ
  have hZ0 : H Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_iff.1 allg
  have mZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have offZ : ∀ g ∉ Z, ∀ᵐ x ∂L, (D1 (g, x) = Dx γ Prod.fst Prod.snd s (s + c ^ 2) (g, x) ∧
      D2 (g, x) = c • Dx γ Prod.fst Prod.snd u (u + 1) (g, x)) ∧ (Good γ g x ∧ x.areaTime ∧ Moves γ g) ∧
      (Two γ g (quantumCurve γ g x) s (s + c ^ 2) ∧ Two γ g (quantumCurve γ g x) u (u + 1)) ∧
      (Typ γ (rootAt ((qc γ g x).η s) x) ∧ Typ γ (rootAt ((qc γ g x).η (s + c ^ 2)) x) ∧
        Typ γ (rootAt ((qc γ g x).η u) x) ∧ Typ γ (rootAt ((qc γ g x).η (u + 1)) x)) := fun g hg => by
    by_contra hn
    exact hg (subset_toMeasurable _ _ hn)
  -- the good pairs of a similarity and a field
  set R : ℝ → PlaneField → Contour → Contour := fun r g x => rootAt ((qc γ g x).η r) x with hR
  have mR : ∀ r, MeasurableSet {q : (ℂ × PlaneField) × Contour | (q.1.1, R r q.1.2 q.2) ∈ covSet γ} := fun r => by
    have m0 : Measurable fun q : (ℂ × PlaneField) × Contour => (qc γ q.1.2 q.2).η r :=
      measurable_qc_eval hγ (fun q : (ℂ × PlaneField) × Contour => q.1.2) (fun q => q.2)
        (measurable_snd.comp measurable_fst) measurable_snd (fun _ => r) measurable_const
    exact ((measurable_fst.comp measurable_fst).prodMk (measurable_rootAt.comp (m0.prodMk measurable_snd)))
      (measurableSet_covSet hγ)
  set W : Set ((ℂ × PlaneField) × Contour) := {q | (q.1.1, R s q.1.2 q.2) ∈ covSet γ ∧
    (q.1.1, R (s + c ^ 2) q.1.2 q.2) ∈ covSet γ ∧ (q.1.1, R u q.1.2 q.2) ∈ covSet γ ∧
    (q.1.1, R (u + 1) q.1.2 q.2) ∈ covSet γ} with hW
  have mW' : MeasurableSet W := (mR s).inter ((mR _).inter ((mR u).inter (mR _)))
  set E : Set (ℂ × PlaneField) := {p | p.2 ∉ Z ∧ p.1 ≠ 0 ∧ ∀ᵐ x ∂L, (p, x) ∈ W} with hE
  have mE : MeasurableSet E := by
    have m3 : MeasurableSet {p : ℂ × PlaneField | ∀ᵐ x ∂L, (p, x) ∈ W} := by
      have := measurable_measure_prodMk_left (ν := L) mW'.compl
      exact this (measurableSet_singleton 0)
    exact (measurable_snd mZ).compl.inter ((measurable_fst (measurableSet_singleton 0)).compl.inter m3)
  have hfull : ∀ᵐ g ∂H, ∀ᵐ a : ℂ, (a, g) ∈ E := by
    have nZ : ∀ᵐ g ∂H, g ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
    filter_upwards [nZ] with g hg
    have h1 : ∀ᵐ x ∂L, ∀ᵐ a : ℂ, ((a, g), x) ∈ W := by
      filter_upwards [offZ g hg] with x hx
      obtain ⟨-, -, -, t1, t2, t3, t4⟩ := hx
      filter_upwards [t1, t2, t3, t4] with a a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    have mS : MeasurableSet {q : Contour × ℂ | ((q.2, g), q.1) ∈ W} :=
      ((measurable_snd.prodMk measurable_const).prodMk measurable_fst) mW'
    have h2 : ∀ᵐ a : ℂ, ∀ᵐ x ∂L, ((a, g), x) ∈ W :=
      (Measure.ae_ae_comm (μ := L) (ν := volume) (p := fun x a => ((a, g), x) ∈ W) mS).1 h1
    filter_upwards [h2, Measure.ae_ne volume (0 : ℂ)] with a a1 a2
    exact ⟨hg, a2, a1⟩
  -- the two identities in law over the curve, for one good pair
  have law : ∀ (a : ℂ) (g : PlaneField), (a, g) ∈ E → ∀ (w : PlaneField) (Dg : Contour → ℝ × ℝ), Measurable Dg →
      (∀ x : Contour, ((D1 (g, x) = Dx γ Prod.fst Prod.snd s (s + c ^ 2) (g, x) ∧
          D2 (g, x) = c • Dx γ Prod.fst Prod.snd u (u + 1) (g, x)) ∧ (Good γ g x ∧ x.areaTime ∧ Moves γ g) ∧
          (Two γ g (quantumCurve γ g x) s (s + c ^ 2) ∧ Two γ g (quantumCurve γ g x) u (u + 1))) → ((a, g), x) ∈ W →
        Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, dil a x) = Dg x) →
      ∀ S : Set (ℝ × ℝ), MeasurableSet S →
        L {x | Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, x) ∈ S} = L {x | Dg x ∈ S} := by
    intro a g hag w Dg mDg hD S hS
    obtain ⟨hgZ, ha, hW1⟩ := hag
    have both : ∀ᵐ x ∂L, Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, dil a x) = Dg x := by
      filter_upwards [offZ g hgZ, hW1] with x hx hxW
      exact hD x ⟨hx.1, hx.2.1, hx.2.2.1⟩ hxW
    have hδ := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ a ha
    have both' : ∀ᵐ x' ∂L, Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, x') ∈ S ↔
        Dg (clocked volume (dilate a x')) ∈ S := by
      have h3 := ae_of_ae_map (p := fun x => Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, dil a x) = Dg x) hδ.1
        (by rw [hδ.2]; exact both)
      filter_upwards [h3, curveLaw_good hγ] with x' hx' hg'
      have e : clocked volume (dilate a x') = dil a⁻¹ x' := by
        have := clocked_dil hg'.1 (inv_ne_zero ha)
        rwa [inv_inv] at this
      rw [e, dil_dil ha] at hx'
      rw [e, hx']
    calc L {x | Dx γ Prod.fst Prod.snd s (s + c ^ 2) (w, x) ∈ S}
        = L ((fun x => clocked volume (dilate a x)) ⁻¹' (Dg ⁻¹' S)) :=
          measure_congr (both'.mono fun x hx => propext hx)
      _ = (L.map fun x => clocked volume (dilate a x)) (Dg ⁻¹' S) :=
          (Measure.map_apply_of_aemeasurable hδ.1 (mDg hS)).symm
      _ = L {x | Dg x ∈ S} := by rw [hδ.2]; rfl
  have mD1 : Measurable D1 := m1.measurable_mk
  have mD2 : Measurable D2 := m2.measurable_mk
  have mainlaw : (H.prod L).map D1 = (H.prod L).map D2 := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply mD1 hS, Measure.map_apply mD2 hS, Measure.prod_apply (mD1 hS), Measure.prod_apply (mD2 hS)]
    set G : PlaneField → ℝ≥0∞ := fun g => L {x | Dx γ Prod.fst Prod.snd s (s + c ^ 2) (g, x) ∈ S} with hG
    set G1 : PlaneField → ℝ≥0∞ := fun g => L (Prod.mk g ⁻¹' (D1 ⁻¹' S)) with hG1
    set G2 : PlaneField → ℝ≥0∞ := fun g => L (Prod.mk g ⁻¹' (D2 ⁻¹' S)) with hG2
    have mG1 : Measurable G1 := measurable_measure_prodMk_left (mD1 hS)
    have mG2 : Measurable G2 := measurable_measure_prodMk_left (mD2 hS)
    have r1 : ∀ a g, (a, g) ∈ E → G (act γ a g) = G1 g := fun a g hag => by
      have ha : a ≠ 0 := hag.2.1
      refine law a g hag _ (fun x => D1 (g, x)) (mD1.comp measurable_prodMk_left) (fun x hx hxW => ?_) S hS
      obtain ⟨⟨d1, -⟩, ⟨hg, hxa, hm⟩, T1, -⟩ := hx
      rw [d1, act_of ha]
      refine Dx_dil hm hg hxa T1 ha fun r hr => ?_
      rcases hr with rfl | rfl
      exacts [hxW.1, hxW.2.1]
    have r2 : ∀ a g, (a, g) ∈ E → G (act γ a (shift g b)) = G2 g := fun a g hag => by
      have ha : a ≠ 0 := hag.2.1
      refine law a g hag _ (fun x => D2 (g, x)) (mD2.comp measurable_prodMk_left) (fun x hx hxW => ?_) S hS
      obtain ⟨⟨-, d2⟩, ⟨hg, hxa, hm⟩, -, T2⟩ := hx
      rw [d2, act_of ha]
      refine Dx_shift_dil hc hb1 hb2 hm hg hxa hu.symm hv T2 ha fun r hr => ?_
      rcases hr with rfl | rfl
      exacts [hxW.2.2.1, hxW.2.2.2]
    have := law_shift hγ b G G1 G2 mG1 mG2 E mE r1 r2 hfull
    calc ∫⁻ g, G1 g ∂H = ∫⁻ v, v ∂H.map G1 := (lintegral_map measurable_id mG1).symm
      _ = ∫⁻ v, v ∂H.map G2 := by rw [this]
      _ = ∫⁻ g, G2 g ∂H := lintegral_map measurable_id mG2
  have mid : IdentDistrib (Dx γ Prod.fst Prod.snd s (s + c ^ 2))
      (fun p => c • Dx γ Prod.fst Prod.snd u (u + 1) p) (H.prod L) (H.prod L) := by
    refine ⟨m1, m2, ?_⟩
    rw [Measure.map_congr m1.ae_eq_mk, Measure.map_congr m2.ae_eq_mk]
    exact mainlaw
  have first := identDistrib_Dx (s' := s) (t' := s + c ^ 2) hγ hC hQ hc2.le (by ring)
  have last := identDistrib_Dx (s := u) (t := u + 1) (s' := 0) (t' := 1) hγ hQ hC (by linarith) (by ring)
  exact first.trans (mid.trans (last.comp (measurable_const_smul c)))

end MoT.Pf.S19_Scal
