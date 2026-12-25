import MoT.Num.N23_RayDef
import MoT.Pf.S19_N5a
import MoT.Pf.S19_N19_4e

/-! # 23.6: content measures on a common tail, and the triangle inequality for three curves

Two curves with a common tail differ there by a change of time, so subarcs of the tail are the same sets and have the same
content (`mass_tail`). The sum of the lengths of two curves up to their merger then satisfies the triangle inequality
(`curveDist_triangle`). Nothing here is random. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23 MoT.Pf.S19_N19_4e

/-! ### The content of a point -/

theorem content_subsingleton {d : ℝ} (hd : 0 < d) {S : Set ℂ} (hS : S.Subsingleton) : HasContent d S 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · simp [HasContent, Metric.cthickening_empty]
  · have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (π * ε ^ d)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => π * ε ^ d) (𝓝[>] 0) (𝓝 (π * 0 ^ d)) :=
        ((Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul π
      rw [Real.zero_rpow hd.ne', mul_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    rw [Metric.cthickening_singleton _ hε'.le, Complex.volume_closedBall, ← ENNReal.ofReal_pow hε'.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : ε ^ d = ε ^ (2 : ℕ) * ε ^ (d - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε']
      congr 1
      push_cast
      ring
    rw [h3, NNReal.coe_real_pi]
    ring

/-- A curve with a content measure rests at no point. -/
theorem light_of_content {d : ℝ} (hd : 0 < d) {A : Curve} {m : Measure ℝ} (h : IsContentMeasure d A m) : Light A := by
  intro a b ha hab hb x hx
  obtain ⟨s, hs⟩ := exists_between hab
  obtain ⟨t, ht⟩ := exists_between hs.2
  have hs0 : 0 < s := ha.trans_lt hs.1
  have ht1 : t < 1 := ht.2.trans_le hb
  have hsub : (arc A s t).Subsingleton := by
    rintro z ⟨r, hr, hz⟩ w ⟨r', hr', hw⟩
    have e1 := hx r ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
    have e2 := hx r' ⟨hs.1.trans_le hr'.1, hr'.2.trans_lt ht.2⟩
    have : pt z = pt w := by rw [← hz, ← hw, e1, e2]
    exact OnePoint.coe_injective this
  have h0 := tendsto_nhds_unique (h.content s t hs0 ht.1.le ht1) (content_subsingleton hd hsub)
  exact (h.full s t hs0 ht.1 ht1).ne' h0

/-! ### Positions on a common tail -/

/-- A curve which rests at no point has no two different positions with the same tail. -/
theorem tail_inj_aux {B : Curve} (lB : Light B) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) (huv : u < v)
    (h : B.part u 1 = B.part v 1) : False := by
  obtain ⟨ψ, ψm, -, ψu, ψ1, hrun, -⟩ := tail_change hu hv lB lB h
  have hmaps : MapsTo ψ (Icc u 1) (Icc u 1) := fun a ha =>
    ⟨huv.le.trans (ψu ▸ ψm ha.1), ψ1 ▸ ψm ha.2⟩
  have hit : ∀ n, MapsTo ψ^[n] (Icc u 1) (Icc u 1) := fun n => hmaps.iterate n
  have hrunit : ∀ n, ∀ w ∈ Icc u 1, B.run (ψ^[n] w) = B.run w := by
    intro n
    induction n with
    | zero => intro w _; rfl
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply, ih _ (hmaps hw), ← hrun w hw]
  have huI : u ∈ Icc u 1 := ⟨le_rfl, hu.2.le⟩
  have hmono : Monotone fun n => ψ^[n] u := by
    refine monotone_nat_of_le_succ fun n => ?_
    show ψ^[n] u ≤ ψ^[n + 1] u
    rw [Function.iterate_succ_apply, ψu]
    exact ψm.iterate n huv.le
  have hbdd : BddAbove (range fun n => ψ^[n] u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hit n huI).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, ψ^[n] u with hL
  have hlim' : Tendsto (fun n => ψ^[n + 1] u) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  refine lB u v hu.1 huv hv.2.le (B.run L) fun w hw => ?_
  have hwI : w ∈ Icc u 1 := ⟨hw.1.le, hw.2.le.trans hv.2.le⟩
  have hw' : Tendsto (fun n => ψ^[n] w) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hlim' (fun n => ψm.iterate n hw.1.le) fun n => ?_
    show ψ^[n] w ≤ ψ^[n + 1] u
    rw [Function.iterate_succ_apply, ψu]
    exact ψm.iterate n hw.2.le
  have h1 : Tendsto (fun n => B.run (ψ^[n] w)) atTop (𝓝 (B.run L)) :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run B).tendsto L).comp hw'
  have h2 : (fun n => B.run (ψ^[n] w)) = fun _ => B.run w := funext fun n => hrunit n w hwI
  rw [h2] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

theorem tail_inj {B : Curve} (lB : Light B) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (h : B.part u 1 = B.part v 1) : u = v := by
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact (tail_inj_aux lB hu hv h1 h).elim
  · exact h1
  · exact (tail_inj_aux lB hv hu h1 h.symm).elim

/-- **Subarcs of a common tail have the same content**, whichever of the two curves is used. -/
theorem mass_tail {d : ℝ} (hd : 0 < d) {A B : Curve} {mA mB : Measure ℝ} (hA : IsContentMeasure d A mA)
    (hB : IsContentMeasure d B mB) {p q p' q' : ℝ} (h : (p, q) ∈ A.tailPairs B) (h' : (p', q') ∈ A.tailPairs B)
    (hp : p ≤ p') (hq : q ≤ q') : mA (Icc p p') = mB (Icc q q') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  dsimp only at h1 h2 h3 h1' h2' h3'
  have lA := light_of_content hd hA
  have lB := light_of_content hd hB
  obtain ⟨φ, φm, φc, φp, -, hrun, htail⟩ := tail_change ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ lA lB h3
  obtain ⟨h4, h5⟩ := htail p' ⟨hp, h1'.2⟩
  have hφ : φ p' = q' :=
    tail_inj lB ⟨h2.1.le.trans h4.1, h4.2⟩ ⟨h2'.1.le, h2'.2⟩ (h5.symm.trans h3')
  have harc : arc A p p' = arc B q q' := by
    unfold arc
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨φ a, ⟨φp ▸ φm ha.1, hφ ▸ φm ha.2⟩, (hrun a ⟨ha.1, ha.2.trans h1'.2.le⟩).symm⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc hp φc.continuousOn (by rwa [φp, hφ])
      exact ⟨a, ha, hrun a ⟨ha.1, ha.2.trans h1'.2.le⟩⟩
  have c1 := hA.content p p' h1.1 hp h1'.2
  have c2 := hB.content q q' h2.1 hq h2'.2
  rw [harc] at c1
  exact tendsto_nhds_unique c1 c2

/-! ### The length from the start -/

theorem mass_split {d : ℝ} {A : Curve} {m : Measure ℝ} (h : IsContentMeasure d A m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    m (Icc 0 y) = m (Icc 0 x) + m (Icc x y) := by
  have h1 : m (Ioc x y) = m (Icc x y) := by
    refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
    have : Icc x y ⊆ {x} ∪ Ioc x y := by
      intro z hz
      rcases lt_or_eq_of_le hz.1 with h1 | h1
      · exact Or.inr ⟨h1, hz.2⟩
      · exact Or.inl h1.symm
    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
    rw [h.diffuse, zero_add]
  rw [← Icc_union_Ioc_eq_Icc hx hxy, measure_union _ measurableSet_Ioc, h1]
  exact Set.disjoint_left.2 fun z hz hz' => not_lt.2 hz.2 hz'.1

/-- The curve ends at `∞`, reaches it only there, and has a content measure. -/
structure RayLike (γ : ℝ) (A : Curve) : Prop where
  finish : A.run 1 = pole
  times : A.times pole = {1}
  content : ∃ μ : Measure ℝ, IsContentMeasure (dim γ) A μ

theorem dim_pos (γ : ℝ) : 0 < dim γ := by unfold dim; positivity

theorem RayLike.contentOf {γ : ℝ} {A : Curve} (h : RayLike γ A) : IsContentMeasure (dim γ) A (contentOf γ A) :=
  Classical.epsilon_spec h.content

/-- The sum of the lengths of two curves up to their merger. -/
def curveDist (γ : ℝ) (A B : Curve) : ℝ≥0∞ :=
  if A = B then 0 else contentOf γ A (Icc 0 (A.merger B).1) + contentOf γ B (Icc 0 (A.merger B).2)

theorem rayDist_eq (γ : ℝ) (c : Contour) (s t : ℝ) (i : Side) :
    rayDist γ c s t i = curveDist γ (Sfc.walk (γ ^ 2) c t i) (Sfc.walk (γ ^ 2) c s i) := rfl

/-- Three curves have common tails at compatible positions; the middle one is read at the later of its two mergers. -/
theorem curveDist_triangle {γ : ℝ} {T S R : Curve} (hT : RayLike γ T) (hS : RayLike γ S) (hR : RayLike γ R)
    (hTS : T ≠ S → IsLeast (T.tailPairs S) (T.merger S)) (hSR : S ≠ R → IsLeast (S.tailPairs R) (S.merger R))
    (hTR : T ≠ R → IsLeast (T.tailPairs R) (T.merger R)) :
    curveDist γ T R ≤ curveDist γ S R + curveDist γ T S := by
  by_cases e1 : T = R
  · simp [curveDist, e1]
  by_cases e2 : T = S
  · subst e2
    exact le_self_add
  by_cases e3 : S = R
  · subst e3
    exact le_add_self
  have m1 := (hTS e2).1
  have m2 := (hSR e3).1
  have m0 := hTR e1
  simp only [curveDist, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
  set t1 := (T.merger S).1
  set s1 := (T.merger S).2
  set s2 := (S.merger R).1
  set r2 := (S.merger R).2
  have m1' : (t1, s1) ∈ T.tailPairs S := m1
  have m2' : (s2, r2) ∈ S.tailPairs R := m2
  have cT := hT.contentOf
  have cS := hS.contentOf
  have cR := hR.contentOf
  rcases le_total s1 s2 with hle | hle
  · obtain ⟨t', ht', hp⟩ := MoT.Pf.S19_N5a.tail_later hT.finish hS.times m1' hle m2'.1.2
    have h0 := m0.2 (MoT.Pf.S19_N5a.tail_trans hp m2')
    have hT1 : contentOf γ T (Icc 0 (T.merger R).1) ≤ contentOf γ T (Icc 0 t1) + contentOf γ S (Icc 0 s2) := by
      refine (measure_mono (Icc_subset_Icc_right h0.1)).trans ?_
      rw [mass_split cT m1'.1.1.le ht'.1, mass_tail (dim_pos γ) cT cS m1' hp ht'.1 hle]
      gcongr
      exact m1'.2.1.1.le
    have hR1 : contentOf γ R (Icc 0 (T.merger R).2) ≤ contentOf γ R (Icc 0 r2) :=
      measure_mono (Icc_subset_Icc_right h0.2)
    calc _ ≤ (contentOf γ T (Icc 0 t1) + contentOf γ S (Icc 0 s2)) + contentOf γ R (Icc 0 r2) := add_le_add hT1 hR1
      _ = (contentOf γ S (Icc 0 s2) + contentOf γ R (Icc 0 r2)) + contentOf γ T (Icc 0 t1) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · obtain ⟨r', hr', hp⟩ :=
      MoT.Pf.S19_N5a.tail_later hR.finish hS.times (MoT.Pf.S19_N5a.tail_swap m2') hle m1'.2.1.2
    have h0 := m0.2 (MoT.Pf.S19_N5a.tail_trans m1' (MoT.Pf.S19_N5a.tail_swap hp))
    have hT1 : contentOf γ T (Icc 0 (T.merger R).1) ≤ contentOf γ T (Icc 0 t1) :=
      measure_mono (Icc_subset_Icc_right h0.1)
    have hR1 : contentOf γ R (Icc 0 (T.merger R).2) ≤ contentOf γ R (Icc 0 r2) + contentOf γ S (Icc 0 s1) := by
      refine (measure_mono (Icc_subset_Icc_right h0.2)).trans ?_
      rw [mass_split cR m2'.2.1.1.le hr'.1,
        mass_tail (dim_pos γ) cR cS (MoT.Pf.S19_N5a.tail_swap m2') hp hr'.1 hle]
      gcongr
      exact m2'.1.1.le
    calc _ ≤ contentOf γ T (Icc 0 t1) + (contentOf γ R (Icc 0 r2) + contentOf γ S (Icc 0 s1)) := add_le_add hT1 hR1
      _ = contentOf γ R (Icc 0 r2) + (contentOf γ T (Icc 0 t1) + contentOf γ S (Icc 0 s1)) := by ring
      _ ≤ _ := by gcongr; exact le_add_self

end MoT.N23.Piece
