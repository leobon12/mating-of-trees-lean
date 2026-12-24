import MoT.Anc16Def
import MoT.SfcSides
import IGBlueprint.Lib.N17_1FinScale

/-!
# Shore charts of the slit plane are cut piece charts

The curve `A` runs to infinity and the plane is cut along it, with `d` the list of the pieces.  A shore
chart of `A` differs from the chart of one piece by a real Möbius map `M` of the half-plane.  On the arc
of the shore chart `M` has no pole and no zero, its sign is that of the other side, and the times read by
the two charts are the same.  So one chart per piece reads every shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc
open scoped NNReal ENNReal
open QuantumZipper.CA (realMobius exists_realMobius_of_bijOn_H realMobius_mem_H univalentOPH
  univalentOPH_apply_symm_apply univalentOPH_symm_apply_apply differentiableOn_univalentOPH_symm)

namespace MoT.Pf.S18_N4e

local notation "QH" => QuantumZipper.H

/-! ### Two charts of one component -/

/-- A chart of a region without the point at infinity, read in the finite coordinate. -/
theorem chart_plane {F : SphereMap} {U : Region} (hF : Extended F half U) (hU : pole ∉ U) :
    (∀ z ∈ QH, F (pt z) = pt (localCoord F z) ∧ pt (localCoord F z) ∈ U) ∧
      DifferentiableOn ℂ (localCoord F) QH ∧ InjOn (localCoord F) QH ∧
      localCoord F '' QH = pt ⁻¹' U := by
  obtain ⟨⟨-, -, hfb, -, hfd⟩, -⟩ := hF
  have hm : ∀ {z : ℂ}, z ∈ QH → pt z ∈ half := fun hz => ⟨_, hz, rfl⟩
  have hfin : ∀ w ∈ U, ∃ v : ℂ, w = pt v := by
    intro w hw
    have hne : w ≠ pole := fun h => hU (h ▸ hw)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨v, hv.symm⟩
  have hlc : ∀ z ∈ QH, F (pt z) = pt (localCoord F z) ∧ pt (localCoord F z) ∈ U := fun z hz => by
    obtain ⟨v, hv⟩ := hfin _ (hfb.mapsTo (hm hz))
    have : localCoord F z = v := by simp only [localCoord, Function.comp_apply, hv]; rfl
    rw [this]; exact ⟨hv, hv ▸ hfb.mapsTo (hm hz)⟩
  refine ⟨hlc, fun z hz => ?_, fun z hz w hw he => ?_, ?_⟩
  · exact (hfd z (hm hz) (by rw [(hlc z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  · have : F (pt z) = F (pt w) := by rw [(hlc z hz).1, (hlc w hw).1, he]
    exact OnePoint.coe_injective (hfb.injOn (hm hz) (hm hw) this)
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hlc z hz).2
    · intro hw
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hfb.surjOn (show pt w ∈ U from hw)
      exact ⟨z, hz, OnePoint.coe_injective ((hlc z hz).1.symm.trans e)⟩

/-- Two charts of one region differ by a real Möbius map of the half-plane. -/
theorem two_charts {F G : SphereMap} {U : Region} (hF : Extended F half U) (hG : Extended G half U)
    (hU : pole ∉ U) :
    ∃ a b c e : ℝ, 0 < a * e - b * c ∧ ∀ z ∈ QH, F (pt z) = G (pt (realMobius a b c e z)) := by
  obtain ⟨hFv, hFd, hFi, hFs⟩ := chart_plane hF hU
  obtain ⟨hGv, hGd, hGi, hGs⟩ := chart_plane hG hU
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  set f := localCoord G
  set g := localCoord F
  set E := univalentOPH hHo hGd hGi
  have hgV : ∀ z ∈ QH, g z ∈ f '' QH := fun z hz => by
    rw [hGs, ← hFs]; exact mem_image_of_mem _ hz
  have hh : ∀ z ∈ QH, f (E.symm (g z)) = g z := fun z hz =>
    univalentOPH_apply_symm_apply hHo hGd hGi (hgV z hz)
  have hhH : ∀ z ∈ QH, E.symm (g z) ∈ QH := fun z hz =>
    (univalentOPH hHo hGd hGi).map_target (hgV z hz)
  have hhd : DifferentiableOn ℂ (fun z => E.symm (g z)) QH :=
    (differentiableOn_univalentOPH_symm hHo hGd hGi).comp hFd fun z hz => hgV z hz
  have hbij : BijOn (fun z => E.symm (g z)) QH QH := by
    refine ⟨fun z hz => hhH z hz, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · exact hFi hz hw (by rw [← hh z hz, ← hh w hw]; exact congrArg _ he)
    · have : f w ∈ g '' QH := by rw [hFs, ← hGs]; exact mem_image_of_mem _ hw
      obtain ⟨z, hz, h⟩ := this
      refine ⟨z, hz, ?_⟩
      show E.symm (g z) = w
      rw [h]; exact univalentOPH_symm_apply_apply hHo hGd hGi hw
  obtain ⟨a, b, c, e, hdet, hM⟩ := exists_realMobius_of_bijOn_H hhd hbij
  refine ⟨a, b, c, e, hdet, fun z hz => ?_⟩
  rw [← hM hz, (hGv _ (hhH z hz)).1, hh z hz, (hFv z hz).1]

/-- The same holds on the real line, off the pole. -/
theorem boundary_value {F G : SphereMap} (hF : ContinuousOn F (closure half))
    (hG : ContinuousOn G (closure half)) {a b c e : ℝ} (hdet : 0 < a * e - b * c)
    (hg : ∀ z ∈ QH, F (pt z) = G (pt (realMobius a b c e z))) {x : ℝ} (hx : c * x + e ≠ 0) :
    F (realPt x) = G (realPt ((a * x + b) / (c * x + e))) := by
  have := N6_6.neBot_real x
  have h1 : Tendsto (fun z : ℂ => F (pt z)) (𝓝[QH] (x : ℂ)) (𝓝 (F (realPt x))) :=
    N6_6.tendsto_chart hF (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin
  have h2 : Tendsto (fun z : ℂ => G (pt (realMobius a b c e z))) (𝓝[QH] (x : ℂ))
      (𝓝 (G (realPt ((a * x + b) / (c * x + e))))) := by
    refine N6_6.tendsto_chart hG ?_ ?_
    · have hc := (N6_6.continuousAt_realMobius (a := a) (b := b) (c := c) (d := e) hx).tendsto
      rw [N6_6.realMobius_ofReal] at hc
      exact tendsto_nhdsWithin_of_tendsto_nhds hc
    · filter_upwards [self_mem_nhdsWithin] with z hz using realMobius_mem_H hdet hz
  exact tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (hg z hz).symm))

/-! ### The times at multiple points contain no interval -/

theorem dense_single {γ : ℝ} {A : Curve} {d : CutData} (h : SlitMatches γ A d) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < 1) : ∃ r ∈ Ioo s t, r ∉ multipleTimes A := by
  by_contra H
  push Not at H
  set μ := shoreLen γ d .left
  have hm : (s + t) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have h0 : μ (Ioc s ((s + t) / 2)) = 0 :=
    measure_mono_null (fun r hr => H r ⟨hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩)
      (h.multiple .left)
  have hle : μ (Iic ((s + t) / 2)) ≤ μ (Iic s) := by
    have hsub : Iic ((s + t) / 2) ⊆ Iic s ∪ Ioc s ((s + t) / 2) := fun r hr =>
      (le_or_gt r s).imp id fun h => ⟨h, hr⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]
  have hlt := (h.clock .left).mono hsI hm (by linarith)
  exact absurd (ENNReal.toReal_mono ((h.clock .left).finite s hsI).ne hle) (not_le.2 hlt)

/-! ### A wall read along the bank of a piece -/

theorem tendsto_wall_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hm : StrictMonoOn f (Ioi 0))
    (hi : f '' Ioi 0 = Ioo a b) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have hmaps : ∀ t ∈ Ioi (0 : ℝ), f t ∈ Ioo a b := fun t ht => hi ▸ mem_image_of_mem f ht
  refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using hl.trans (hmaps t ht).1
  · have hmid : (a + min r b) / 2 ∈ Ioo a b :=
      ⟨by have := lt_min hr hab; linarith, by have := min_le_right r b; linarith⟩
    rw [← hi] at hmid
    obtain ⟨t0, ht0, e⟩ := hmid
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t0 from ht0)] with t ht
    refine (hm ht.1 ht0 ht.2).trans ?_
    rw [e]
    have := min_le_left r b
    linarith

theorem tendsto_wall_top {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hm : StrictMonoOn f (Ioi 0))
    (hi : f '' Ioi 0 = Ioo a b) : Tendsto f atTop (𝓝 b) := by
  have hmaps : ∀ t ∈ Ioi (0 : ℝ), f t ∈ Ioo a b := fun t ht => hi ▸ mem_image_of_mem f ht
  refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
  · have hmid : (b + max l a) / 2 ∈ Ioo a b :=
      ⟨by have := le_max_right l a; linarith, by have := max_lt hl hab; linarith⟩
    rw [← hi] at hmid
    obtain ⟨t0, ht0, e⟩ := hmid
    filter_upwards [eventually_gt_atTop t0] with t ht
    refine lt_trans ?_ (hm ht0 (lt_trans (show (0 : ℝ) < t0 from ht0) ht) ht)
    rw [e]
    have := le_max_left l a
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hmaps t ht).2.trans hr

/-! ### The arc of a shore chart does not reach the marks of the piece -/

section

variable {γ : ℝ} {A : Curve} {d : CutData} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
  {p : Piece} {a b c e : ℝ}

/-- On an arc on which `M` has one sign, the two charts read the same times. -/
theorem times_eq (hm : SlitMatches γ A d) (hF : ShoreChart A i F J u)
    (hp : IsPiece planeRegion (fun _ => A) p)
    (hbd : ∀ x ∈ J, c * x + e ≠ 0 → F (realPt x) = p.F (realPt ((a * x + b) / (c * x + e))))
    {σ : Side} {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) (hIJ : I ⊆ J)
    (hden : ∀ x ∈ I, c * x + e ≠ 0) (hsign : ∀ x ∈ I, 0 < σ.sign * ((a * x + b) / (c * x + e))) :
    EqOn u (fun x => p.u σ |(a * x + b) / (c * x + e)|) I := by
  obtain ⟨-, hs⟩ := hp
  obtain ⟨-, hA0, hab, hb1, hcont, -, himg, hval⟩ := hs σ
  have habs : ∀ x ∈ I, |(a * x + b) / (c * x + e)| = σ.sign * ((a * x + b) / (c * x + e)) := by
    intro x hx
    have := hsign x hx
    cases σ <;> simp only [Side.sign] at this ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hpos : ∀ x ∈ I, 0 < |(a * x + b) / (c * x + e)| := fun x hx => habs x hx ▸ hsign x hx
  have hgc : ContinuousOn (fun x => p.u σ |(a * x + b) / (c * x + e)|) I := by
    refine hcont.comp (ContinuousOn.abs ?_) hpos
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hden
  have huc : ContinuousOn u I := hF.cont.mono hIJ
  set D := {x ∈ I | u x ∉ multipleTimes A}
  have hD : EqOn u (fun x => p.u σ |(a * x + b) / (c * x + e)|) D := by
    rintro x ⟨hx, hsingle⟩
    set t := |(a * x + b) / (c * x + e)| with ht
    have hsm : σ.sign * t = (a * x + b) / (c * x + e) := by
      rw [ht, habs x hx]
      cases σ <;> simp [Side.sign]
    have hv := hval t (hpos x hx)
    rw [hsm, ← hbd x (hIJ hx) (hden x hx), hF.value x (hIJ hx)] at hv
    have hmem : p.u σ t ∈ Ioo (p.a σ) (p.b σ) := himg ▸ mem_image_of_mem _ (hpos x hx)
    by_contra hne
    exact hsingle ⟨hF.maps (hIJ hx), p.u σ t,
      ⟨hA0.trans hmem.1.le, hmem.2.le.trans hb1⟩, fun h => hne h.symm, hv.symm⟩
  have hDd : I ⊆ closure D := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI x hx
    set y := x + min δ ε / 2 with hy
    have hmin : 0 < min δ ε := lt_min hδ hε
    have hxy : x < y := by rw [hy]; linarith
    have hyI : y ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith), hy]
      have := min_le_left δ ε; linarith)
    have hsub : Icc x y ⊆ I := hIc.out hx hyI
    have huxy : u x ≠ u y := fun h => hxy.ne (hF.injOn (hIJ hx) (hIJ hyI) h)
    have hux := hF.maps (hIJ hx)
    have huy := hF.maps (hIJ hyI)
    obtain ⟨r, hr, hrm⟩ := dense_single hm (s := min (u x) (u y)) (t := max (u x) (u y))
      (lt_min hux.1 huy.1) (min_lt_max.2 huxy) (max_lt hux.2 huy.2)
    have hrI : r ∈ u '' Ioo x y := by
      rcases lt_or_gt_of_ne huxy with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hr
        exact intermediate_value_Ioo hxy.le (huc.mono hsub) hr
      · rw [min_eq_right h.le, max_eq_left h.le] at hr
        exact intermediate_value_Ioo' hxy.le (huc.mono hsub) hr
    obtain ⟨z, hz, rfl⟩ := hrI
    refine ⟨z, ⟨hsub (Ioo_subset_Icc_self hz), hrm⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hz.1])]
    have := min_le_right δ ε
    have := hz.2
    rw [hy] at this
    linarith
  exact hD.of_subset_closure huc hgc (fun x hx => hx.1) hDd

/-- A shore time cannot be a strict two-sided extremum. -/
theorem no_extremum (hF : ShoreChart A i F J u) {x0 : ℝ} (hx0 : x0 ∈ J)
    (h : (∀ᶠ y in 𝓝[≠] x0, u x0 < u y) ∨ ∀ᶠ y in 𝓝[≠] x0, u y < u x0) : False := by
  have hJ : ∀ᶠ y in 𝓝 x0, y ∈ J := hF.isOpen.mem_nhds hx0
  have key : ∀ P : ℝ → Prop, (∀ᶠ y in 𝓝[≠] x0, P y) →
      (∃ y ∈ J, y < x0 ∧ P y) ∧ ∃ y ∈ J, x0 < y ∧ P y := by
    intro P hP
    have h1 : ∀ᶠ y in 𝓝[<] x0, y ∈ J ∧ y < x0 ∧ P y := by
      filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin,
        nhdsWithin_mono x0 (fun y (hy : y < x0) => hy.ne) hP] with y a b c using ⟨a, b, c⟩
    have h2 : ∀ᶠ y in 𝓝[>] x0, y ∈ J ∧ x0 < y ∧ P y := by
      filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin,
        nhdsWithin_mono x0 (fun y (hy : x0 < y) => hy.ne') hP] with y a b c using ⟨a, b, c⟩
    exact ⟨h1.exists, h2.exists⟩
  have hmono := hF.mono
  cases i <;> simp only [Side.select] at hmono <;> rcases h with h | h <;>
    obtain ⟨⟨y, hy, hlt, hy'⟩, ⟨z, hz, hgt, hz'⟩⟩ := key _ h
  · exact lt_asymm hy' (hmono hy hx0 hlt)
  · exact lt_asymm hz' (hmono hx0 hz hgt)
  · exact lt_asymm hz' (hmono hx0 hz hgt)
  · exact lt_asymm hy' (hmono hy hx0 hlt)

/-- `M` has no zero on the arc. -/
theorem no_zero (hm : SlitMatches γ A d) (hF : ShoreChart A i F J u)
    (hp : IsPiece planeRegion (fun _ => A) p) (hdet : 0 < a * e - b * c)
    (hbd : ∀ x ∈ J, c * x + e ≠ 0 → F (realPt x) = p.F (realPt ((a * x + b) / (c * x + e))))
    {x0 : ℝ} (hx0 : x0 ∈ J) (h0 : a * x0 + b = 0) : False := by
  have hden0 : c * x0 + e ≠ 0 := by
    intro h
    have : a * e - b * c = 0 := by linear_combination a * h - c * h0
    linarith
  set M := fun x => (a * x + b) / (c * x + e) with hM
  have hMc : ContinuousAt M x0 := ContinuousAt.div (by fun_prop) (by fun_prop) hden0
  have hM0 : M x0 = 0 := by rw [hM]; simp only [h0, zero_div]
  have hnear : ∀ᶠ y in 𝓝 x0, y ∈ J ∧ c * y + e ≠ 0 := by
    refine Filter.Eventually.and (hF.isOpen.mem_nhds hx0) ?_
    exact (by fun_prop : ContinuousAt (fun y => c * y + e) x0).eventually_ne hden0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hincr : ∀ y ∈ Metric.ball x0 δ, ∀ z ∈ Metric.ball x0 δ, y < z → M y < M z := by
    intro y hy z hz hyz
    have hy0 := (hball y hy).2
    have hz0 := (hball z hz).2
    have hprod : 0 < (c * y + e) * (c * z + e) := by
      have hconn : IsPreconnected ((fun y => c * y + e) '' Metric.ball x0 δ) :=
        (convex_ball x0 δ).isPreconnected.image _ (by fun_prop)
      rcases lt_or_gt_of_ne hy0 with h | h <;> rcases lt_or_gt_of_ne hz0 with h' | h'
      · exact mul_pos_of_neg_of_neg h h'
      · obtain ⟨w, hw, hw0⟩ := hconn.ordConnected.out (mem_image_of_mem _ hy)
          (mem_image_of_mem _ hz) ⟨h.le, h'.le⟩
        exact absurd hw0 (hball w hw).2
      · obtain ⟨w, hw, hw0⟩ := hconn.ordConnected.out (mem_image_of_mem _ hz)
          (mem_image_of_mem _ hy) ⟨h'.le, h.le⟩
        exact absurd hw0 (hball w hw).2
      · exact mul_pos h h'
    have : M z - M y = (a * e - b * c) * (z - y) / ((c * y + e) * (c * z + e)) := by
      simp only [hM]
      rw [div_sub_div _ _ hz0 hy0]
      congr 1 <;> ring
    have : 0 < M z - M y := this ▸ div_pos (mul_pos hdet (by linarith)) hprod
    linarith
  have hx0b : x0 ∈ Metric.ball x0 δ := Metric.mem_ball_self hδ
  have hlimit : ∀ (σ : Side) (I : Set ℝ), IsOpen I → I.OrdConnected → I ⊆ Metric.ball x0 δ →
      (∀ y ∈ I, 0 < σ.sign * M y) → ∀ [NeBot (𝓝[I] x0)], u x0 = p.a σ ∧ ∀ y ∈ I, p.a σ < u y := by
    intro σ I hI hIc hIb hsign _
    have heq := times_eq (a := a) (b := b) (c := c) (e := e) hm hF hp hbd hI hIc
      (fun y hy => (hball y (hIb hy)).1) (fun y hy => (hball y (hIb hy)).2) hsign
    obtain ⟨-, hs⟩ := hp
    obtain ⟨-, -, hab, -, -, hmon, himg, -⟩ := hs σ
    have hpos : ∀ y ∈ I, 0 < |M y| := fun y hy =>
      abs_pos.2 fun h => by have := hsign y hy; rw [h, mul_zero] at this; exact lt_irrefl 0 this
    have hto : Tendsto (fun y => |M y|) (𝓝[I] x0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hMc.tendsto.abs).mono_left (nhdsWithin_le_nhds (s := I))
        simpa [hM0] using this
      · filter_upwards [self_mem_nhdsWithin] with y hy using hpos y hy
    have h1 : Tendsto u (𝓝[I] x0) (𝓝 (p.a σ)) :=
      ((tendsto_wall_zero hab hmon himg).comp hto).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (heq hy).symm)
    have h2 : Tendsto u (𝓝[I] x0) (𝓝 (u x0)) :=
      (hF.cont.continuousAt (hF.isOpen.mem_nhds hx0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨tendsto_nhds_unique h2 h1, fun y hy => ?_⟩
    rw [heq hy]
    exact (himg ▸ mem_image_of_mem (p.u σ) (hpos y hy) : p.u σ |M y| ∈ Ioo (p.a σ) (p.b σ)).1
  set Il := Ioo (x0 - δ) x0
  set Ir := Ioo x0 (x0 + δ)
  have hIl : Il ⊆ Metric.ball x0 δ := fun y hy => by
    rw [Real.ball_eq_Ioo]; exact ⟨hy.1, hy.2.trans (by linarith)⟩
  have hIr : Ir ⊆ Metric.ball x0 δ := fun y hy => by
    rw [Real.ball_eq_Ioo]; exact ⟨lt_trans (by linarith) hy.1, hy.2⟩
  have hnl : NeBot (𝓝[Il] x0) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith : x0 - δ < x0)]; infer_instance
  have hnr : NeBot (𝓝[Ir] x0) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith : x0 < x0 + δ)]; infer_instance
  have hl := hlimit .left Il isOpen_Ioo ordConnected_Ioo hIl (fun y hy => by
    have := hincr y (hIl hy) x0 hx0b hy.2
    simp only [Side.sign]; linarith)
  have hr := hlimit .right Ir isOpen_Ioo ordConnected_Ioo hIr (fun y hy => by
    have := hincr x0 hx0b y (hIr hy) hy.1
    simp only [Side.sign]; linarith)
  refine no_extremum hF hx0 (Or.inl ?_)
  have hmem : ∀ᶠ y in 𝓝[≠] x0, y ∈ Il ∪ Ir := by
    have hb : ∀ᶠ y in 𝓝[≠] x0, y ∈ Metric.ball x0 δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x0 hδ)
    filter_upwards [hb, self_mem_nhdsWithin] with y hy hne
    rw [Real.ball_eq_Ioo] at hy
    exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hy.1, h⟩) fun h => ⟨h, hy.2⟩
  filter_upwards [hmem] with y hy
  rcases hy with hy | hy
  · rw [hl.1]; exact hl.2 y hy
  · rw [hr.1]; exact hr.2 y hy

/-- `M` has no pole on the arc. -/
theorem no_pole (hm : SlitMatches γ A d) (hF : ShoreChart A i F J u)
    (hp : IsPiece planeRegion (fun _ => A) p) (hdet : 0 < a * e - b * c)
    (hbd : ∀ x ∈ J, c * x + e ≠ 0 → F (realPt x) = p.F (realPt ((a * x + b) / (c * x + e))))
    {x0 : ℝ} (hx0 : x0 ∈ J) (h0 : c * x0 + e = 0) : False := by
  have hc : c ≠ 0 := by
    rintro rfl
    have he : e = 0 := by linarith
    rw [he] at hdet
    simp at hdet
  have hnum0 : a * x0 + b ≠ 0 := by
    intro h
    have : a * e - b * c = 0 := by linear_combination a * h0 - c * h
    linarith
  set M := fun x => (a * x + b) / (c * x + e) with hM
  have hcy : ∀ y, c * y + e = c * (y - x0) := fun y => by linear_combination h0
  have hsgn : ∀ᶠ y in 𝓝 x0, y ∈ J ∧ (a * y + b) * c < 0 := by
    refine Filter.Eventually.and (hF.isOpen.mem_nhds hx0) ?_
    refine (by fun_prop : ContinuousAt (fun y => (a * y + b) * c) x0).eventually_lt_const ?_
    have : (a * x0 + b) * c = -(a * e - b * c) := by linear_combination a * h0
    show (a * x0 + b) * c < 0
    rw [this]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsgn
  have hden : ∀ y, y ≠ x0 → c * y + e ≠ 0 := fun y hy => by
    rw [hcy]; exact mul_ne_zero hc (sub_ne_zero.2 hy)
  have hprod : ∀ y ∈ Metric.ball x0 δ, (a * y + b) * (c * y + e) = (a * y + b) * c * (y - x0) :=
    fun y _ => by rw [hcy]; ring
  have hMsign : ∀ y ∈ Metric.ball x0 δ, y ≠ x0 → ∀ s : ℝ, 0 < s * ((a * y + b) * (c * y + e)) →
      0 < s * M y := by
    intro y _ hne s hs
    have hsq : 0 < (c * y + e) ^ 2 := sq_pos_of_ne_zero (hden y hne)
    have : s * M y = s * ((a * y + b) * (c * y + e)) / (c * y + e) ^ 2 := by
      simp only [hM]
      field_simp [hden y hne]
    rw [this]; exact div_pos hs hsq
  have htop : Tendsto (fun y => |M y|) (𝓝[≠] x0) atTop := by
    have h1 : Tendsto (fun y => |c * y + e|) (𝓝[≠] x0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y => |c * y + e|) (𝓝 x0) (𝓝 |c * x0 + e|) :=
          (by fun_prop : Continuous fun y => |c * y + e|).tendsto x0
        rw [h0, abs_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy using abs_pos.2 (hden y hy)
    have h2 : Tendsto (fun y => |a * y + b|) (𝓝[≠] x0) (𝓝 |a * x0 + b|) :=
      ((by fun_prop : Continuous fun y => |a * y + b|).tendsto x0).mono_left nhdsWithin_le_nhds
    have := h2.pos_mul_atTop (abs_pos.2 hnum0) (tendsto_inv_nhdsGT_zero.comp h1)
    refine this.congr fun y => ?_
    simp only [hM, Function.comp_apply, div_eq_mul_inv, abs_mul, abs_inv]
  have hlimit : ∀ (σ : Side) (I : Set ℝ), IsOpen I → I.OrdConnected → I ⊆ Metric.ball x0 δ →
      (∀ y ∈ I, y ≠ x0) → (∀ y ∈ I, 0 < σ.sign * M y) → ∀ [NeBot (𝓝[I] x0)],
      u x0 = p.b σ ∧ ∀ y ∈ I, u y < p.b σ := by
    intro σ I hI hIc hIb hne hsign _
    have heq := times_eq (a := a) (b := b) (c := c) (e := e) hm hF hp hbd hI hIc
      (fun y hy => (hball y (hIb hy)).1) (fun y hy => hden y (hne y hy)) hsign
    obtain ⟨-, hs⟩ := hp
    obtain ⟨-, -, hab, -, -, hmon, himg, -⟩ := hs σ
    have hpos : ∀ y ∈ I, 0 < |M y| := fun y hy =>
      abs_pos.2 fun h => by have := hsign y hy; rw [h, mul_zero] at this; exact lt_irrefl 0 this
    have h1 : Tendsto u (𝓝[I] x0) (𝓝 (p.b σ)) :=
      ((tendsto_wall_top hab hmon himg).comp (htop.mono_left (nhdsWithin_mono x0 hne))).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (heq hy).symm)
    have h2 : Tendsto u (𝓝[I] x0) (𝓝 (u x0)) :=
      (hF.cont.continuousAt (hF.isOpen.mem_nhds hx0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨tendsto_nhds_unique h2 h1, fun y hy => ?_⟩
    rw [heq hy]
    exact (himg ▸ mem_image_of_mem (p.u σ) (hpos y hy) : p.u σ |M y| ∈ Ioo (p.a σ) (p.b σ)).2
  set Il := Ioo (x0 - δ) x0
  set Ir := Ioo x0 (x0 + δ)
  have hIl : Il ⊆ Metric.ball x0 δ := fun y hy => by
    rw [Real.ball_eq_Ioo]; exact ⟨hy.1, hy.2.trans (by linarith)⟩
  have hIr : Ir ⊆ Metric.ball x0 δ := fun y hy => by
    rw [Real.ball_eq_Ioo]; exact ⟨lt_trans (by linarith) hy.1, hy.2⟩
  have hnl : NeBot (𝓝[Il] x0) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith : x0 - δ < x0)]; infer_instance
  have hnr : NeBot (𝓝[Ir] x0) := by
    rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith : x0 < x0 + δ)]; infer_instance
  -- to the left of the pole `M` is positive, to the right negative
  have hl := hlimit .right Il isOpen_Ioo ordConnected_Ioo hIl (fun y hy => hy.2.ne) (fun y hy => by
    refine hMsign y (hIl hy) hy.2.ne _ ?_
    rw [hprod y (hIl hy)]
    have := mul_pos_of_neg_of_neg (hball y (hIl hy)).2 (sub_neg.2 hy.2)
    simpa [Side.sign] using this)
  have hr := hlimit .left Ir isOpen_Ioo ordConnected_Ioo hIr (fun y hy => hy.1.ne') (fun y hy => by
    refine hMsign y (hIr hy) hy.1.ne' _ ?_
    rw [hprod y (hIr hy)]
    have := mul_neg_of_neg_of_pos (hball y (hIr hy)).2 (sub_pos.2 hy.1)
    simp only [Side.sign]; linarith)
  refine no_extremum hF hx0 (Or.inr ?_)
  have hmem : ∀ᶠ y in 𝓝[≠] x0, y ∈ Il ∪ Ir := by
    have hb : ∀ᶠ y in 𝓝[≠] x0, y ∈ Metric.ball x0 δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x0 hδ)
    filter_upwards [hb, self_mem_nhdsWithin] with y hy hne
    rw [Real.ball_eq_Ioo] at hy
    exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hy.1, h⟩) fun h => ⟨h, hy.2⟩
  filter_upwards [hmem] with y hy
  rcases hy with hy | hy
  · rw [hl.1]; exact hl.2 y hy
  · rw [hr.1]; exact hr.2 y hy

end

/-! ### The statement -/

/-- **A shore chart is the chart of a cut piece after a real Möbius map.** -/
theorem shore_piece {γ : ℝ} {h : PlaneField} {A : Curve} (hA : A.finish = pole) {d : CutData}
    (hd : IsSlitCut γ (h, fun _ => A) d)
    (hall : ∀ U, IsComp A.traceᶜ U → ∃ m, (d.out m).isSome ∧ (d.piece m).U = U)
    (hm : SlitMatches γ A d) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : ShoreChart A i F J u) :
    ∃ m, (d.out m).isSome ∧ IsPiece planeRegion (fun _ => A) (d.piece m) ∧
      ∃ a b c e : ℝ, 0 < a * e - b * c ∧
        (∀ z ∈ QH, F (pt z) = (d.piece m).F (pt (realMobius a b c e z))) ∧
        ∀ x ∈ J, c * x + e ≠ 0 ∧ 0 < i.opp.sign * ((a * x + b) / (c * x + e)) ∧
          F (realPt x) = (d.piece m).F (realPt ((a * x + b) / (c * x + e))) ∧
          u x = (d.piece m).u i.opp |(a * x + b) / (c * x + e)| := by
  obtain ⟨U, hU, hFU⟩ := hF.comp
  obtain ⟨m, hmS, hmU⟩ := hall U hU
  have hp : IsPiece planeRegion (fun _ => A) (d.piece m) := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hmS
    obtain ⟨l, f, c, hr, hp, -⟩ := hd.1 m v.1 v.2 hv
    unfold RawChain.single at hr
    split_ifs at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl, rfl⟩ := hr
    exact hp
  have hpole : pole ∉ U := by
    obtain ⟨z, -, rfl⟩ := hU
    exact fun h => connectedComponentIn_subset _ _ h
      (⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← hA]; rfl⟩ : pole ∈ A.trace)
  have hG : Extended (d.piece m).F half U := hmU ▸ (hp.2 .left).1.1
  obtain ⟨a, b, c, e, hdet, hM⟩ := two_charts hFU hG hpole
  have hbd : ∀ x ∈ J, c * x + e ≠ 0 →
      F (realPt x) = (d.piece m).F (realPt ((a * x + b) / (c * x + e))) :=
    fun x _ hx => boundary_value hFU.2 hG.2 hdet hM hx
  refine ⟨m, hmS, hp, a, b, c, e, hdet, hM, fun x hx => ?_⟩
  have hden : c * x + e ≠ 0 := fun h0 => no_pole hm hF hp hdet hbd hx h0
  have hnum : a * x + b ≠ 0 := fun h0 => no_zero hm hF hp hdet hbd hx h0
  set M := fun y => (a * y + b) / (c * y + e) with hMdef
  have hMc : ContinuousAt M x := ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hMx : M x ≠ 0 := div_ne_zero hnum hden
  -- the side on which `M x` lies
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, 0 < σ.sign * M x := by
    rcases lt_or_gt_of_ne hMx with h | h
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simpa [Side.sign] using h⟩
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ J ∧ c * y + e ≠ 0 ∧ 0 < σ.sign * M y := by
    refine Filter.Eventually.and (hF.isOpen.mem_nhds hx) (Filter.Eventually.and ?_ ?_)
    · exact (by fun_prop : ContinuousAt (fun y => c * y + e) x).eventually_ne hden
    · exact (hMc.const_mul σ.sign).eventually_const_lt hσ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have heq := times_eq (a := a) (b := b) (c := c) (e := e) (σ := σ) (I := Metric.ball x δ) hm hF hp
    hbd Metric.isOpen_ball (convex_ball x δ).isPreconnected.ordConnected
    (fun y hy => (hball y hy).1) (fun y hy => (hball y hy).2.1) (fun y hy => (hball y hy).2.2)
  -- monotonicity tells the side
  have hσi : σ = i.opp := by
    set y := x + δ / 2 with hy
    have hxb : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
    have hyb : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, hy, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have hxy : x < y := by rw [hy]; linarith
    have hyd := (hball y hyb).2.1
    have hincr : M x < M y := by
      have hprod : 0 < (c * x + e) * (c * y + e) := by
        have hconn : IsPreconnected ((fun y => c * y + e) '' Metric.ball x δ) :=
          (convex_ball x δ).isPreconnected.image _ (by fun_prop)
        rcases lt_or_gt_of_ne hden with h | h <;> rcases lt_or_gt_of_ne hyd with h' | h'
        · exact mul_pos_of_neg_of_neg h h'
        · obtain ⟨w, hw, hw0⟩ := hconn.ordConnected.out (mem_image_of_mem _ hxb)
            (mem_image_of_mem _ hyb) ⟨h.le, h'.le⟩
          exact absurd hw0 (hball w hw).2.1
        · obtain ⟨w, hw, hw0⟩ := hconn.ordConnected.out (mem_image_of_mem _ hyb)
            (mem_image_of_mem _ hxb) ⟨h'.le, h.le⟩
          exact absurd hw0 (hball w hw).2.1
        · exact mul_pos h h'
      have : M y - M x = (a * e - b * c) * (y - x) / ((c * x + e) * (c * y + e)) := by
        simp only [hMdef]
        rw [div_sub_div _ _ hyd hden]
        congr 1 <;> ring
      have : 0 < M y - M x := this ▸ div_pos (mul_pos hdet (by linarith)) hprod
      linarith
    obtain ⟨-, hs⟩ := hp
    obtain ⟨-, -, -, -, -, hmon, -, -⟩ := hs σ
    have hux := heq hxb
    have huy := heq hyb
    have hpos : ∀ z ∈ Metric.ball x δ, 0 < |M z| := fun z hz =>
      abs_pos.2 fun h => by
        have := (hball z hz).2.2
        rw [h, mul_zero] at this
        exact lt_irrefl 0 this
    have hi := hF.mono
    have hyJ := (hball y hyb).1
    have hyσ := (hball y hyb).2.2
    cases σ
    · simp only [Side.sign] at hσ hyσ
      have h1 : |M y| < |M x| := by
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      have h2 : u y < u x := by
        rw [hux, huy]; exact hmon (hpos y hyb) (hpos x hxb) h1
      cases i
      · exact absurd (hi hx hyJ hxy) (lt_asymm h2)
      · rfl
    · simp only [Side.sign, one_mul] at hσ hyσ
      have h1 : |M x| < |M y| := by
        rw [abs_of_pos hσ, abs_of_pos hyσ]; exact hincr
      have h2 : u x < u y := by
        rw [hux, huy]; exact hmon (hpos x hxb) (hpos y hyb) h1
      cases i
      · rfl
      · exact absurd (hi hx hyJ hxy) (lt_asymm h2)
  subst hσi
  exact ⟨hden, hσ, hbd x hx hden, heq (Metric.mem_ball_self hδ)⟩

end MoT.Pf.S18_N4e
