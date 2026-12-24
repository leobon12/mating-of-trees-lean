import MoT.S31CHDef
import MoT.S27CBD
import MoT.S25FL3B

/-!
# 31.B1c, part B: the traversal interval determines the bead

`AbsBead.of_path`: a bead of the half at `a` in absolute time. `AbsBead.region`: two beads, of the halves at two times, with the same traversal
interval are the same component. `AbsBead.dil`: then their blocks and charts differ by one dilation (25.J2, in absolute time).
`AbsBead.spot`: the curve is at the point `y` of the open outward chart exactly when it is at the image of `y`. Everything is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Bornology
open scoped NNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S31CH

open MoT.Sfc MoT.Sk25 IGBlueprint.Lib MoT.S25J

variable {γ : ℝ} {h : PlaneField} {c : Contour} {A B : ℝ} {D D' : Region} {p p' : Dec hWin 1} {F F' : SphereMap} {β β' : ℝ → Sph}

theorem AbsBead.of_path {a : ℝ} {o e : ℝ≥0} (H : BeadPath γ h c a D p F o e β) (ho : 0 < o)
    (hp : (readIn p).projectsTo half pole (inChord p)) : AbsBead γ h c (a + o) (a + e) D p F fun t => β (t - a) where
  lt := by have := NNReal.coe_lt_coe.2 H.lt; linarith
  comp := ⟨a, by have : (0 : ℝ) < o := ho; linarith, H.bead.comp⟩
  chart := H.chart.1
  field := H.bead.field
  times := by
    have h1 := visits_dense H
    have h2 : {t : ℝ | pt (c.η t) ∈ D} = (Homeomorph.subRight a) ⁻¹' {u : ℝ | pt (c.η (a + u)) ∈ D} := by
      ext t
      show _ ↔ pt (c.η (a + (t - a))) ∈ D
      rw [add_sub_cancel]; rfl
    rw [h2, ← Homeomorph.preimage_closure, h1]
    ext t
    show _ ≤ t - a ∧ t - a ≤ _ ↔ _
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
  cont := H.cont.comp (by fun_prop)
  before t ht := H.before _ (by linarith)
  after t ht := H.after _ (by linarith)
  inside t := mem_closure H _
  lift t ht := by rw [H.lift _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel]
  fill := by
    rw [H.fill]
    refine congrArg Curve.ofFun (funext fun s => ?_)
    congr 1; ring
  chord := hp

namespace AbsBead

theorem pole_notMem (H : AbsBead γ h c A B D p F β) : pole ∉ D := by
  obtain ⟨a, -, z, -, rfl⟩ := H.comp
  intro hm
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hm
  exact OnePoint.coe_ne_infty w hw

theorem isOpen (H : AbsBead γ h c A B D p F β) : IsOpen D := H.chart.1.2.1.1

theorem visit (H : AbsBead γ h c A B D p F β) {t : ℝ} (ht : pt (c.η t) ∈ D) : t ∈ Icc A B := H.times ▸ subset_closure ht

theorem visit_half (H : AbsBead γ h c A B D p F β) {t : ℝ} (ht : pt (c.η t) ∈ D) : β t ∈ half := by
  by_contra hn
  exact Pf.S19_N19_U.chart_outside H.chart H.pole_notMem (H.inside t) hn (by rw [H.lift t (H.visit ht)]; exact ht)

/-- **The same interval, the same bead**, one half: a component of a half is not left inside its interval by a component of another half. -/
theorem region_sub (hc : ContourFacts c) (hcont : Continuous c.η) (H : AbsBead γ h c A B D p F β) (H' : AbsBead γ h c A B D' p' F' β') : D ⊆ D' := by
  obtain ⟨a, -, hD⟩ := H.comp
  obtain ⟨a', ha', hD'⟩ := H'.comp
  have hpt : Continuous fun t => pt (c.η t) := OnePoint.continuous_coe.comp hcont
  -- a common point
  have h1 : (Ioo A B ∩ {t | pt (c.η t) ∈ D}).Nonempty := by
    have h2 : (A + B) / 2 ∈ closure {t | pt (c.η t) ∈ D} := by rw [H.times]; constructor <;> linarith [H.lt]
    exact mem_closure_iff.1 h2 _ isOpen_Ioo ⟨by linarith [H.lt], by linarith [H.lt]⟩
  obtain ⟨t, ht, htD⟩ := h1
  obtain ⟨t', ⟨-, h3⟩, h4⟩ := mem_closure_iff.1 (show t ∈ closure {t | pt (c.η t) ∈ D'} by rw [H'.times]; exact Ioo_subset_Icc_self ht) _
    (isOpen_Ioo.inter (H.isOpen.preimage hpt)) ⟨ht, htD⟩
  have hconn : IsPreconnected D := by obtain ⟨z, -, rfl⟩ := hD; exact isPreconnected_connectedComponentIn
  by_contra hsub
  obtain ⟨x, hxD, hx⟩ := not_subset.1 hsub
  obtain ⟨y, hyD, hy⟩ : (D ∩ frontier D').Nonempty := by
    by_contra hne
    have hdis : Disjoint D (frontier D') := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
    exact hx (N53_1Fin.sub_frontier hconn ⟨_, h3, h4⟩ hdis hxD)
  rw [H'.isOpen.frontier_eq] at hy
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun e => H.pole_notMem (show pole ∈ D from (show y = pole from e) ▸ hyD) : y ≠ OnePoint.infty)
  have h5 : pt w ∉ openHalf c a' := fun h => hy.2 (S25FL3.comp_closed (S25FL3.isOpen_openHalf c a') hD' hy.1 h)
  have h6 : w ∈ closure (pt ⁻¹' D') := OnePoint.isOpenMap_coe.preimage_closure_subset_closure_preimage (show pt w ∈ closure D' from hy.1)
  have h7 : pt ⁻¹' D' ⊆ interior (future c a') := fun z hz => by
    obtain ⟨z₀, -, rfl⟩ := hD'
    obtain ⟨z', hz', e⟩ := connectedComponentIn_subset _ _ hz
    exact (OnePoint.coe_injective e : z' = z) ▸ hz'
  have h8 : w ∈ Sfc.cut c a' := by
    rw [hc.cut_future a']
    exact ⟨closure_mono (h7.trans interior_subset) h6, fun h => h5 ⟨w, h, rfl⟩⟩
  obtain ⟨s, hs, hsw⟩ := h8.1
  have h9 := (H.visit (t := s) (by rw [hsw]; exact hyD)).1
  exact absurd (show s ≤ a' from hs) (by linarith)

theorem region (hc : ContourFacts c) (hcont : Continuous c.η) (H : AbsBead γ h c A B D p F β) (H' : AbsBead γ h c A B D' p' F' β') : D = D' :=
  (H.region_sub hc hcont H').antisymm (H'.region_sub hc hcont H)

/-- **Two charts of one bead** (25.J2 in absolute time). -/
theorem charts (H : AbsBead γ h c A B D p F β) (H' : AbsBead γ h c A B D p' F' β') :
    ∃ v : ℝ, 0 < v ∧ (∀ u, β u = dilation v (β' u)) ∧ EqOn F' (F ∘ dilation v) (closure half) := by
  have hpole := H.pole_notMem
  have hcf := N13_1Fin.cc_conformal hpole ⟨H.chart, rfl, rfl⟩
  have hcf' := N13_1Fin.cc_conformal hpole ⟨H'.chart, rfl, rfl⟩
  set g := Function.invFunOn (localCoord F) QuantumZipper.H ∘ localCoord F' with hg
  have hgc : IsConformalBijection g QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hcf) hcf'
  have hgf : ∀ z ∈ QuantumZipper.H, F (pt (g z)) = F' (pt z) := by
    intro z hz
    have h1 : localCoord F' z ∈ localCoord F '' QuantumZipper.H := hcf.2.surjOn (hcf'.2.mapsTo hz)
    have h2 : localCoord F (g z) = localCoord F' z := Function.invFunOn_eq h1
    rw [N13_1Fin.cc_pt hpole ⟨H.chart, rfl, rfl⟩ (hgc.2.mapsTo hz), N13_1Fin.cc_pt hpole ⟨H'.chart, rfl, rfl⟩ hz, h2]
  have hvis : ∀ u, pt (c.η u) ∈ D → ∃ z ∈ QuantumZipper.H, β' u = pt z ∧ β u = pt (g z) := by
    intro u hu
    have hu' := H.visit hu
    obtain ⟨z, hz, hzu⟩ := H'.visit_half hu
    refine ⟨z, hz, hzu.symm, H.chart.1.2.2.1.injOn (H.visit_half hu) ⟨_, hgc.2.mapsTo hz, rfl⟩ ?_⟩
    rw [H.lift u hu', hgf z hz, ← H'.lift u hu', ← hzu]
  have hend : ∀ t ∈ Icc A B, ∃ z : ℕ → ℂ, (∀ n, z n ∈ QuantumZipper.H) ∧ Tendsto (fun n => pt (z n)) atTop (𝓝 (β' t)) ∧
      Tendsto (fun n => pt (g (z n))) atTop (𝓝 (β t)) := by
    intro t ht
    rw [← H.times] at ht
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 ht
    choose z hz h1 h2 using fun n => hvis (w n) (hw n)
    exact ⟨z, hz, ((H'.cont.tendsto t).comp hlim).congr h1, ((H.cont.tendsto t).comp hlim).congr h2⟩
  obtain ⟨z1, hz1, a1, a2⟩ := hend B (right_mem_Icc.2 H.lt.le)
  obtain ⟨z2, hz2, b1, b2⟩ := hend A (left_mem_Icc.2 H.lt.le)
  rw [H'.after B le_rfl] at a1
  rw [H.after B le_rfl] at a2
  rw [H'.before A le_rfl] at b1
  rw [H.before A le_rfl] at b2
  have hzero : ∀ w : ℕ → ℂ, Tendsto (fun n => pt (w n)) atTop (𝓝 (pt 0)) → Tendsto w atTop (𝓝 0) := fun w h =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.tendsto_nhds_iff.2 h
  have hinf : ∀ w : ℕ → ℂ, Tendsto (fun n => pt (w n)) atTop (𝓝 pole) → Tendsto w atTop (cobounded ℂ) := by
    intro w h
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  obtain ⟨v, hv, hgv⟩ := Pf.S19_N19_U.dilation_of_aut hgc hz1 hz2 (hzero _ a1) (hzero _ a2) (hinf _ b1) (hinf _ b2)
  refine ⟨v, hv, fun u => ?_, ?_⟩
  · rcases le_total u A with h1 | h1
    · rw [H.before u h1, H'.before u h1]; rfl
    rcases le_total B u with h2 | h2
    · rw [H.after u h2, H'.after u h2, N6_5.dilation_pt, mul_zero]
    have hcl : IsClosed {u | β u = dilation v (β' u)} := isClosed_eq H.cont ((dil_cont hv).comp H'.cont)
    refine closure_minimal (fun w hw => ?_) hcl (by rw [H.times]; exact ⟨h1, h2⟩ : u ∈ closure {u : ℝ | pt (c.η u) ∈ D})
    obtain ⟨z, hz, e1, e2⟩ := hvis w hw
    show β w = dilation v (β' w)
    rw [e1, e2, hgv z hz]; rfl
  · have h1 : EqOn F' (F ∘ dilation v) half := by
      rintro _ ⟨z, hz, rfl⟩
      rw [← hgf z hz, hgv z hz]; rfl
    exact h1.of_subset_closure H'.chart.2
      (H.chart.2.comp (dil_cont hv).continuousOn (N6_5.dilation_mapsTo_closure_half hv)) subset_closure subset_rfl

theorem trace (H : AbsBead γ h c A B D p F β) : (readIn p).trace ⊆ closure half := by
  have hq : Continuous fun s : ℝ => β (B - s * (B - A)) := H.cont.comp (by fun_prop)
  rw [H.fill, N30_2Trace.trace_ofFun hq.continuousOn]
  rintro _ ⟨s, -, rfl⟩
  exact H.inside _

/-- **One interval, one block with chord and one chart**, up to a dilation. -/
theorem dil (H : AbsBead γ h c A B D p F β) (H' : AbsBead γ h c A B D p' F' β') : ∃ v : ℝ, 0 < v ∧
    outBead p = mulDec γ (v : ℂ) (outBead p') ∧ ∀ z ∈ points hWin, localCoord (F ∘ exchange) z = localCoord (F' ∘ exchange) ((v : ℂ) * z) := by
  obtain ⟨v, hv, h1, h2⟩ := H.charts H'
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  have hread : readIn p = (readIn p').map (dilation v) := by
    have hq : Continuous fun s : ℝ => β' (B - s * (B - A)) := H'.cont.comp (by fun_prop)
    rw [H.fill, H'.fill, N5_2.map_ofFun hq.continuousOn (dil_cont hv)]
    exact congrArg Curve.ofFun (funext fun s => h1 _)
  have hex : ∀ x, exchange (dilation v x) = dilation v⁻¹ (exchange x) := fun x => by
    rw [N17_2Rev.dilation_exchange (inv_pos.2 hv), inv_inv]
  have hloc : ∀ z ∈ points hWin, localCoord (F ∘ exchange) z = localCoord (F' ∘ exchange) ((v : ℂ) * z) := fun z hz => by
    have hz' : (v : ℂ) * z ∈ points hWin := (conf_mul_half hv).maps hz
    have h3 : exchange (pt ((v : ℂ) * z)) ∈ closure half := subset_closure (S27CB.ext_exchange.1.2.2.1.mapsTo ⟨_, hz', rfl⟩)
    show value (F (exchange (pt z))) = value (F' (exchange (pt ((v : ℂ) * z))))
    rw [h2 h3]
    show _ = value (F (dilation v (exchange (dilation v (pt z)))))
    rw [hex]
    have h5 : ∀ x, dilation v (dilation v⁻¹ x) = x := fun x => by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe w =>
        show pt ((v : ℂ) * (((v⁻¹ : ℝ) : ℂ) * w)) = pt w
        rw [Complex.ofReal_inv, mul_inv_cancel_left₀ hv']
    rw [h5]
  refine ⟨v, hv, Prod.ext ?_ (funext fun _ => ?_), hloc⟩
  · have hFx : ∀ {F : SphereMap}, Extended F half D → Conf (localCoord (F ∘ exchange)) hWin ⊤ := fun hF => by
      have := S27CB.ext_comp hF H.pole_notMem S27CB.ext_exchange subset_rfl
      rw [hF.1.2.2.1.image_eq] at this
      exact (S27CB.conf_of_ext (U := ⊤) this H.pole_notMem fun _ _ => trivial).1
    show p.1 = chg γ hWin (mulChart v) p'.1
    rw [H.field, H'.field, chg_comp γ (hFx H'.chart) (conf_mul_half hv)]
    exact S27CB.chg_congr hloc h
  · show ((chordOf (readIn p)).map exchange).rev = (((chordOf (readIn p')).map exchange).rev).map (atInfinity (mulChart (v : ℂ)⁻¹))
    have h4 : atInfinity (mulChart (v : ℂ)⁻¹) = dilation v⁻¹ := by
      show OnePoint.map _ = OnePoint.map _
      congr 1; funext z
      show (v : ℂ)⁻¹ * z = ((v⁻¹ : ℝ) : ℂ) * z
      rw [Complex.ofReal_inv]
    have hcd := dil_cont (inv_pos.2 hv)
    rw [hread, chordOf_dil H'.trace H'.chord hv, h4, ← N77_3Fin.Sup.map_rev hcd.continuousOn,
      N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (dil_cont hv).continuousOn (mapsTo_univ _ _)
        N17_2Rev.continuous_exchange.continuousOn,
      N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) N17_2Rev.continuous_exchange.continuousOn (mapsTo_univ _ _)
        hcd.continuousOn]
    exact congrArg (fun f => ((chordOf (readIn p')).map f).rev) (funext hex)

/-- **The place of the curve, read in the plane**: the curve is at the point `y` of the open chart exactly when it is at the image of `y`. -/
theorem spot (H : AbsBead γ h c A B D p F β) (t : ℝ) {y : ℂ} (hy : y ∈ points hWin) :
    exchange (β t) = pt y ↔ c.η t = localCoord (F ∘ exchange) y := by
  have hy' : exchange (pt y) ∈ half := S27CB.ext_exchange.1.2.2.1.mapsTo ⟨y, hy, rfl⟩
  have hD : F (exchange (pt y)) ∈ D := H.chart.1.2.2.1.mapsTo hy'
  have hpt : F (exchange (pt y)) = pt (localCoord (F ∘ exchange) y) :=
    (N17_2Chart.pt_value fun e => H.pole_notMem (e ▸ hD)).symm
  have hsw : exchange (β t) = pt y ↔ β t = exchange (pt y) :=
    ⟨fun e => by rw [← e, N3_2.exchange_exchange], fun e => by rw [e, N3_2.exchange_exchange]⟩
  have hy0 : y ≠ 0 := fun e => by
    have : 0 < y.im := hy
    rw [e] at this; exact lt_irrefl _ this
  rw [hsw]
  constructor
  · intro e
    have ht : t ∈ Icc A B := by
      constructor
      · by_contra hlt
        have h1 := hsw.2 e
        rw [H.before t (not_le.1 hlt).le, N6_3.exchange_pole] at h1
        exact hy0 (OnePoint.coe_injective h1).symm
      · by_contra hlt
        have h1 := hsw.2 e
        rw [H.after t (not_le.1 hlt).le, N17_2Ends.exchange_pt_zero] at h1
        exact OnePoint.coe_ne_infty _ h1.symm
    refine OnePoint.coe_injective (?_ : pt (c.η t) = pt _)
    rw [← H.lift t ht, e, hpt]
  · intro e
    have h1 : pt (c.η t) ∈ D := by rw [e, ← hpt]; exact hD
    refine H.chart.1.2.2.1.injOn (H.visit_half h1) hy' ?_
    rw [H.lift t (H.visit h1), e, hpt]

end AbsBead

end MoT.S31CH
