import MoT.S25BRC

/-!
# 25.J2: two charts of one bead differ by a dilation

`charts_dil`: the deterministic part: the transition is an automorphism of the half-plane which carries one timed curve into the other at the dense
set of times at which the curve is in the open bead; the two ends of the interval show that it fixes `0` and `∞`. No property of the curve is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Bornology
open scoped NNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S25J

open MoT.Sfc MoT.Sk25 MoT.Sec25Comp IGBlueprint.Lib

section Det

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p p' : Dec hWin 1} {F F' : SphereMap} {o e o' e' : ℝ≥0}
  {β β' : ℝ → Sph}

theorem pole_notMem (H : BeadPath γ h c a D p F o e β) : pole ∉ D := by
  obtain ⟨z, -, rfl⟩ := H.bead.comp
  intro hm
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hm
  exact OnePoint.coe_ne_infty w hw

/-- The times at which the curve is in the open bead are dense in the interval. -/
theorem visits_dense (H : BeadPath γ h c a D p F o e β) : closure {u : ℝ | pt (c.η (a + u)) ∈ D} = Icc (o : ℝ) e := by
  rw [← H.times]
  unfold SkB.beadTimes
  congr 1
  ext u
  simp [SkB.outPath, Side.sign]

theorem visits_half (H : BeadPath γ h c a D p F o e β) {u : ℝ} (hu : pt (c.η (a + u)) ∈ D) : β u ∈ half := by
  have hu' : u ∈ Icc (o : ℝ) e := visits_dense H ▸ subset_closure hu
  by_contra hn
  exact Pf.S19_N19_U.chart_outside H.chart.1 (pole_notMem H) (mem_closure H u) hn (by rw [H.lift u hu']; exact hu)

theorem same_times (H : BeadPath γ h c a D p F o e β) (H' : BeadPath γ h c a D p' F' o' e' β') : o = o' ∧ e = e' := by
  have h1 : Icc (o : ℝ) e = Icc (o' : ℝ) e' := H.times.symm.trans H'.times
  have h2 := (Icc_eq_Icc_iff (NNReal.coe_le_coe.2 H.lt.le)).1 h1
  exact ⟨NNReal.coe_injective h2.1, NNReal.coe_injective h2.2⟩

/-- **Two charts of one bead**, with the timed curves. -/
theorem charts_dil (H : BeadPath γ h c a D p F o e β) (H' : BeadPath γ h c a D p' F' o' e' β') :
    ∃ v : ℝ, 0 < v ∧ (∀ u, β u = dilation v (β' u)) ∧ EqOn F' (F ∘ dilation v) (closure half) := by
  obtain ⟨rfl, rfl⟩ := same_times H H'
  have hpole := pole_notMem H
  have hcf := N13_1Fin.cc_conformal hpole H.chart
  have hcf' := N13_1Fin.cc_conformal hpole H'.chart
  set g := Function.invFunOn (localCoord F) QuantumZipper.H ∘ localCoord F' with hg
  have hgc : IsConformalBijection g QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hcf) hcf'
  have hgf : ∀ z ∈ QuantumZipper.H, F (pt (g z)) = F' (pt z) := by
    intro z hz
    have h1 : localCoord F' z ∈ localCoord F '' QuantumZipper.H := hcf.2.surjOn (hcf'.2.mapsTo hz)
    have h2 : localCoord F (g z) = localCoord F' z := Function.invFunOn_eq h1
    rw [N13_1Fin.cc_pt hpole H.chart (hgc.2.mapsTo hz), N13_1Fin.cc_pt hpole H'.chart hz, h2]
  -- at the visits the transition carries one curve into the other
  have hvis : ∀ u, pt (c.η (a + u)) ∈ D → ∃ z ∈ QuantumZipper.H, β' u = pt z ∧ β u = pt (g z) := by
    intro u hu
    have hu' : u ∈ Icc (o : ℝ) e := visits_dense H ▸ subset_closure hu
    obtain ⟨z, hz, hzu⟩ := visits_half H' hu
    refine ⟨z, hz, hzu.symm, H.chart.1.1.2.2.1.injOn (visits_half H hu) ⟨_, hgc.2.mapsTo hz, rfl⟩ ?_⟩
    rw [H.lift u hu', hgf z hz, ← H'.lift u hu', ← hzu]
  -- the two ends
  have hend : ∀ t ∈ Icc (o : ℝ) e, ∃ z : ℕ → ℂ, (∀ n, z n ∈ QuantumZipper.H) ∧ Tendsto (fun n => pt (z n)) atTop (𝓝 (β' t)) ∧
      Tendsto (fun n => pt (g (z n))) atTop (𝓝 (β t)) := by
    intro t ht
    rw [← visits_dense H] at ht
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 ht
    choose z hz h1 h2 using fun n => hvis (w n) (hw n)
    exact ⟨z, hz, ((H'.cont.tendsto t).comp hlim).congr h1, ((H.cont.tendsto t).comp hlim).congr h2⟩
  have hoe : (o : ℝ) ≤ e := NNReal.coe_le_coe.2 H.lt.le
  obtain ⟨z1, hz1, a1, a2⟩ := hend e (right_mem_Icc.2 hoe)
  obtain ⟨z2, hz2, b1, b2⟩ := hend o (left_mem_Icc.2 hoe)
  rw [H'.after e le_rfl] at a1
  rw [H.after e le_rfl] at a2
  rw [H'.before o le_rfl] at b1
  rw [H.before o le_rfl] at b2
  have hzero : ∀ w : ℕ → ℂ, Tendsto (fun n => pt (w n)) atTop (𝓝 (pt 0)) → Tendsto w atTop (𝓝 0) := fun w h =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.tendsto_nhds_iff.2 h
  have hinf : ∀ w : ℕ → ℂ, Tendsto (fun n => pt (w n)) atTop (𝓝 pole) → Tendsto w atTop (cobounded ℂ) := by
    intro w h
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  obtain ⟨v, hv, hgv⟩ := Pf.S19_N19_U.dilation_of_aut hgc hz1 hz2 (hzero _ a1) (hzero _ a2) (hinf _ b1) (hinf _ b2)
  refine ⟨v, hv, fun u => ?_, ?_⟩
  · rcases le_total u o with h1 | h1
    · rw [H.before u h1, H'.before u h1]; rfl
    rcases le_total (e : ℝ) u with h2 | h2
    · rw [H.after u h2, H'.after u h2, N6_5.dilation_pt, mul_zero]
    have hcl : IsClosed {u | β u = dilation v (β' u)} := isClosed_eq H.cont ((dil_cont hv).comp H'.cont)
    refine closure_minimal (fun w hw => ?_) hcl (by rw [visits_dense H]; exact ⟨h1, h2⟩ : u ∈ closure {u : ℝ | pt (c.η (a + u)) ∈ D})
    obtain ⟨z, hz, e1, e2⟩ := hvis w hw
    show β w = dilation v (β' w)
    rw [e1, e2, hgv z hz]; rfl
  · have h1 : EqOn F' (F ∘ dilation v) half := by
      rintro _ ⟨z, hz, rfl⟩
      rw [← hgf z hz, hgv z hz]; rfl
    exact h1.of_subset_closure H'.chart.1.2
      (H.chart.1.2.comp (dil_cont hv).continuousOn (N6_5.dilation_mapsTo_closure_half hv)) subset_closure subset_rfl

/-- The filling of one chart is the dilated filling of the other. -/
theorem readIn_dil (H : BeadPath γ h c a D p F o e β) (H' : BeadPath γ h c a D p' F' o' e' β') {v : ℝ} (hv : 0 < v)
    (hb : ∀ u, β u = dilation v (β' u)) : readIn p = (readIn p').map (dilation v) := by
  obtain ⟨rfl, rfl⟩ := same_times H H'
  have hq : Continuous fun s : ℝ => β' (e - s * (e - o)) := H'.cont.comp (by fun_prop)
  rw [H.fill, H'.fill, N5_2.map_ofFun hq.continuousOn (dil_cont hv)]
  exact congrArg Curve.ofFun (funext fun s => hb _)

theorem readIn_trace (H : BeadPath γ h c a D p F o e β) : (readIn p).trace ⊆ closure half := by
  have hq : Continuous fun s : ℝ => β (e - s * (e - o)) := H.cont.comp (by fun_prop)
  rw [H.fill, N30_2Trace.trace_ofFun hq.continuousOn]
  rintro _ ⟨s, -, rfl⟩
  exact mem_closure H _

end Det

/-- The chord of a dilated filling is the dilated chord. -/
theorem chordOf_dil {A : Curve} (hA : A.trace ⊆ closure half) (hp : A.projectsTo half pole (chordOf A)) {v : ℝ} (hv : 0 < v) :
    chordOf (A.map (dilation v)) = (chordOf A).map (dilation v) := by
  have h1 := N36_2Fin.Phy.projects_map (dil_cont hv).continuousOn (dil_inj hv).injOn hA hp
  rw [dil_half hv, N6_5.dilation_pole] at h1
  exact chordOf_eq h1

/-! ## The piece -/

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

open scoped ENNReal in
theorem n25_J2_of (hB : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
      (∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let A := readIn p
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ Γ.singleBirths ∧ frontier half ⊆ Γ.trace ∧ A.projectsTo half pole Γ ∧
        (∃ T, A.collapse half pole Γ T ∧ ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧
          ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
        ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ A V s φ u ∧ fillRoot β V = φ pole)) (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β p' F' o' e' β', BeadPath γ (h x) η a D p F o e β → BeadPath γ (h x) η a D p' F' o' e' β' →
        ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ EqOn F' (F ∘ dilation c) (closure half) ∧
          inChord p = (inChord p').map (dilation c) ∧
          ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces := by
  filter_upwards [hB hγ P h ξ hC a] with x hx
  intro _ D p F o e β p' F' o' e' β' H H'
  obtain ⟨v, hv, h1, h2⟩ := charts_dil H H'
  have h3 : inChord p = (inChord p').map (dilation v) := by
    show chordOf (readIn p) = _
    rw [readIn_dil H H' hv h1]
    exact chordOf_dil (readIn_trace H') (hx.2.2 D p' F' o' e' β' H').2.2.2.2.1 hv
  exact ⟨v, hv, h1, h2, h3, fun V => h3 ▸ faces_dil hv _ V⟩

/-- **25.J2, the charts of one bead**: two charts of the same bead differ by a dilation, which carries the timed curve, the chord and its components
along. -/
theorem n25_J2 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β p' F' o' e' β', BeadPath γ (h x) η a D p F o e β → BeadPath γ (h x) η a D p' F' o' e' β' →
        ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ EqOn F' (F ∘ dilation c) (closure half) ∧
          inChord p = (inChord p').map (dilation c) ∧
          ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces :=
  n25_J2_of MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a

end MoT.S25J
