import MoT.Pf.S19_N19_4
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N34_4RoomCorners
import IGBlueprint.Lib.N34_4SideLocal
import IGBlueprint.Lib.N34_4LineExit

/-!
# A walk does not leave its lens before the merger

`D` is a component of the gap between two lines, `c0` and `c1` its corners. A continuous lift of a walk which starts
in `D` and stays between the two lines can leave the closure of `D` only through a corner (`path_pinch`). The chart
takes the corners to `0` and `∞`, and the arc over the walk lies on both sides of the tip of the block, so a corner
reached before the merger would make the block curve return to `0` or to `∞`. Hence the arc is the chart of the lift.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N34_4 (RoomCorners path_pinch side_locally)

namespace MoT.Pf.S19_N19_4f

open MoT.Pf.S19_N19_4

/-- **A point of the closed component on both lines is a corner.** -/
theorem corner {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) {D : Set ℂ} {u0 : ℂ}
    (hD : D = connectedComponentIn (upSet a.pos ∩ downSet c.pos) u0) {c0 c1 : ℂ} {s0 s1 t0 t1 : ℝ}
    (R : RoomCorners a c D c0 c1 s0 s1 t0 t1) (hac : range a.pos ⊆ closure (downSet c.pos))
    (hca : range c.pos ⊆ closure (upSet a.pos))
    (norun_a : ∀ p q, p < q → ¬ a.pos '' Icc p q ⊆ range c.pos)
    (norun_c : ∀ p q, p < q → ¬ c.pos '' Icc p q ⊆ range a.pos)
    {p : ℂ} (hp : p ∈ closure D) (h1 : p ∈ range a.pos) (h2 : p ∈ range c.pos) : p = c0 ∨ p = c1 := by
  obtain ⟨hUa, hDa, hdisa, hcova, -, -, -, -, -⟩ := ha.sides'
  obtain ⟨hUc, hDc, hdisc, hcovc, -, -, -, -, -⟩ := hc.sides'
  have hDo : IsOpen D := hD ▸ (hUa.inter hDc).connectedComponentIn
  have hDsub : D ⊆ upSet a.pos ∩ downSet c.pos := hD ▸ connectedComponentIn_subset _ _
  have offa : ∀ {w}, w ∈ range a.pos → w ∉ upSet a.pos := fun hw h => (Set.ext_iff.1 hcova _).1 (Or.inl h) hw
  have offc : ∀ {w}, w ∈ range c.pos → w ∉ downSet c.pos := fun hw h => (Set.ext_iff.1 hcovc _).1 (Or.inr h) hw
  -- one half of the claim, for either line
  have key : ∀ (f g : ℝ → ℂ), ProperLine f → ProperLine g → ∀ (S S' T T' : Set ℂ),
      IGBlueprint.Lib.N29_1.SidePair g S S' → Continuous f → D ⊆ S → D ⊆ T → (∀ w ∈ range g, w ∉ S) →
      (∀ w ∈ range f, w ∉ T) → range f ⊆ closure S → (∀ p q, p < q → ¬ f '' Icc p q ⊆ range g) →
      (∀ w, w ∉ range g → w ∈ closure S → w ∈ S) →
      ∀ q0 q1 r0 r1 : ℝ, frontier D ⊆ f '' Icc q0 q1 ∪ g '' Icc r0 r1 → p ∈ range f → p ∈ range g →
        p ∈ f '' Icc q0 q1 := by
    intro f g hf hg S S' T _ hS hfc hDS hDT hgS hfT hfS norun hcl q0 q1 r0 r1 hfr hpf hpg
    by_contra hnot
    obtain ⟨sf, hsf⟩ := hpf
    obtain ⟨sg, hsg⟩ := hpg
    have hB : (f '' Icc q0 q1)ᶜ ∈ 𝓝 (g sg) := by
      rw [hsg]
      exact (isCompact_Icc.image hfc).isClosed.isOpen_compl.mem_nhds hnot
    obtain ⟨M, hM, U, hU, hSM, hUS⟩ := side_locally hg hS sg hB
    rw [hsg] at hM
    obtain ⟨x, hxM, hxD⟩ := mem_closure_iff_nhds.1 hp M hM
    have hUD : U ⊆ D := by
      refine hU.subset_left_of_subset_union (v := (closure D)ᶜ) hDo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_)
        ⟨x, hSM ⟨hDS hxD, hxM⟩, hxD⟩
      by_cases hwD : w ∈ closure D
      · refine Or.inl (by_contra fun h => ?_)
        have : w ∈ frontier D := by rw [frontier, hDo.interior_eq]; exact ⟨hwD, h⟩
        rcases hfr this with h' | ⟨r, -, hr⟩
        · exact (hUS hw).2 h'
        · exact hgS w ⟨r, hr⟩ (hUS hw).1
      · exact Or.inr hwD
    have hev : ∀ᶠ r in 𝓝 sf, f r ∈ M := hfc.continuousAt.preimage_mem_nhds (hsf ▸ hM)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine norun (sf - δ / 2) (sf + δ / 2) (by linarith) ?_
    rintro _ ⟨r, hr, rfl⟩
    by_contra hrg
    have h3 : f r ∈ M := hball (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have h4 : f r ∈ S := hcl _ hrg (hfS (mem_range_self r))
    exact hfT _ (mem_range_self r) (hDT (hUD (hSM ⟨h4, h3⟩)))
  have pa : p ∈ a.pos '' Icc s0 s1 := by
    refine key a.pos c.pos ha hc (downSet c.pos) (upSet c.pos) (upSet a.pos) (downSet a.pos)
      (Or.inr ⟨rfl, rfl⟩) ha.cont (hDsub.trans inter_subset_right) (hDsub.trans inter_subset_left)
      (fun w hw => offc hw) (fun w hw => offa hw) hac norun_a (fun w hw hwc => ?_)
      s0 s1 t0 t1 R.front h1 h2
    have : w ∈ upSet c.pos ∪ downSet c.pos := (Set.ext_iff.1 hcovc _).2 hw
    exact this.resolve_left fun h => Set.disjoint_left.1 (hdisc.symm.closure_left hUc) hwc h
  have pc : p ∈ c.pos '' Icc t0 t1 := by
    refine key c.pos a.pos hc ha (upSet a.pos) (downSet a.pos) (downSet c.pos) (upSet c.pos)
      (Or.inl ⟨rfl, rfl⟩) hc.cont (hDsub.trans inter_subset_left) (hDsub.trans inter_subset_right)
      (fun w hw => offa hw) (fun w hw => offc hw) hca norun_c (fun w hw hwa => ?_)
      t0 t1 s0 s1 (by rw [union_comm]; exact R.front) h2 h1
    have : w ∈ upSet a.pos ∪ downSet a.pos := (Set.ext_iff.1 hcova _).2 hw
    exact this.resolve_right fun h => Set.disjoint_left.1 (hdisa.closure_left hDa) hwa h
  obtain ⟨q, hq, hqp⟩ := pa
  obtain ⟨r, hr, hrp⟩ := pc
  rcases eq_or_lt_of_le hq.1 with h | h
  · exact Or.inl (by rw [← hqp, ← h]; exact R.a0)
  rcases eq_or_lt_of_le hq.2 with h' | h'
  · exact Or.inr (by rw [← hqp, h']; exact R.a1)
  rcases eq_or_lt_of_le hr.1 with g | g
  · exact Or.inl (by rw [← hrp, ← g]; exact R.b0)
  rcases eq_or_lt_of_le hr.2 with g' | g'
  · exact Or.inr (by rw [← hrp, g']; exact R.b1)
  exact absurd ⟨r, ⟨g, g'⟩, hrp⟩ (Set.disjoint_left.1 R.apart ⟨q, ⟨h, h'⟩, hqp⟩)

/-- The arc over the walk up to `T`: the chart of the lift. -/
theorem arc_of_room {f : SphereMap} {B : Curve} {D : Set ℂ} {g : ℂ → Sph} (hg : ContinuousOn g (closure D))
    (hgm : MapsTo g (closure D) (closure half)) (hfc : ContinuousOn f (closure half))
    (hfg : ∀ w ∈ closure D, f (g w) = pt (Complex.exp w)) {F : ℝ → ℂ} (hF : ContinuousOn F (Ico 0 1))
    (hrun : ∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (F s)) = B.run s) {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (hcl : ∀ s ∈ Icc 0 T, F s ∈ closure D) :
    ∃ α : Curve, α.trace ⊆ closure half ∧ α.finish = g (F T) ∧ α.map f = B.part 0 T := by
  have hmem : ∀ x : unitInterval, T * (x : ℝ) ∈ Icc 0 T := fun x =>
    ⟨mul_nonneg hT0.le x.2.1, mul_le_of_le_one_right hT0.le x.2.2⟩
  have hsub : ∀ x : unitInterval, T * (x : ℝ) ∈ Ico (0 : ℝ) 1 := fun x => ⟨(hmem x).1, (hmem x).2.trans_lt hT1⟩
  have hcont : Continuous fun x : unitInterval => F (T * x) :=
    hF.comp_continuous (by fun_prop) hsub
  let p : RawCurve := ⟨fun x => g (F (T * x)), hg.comp_continuous hcont fun x => hcl _ (hmem x)⟩
  have hp : ∀ x, p x ∈ closure half := fun x => hgm (hcl _ (hmem x))
  have hKc : IsCompact (closure half) := isClosed_closure.isCompact
  refine ⟨Curve.ofRaw p, IGBlueprint.Lib.N2_3.trace_ofRaw_subset hp, ?_, ?_⟩
  · have h1 : (Curve.ofRaw p).finish = p 1 := by
      have := IGBlueprint.Lib.N4_3Rep.finish_ofRaw p
      exact this
    rw [h1]
    show g (F (T * ((1 : unitInterval) : ℝ))) = g (F T)
    simp
  · rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw hKc hp hfc]
    refine (ofFun_eq _ fun x => ?_).symm
    show f (g (F (T * x))) = B.run (0 + (T - 0) * x)
    rw [zero_add, sub_zero, hfg _ (hcl _ (hmem x))]
    exact hrun _ (hsub x)

/-- **The walk stays in the closed lens up to the merger**, and the chart of its lift is the arc. -/
theorem arc_of_lift {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) {D : Set ℂ} {u0 : ℂ}
    (hD : D = connectedComponentIn (upSet a.pos ∩ downSet c.pos) u0)
    {f : SphereMap} {b B : Curve} {g : ℂ → Sph} (hg : ContinuousOn g (closure D))
    (hgm : MapsTo g (closure D) (closure half)) (hfc : ContinuousOn f (closure half))
    (hfg : ∀ w ∈ closure D, f (g w) = pt (Complex.exp w))
    (bad : ∀ p ∈ closure D, p ∈ range a.pos → p ∈ range c.pos → g p = pt 0 ∨ g p = pole)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Ico 0 1)) (hrun : ∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (F s)) = B.run s)
    (hF0 : F 0 ∈ D) (hC : ∀ s ∈ Ico (0 : ℝ) 1, F s ∈ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hb0 : b.times (pt 0) = {0})
    (hb1 : b.times pole = {1})
    (sides : ∀ T ∈ Ioc 0 n, ∀ α : Curve, α.trace ⊆ closure half → α.map f = B.part 0 T →
      α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1) :
    F n ∈ closure D ∧ g (F n) ≠ pt 0 ∧ g (F n) ≠ pole ∧
      ∃ α : Curve, α.trace ⊆ closure half ∧ α.finish = g (F n) ∧ α.map f = B.part 0 n := by
  have hDo : IsOpen D := by
    obtain ⟨hUa, -⟩ := ha.sides'
    obtain ⟨-, hDc, -⟩ := hc.sides'
    exact hD ▸ (hUa.inter hDc).connectedComponentIn
  -- the chart's `0` and `∞` are not reached while the lift has stayed in the closed lens
  have no : ∀ T ∈ Ioc 0 n, (∀ s ∈ Icc 0 T, F s ∈ closure D) → g (F T) ≠ pt 0 ∧ g (F T) ≠ pole := by
    intro T hT hcl
    have hT1 : T < 1 := hT.2.trans_lt hn1
    obtain ⟨α, htr, hfin, hmap⟩ := arc_of_room hg hgm hfc hfg hF hrun hT.1 hT1 hcl
    have hmem : α.finish ∈ b.run '' Icc 0 u ∩ b.run '' Icc u 1 :=
      sides T hT α htr hmap ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hfin] at hmem
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv, hbv⟩ := hmem.2
      have : v ∈ b.times (pt 0) := ⟨⟨hu.1.le.trans hv.1, hv.2⟩, by rw [hbv, h]⟩
      rw [hb0, mem_singleton_iff] at this
      linarith [hv.1, hu.1]
    · obtain ⟨v, hv, hbv⟩ := hmem.1
      have : v ∈ b.times pole := ⟨⟨hv.1, hv.2.trans hu.2.le⟩, by rw [hbv, h]⟩
      rw [hb1, mem_singleton_iff] at this
      linarith [hv.2, hu.2]
  have stay : ∀ s ∈ Icc 0 n, F s ∈ closure D := by
    intro t ht
    by_contra hout
    obtain ⟨s, hs, hst, hsD, hs1, hs2, -⟩ := path_pinch ha hc (u0 := u0) ht.1
      (hF.mono fun r hr => ⟨hr.1, hr.2.trans_lt (ht.2.trans_lt hn1)⟩) (hD ▸ hF0)
      (fun r hr => hC r ⟨hr.1, hr.2.trans_lt (ht.2.trans_lt hn1)⟩) (hD ▸ hout)
    rw [← hD] at hsD
    have hcor := bad _ (hsD s ⟨hs.1, le_rfl⟩) hs1 hs2
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      obtain ⟨-, -, -, hcov, -⟩ := ha.sides'
      have h2 : F s ∈ upSet a.pos := by
        rw [← h]; exact (connectedComponentIn_subset _ _ (hD ▸ hF0)).1
      exact (Set.ext_iff.1 hcov _).1 (Or.inl h2) hs1
    have := no s ⟨hs0, hst.le.trans ht.2⟩ hsD
    exact hcor.elim this.1 this.2
  have h := no n ⟨hn0, le_rfl⟩ stay
  exact ⟨stay n ⟨hn0.le, le_rfl⟩, h.1, h.2, arc_of_room hg hgm hfc hfg hF hrun hn0 hn1 stay⟩

end MoT.Pf.S19_N19_4f
