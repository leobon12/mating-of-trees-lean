import MoT.S26TR14D
import MoT.S26TR14F
import MoT.Sk26tDef
import MoT.S26TR14E

/-!
# 26.Tr14, part G: the side of one component of one bead (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.Sec25Comp

/-- `r(v)` is a suffix minimum at the level `v`. -/
theorem stop_lastAt {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} {a b : ℝ≥0} (hab : a < b) {v : ℝ}
    (hv : v ∈ Ioo 0 (coord j (z b) - coord j (z a))) : IsStop (gapExc z a b) j (lastAt (gapExc z a b) j v) v := by
  obtain ⟨h1, h2, h3⟩ := lastAt_spec (gapExc z a b) j (by rw [gapExc_apply hz, coord_sub]; simp)
    (show coord j ((gapExc z a b).1 (b - a)) = _ by rw [gapExc_apply hz, min_self, add_tsub_cancel_of_le hab.le, coord_sub]) hv
  refine ⟨h1.1, h1.2, h2, fun w hw => ?_⟩
  rcases hw.1.eq_or_lt with e | e
  · exact e ▸ h2.ge
  · exact (h3 w ⟨e, hw.2⟩).le

/-- The points at two levels are on the line, in the order of the side. -/
theorem sidePt_mono {γ : ℝ} {g : HField} {l : ℝ} (hl : For.rootLen γ g univ = ENNReal.ofReal l) (j : Side) {v v' : ℝ} (hv : 0 < v)
    (hvv : v < v') (hv' : v' < l) :
    ∃ x x' : ℝ, j.select (x' ≤ x) (x ≤ x') ∧ sidePt γ g j l v = realPt x ∧ sidePt γ g j l v' = realPt x' := by
  cases j
  · obtain ⟨x, x', h1, h2, h3⟩ := bdryPt_mono hl (v := l - v') (v' := l - v) (by linarith) (by linarith) (by linarith)
    exact ⟨x', x, h1, h3, h2⟩
  · exact bdryPt_mono hl hv hvv hv'

/-- **26.Tr14b for one component of one bead.** `hvis`: the visits at almost every level (26.Tr14a); `hpos`: the positions (26.Tr13b); `hgo`: the side of
the chord in one chart (25.Fl11); the other hypotheses are the clauses of 25.Fl2, Fl4, Fl10 for this bead. -/
theorem turns_of_bead {γ : ℝ} {h : PlaneField} {η : Contour} (hη : Continuous η.η) (hs : Function.Surjective η.η) {μ : Measure ℂ}
    (hμ : MeasureTime μ η) {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (H : Sk25.BeadPath γ h η 0 D p F o e β) {V : Region} {j : Side} {a b : ℝ≥0} (hG : IsJumpGap z j a b)
    (ea : (a : ℝ) = fillStart β V) (eb : (b : ℝ) = fillEnd β V) {q : TDisk} (hq : IsTimedDisk γ h η a b q)
    (hpos : let l := coord j (z b) - coord j (z a)
      For.rootLen γ q.1 univ = ENNReal.ofReal l ∧ ∀ u v, IsStop (gapExc z a b) j u v → q.2 u = sidePt γ q.1 j l v)
    (hvis : let l := coord j (z b) - coord j (z a)
      let τ := fun v : ℝ => firstBelow z j b (coord j (z a) + v)
      (∀ v ∈ Ioo 0 l, τ v ∈ ancFree z ∧ b < τ v) ∧ StrictAntiOn τ (Ioo 0 l) ∧
      ∀ᵐ v ∂volume.restrict (Ioo 0 l),
        {t : ℝ | η.η t = η.η (a + lastAt (gapExc z a b) j v)} = {((a + lastAt (gapExc z a b) j v : ℝ≥0) : ℝ), (τ v : ℝ)})
    (h4 : (∀ u, β u ∈ V → u ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
      β '' Icc (fillStart β V) (fillEnd β V) = closure V ∧
      (∀ y ∈ frontier V, ∃ u ∈ Icc (fillEnd β V) e, β u = y ∧ ∀ W ∈ (Sk25.inChord p).faces, u ∉ Ioo (fillStart β W) (fillEnd β W)) ∧
      InjOn F V ∧ IsOpen (F '' V) ∧
      (∀ t, pt (η.η t) ∈ F '' V → t - 0 ∈ Ioo (fillStart β V) (fillEnd β V)) ∧
      ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (0 + u)) = y)
    (h10 : o ∈ ancFree z ∧ e ∈ ancFree z ∧
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc o e) ∧ AntitoneOn θ (Icc o e) ∧ θ o = 1 ∧ θ e = 0 ∧
        (∀ u ∈ ancFree z, o ≤ u → u ≤ e → β u = (Sk25.inChord p).run (θ u)) ∧
        ∀ u v : ℝ≥0, o ≤ u → u < v → v ≤ e → (θ u = θ v ↔ ∃ c d, IsGap (ancFree z) c d ∧ c ≤ u ∧ v ≤ d))
    (hab : (o : ℝ) ≤ fillStart β V ∧ fillEnd β V ≤ e) {φ : SphereMap} (hφ : Extended φ half V) (hi : InjOn φ (closure half)) (hV : V ⊆ half)
    (hroot : β (fillStart β V) = φ pole) {t : ℝ} (ht : (Sk25.inChord p).born V t) {s : Side}
    (hgo : s.select (GoesCw ((Sk25.inChord p).part 0 t) φ) (GoesCcw ((Sk25.inChord p).part 0 t) φ)) :
    Turns j ((Sk25.inChord p).part 0 t) φ := by
  rw [← ea, ← eb] at h4 hab
  rw [← ea] at hroot
  obtain ⟨-, hK, hret, -, hO, hin, hfr⟩ := h4
  obtain ⟨hoA, heA, θ, k1, k2, k3, k4, k5, k6⟩ := h10
  have hF : Extended F half D := H.chart.1
  have hD : pole ∉ D := fun h' => by
    obtain ⟨z, -, e'⟩ : pole ∈ Sk25.openHalf η 0 := by
      obtain ⟨z, -, e'⟩ := H.bead.comp
      exact connectedComponentIn_subset _ _ (e' ▸ h')
    exact OnePoint.coe_ne_infty z e'
  have hVo : IsOpen V := hφ.1.2.1.1
  have hba : (a : ℝ) < b := NNReal.coe_lt_coe.2 hG.1.lt
  have hlift : ∀ u ∈ Icc (o : ℝ) e, F (β u) = pt (η.η u) := fun u hu => by have := H.lift u hu; rwa [zero_add] at this
  have hlab : ∀ u ∈ Icc (a : ℝ) b, F (β u) = pt (η.η u) := fun u hu => hlift u ⟨hab.1.trans hu.1, hu.2.trans hab.2⟩
  have hbcl : ∀ u, β u ∈ closure half := fun u => H.inside ▸ mem_range_self u
  have hcV : closure V ⊆ closure half := closure_mono hV
  -- the component in the plane is the interior of the image of the gap
  have hEq : onSphere (win (η.interval a b)) = F '' V := by
    refine component_eq hη hs hμ hba hO ?_ (fun t ht => ?_) (K := F '' closure V) ?_ ?_ (fun y hy => ?_)
    · rintro ⟨x, hx, hx'⟩; exact hD (hx' ▸ hF.1.2.2.1.mapsTo (hV hx))
    · have := hin t ht; rw [sub_zero] at this; exact Ioo_subset_Icc_self this
    · rw [← hK, image_image]; exact image_congr fun u hu => (hlab u hu).symm
    · exact (hF.2.mono hcV).image_closure
    · obtain ⟨u, hu, hu'⟩ := hfr y hy; rw [zero_add] at hu'; exact ⟨u, hu, hu'⟩
  obtain ⟨c, d, hc, hdisk⟩ := disk_in_bead hq H.cont hF hD hV hφ hi N4_5.pole_mem_closure_half hEq hbcl hlab hroot
  set l := coord j (z b) - coord j (z a) with hl
  have hl0 : 0 < l := sub_pos.2 hG.2
  obtain ⟨m1, m2, m3⟩ := hvis
  -- two good levels
  have hdense : Dense {v : ℝ | v ∈ Ioo 0 l → {t : ℝ | η.η t = η.η (a + lastAt (gapExc z a b) j v)} =
      {((a + lastAt (gapExc z a b) j v : ℝ≥0) : ℝ), (firstBelow z j b (coord j (z a) + v) : ℝ)}} :=
    Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 m3)
  obtain ⟨v, hv, hgv⟩ := hdense.inter_open_nonempty (Ioo 0 (l / 2)) isOpen_Ioo (nonempty_Ioo.2 (by linarith))
  obtain ⟨v', hv', hgv'⟩ := hdense.inter_open_nonempty (Ioo (l / 2) l) isOpen_Ioo (nonempty_Ioo.2 (by linarith))
  have hvl : v ∈ Ioo 0 l := ⟨hv.1, by linarith [hv.2]⟩
  have hvl' : v' ∈ Ioo 0 l := ⟨by linarith [hv'.1], hv'.2⟩
  have hvv : v < v' := hv.2.trans hv'.1
  obtain ⟨x, x', hx, ex, ex'⟩ := sidePt_mono hpos.1 j hvl.1 hvv hvl'.2
  -- what holds at a good level
  have key : ∀ w ∈ Ioo 0 l, {t : ℝ | η.η t = η.η (a + lastAt (gapExc z a b) j w)} =
      {((a + lastAt (gapExc z a b) j w : ℝ≥0) : ℝ), (firstBelow z j b (coord j (z a) + w) : ℝ)} → ∀ y : ℝ, sidePt γ q.1 j l w = realPt y →
      let τ := firstBelow z j b (coord j (z a) + w)
      φ (realPt (c * y + d)) ∈ frontier V ∧ τ ∈ Icc o e ∧ β τ = φ (realPt (c * y + d)) ∧ (∀ u : ℝ≥0, b ≤ u → η.η u = η.η τ → u = τ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (Sk25.inChord p).run s = φ (realPt (c * y + d)) → s = θ τ := by
    intro w hw hgood y hy τ
    obtain ⟨r1, -, -⟩ := last_passage hz hG.1.lt hw
    set r := lastAt (gapExc z a b) j w with hr
    have hrs : IsStop (gapExc z a b) j r w := stop_lastAt hz hG.1.lt hw
    have hr1 : (a : ℝ) + r < b := by have := NNReal.coe_lt_coe.2 r1.2; rwa [NNReal.coe_add] at this
    have hβr : β (a + r) = φ (realPt (c * y + d)) := hdisk r y (by linarith) ((hpos.2 r w hrs).trans hy)
    have hsee : ∀ t : ℝ, η.η t = η.η (a + r) ↔ t = ((a + r : ℝ≥0) : ℝ) ∨ t = τ := fun t => Set.ext_iff.1 hgood t
    have hfrV : φ (realPt (c * y + d)) ∈ frontier V := by
      refine N77_3Fin.Sup.ext_front hφ (N9_8.realPt_mem_closure_half _) ?_
      rintro ⟨w, hw, e'⟩
      have : w = ((c * y + d : ℝ) : ℂ) := OnePoint.coe_injective e'
      rw [this] at hw
      exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (((c * y + d : ℝ) : ℂ)).im from hw))
    have hFr : F (φ (realPt (c * y + d))) = pt (η.η (a + r)) := by
      rw [← hβr]; exact hlab _ ⟨by linarith [r.2], hr1.le⟩
    have hbτ := (m1 w hw).2
    -- a visit of the bead at or after `b`, or at an ancestor-free time, is at `τ`
    have hone : ∀ u ∈ Icc (o : ℝ) e, β u = φ (realPt (c * y + d)) → u = ((a + r : ℝ≥0) : ℝ) ∨ u = τ := fun u hu hu' =>
      (hsee u).1 (OnePoint.coe_injective ((hlift u hu).symm.trans ((congrArg F hu').trans hFr)))
    obtain ⟨u, hu, hu', -⟩ := hret _ hfrV
    have huI : u ∈ Icc (o : ℝ) e := ⟨(hab.1.trans hba.le).trans hu.1, hu.2⟩
    have hueq : u = τ := (hone u huI hu').resolve_left fun h => by
      rw [NNReal.coe_add] at h; linarith [hu.1]
    rw [hueq] at huI hu'
    have hτI : τ ∈ Icc o e := ⟨NNReal.coe_le_coe.1 huI.1, NNReal.coe_le_coe.1 huI.2⟩
    have hrA : a + r ∉ ancFree z := hG.1.empty _ r1
    refine ⟨hfrV, hτI, hu', fun u hu1 hu2 => ?_, fun s hs' hy' => ?_⟩
    · have h1 : η.η τ = η.η (a + r) := (hsee τ).2 (Or.inr rfl)
      rcases (hsee u).1 (hu2.trans h1) with h | h
      · exact absurd hu1 (not_le.2 (NNReal.coe_injective h ▸ r1.2))
      · exact NNReal.coe_injective h
    · refine chord_once (MoT.Pf.S02_C4.isClosed_ancFree hz) hoA heA H.lt.le k1 k3 k4 k5 k6 (fun u huA h1 h2 h3 => ?_) hs' (hy'.trans hu'.symm)
      rcases hone u ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩ (h3.trans hu') with h | h
      · exact absurd (NNReal.coe_injective h ▸ huA) hrA
      · exact NNReal.coe_injective h
  obtain ⟨f1, i1, b1, o1, s1⟩ := key v hvl (hgv hvl) x ex
  obtain ⟨f2, i2, b2, -, s2⟩ := key v' hvl' (hgv' hvl') x' ex'
  have hττ := m2 hvl hvl' hvv
  have hle := k2 ⟨NNReal.coe_le_coe.2 i2.1, NNReal.coe_le_coe.2 i2.2⟩ ⟨NNReal.coe_le_coe.2 i1.1, NNReal.coe_le_coe.2 i1.2⟩ (NNReal.coe_le_coe.2 hττ.le)
  obtain ⟨p1, p2, p3⟩ := part_order ht f1 f2 s1 s2 hle
  refine turns_of_two hgo (fun h => ?_) p1 p2 p3 ?_
  · rw [← b1, ← b2] at h
    refine hττ.ne (o1 _ (m1 v' hvl').2.le ?_)
    have := congrArg F h
    rw [hlift _ ⟨NNReal.coe_le_coe.2 i1.1, NNReal.coe_le_coe.2 i1.2⟩, hlift _ ⟨NNReal.coe_le_coe.2 i2.1, NNReal.coe_le_coe.2 i2.2⟩] at this
    exact (OnePoint.coe_injective this).symm
  · cases j
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hx hc.le) d
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hx hc.le) d

end MoT.S26TR14
