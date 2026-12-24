import MoT.Pf.S19_N19_4e
import MoT.Pf.S19_N19_4g
import MoT.Pf.S19_N19_4h
import IGBlueprint.Lib.N32_1FinIdx
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N34_4BandDense
import MoT.Pf.S18_main

/-!
# The arc at the marked points, from the rays rooted at the tip

`MarkedArc` follows from `Rooted`. At a marked point `u` the walk is the ray from `u`, and the ray lifts into the lens
of the block, with one of its walls as the wall it merges with. The chart of the lens, moved to the chart of the block,
takes the lift to a path in the closed half-plane. The point of the path at the merger is on the ray of the axis of the
side of the wall; it is at `x_i(u)` because the simple points of the walk from the tip are dense on it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

namespace MoT.Pf.S19_N19_4i

open MoT MoT.Sfc IGBlueprint.Lib MoT.Pf.S19_N19_4 MoT.Pf.S19_N19_4e MoT.Pf.S19_N19_4h
open MoT.S19 (BlockChart axisSet axisEnd chartSide)

attribute [local instance] sphMetric sph_secondCountable

/-! ### The lift of a ray from a marked point -/

section Lift

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ} {d : ℤ}

/-- The ray from `u` has a lift which starts at the given point of a band about `v`. -/
theorem lift_region (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d) (c : ℤ)
    (i : Fin 2) {a0 : ℂ} (h0 : i = 0 → a0 ∈ upSet (line (e v) c) ∩ downSet (line (e' v) (c + 1 - d)))
    (h1 : i = 1 → a0 ∈ upSet (line (e' v) (c + 1 - d)) ∩ downSet (line (e v) (c + 1)))
    (hau : Complex.exp a0 + v = u) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Ico 0 1) ∧ (∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (F s) + v) = (cv e u).run s) ∧
      F 0 = a0 ∧ Tailed F (e v) (c + (i.val : ℤ)) ∧ (∀ s ∈ Ico (0 : ℝ) 1, F s ∈ Strip (e v) c) ∧
      (i = 0 → ∀ s ∈ Ico (0 : ℝ) 1, F s ∈ closure (downSet (line (e' v) (c + 1 - d)))) ∧
      (i = 1 → ∀ s ∈ Ico (0 : ℝ) 1, F s ∈ closure (upSet (line (e' v) (c + 1 - d)))) := by
  have nL := W.nL v hv
  have nR := W.nR v hv
  have hi : Idx e c u v i := by
    obtain ⟨R0, R1⟩ := region W hu hv huv hd c
    fin_cases i
    · exact R0.2 ⟨a0, h0 rfl, hau⟩
    · exact R1.2 ⟨a0, h1 rfl, hau⟩
  obtain ⟨l, hl, hT⟩ := hi
  have ha0 : a0 ∈ Gap (e v) c := by
    obtain ⟨lo, up⟩ := sand hd c
    fin_cases i
    · exact ⟨(h0 rfl).1, up (h0 rfl).2⟩
    · exact ⟨IGBlueprint.Lib.N29_11Fin.up_sub (properLine nL c) (properLine nR (c + 1 - d)) lo (h1 rfl).1, (h1 rfl).2⟩
  have hz0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hx := W.ridge hu
  have h00 := hl.lift.val 0 hz0
  rw [show (cv e u).run 0 = pt u from run_zero hx] at h00
  have e0 : Complex.exp (l 0) + v = u := OnePoint.coe_injective h00
  have hl0 : l 0 = a0 := by
    obtain ⟨n, hn⟩ := exists_turn (add_right_cancel (hau.trans e0.symm))
    have := gapOnce _ _ (W.hub hv) c (l 0) n hl.gap (hn ▸ ⟨subset_closure ha0.1, subset_closure ha0.2⟩)
    rw [hn, this, turn_zero, add_zero]
  obtain ⟨hb, hp⟩ := lift_path hx hl.lift
  have hab : a0 ∈ closure (range (l ∘ ck hx)) := by
    have h3 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    rw [← hl0]
    refine ((hl.lift.cont 0 hz0).mono Ioo_subset_Ico_self).mem_closure h3 fun r hr => ?_
    obtain ⟨q, rfl⟩ := exists_ck hx hr
    exact ⟨q, rfl⟩
  have key : ∀ X : Set ℂ, range (l ∘ ck hx) ⊆ closure X → ∀ s ∈ Ico (0 : ℝ) 1, l s ∈ closure X := by
    intro X hr s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hl0]
      exact closure_minimal hr isClosed_closure hab
    · obtain ⟨q, rfl⟩ := exists_ck hx (q := s) ⟨h, hs.2⟩
      exact hr (mem_range_self q)
  have hs := (W.sw.arm' hu hv huv).side _ hb hp (c + 1 - d)
  refine ⟨l, hl.lift.cont, hl.lift.val, hl0, hT, hl.strip, fun hi => ?_, fun hi => ?_⟩
  · rcases hs with hr | hr
    · exact (not_down_up nR (h0 hi).2 (closure_minimal hr isClosed_closure hab)).elim
    · exact key _ hr
  · rcases hs with hr | hr
    · exact key _ hr
    · exact (not_up_down nR (h1 hi).1 (closure_minimal hr isClosed_closure hab)).elim

end Lift

/-! ### Reading the merger on the axis -/

/-- The simple points of a walk are dense in its time. -/
theorem exists_simple {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) {t : ℝ} (ht : t ∈ S)
    (i : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ r ∈ Ioo a b, ∀ r' ∈ unitInterval,
      (walk (γ ^ 2) c t i).run r' = (walk (γ ^ 2) c t i).run r → r' = r := by
  by_contra hcon
  push Not at hcon
  set A := walk (γ ^ 2) c t i with hA
  have hpos : 0 < wallLen γ h A (Ioo a b) := (hG.common t ht i).2.2.1 a b ha hab hb
  refine hpos.ne' (measure_mono_null (fun r hr => ?_) (hG.simple t ht i))
  have hr1 : r ∈ unitInterval := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  obtain ⟨r', hr', he, hne⟩ := hcon r hr
  refine ⟨hr1, ?_⟩
  show 1 < (A.times (A.run r)).encard
  exact one_lt_encard_iff.2 ⟨r, r', ⟨hr1, rfl⟩, ⟨hr', he⟩, hne.symm⟩

/-- A path over the ray whose points are on one ray of the axis is read by the parameter of the axis: the value at a
time is the value at which the curve of the chart is at the same point of the walk. -/
theorem reading_at {y : ℝ → ℂ} {w : ℂ} (hy : Ridge y w)
    (simple : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Ioo a b, ∀ r' ∈ unitInterval,
      (crv y w).run r' = (crv y w).run r → r' = r)
    {f : SphereMap} {τ : ℝ → ℝ} (τcont : ContinuousOn τ (Ioi 0)) {σ : Side}
    (τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (crv y w).run (τ r) = f (realPt (σ.sign * r)))
    {Z : ℝ → Sph} {T : ℝ} (Zc : ContinuousAt Z T)
    (hZ : ∀ᶠ t in 𝓝 T, (∃ r : ℝ, 0 < r ∧ Z t = realPt (σ.sign * r)) ∧ f (Z t) = pt (y t)) :
    ∃ r : ℝ, 0 < r ∧ Z T = realPt (σ.sign * r) ∧ τ r = ck hy T := by
  set R : Sph → ℝ := fun z => σ.sign * Option.elim z 0 Complex.re with hRdef
  have hσ : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  have hR : ∀ r : ℝ, R (realPt (σ.sign * r)) = r := fun r => by
    show σ.sign * (((σ.sign * r : ℝ)) : ℂ).re = r
    rw [Complex.ofReal_re, ← mul_assoc, hσ, one_mul]
  obtain ⟨r0, hr0, e0⟩ := hZ.self_of_nhds.1
  have Rc : ContinuousAt (fun t => R (Z t)) T := by
    refine ContinuousAt.comp (g := R) ?_ Zc
    rw [e0]
    show ContinuousAt R ((((σ.sign * r0 : ℝ)) : ℂ) : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    exact (continuous_const.mul Complex.continuous_re).continuousAt
  have RT : R (Z T) = r0 := by rw [e0, hR]
  have φc : ContinuousAt (fun t => τ (R (Z t)) - ck hy t) T := by
    refine ContinuousAt.sub ?_ (continuous_ck hy).continuousAt
    refine ContinuousAt.comp (g := τ) ?_ Rc
    rw [RT]; exact τcont.continuousAt (Ioi_mem_nhds hr0)
  have hz : ∃ᶠ t in 𝓝 T, τ (R (Z t)) - ck hy t = 0 := by
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hZ
    set m := min ε δ / 2 with hm
    have hm0 : 0 < m := by have := lt_min hε hδ; rw [hm]; linarith
    have hlt : ck hy (T - m) < ck hy (T + m) := ck_strictMono hy (by linarith)
    obtain ⟨s, hs, hsim⟩ := simple _ _ (ck_mem hy (T - m)).1.le hlt (ck_mem hy (T + m)).2.le
    obtain ⟨t, ht⟩ := exists_ck hy (q := s) ⟨(ck_mem hy (T - m)).1.trans hs.1, hs.2.trans (ck_mem hy (T + m)).2⟩
    have t1 : T - m < t := (ck_strictMono hy).lt_iff_lt.1 (ht.symm ▸ hs.1)
    have t2 : t < T + m := (ck_strictMono hy).lt_iff_lt.1 (ht.symm ▸ hs.2)
    have htT : dist t T < min ε δ := by
      have := lt_min hε hδ
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    refine ⟨t, htT.trans_le (min_le_left _ _), ?_⟩
    obtain ⟨⟨r, hr, er⟩, hf⟩ := hball (htT.trans_le (min_le_right _ _))
    rw [er, hR]
    obtain ⟨m1, m2⟩ := τrun r hr.le
    have : τ r = s := hsim _ m1 (by rw [m2, ← er, hf, ← ht, run_ck])
    rw [this, ht, sub_self]
  have h0 : τ (R (Z T)) - ck hy T = 0 :=
    (isClosed_singleton (x := (0 : ℝ))).mem_of_frequently_of_tendsto hz φc
  rw [RT] at h0
  exact ⟨r0, hr0, e0, by linarith⟩

/-! ### The path at a marked point, for one colour -/

theorem colour {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ} {u a0 : ℂ} {d c' : ℤ} {j : Fin 2}
    (W : World k E E' S) (h0S : (0 : ℂ) ∈ S) (hu : u ∈ S) (hu0 : u ≠ 0) (hd : Alt (E 0) (E' 0) d)
    {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) {D : Set ℂ} {x0 : ℂ}
    (hD : D = connectedComponentIn (upSet a.pos ∩ downSet c.pos) x0)
    {f : SphereMap} {g : ℂ → Sph} (H : LensChart a c D f g)
    (haD : a0 ∈ D) (hau : Complex.exp a0 = u)
    (h0 : j = 0 → a0 ∈ upSet (line (E 0) c') ∩ downSet (line (E' 0) (c' + 1 - d)))
    (h1 : j = 1 → a0 ∈ upSet (line (E' 0) (c' + 1 - d)) ∩ downSet (line (E 0) (c' + 1)))
    (hC : ∀ z ∈ Strip (E 0) c', (j = 0 → z ∈ closure (downSet (line (E' 0) (c' + 1 - d)))) →
      (j = 1 → z ∈ closure (upSet (line (E' 0) (c' + 1 - d)))) →
        z ∈ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {σ : Side} (own : a.pos = line (E 0) (c' + (j.val : ℤ)) ∧ σ = Side.right ∨
      c.pos = line (E 0) (c' + (j.val : ℤ)) ∧ σ = Side.left)
    {V : Region} (hf : Extended f half V) (huV : pt u ∈ V)
    {b : Curve} (hb0 : b.times (pt 0) = {0}) (hb1 : b.times pole = {1})
    {u' : ℝ} (hu' : u' ∈ unitInterval) {z : Sph} (hz : z ∈ half) (hbu : b.run u' = z) (hfz : f z = pt u)
    {m : ℝ × ℝ} (hm : m ∈ (cv E u).tailPairs (cv E 0))
    (simple : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Ioo a b, ∀ r' ∈ unitInterval,
      (cv E 0).run r' = (cv E 0).run r → r' = r)
    {τ : ℝ → ℝ} (τmono : StrictMonoOn τ (Ici 0)) (τcont : ContinuousOn τ (Ioi 0))
    (τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (cv E 0).run (τ r) = f (realPt (σ.sign * r)))
    {X : ℝ} (hX : 0 < X) (hXm : m.2 = τ X)
    (sides : ∀ (n : ℝ) (α : Curve), 0 < n → n ≤ m.1 → α.trace ⊆ closure half → α.map f = (cv E u).part 0 n →
      α.trace ⊆ b.run '' Icc 0 u' ∩ b.run '' Icc u' 1) :
    ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 m.1) ∧
      (∀ t ∈ Icc 0 m.1, G t ∈ closure half ∧ f (G t) = (cv E u).run t) ∧ G 0 = z ∧ G m.1 = realPt (σ.sign * X) := by
  have nL := W.nL 0 h0S
  have hx := W.ridge hu
  have hy : Ridge (pth E 0) 0 := W.ridge h0S
  obtain ⟨F, Fc, Fv, F0, FT, Fstrip, F0side, F1side⟩ :=
    lift_region W hu h0S hu0 hd c' j h0 h1 (by rw [add_zero]; exact hau)
  have Fv' : ∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (F s)) = (cv E u).run s := fun s hs => by
    have := Fv s hs; rwa [add_zero] at this
  have hF0 : F 0 ∈ D := F0.symm ▸ haD
  have hC' : ∀ s ∈ Ico (0 : ℝ) 1, F s ∈ closure (upSet a.pos) ∩ closure (downSet c.pos) := fun s hs =>
    hC _ (Fstrip s hs) (fun h => F0side h s hs) (fun h => F1side h s hs)
  obtain ⟨s1, t1, hMat, hm12⟩ := (mem_tailPairs hx hy).1 hm
  have hm1 : m.1 = ck hx s1 := congrArg Prod.fst hm12
  have hm2 : m.2 = ck hy t1 := congrArg Prod.snd hm12
  have m1I : m.1 ∈ Ioo (0 : ℝ) 1 := hm1.symm ▸ ck_mem hx s1
  have hu'I : u' ∈ Ioo (0 : ℝ) 1 := by
    have zne : z ≠ pt 0 ∧ z ≠ pole := by
      obtain ⟨y, hy', rfl⟩ := hz
      refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
      have : y = 0 := OnePoint.coe_injective h
      rw [this] at hy'
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hy') (by simp)
    refine ⟨lt_of_le_of_ne hu'.1 fun h => zne.1 ?_, lt_of_le_of_ne hu'.2 fun h => zne.2 ?_⟩
    · have : (0 : ℝ) ∈ b.times (pt 0) := by rw [hb0]; rfl
      rw [← hbu, ← h]; exact this.2
    · have : (1 : ℝ) ∈ b.times pole := by rw [hb1]; rfl
      rw [← hbu, h]; exact this.2
  have lift : ∀ n ∈ Ioc 0 m.1, F n ∈ closure D ∧ g (F n) ≠ pt 0 ∧ g (F n) ≠ pole := fun n hn => by
    obtain ⟨p1, p2, p3, -⟩ := MoT.Pf.S19_N19_4f.arc_of_lift ha hc hD H.cont H.maps hf.2 H.val H.bad Fc Fv' hF0 hC'
      hn.1 (hn.2.trans_lt m1I.2) hu'I hb0 hb1 (fun T hT α htr hmap => sides T α hT.1 (hT.2.trans hn.2) htr hmap)
    exact ⟨p1, p2, p3⟩
  have hcl : ∀ t ∈ Icc 0 m.1, F t ∈ closure D := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact h ▸ subset_closure hF0
    · exact (lift t ⟨h, ht.2⟩).1
  have Gc : ContinuousOn (g ∘ F) (Icc 0 m.1) := H.cont.comp (Fc.mono fun t ht => ⟨ht.1, ht.2.trans_lt m1I.2⟩) hcl
  have Gspec : ∀ t ∈ Icc 0 m.1, (g ∘ F) t ∈ closure half ∧ f ((g ∘ F) t) = (cv E u).run t := fun t ht =>
    ⟨H.maps (hcl t ht), (H.val _ (hcl t ht)).trans (Fv' t ⟨ht.1, ht.2.trans_lt m1I.2⟩)⟩
  refine ⟨g ∘ F, Gc, Gspec, ?_, ?_⟩
  · have h00 : (0 : ℝ) ∈ Icc 0 m.1 := ⟨le_rfl, m1I.1.le⟩
    have e1 : f (g (F 0)) = pt u := by rw [H.val _ (hcl 0 h00), F0, hau]
    have e2 : g (F 0) ∈ half := S19_N19_4b.mem_half_of_mem hf (Gspec 0 h00).1 (e1.symm ▸ huV)
    exact hf.1.2.2.1.injOn e2 hz (e1.trans hfz.symm)
  obtain ⟨F', hF'⟩ := tail_at (W.hub h0S) hx (l := F) ⟨Fc, fun s hs => Fv s hs⟩ hMat FT
  set mm : ℤ := c' + (j.val : ℤ) with hmm
  set T : ℝ := (F' ⟨s1, self_mem_Ici⟩ : ℝ) with hTdef
  have hTt : T = t1 := by
    have : F' ⟨s1, self_mem_Ici⟩ = ⟨t1, self_mem_Ici⟩ := F'.map_bot
    exact congrArg Subtype.val this
  have hFT : F m.1 = line (E 0) mm T := by rw [hm1]; exact hF' ⟨s1, self_mem_Ici⟩
  have wall : (∀ t, line (E 0) mm t ∈ closure D → g (line (E 0) mm t) ≠ pt 0 → g (line (E 0) mm t) ≠ pole →
        ∀ᶠ t' in 𝓝 t, line (E 0) mm t' ∈ closure D) ∧
      (∀ t, line (E 0) mm t ∈ closure D → g (line (E 0) mm t) = pt 0 ∨ g (line (E 0) mm t) = pole ∨
        ∃ r : ℝ, 0 < r ∧ g (line (E 0) mm t) = realPt (σ.sign * r)) := by
    rcases own with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [← h]; exact ⟨H.arcA, fun t ht => H.onA _ ht (mem_range_self t)⟩
    · rw [← h]; exact ⟨H.arcC, fun t ht => H.onC _ ht (mem_range_self t)⟩
  have hpT : line (E 0) mm T ∈ closure D := hFT ▸ (lift m.1 ⟨m1I.1, le_rfl⟩).1
  have n0 : g (line (E 0) mm T) ≠ pt 0 := hFT ▸ (lift m.1 ⟨m1I.1, le_rfl⟩).2.1
  have n1 : g (line (E 0) mm T) ≠ pole := hFT ▸ (lift m.1 ⟨m1I.1, le_rfl⟩).2.2
  have pc : Continuous (line (E 0) mm) := (properLine nL mm).cont
  have ev1 := wall.1 T hpT n0 n1
  have Zc : ContinuousAt (fun t => g (line (E 0) mm t)) T :=
    Filter.Tendsto.comp (H.cont _ hpT) (tendsto_nhdsWithin_iff.2 ⟨pc.continuousAt, ev1⟩)
  have ev : ∀ᶠ t in 𝓝 T, (∃ r : ℝ, 0 < r ∧ g (line (E 0) mm t) = realPt (σ.sign * r)) ∧
      f (g (line (E 0) mm t)) = pt (pth E 0 t) := by
    filter_upwards [ev1, Zc.eventually_ne n0, Zc.eventually_ne n1] with t p1 p2 p3
    refine ⟨((wall.2 t p1).resolve_left p2).resolve_left p3, ?_⟩
    have : Complex.exp (line (E 0) mm t) + 0 = pth E 0 t := exp_line nL mm t
    rw [add_zero] at this
    rw [H.val _ p1, this]
  obtain ⟨r, hr, er, hτ⟩ := reading_at hy simple τcont τrun Zc ev
  have hrX : r = X := τmono.injOn (mem_Ici.2 hr.le) (mem_Ici.2 hX.le) (by rw [hτ, hTt, ← hm2, hXm])
  show g (F m.1) = realPt (σ.sign * X)
  rw [hFT, er, hrX]

/-! ### The chart of the lens of a block -/

theorem lens_chart {γ : ℝ} (l : Lens) (a c : Passage) (ha : a.line) (hc : c.line) (hinc : l.incident a c)
    {V : Region} (hcpt : 2 < γ ^ 2 → IsCompact (closure (points l.dom)))
    (hstrip : γ ^ 2 ≤ 2 → StripChart (l.chartAt 0) V (pt 0) pole) (hlo : downSet a.pos ⊆ downSet c.pos)
    (no_ac : ∀ p q, p < q → ¬ a.pos '' Icc p q ⊆ range c.pos)
    (no_ca : ∀ p q, p < q → ¬ c.pos '' Icc p q ⊆ range a.pos) :
    ∃ g : ℂ → Sph, LensChart a c (points l.dom) (l.chartAt 0) g := by
  have hpa := IGBlueprint.Lib.N29_5.properLine_of_line ha
  have hpc := IGBlueprint.Lib.N29_5.properLine_of_line hc
  by_cases hγ : 2 < γ ^ 2
  · exact chart_bounded l a c ha hc hinc (hcpt hγ) (fun x hx => closure_mono hlo (hpa.subset_closure_sides hx).2)
      (fun x hx => closure_mono (IGBlueprint.Lib.N29_11Fin.up_sub hpa hpc hlo) (hpc.subset_closure_sides hx).1)
      no_ac no_ca
  · exact chart_strip l a c ha hc hinc (hstrip (not_lt.1 hγ))

/-- A wall of the lenses of the ray `e` is a line. -/
theorem sheet_line {e : PlaneRay} (h : Nice e) (p : Seed) (θ : ℝ) (n j : ℤ) :
    (sheets p θ (e.addIndex n).sequence j).line ∧ (sheets p θ (e.addIndex n).sequence j).pos = line e (n + j) := by
  have hpos := IGBlueprint.Lib.N34_5Fin.sheet_pos h p θ n j
  have hL := properLine h (n + j)
  refine ⟨⟨IGBlueprint.Lib.N29_1.logLine_I (logProps h).toTipProps n j p θ, ?_⟩, hpos⟩
  rw [hpos]
  exact ⟨hL.cont, hL.inj, hL.lo, hL.hi⟩

/-! ### The arc at the marked points -/

section
variable (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)

/-- The chart of a block reaches its start at time `0` only. -/
def StartOnce : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
      BlockChart (outward η 0 e) V f b → b.times (pt 0) = {0}

theorem markedArc_of (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hStays : StaysInBlocks γ P h ξ)
    (hPieces : BlocksArePieces γ P h ξ) (hMarks : MarkedCharts γ P h ξ) (hBanks : BankPoints γ P h ξ)
    (hFill : FillingFacts γ P h ξ) (hOnce : StartOnce γ P h ξ) (w : ℕ → ℂ)
    (hR : ∀ᵐ x ∂P, MoT.Pf.S19_N19_4g.Rooted γ (quantumCurve γ (h x) (ξ x)) w) : MarkedArc γ P h ξ w := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC w (fun _ => 0) 1).1,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs, hStays, hPieces, hMarks, hBanks, hFill, hOnce, hR]
    with x hG hq hb1 hst hpc hmk hbk hfl hon hrt
  intro η e V f b hV hb i n s hs hs0 hsV u hu z hz hbu hfz B σ' m
  obtain ⟨-, hproper, hsur, -, -, ρ, -, -, hρ⟩ := hq
  have reg : ∀ t e, halfImage η t e = closure (interior (halfImage η t e)) := fun t e => by
    have h1 := hb1.2.2 (ρ.symm t) e
    rwa [hρ, halfImage_retime, ρ.apply_symm_apply] at h1
  obtain ⟨E, E', S0, δ, W, h0S0, hwS, hd, h0th, hwalk, hcells⟩ := hrt
  -- the times used
  obtain ⟨t, hGs⟩ := hG.exists
  set S := markTimes η w ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range t with hSdef
  have h0S : (0 : ℝ) ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have htS : e.sign * s ∈ S := Or.inl (Or.inl ⟨n, hs.symm⟩)
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign] <;> intro h <;> linarith
  -- the marked point
  have hwn := hwalk (w n) (mem_insert_of_mem _ ⟨n, rfl⟩)
  have h00 := hwalk 0 (mem_insert _ _)
  have hηt : η.η (e.sign * s) = w n := by rw [hs]; exact hwn.1
  have hw0 : w n ≠ 0 := fun h => ht0 (by rw [hs, h, h0th])
  have hwS0 : w n ∈ S0 := hwS ⟨n, rfl⟩
  have huV : pt (w n) ∈ V := hηt ▸ hsV
  have hfz' : f z = pt (w n) := hηt ▸ hfz
  -- the chart of the block and the merger
  obtain ⟨hbfin, -, fill0, fill3⟩ := hfl e V f b hV hb
  have hb0 := hon e V f b hV hb
  obtain ⟨y1, y2, hchart⟩ := hb.1
  have hf : Extended f half V := hchart.1
  set σ := chartSide e i with hσ
  obtain ⟨p, hp, hpU⟩ := hpc e V hV
  obtain ⟨a1, ha1, hfa⟩ := hmk e p f b hp (hpU ▸ hV) (hpU ▸ hb)
  obtain ⟨τ, τmono, τcont, τrun⟩ := wall_reading hp ha1 hfa σ
  have hcol : walk (γ ^ 2) η 0 (e.select σ.opp σ) = walk (γ ^ 2) η 0 i := by
    have : e.select σ.opp σ = i := by
      show e.select (e.select i.opp i).opp (e.select i.opp i) = i
      cases e <;> cases i <;> rfl
    rw [this]
  replace τrun : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ (walk (γ ^ 2) η 0 i).run (τ r) = f (realPt (σ.sign * r)) :=
    fun r hr => hcol ▸ τrun r hr
  have h1 := walk_core γ hproper hsur reg hGs h0S e hs0 htS (hst e) hV hb hbfin i
    (hbk e V f y1 y2 hV hchart σ) (fill0 σ) (fill3 σ) τmono τcont τrun hsV hu hz hbu hfz False False.elim
  obtain ⟨-, hX, -, hXm, -, sides⟩ := h1
  have hm := hGs.merge _ htS 0 h0S ht0 i
  have simple : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Ioo a b, ∀ r' ∈ unitInterval,
      (walk (γ ^ 2) η 0 i).run r' = (walk (γ ^ 2) η 0 i).run r → r' = r :=
    fun a b ha hab hb => exists_simple hGs h0S i ha hab hb
  -- the lens of the block
  obtain ⟨l, hwalls, hcpt, hstrip, hwin, hchord, hblock⟩ := hcells e V hV
  have hout : η.outward 0 e = outward η 0 e := by
    rw [IGBlueprint.Lib.N34_4.outward_eq]
    unfold IGBlueprint.Lib.N34_3.sideRun MoT.Sfc.outward
    rw [h0th]
  obtain ⟨-, -, -, b', hb', -⟩ := hblock
  have hblk : l.block 0 (η.outward 0 e) = (η.outward 0 e).inBlock V := by
    have : l.hits 0 (η.outward 0 e) = (η.outward 0 e).inRegion V := by
      unfold Lens.hits Curve.inRegion; rw [hwin]
    unfold Lens.block Curve.inBlock Curve.firstIn Curve.lastIn
    rw [this]
  have hbc : BlockChart (outward η 0 e) V (l.chartAt 0) b' :=
    ⟨⟨_, _, hchord⟩, hb'.1, hb'.2.1, hb'.2.2.1, (hb'.2.2.2.trans hblk).trans (by rw [hout])⟩
  obtain ⟨a2, ha2, hfa'⟩ := hmk e p (l.chartAt 0) b' hp (hpU ▸ hV) (hpU ▸ hbc)
  -- the two charts differ by a dilation
  set κ := a2 / a1 with hκ
  have hκ0 : 0 < κ := div_pos ha2 ha1
  have hmaps : ∀ x ∈ closure half, dilation κ x ∈ closure half := by
    intro x hx
    rw [IGBlueprint.Lib.N29_5.closure_half] at hx ⊢
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ⟨(κ : ℂ) * y, ?_, rfl⟩
      simpa [Complex.mul_im] using mul_nonneg hκ0.le hy
  have hcomp : ∀ x : Sph, dilation a1 (dilation κ x) = dilation a2 x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      show pt ((a1 : ℂ) * ((κ : ℂ) * y)) = pt ((a2 : ℂ) * y)
      rw [← mul_assoc, ← Complex.ofReal_mul, hκ, mul_div_cancel₀ _ ha1.ne']
  have hdil : ∀ x ∈ closure half, l.chartAt 0 x = f (dilation κ x) := fun x hx => by
    rw [hfa' hx, hfa (hmaps x hx), Function.comp_apply, Function.comp_apply, hcomp]
  -- the point of the lens over the marked point
  obtain ⟨a0, ha0D, ha0e⟩ : ∃ a0 ∈ points l.dom, Complex.exp a0 = w n := by
    rw [← hwin] at huV
    obtain ⟨y, hy, hyw⟩ := huV
    obtain ⟨y', ⟨a0, ha0, rfl⟩, rfl⟩ := interior_subset (s := (fun x => x + 0) '' l.physical) hy
    refine ⟨a0, ha0, ?_⟩
    have : Complex.exp a0 + 0 = w n := OnePoint.coe_injective hyw
    rwa [add_zero] at this
  -- the walls and the colours
  have nL := W.nL 0 h0S0
  have nR := W.nR 0 h0S0
  have nr1 : ∀ m1 m2 : ℤ, ∀ p q, p < q → ¬ line (E 0) m1 '' Icc p q ⊆ range (line (E' 0) m2) := fun m1 m2 p q hpq =>
    W.sw.noRun h0S0 h0S0 _ (properLine nL m1).cont (prj_line nL m1 0) m2 p q hpq
  have nr2 : ∀ m1 m2 : ℤ, ∀ p q, p < q → ¬ line (E' 0) m1 '' Icc p q ⊆ range (line (E 0) m2) := fun m1 m2 p q hpq =>
    W.noRun h0S0 h0S0 _ (properLine nR m1).cont (prj_line nR m1 0) m2 p q hpq
  have hinc : l.incident (incidentPair (γ ^ 2) ((E 0).sequence, ((E' 0).addIndex (-δ)).sequence) e).1
      (incidentPair (γ ^ 2) ((E 0).sequence, ((E' 0).addIndex (-δ)).sequence) e).2 := hwalls.1
  have hwalkE : walk (γ ^ 2) η 0 .left = cv E 0 := by rw [← h0th]; exact h00.2.1
  have hwalkE' : walk (γ ^ 2) η 0 .right = cv E' 0 := by rw [← h0th]; exact h00.2.2
  have hBE : walk (γ ^ 2) η (e.sign * s) .left = cv E (w n) := by rw [hs]; exact hwn.2.1
  have hBE' : walk (γ ^ 2) η (e.sign * s) .right = cv E' (w n) := by rw [hs]; exact hwn.2.2
  obtain ⟨sA, sA'⟩ := sheet_line nL (Seed.flow (γ ^ 2) 0 0) (π / 2) 0 0
  obtain ⟨sB, sB'⟩ := sheet_line nR (Seed.flow (γ ^ 2) 0 0) (-π / 2) (-δ) 1
  obtain ⟨sC, sC'⟩ := sheet_line nR (Seed.flow (γ ^ 2) 0 0) (-π / 2) (-δ) 0
  rw [IGBlueprint.Lib.N25_1Fin.addIndex_zero'] at sA sA'
  rw [zero_add] at sA'
  rw [add_zero] at sC'
  -- the chart of the lens for two walls
  have walls : ∀ a c : Passage, l.incident a c → a.line → c.line → downSet a.pos ⊆ downSet c.pos →
      (∀ p q, p < q → ¬ a.pos '' Icc p q ⊆ range c.pos) → (∀ p q, p < q → ¬ c.pos '' Icc p q ⊆ range a.pos) →
      ∃ g, LensChart a c (points l.dom) f g ∧ ProperLine a.pos ∧ ProperLine c.pos ∧
        ∃ x0, points l.dom = connectedComponentIn (upSet a.pos ∩ downSet c.pos) x0 := by
    intro a c hi ha hc hlo n1 n2
    obtain ⟨g, H⟩ := lens_chart (γ := γ) l a c ha hc hi hcpt hstrip hlo n1 n2
    obtain ⟨x0, -, hD⟩ := hi.2.1
    exact ⟨_, H.dilate hκ0 hdil, IGBlueprint.Lib.N29_5.properLine_of_line ha,
      IGBlueprint.Lib.N29_5.properLine_of_line hc, x0, hD⟩
  have inD : ∀ (a c : Passage) (x0 : ℂ), points l.dom = connectedComponentIn (upSet a.pos ∩ downSet c.pos) x0 →
      a0 ∈ upSet a.pos ∩ downSet c.pos := fun a c x0 hD => by
    have : a0 ∈ connectedComponentIn (upSet a.pos ∩ downSet c.pos) x0 := hD ▸ ha0D
    exact connectedComponentIn_subset _ _ this
  have key : ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 (B.merger (walk (γ ^ 2) η 0 i)).1) ∧
      (∀ t ∈ Icc 0 (B.merger (walk (γ ^ 2) η 0 i)).1, G t ∈ closure half ∧ f (G t) = B.run t) ∧
      G 0 = z ∧ G (B.merger (walk (γ ^ 2) η 0 i)).1 = realPt (σ.sign * axisEnd b u σ) := by
    cases e
    · -- the past
      obtain ⟨g, H, ha, hc, x0, hD⟩ := walls _ _ hinc sA sB
        (by change downSet (sheets _ (π / 2) (E 0).sequence 0).pos ⊆
              downSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos
            rw [sA', sB', show -δ + 1 = 0 + 1 - δ by ring]; exact (sand hd 0).1)
        (by change ∀ p q, p < q → ¬ (sheets _ (π / 2) (E 0).sequence 0).pos '' Icc p q ⊆
              range (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos
            rw [sA', sB']; exact nr1 _ _)
        (by change ∀ p q, p < q → ¬ (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos '' Icc p q ⊆
              range (sheets _ (π / 2) (E 0).sequence 0).pos
            rw [sA', sB']; exact nr2 _ _)
      have h2 := inD _ _ _ hD
      change a0 ∈ upSet (sheets _ (π / 2) (E 0).sequence 0).pos ∩
        downSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos at h2
      rw [sA', sB'] at h2
      cases i
      · have eB : B = cv E (w n) := hBE
        change IsLeast (B.tailPairs (walk (γ ^ 2) η 0 .left)) (B.merger (walk (γ ^ 2) η 0 .left)) at hm
        rw [eB, hwalkE]
        rw [eB, hwalkE] at hm
        rw [hwalkE] at simple τrun hXm
        rw [hBE] at hXm
        refine colour (j := 0) (c' := 0) (a0 := a0) W h0S0 hwS0 hw0 hd ha hc hD H ha0D ha0e ?_ ?_ ?_ ?_ hf huV
          hb0 hbfin hu hz hbu hfz' hm.1 simple τmono τcont τrun hX hXm ?_
        · intro _
          rwa [show 0 + 1 - δ = -δ + 1 by ring]
        · exact fun h => absurd h (by decide)
        · intro y hy h0 _
          change y ∈ closure (upSet (sheets _ (π / 2) (E 0).sequence 0).pos) ∩
            closure (downSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos)
          rw [sA', sB', show -δ + 1 = 0 + 1 - δ by ring]
          exact ⟨hy.1, h0 rfl⟩
        · exact Or.inl ⟨sA'.trans (by simp), rfl⟩
        · try rw [hBE] at sides
          try rw [hwalkE] at sides
          exact sides
      · have eB : B = cv E' (w n) := hBE'
        change IsLeast (B.tailPairs (walk (γ ^ 2) η 0 .right)) (B.merger (walk (γ ^ 2) η 0 .right)) at hm
        rw [eB, hwalkE']
        rw [eB, hwalkE'] at hm
        rw [hwalkE'] at simple τrun hXm
        rw [hBE'] at hXm
        refine colour (j := 1) (c' := -δ) (a0 := a0) W.sw h0S0 hwS0 hw0 (alt_symm hd) ha hc hD H ha0D ha0e
          ?_ ?_ ?_ ?_ hf huV hb0 hbfin hu hz hbu hfz' hm.1 simple τmono τcont τrun hX hXm ?_
        · exact fun h => absurd h (by decide)
        · intro _
          rwa [show -δ + 1 - (1 - δ) = 0 by ring]
        · intro y hy _ h1
          change y ∈ closure (upSet (sheets _ (π / 2) (E 0).sequence 0).pos) ∩
            closure (downSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 1).pos)
          rw [sA', sB']
          have h3 := h1 rfl
          rw [show -δ + 1 - (1 - δ) = 0 by ring] at h3
          exact ⟨h3, hy.2⟩
        · exact Or.inr ⟨sB'.trans (by simp), rfl⟩
        · try rw [hBE'] at sides
          try rw [hwalkE'] at sides
          exact sides
    · -- the future
      obtain ⟨g, H, ha, hc, x0, hD⟩ := walls _ _ hinc sC sA
        (by change downSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos ⊆
              downSet (sheets _ (π / 2) (E 0).sequence 0).pos
            rw [sA', sC']
            have := (sand hd (-1)).2
            rwa [show -1 + 1 - δ = -δ by ring, show (-1 : ℤ) + 1 = 0 by ring] at this)
        (by change ∀ p q, p < q → ¬ (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos '' Icc p q ⊆
              range (sheets _ (π / 2) (E 0).sequence 0).pos
            rw [sA', sC']; exact nr2 _ _)
        (by change ∀ p q, p < q → ¬ (sheets _ (π / 2) (E 0).sequence 0).pos '' Icc p q ⊆
              range (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos
            rw [sA', sC']; exact nr1 _ _)
      have h2 := inD _ _ _ hD
      change a0 ∈ upSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos ∩
        downSet (sheets _ (π / 2) (E 0).sequence 0).pos at h2
      rw [sA', sC'] at h2
      cases i
      · have eB : B = cv E (w n) := hBE
        change IsLeast (B.tailPairs (walk (γ ^ 2) η 0 .left)) (B.merger (walk (γ ^ 2) η 0 .left)) at hm
        rw [eB, hwalkE]
        rw [eB, hwalkE] at hm
        rw [hwalkE] at simple τrun hXm
        rw [hBE] at hXm
        refine colour (j := 1) (c' := -1) (a0 := a0) W h0S0 hwS0 hw0 hd ha hc hD H ha0D ha0e ?_ ?_ ?_ ?_ hf huV
          hb0 hbfin hu hz hbu hfz' hm.1 simple τmono τcont τrun hX hXm ?_
        · exact fun h => absurd h (by decide)
        · intro _
          rwa [show -1 + 1 - δ = -δ by ring, show (-1 : ℤ) + 1 = 0 by ring]
        · intro y hy _ h1
          change y ∈ closure (upSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos) ∩
            closure (downSet (sheets _ (π / 2) (E 0).sequence 0).pos)
          rw [sA', sC']
          have h3 := h1 rfl
          rw [show -1 + 1 - δ = -δ by ring] at h3
          have h4 := hy.2
          rw [show (-1 : ℤ) + 1 = 0 by ring] at h4
          exact ⟨h3, h4⟩
        · exact Or.inr ⟨sA'.trans (by simp), rfl⟩
        · try rw [hBE] at sides
          try rw [hwalkE] at sides
          exact sides
      · have eB : B = cv E' (w n) := hBE'
        change IsLeast (B.tailPairs (walk (γ ^ 2) η 0 .right)) (B.merger (walk (γ ^ 2) η 0 .right)) at hm
        rw [eB, hwalkE']
        rw [eB, hwalkE'] at hm
        rw [hwalkE'] at simple τrun hXm
        rw [hBE'] at hXm
        refine colour (j := 0) (c' := -δ) (a0 := a0) W.sw h0S0 hwS0 hw0 (alt_symm hd) ha hc hD H ha0D ha0e
          ?_ ?_ ?_ ?_ hf huV hb0 hbfin hu hz hbu hfz' hm.1 simple τmono τcont τrun hX hXm ?_
        · intro _
          rwa [show -δ + 1 - (1 - δ) = 0 by ring]
        · exact fun h => absurd h (by decide)
        · intro y hy h0 _
          change y ∈ closure (upSet (sheets _ (-π / 2) ((E' 0).addIndex (-δ)).sequence 0).pos) ∩
            closure (downSet (sheets _ (π / 2) (E 0).sequence 0).pos)
          rw [sA', sC']
          have h3 := h0 rfl
          rw [show -δ + 1 - (1 - δ) = 0 by ring] at h3
          exact ⟨hy.1, h3⟩
        · exact Or.inl ⟨sC'.trans (by simp), rfl⟩
        · try rw [hBE'] at sides
          try rw [hwalkE'] at sides
          exact sides
  exact key

end

end MoT.Pf.S19_N19_4i
