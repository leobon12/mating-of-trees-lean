import MoT.Num.N23_5_lengthDef
import MoT.Pf.S18_N4e
import IGBlueprint.Lib.N77_3FinFirstTub
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N74_1Full
import InteractingSLE.Spec.Supplement.R6RefPhase

/-! # 23.5, d, step (b): shore charts in the plane and in the half-plane

The two sides of the chord carry charts of the half-plane which are injective up to the boundary (library).  A chart of
the complement of the chord, near a boundary point which goes to an interior point of the chord, lands in one side; the
passage to the chart of that side is a boundary conformal map, so by reflection it is an increasing analytic change of the
line. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open IGBlueprint.Lib.N7_3Fin (Emb closed_cases realPt_not_half realPt_mem realPt_inj realPt_zero)

open QuantumZipper.CA (realMobius)

local notation "QH" => QuantumZipper.H

private theorem sel_l {α : Type} (a b : α) : Side.left.select a b = a := if_pos rfl

private theorem sel_r {α : Type} (a b : α) : Side.right.select a b = b := if_neg (by intro h; cases h)

/-- A chart of one side of the chord. -/
private structure SideCh (A : Curve) (f : SphereMap) (V : Region) : Prop where
  emb : Emb f
  ext : Extended f half V
  img : f '' half = V
  zero : f (pt 0) = pt 0
  comp : V ∈ componentsOf (half \ A.trace)
  opened : IsOpen V
  off : Disjoint V A.trace

private theorem chord_trace {A : Curve} (hA : OpenChord A) : A.trace ⊆ closure half := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, show A.run 0 = pt 0 from hA.start]
    exact IGBlueprint.Lib.N17_2Chart.pt_zero_mem
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, show A.run 1 = pole from hA.finish]
    exact IGBlueprint.Lib.N17_2Chart.pole_mem
  exact subset_closure (hA.inside ⟨t, ⟨h0, h1⟩, rfl⟩)

private theorem middle {A : Curve} (hA : OpenChord A) : IGBlueprint.Middle A :=
  ⟨⟨hA.start, hA.finish, chord_trace hA⟩, hA.simple, hA.inside⟩

private theorem trace_half {A : Curve} (hA : OpenChord A) {p : Sph} (hp : p ∈ A.trace) (hh : p ∈ half) :
    p ∈ A.openTrace := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, show A.run 0 = pt 0 from hA.start, ← realPt_zero] at hh
    exact absurd hh (realPt_not_half 0)
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, show A.run 1 = pole from hA.finish] at hh
    exact absurd hh IGBlueprint.Lib.N17_2Comp.pole_not_mem_half
  exact ⟨t, ⟨h0, h1⟩, rfl⟩

/-- The two sides of the chord, with their charts; every point off the chord is on one of them. -/
private theorem exists_sides {A : Curve} (hA : OpenChord A) : ∃ (f : Side → SphereMap) (V : Side → Region),
    (∀ s, SideCh A (f s) (V s)) ∧ ∀ p ∈ half, p ∉ A.trace → ∃ s, p ∈ V s := by
  have ha := middle hA
  refine ⟨fun s => (IGBlueprint.incident A s.sign).chart, fun s => (IGBlueprint.incident A s.sign).chart '' half,
    fun s => ?_, fun p hp hpa => IGBlueprint.Lib.N77_3Fin.Sup.two_sides ha hp hpa⟩
  have h := IGBlueprint.Lib.N9_4Fin.middle_opp ha s
  set r := IGBlueprint.incident A s.sign with hr
  have hE := h.emb
  have hext : Extended r.chart half (r.chart '' half) := by
    rw [h.image]; exact h.chord.2.2.2.2.1.1.1
  have hopen : IsOpen (r.chart '' half) := hext.1.2.1.1
  have hop : bank r.chart s.opp = A.openTrace := IGBlueprint.Lib.N9_3Fin.S1.bank_opp h
  have hbase : bank r.chart s = s.physicalRay := by
    have hb := h.base
    rw [Pocket.base, h.side, IGBlueprint.Lib.N9_4Fin.opp_opp'] at hb
    exact hb
  have hsub : r.chart '' half ⊆ half \ A.trace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hE.up hz, fun hc => ?_⟩
    have h1 := trace_half hA hc (hE.up hz)
    rw [← hop] at h1
    obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := h1
    rw [← hE.inj (realPt_mem x) (subset_closure hz) e] at hz
    exact realPt_not_half x hz
  have hclos : closure (r.chart '' half) ∩ (half \ A.trace) ⊆ r.chart '' half := by
    rintro p ⟨hp, hph, hpa⟩
    have h1 : closure (r.chart '' half) ⊆ r.chart '' closure half :=
      closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hE.cont).isClosed
    obtain ⟨w, hw, rfl⟩ := h1 hp
    rcases closed_cases hw with hw | rfl | ⟨x, rfl⟩
    · exact ⟨w, hw, rfl⟩
    · rw [hE.inf] at hph; exact absurd hph IGBlueprint.Lib.N17_2Comp.pole_not_mem_half
    exfalso
    rcases lt_trichotomy x 0 with hx | rfl | hx
    all_goals
      first
        | (rw [realPt_zero, h.ends.1, ← realPt_zero] at hph; exact realPt_not_half 0 hph)
        | skip
    all_goals
      have hmem : x ∈ s.ray ∨ x ∈ s.opp.ray := by
        cases s <;> simp only [Side.ray, Side.opp, Side.sign, mem_setOf_eq] <;>
          first
            | (left; linarith)
            | (right; linarith)
      rcases hmem with hm | hm
      · have h2 : r.chart (realPt x) ∈ bank r.chart s := mem_image_of_mem _ (mem_image_of_mem _ hm)
        rw [hbase] at h2
        obtain ⟨y, -, e⟩ := h2
        rw [← e] at hph; exact realPt_not_half y hph
      · have h2 : r.chart (realPt x) ∈ bank r.chart s.opp := mem_image_of_mem _ (mem_image_of_mem _ hm)
        rw [hop] at h2
        exact hpa (image_mono Ioo_subset_Icc_self h2)
  have hconn : IsPreconnected (r.chart '' half) := hext.1.2.1.2.isPreconnected
  refine ⟨hE, hext, rfl, h.ends.1, ?_, hopen, disjoint_left.2 fun p hp => (hsub hp).2⟩
  obtain ⟨p, hp⟩ := hext.1.2.1.2.nonempty
  refine ⟨p, hsub hp, (hconn.subset_connectedComponentIn hp hsub).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩ fun q hq => ?_
  exact hclos ⟨hq.1, connectedComponentIn_subset _ _ hq.2⟩

/-- A connected set off the chord which meets a side lies in that side. -/
private theorem side_absorbs {A : Curve} {f : SphereMap} {V : Region} (h : SideCh A f V) {C : Set Sph}
    (hC : IsPreconnected C) (hCs : C ⊆ half \ A.trace) {p : Sph} (hpC : p ∈ C) (hpV : p ∈ V) : C ⊆ V := by
  obtain ⟨z, -, hz⟩ := h.comp
  rw [hz] at hpV ⊢
  rw [connectedComponentIn_eq hpV]
  exact hC.subset_connectedComponentIn hpC hCs

/-- A boundary value of a chart of a domain which does not contain the pole is not a value inside. -/
private theorem boundary_not_value {F : SphereMap} {W : Region} (hF : Extended F half W) (hW : pole ∉ W) {x : ℝ}
    {z : ℂ} (hz : z ∈ QH) : F (realPt x) ≠ F (pt z) := by
  obtain ⟨hv, hd, hinj, -⟩ := MoT.Pf.S18_N4e.chart_plane hF hW
  intro he
  have hzx : (x : ℂ) ≠ z := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) (by simpa [QuantumZipper.H] using hz)
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hz₂, hdis⟩ := t2_separation hzx
  set O := U₂ ∩ QH with hO
  have hOo : IsOpen O := hU₂.inter IGBlueprint.Lib.N1_1.isOpen_H
  have hOz : z ∈ O := ⟨hz₂, hz⟩
  have himg : IsOpen (localCoord F '' O) := by
    have hQ : AnalyticOnNhd ℂ (localCoord F) QH := hd.analyticOnNhd IGBlueprint.Lib.N1_1.isOpen_H
    rcases hQ.is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | hop
    · exfalso
      have hi : (Complex.I : ℂ) ∈ QH := by simp [QuantumZipper.H]
      have h2i : (2 * Complex.I : ℂ) ∈ QH := by simp [QuantumZipper.H]
      have := hinj hi h2i ((hw _ hi).trans (hw _ h2i).symm)
      have := congrArg Complex.im this
      norm_num at this
    · exact hop O inter_subset_right hOo
  have hsub : pt '' (U₁ ∩ QH) ⊆ (fun p => F p) ⁻¹' (pt '' (localCoord F '' O))ᶜ := by
    rintro _ ⟨a, ⟨ha₁, haH⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, e⟩
    replace e : pt (localCoord F b) = F (pt a) := e
    rw [(hv a haH).1] at e
    have hab : b = a := hinj hb.2 haH (OnePoint.coe_injective e)
    exact disjoint_left.1 hdis ha₁ (hab ▸ hb.1)
  have hcl : realPt x ∈ closure (pt '' (U₁ ∩ QH)) := by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨(x : ℂ), ?_, rfl⟩
    refine hU₁.inter_closure ⟨hx₁, ?_⟩
    rw [show QH = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
    simp
  have hcont : ContinuousWithinAt F (pt '' (U₁ ∩ QH)) (realPt x) :=
    (hF.2 _ (realPt_mem x)).mono (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_closure ⟨a, ha.2, rfl⟩)
  have hopen : IsOpen (pt '' (localCoord F '' O)) := OnePoint.isOpenMap_coe _ himg
  have hmem : F (realPt x) ∈ pt '' (localCoord F '' O) := by
    rw [he, (hv z hz).1]
    exact mem_image_of_mem _ (mem_image_of_mem _ hOz)
  have h3 : F (realPt x) ∈ closure ((pt '' (localCoord F '' O))ᶜ) :=
    hcont.mem_closure hcl (fun q hq => hsub hq)
  rw [hopen.isClosed_compl.closure_eq] at h3
  exact h3 hmem

/-- **The passage between two charts.**  If `F` sends a half-disk into the side of `f` and the edge to interior points of
the half-plane which are not inside values, then on the edge `F = f ∘ g` with `g` increasing and continuous. -/
private theorem transition {A : Curve} {f F : SphereMap} {V W : Region} (h : SideCh A f V) (hF : Extended F half W)
    (hW : pole ∉ W) {x r : ℝ} (hr : 0 < r)
    (hin : ∀ z ∈ QH, z ∈ Metric.ball (x : ℂ) r → F (pt z) ∈ V)
    (hedge : ∀ y ∈ Ioo (x - r) (x + r), F (realPt y) ∈ half ∧ F (realPt y) ∉ V) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioo (x - r) (x + r)) ∧ StrictMonoOn g (Ioo (x - r) (x + r)) ∧
      (∀ y ∈ Ioo (x - r) (x + r), F (realPt y) = f (realPt (g y))) ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (QH ∩ Metric.ball (x : ℂ) r) ∧ InjOn ψ (QH ∩ Metric.ball (x : ℂ) r) ∧
        MapsTo ψ (QH ∩ Metric.ball (x : ℂ) r) QH ∧
        (∀ z ∈ QH ∩ Metric.ball (x : ℂ) r, F (pt z) = f (pt (ψ z))) ∧
        ∀ y ∈ Ioo (x - r) (x + r), Tendsto ψ (𝓝[QH ∩ Metric.ball (x : ℂ) r] (y : ℂ)) (𝓝 (g y : ℂ)) := by
  have hE := h.emb
  obtain ⟨hv, hFd, hFi, -⟩ := MoT.Pf.S18_N4e.chart_plane hF hW
  set S : Set ℂ := QuantumZipper.Hbar ∩ Metric.ball (x : ℂ) r with hS
  have hcl : ∀ z ∈ QuantumZipper.Hbar, pt z ∈ closure half := by
    intro z hz
    refine image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨z, ?_, rfl⟩
    rw [show IGBlueprint.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
    exact hz
  have hreal : ∀ z ∈ S, z.im = 0 → z = (z.re : ℂ) ∧ z.re ∈ Ioo (x - r) (x + r) := by
    intro z hz h0
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
    refine ⟨e, ?_⟩
    have h1 := Metric.mem_ball.1 hz.2
    rw [e, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt] at h1
    simp only [Complex.ofReal_re] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hsplit : ∀ z ∈ S, z ∈ QH ∨ z.im = 0 := by
    intro z hz
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ z.im from hz.1) with h0 | h0
    · exact Or.inr h0.symm
    · exact Or.inl h0
  have himg : ∀ z ∈ S, F (pt z) ∈ f '' closure half := by
    have hcpt : IsClosed (f '' closure half) :=
      (isClosed_closure.isCompact.image_of_continuousOn hE.cont).isClosed
    intro z hz
    have h1 : pt z ∈ closure (pt '' (QH ∩ Metric.ball (x : ℂ) r)) := by
      refine image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨z, ?_, rfl⟩
      rw [inter_comm]
      refine Metric.isOpen_ball.inter_closure ⟨hz.2, ?_⟩
      rw [show QH = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
      exact hz.1
    have hcw : ContinuousWithinAt F (pt '' (QH ∩ Metric.ball (x : ℂ) r)) (pt z) :=
      (hF.2 _ (hcl z hz.1)).mono (by
        rintro _ ⟨a, ha, rfl⟩
        exact subset_closure ⟨a, ha.1, rfl⟩)
    refine hcpt.closure_subset (hcw.mem_closure h1 fun q hq => ?_)
    obtain ⟨a, ha, rfl⟩ := hq
    have h2 := hin a ha.1 ha.2
    rw [← h.img] at h2
    exact image_mono subset_closure h2
  haveI : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hex : ∀ z : S, ∃ w : closure half, f w = F (pt (z : ℂ)) := by
    intro z
    obtain ⟨w, hw, e⟩ := himg z z.2
    exact ⟨⟨w, hw⟩, e⟩
  choose Φ hΦ using hex
  have hΦc : Continuous Φ := by
    have hemb : IsClosedEmbedding (fun w : closure half => f w) :=
      (continuousOn_iff_continuous_domRestrict.1 hE.cont).isClosedEmbedding
        fun a b e => Subtype.ext (hE.inj a.2 b.2 e)
    rw [hemb.isEmbedding.continuous_iff, show (fun w : closure half => f w) ∘ Φ = fun z : S => F (pt (z : ℂ)) from funext hΦ]
    exact (continuousOn_iff_continuous_domRestrict.1
      (hF.2.comp OnePoint.continuous_coe.continuousOn fun z (hz : z ∈ S) => hcl z hz.1) :)
  set ψ : ℂ → ℂ := fun z => if hz : z ∈ S then value (Φ ⟨z, hz⟩ : Sph) else 0 with hψ
  have hQS : ∀ z ∈ QH ∩ Metric.ball (x : ℂ) r, z ∈ S := fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩
  have hin' : ∀ z (hz : z ∈ QH ∩ Metric.ball (x : ℂ) r),
      ψ z ∈ QH ∧ (Φ ⟨z, hQS z hz⟩ : Sph) = pt (ψ z) ∧ F (pt z) = f (pt (ψ z)) := by
    intro z hz
    have h1 := hin z hz.1 hz.2
    rw [← h.img] at h1
    obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := h1
    have h2 : (Φ ⟨z, hQS z hz⟩ : Sph) = pt a :=
      hE.inj (Φ ⟨z, hQS z hz⟩).2 (subset_closure ⟨a, ha, rfl⟩) ((hΦ ⟨z, hQS z hz⟩).trans e.symm)
    have h3 : ψ z = a := by
      simp only [hψ]
      rw [dif_pos (hQS z hz), h2]
      rfl
    rw [h3]
    exact ⟨ha, h2, e.symm⟩
  have hon : ∀ y ∈ Ioo (x - r) (x + r), ∀ hy : (y : ℂ) ∈ S,
      ∃ t : ℝ, (Φ ⟨y, hy⟩ : Sph) = realPt t ∧ ψ y = t := by
    intro y hy hyS
    have e : f (Φ ⟨y, hyS⟩ : Sph) = F (realPt y) := hΦ ⟨y, hyS⟩
    rcases closed_cases (Φ ⟨y, hyS⟩).2 with hc | hc | ⟨t, ht⟩
    · exact absurd (h.img ▸ (e ▸ mem_image_of_mem f hc : F (realPt y) ∈ f '' half)) (hedge y hy).2
    · rw [hc, hE.inf] at e
      exact absurd (e ▸ (hedge y hy).1) IGBlueprint.Lib.N17_2Comp.pole_not_mem_half
    · refine ⟨t, ht, ?_⟩
      simp only [hψ]
      rw [dif_pos hyS, ht]
      rfl
  have hmemS : ∀ y ∈ Ioo (x - r) (x + r), (y : ℂ) ∈ S := by
    intro y hy
    refine ⟨show (0 : ℝ) ≤ (y : ℂ).im by simp, ?_⟩
    rw [Metric.mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]
    simp only [Complex.ofReal_re]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : ∀ z ∈ S, (Φ (if hz : z ∈ S then ⟨z, hz⟩ else ⟨x, hmemS x ⟨by linarith, by linarith⟩⟩) : Sph) ≠ pole := by
    intro z hz
    rw [dif_pos hz]
    rcases hsplit z hz with h0 | h0
    · rw [(hin' z ⟨h0, hz.2⟩).2.1]
      exact OnePoint.coe_ne_infty _
    · obtain ⟨e, hy⟩ := hreal z hz h0
      obtain ⟨t, ht, -⟩ := hon z.re hy (hmemS _ hy)
      have e' : (⟨z, hz⟩ : S) = ⟨(z.re : ℂ), hmemS _ hy⟩ := Subtype.ext e
      rw [e', ht]
      exact OnePoint.coe_ne_infty _
  have hψc : ContinuousOn ψ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun w : S => ψ w
    rw [show (fun w : S => ψ w) = fun w : S => value (Φ w : Sph) from funext fun w => dif_pos w.2,
      continuous_iff_continuousAt]
    intro z
    have hz := hne z z.2
    rw [dif_pos z.2] at hz
    have hv : ContinuousAt value (Φ z : Sph) := by
      obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hz
      rw [← hu, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp (f := fun w : S => (Φ w : Sph)) hv (continuous_subtype_val.comp hΦc).continuousAt
  have hsubS : QH ∩ Metric.ball (x : ℂ) r ⊆ S := hQS
  have hO : IsOpen (QH ∩ Metric.ball (x : ℂ) r) := IGBlueprint.Lib.N1_1.isOpen_H.inter Metric.isOpen_ball
  have hlf : ∀ z ∈ QH ∩ Metric.ball (x : ℂ) r, localCoord f (ψ z) = localCoord F z := by
    intro z hz
    show value (f (pt (ψ z))) = value (F (pt z))
    rw [(hin' z hz).2.2]
  have hψd : DifferentiableOn ℂ ψ (QH ∩ Metric.ball (x : ℂ) r) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hw : ψ z ∈ QH := (hin' z hz).1
    have han : AnalyticAt ℂ (localCoord f) (ψ z) := hE.diff.analyticAt (IGBlueprint.Lib.N1_1.isOpen_H.mem_nhds hw)
    have hfi : InjOn (localCoord f) QH := by
      intro a ha b hb e
      have h1 := hE.pt_eq ha
      have h2 := hE.pt_eq hb
      rw [e, ← h2] at h1
      exact OnePoint.coe_injective (hE.inj (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b, hb, rfl⟩) h1)
    have hd0 : deriv (localCoord f) (ψ z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn IGBlueprint.Lib.N1_1.isOpen_H hE.diff hfi hw
    have hsd := han.hasStrictDerivAt
    set inv := hsd.localInverse (localCoord f) (deriv (localCoord f) (ψ z)) (ψ z) hd0 with hinv
    have hl : ∀ᶠ w in 𝓝 (ψ z), inv (localCoord f w) = w :=
      (hsd.hasStrictFDerivAt_equiv hd0).eventually_left_inverse
    have hinvd : DifferentiableAt ℂ inv (localCoord f (ψ z)) :=
      (hsd.to_localInverse hd0).hasDerivAt.differentiableAt
    have hψz : ContinuousAt ψ z := (hψc.mono hsubS).continuousAt (hO.mem_nhds hz)
    have heq : ψ =ᶠ[𝓝 z] inv ∘ localCoord F := by
      filter_upwards [hψz.eventually hl, hO.mem_nhds hz] with y hy hyO
      rw [Function.comp_apply, ← hlf y hyO, hy]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    rw [hlf z hz] at hinvd
    exact hinvd.comp z (hFd.differentiableAt (IGBlueprint.Lib.N1_1.isOpen_H.mem_nhds hz.1))
  have hψi : InjOn ψ (QH ∩ Metric.ball (x : ℂ) r) := by
    intro a ha b hb e
    exact hFi ha.1 hb.1 (by rw [← hlf a ha, ← hlf b hb, e])
  have hbc : InteractingSLE.R16.IsRealBoundaryConformal ψ x r := by
    refine ⟨hψd, hψc, fun z hz h0 => ?_, fun z hz => (hin' z hz).1, hψi⟩
    by_cases him : z ∈ S
    · obtain ⟨e, hy⟩ := hreal z him h0
      obtain ⟨t, -, ht⟩ := hon z.re hy (hmemS _ hy)
      rw [e, ht, Complex.ofReal_im]
    · simp [hψ, him]
  set Ψ := QuantumZipper.CA.schwarzReflect ψ with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (Metric.ball (x : ℂ) r) := hbc.differentiableOn_schwarzReflect
  have hΨe : ∀ y : ℝ, Ψ (y : ℂ) = ψ y := by
    intro y
    simp [hΨ, QuantumZipper.CA.schwarzReflect]
  set g : ℝ → ℝ := fun y => (ψ (y : ℂ)).re with hg
  have hgψ : ∀ y ∈ Ioo (x - r) (x + r), (ψ (y : ℂ)) = (g y : ℂ) ∧ F (realPt y) = f (realPt (g y)) := by
    intro y hy
    obtain ⟨t, ht, ht'⟩ := hon y hy (hmemS y hy)
    have hgt : g y = t := by rw [hg]; simp only; rw [ht', Complex.ofReal_re]
    refine ⟨by rw [hgt, ht'], ?_⟩
    rw [hgt, ← ht]
    exact (hΦ ⟨y, hmemS y hy⟩).symm
  have hgd : ∀ y ∈ Ioo (x - r) (x + r), HasDerivAt g (deriv Ψ (y : ℂ)).re y ∧ 0 < (deriv Ψ (y : ℂ)).re := by
    intro y hy
    have hyb : (y : ℂ) ∈ Metric.ball (x : ℂ) r := (hmemS y hy).2
    have h1 := (hΨd.differentiableAt (Metric.isOpen_ball.mem_nhds hyb)).hasDerivAt.real_of_complex
    have e : g = fun t : ℝ => (Ψ (t : ℂ)).re := by
      funext t
      rw [hg, hΨe]
    rw [e]
    exact ⟨h1, (hbc.deriv_schwarzReflect_pos hyb).2⟩
  refine ⟨g, fun y hy => (hgd y hy).1.continuousAt.continuousWithinAt, ?_, fun y hy => (hgψ y hy).2,
    ψ, hψd, hψi, fun z hz => (hin' z hz).1, fun z hz => (hin' z hz).2.2, fun y hy => ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun y hy => (hgd y hy).1.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hgd y hy).1.deriv]
    exact (hgd y hy).2
  · rw [← (hgψ y hy).1]
    exact (hψc _ (hmemS y hy)).mono_left (nhdsWithin_mono _ hsubS)

/-- A radius: near a boundary point which goes into the half-plane, `F` stays there. -/
private theorem near_half {F : SphereMap} {W : Region} (hF : Extended F half W) {x : ℝ} (hx : F (realPt x) ∈ half) :
    ∃ r > 0, ∀ z ∈ QuantumZipper.Hbar, z ∈ Metric.ball (x : ℂ) r → F (pt z) ∈ half := by
  have hcl : ∀ z ∈ QuantumZipper.Hbar, pt z ∈ closure half := by
    intro z hz
    refine image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe ⟨z, ?_, rfl⟩
    rw [show IGBlueprint.H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]
    exact hz
  have hc : ContinuousOn (fun z => F (pt z)) QuantumZipper.Hbar :=
    hF.2.comp OnePoint.continuous_coe.continuousOn hcl
  have h1 := hc (x : ℂ) (by simp [QuantumZipper.Hbar])
  have h2 := h1.preimage_mem_nhdsWithin (IGBlueprint.Lib.N17_2Far.isOpen_half.mem_nhds hx)
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨r, hr, fun z hz hzb => h3 ⟨hzb, hz⟩⟩

private theorem pt_bar {y x r : ℝ} (hy : y ∈ Ioo (x - r) (x + r)) :
    (y : ℂ) ∈ QuantumZipper.Hbar ∧ (y : ℂ) ∈ Metric.ball (x : ℂ) r := by
  refine ⟨by simp [QuantumZipper.Hbar], ?_⟩
  rw [Metric.mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]
  simp only [Complex.ofReal_re]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem select_comp {i : Side} {u u₀ g : ℝ → ℝ} {I J₀ : Set ℝ}
    (hm : i.select (StrictMonoOn u I) (StrictAntiOn u I)) (hg : StrictMonoOn g I) (he : EqOn u (u₀ ∘ g) I)
    (hmap : MapsTo g I J₀) (hJ₀ : J₀ = g '' I) :
    i.select (StrictMonoOn u₀ J₀) (StrictAntiOn u₀ J₀) := by
  subst hJ₀
  cases i
  · rw [sel_l] at hm ⊢
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 := hm ha hb ((hg.lt_iff_lt ha hb).1 hab)
    rwa [he ha, he hb] at h1
  · rw [sel_r] at hm ⊢
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 := hm ha hb ((hg.lt_iff_lt ha hb).1 hab)
    rwa [he ha, he hb] at h1

/-- A statement on the chord alone: no field. -/
theorem n23_5_lenB (A : Curve) (hA : OpenChord A) : HalfCover A := by
  obtain ⟨f, V, hs, hcov⟩ := exists_sides hA
  have hpV : ∀ s, pole ∉ V s := fun s h => by
    obtain ⟨z, -, hz⟩ := (hs s).comp
    rw [hz] at h
    exact IGBlueprint.Lib.N17_2Comp.pole_not_mem_half (connectedComponentIn_subset _ _ h).1
  have hopen_trace : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ half ∧ A.run t ∈ A.trace := fun t ht =>
    ⟨hA.inside ⟨t, ht, rfl⟩, ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
  have hpA : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hA.finish⟩
  constructor
  · intro i F J u hF x hx
    obtain ⟨W, ⟨z₀, -, hWz⟩, hFW⟩ := hF.comp
    have hWA : W ⊆ A.traceᶜ := hWz ▸ connectedComponentIn_subset _ _
    have hpW : pole ∉ W := fun h => hWA h hpA
    have hxh : F (realPt x) ∈ half := by
      rw [hF.value x hx]; exact (hopen_trace _ (hF.maps hx)).1
    obtain ⟨r₁, hr₁, h1⟩ := near_half hFW hxh
    obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 hF.isOpen x hx
    set r := min r₁ r₂ with hrdef
    have hr : 0 < r := lt_min hr₁ hr₂
    have hIJ : Ioo (x - r) (x + r) ⊆ J := by
      intro y hy
      apply h2
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hy.1, min_le_right r₁ r₂], by linarith [hy.2, min_le_right r₁ r₂]⟩
    have hW' : ∀ z ∈ QH, z ∈ Metric.ball (x : ℂ) r → F (pt z) ∈ half \ A.trace := by
      intro z hz hzb
      refine ⟨h1 z (le_of_lt (show (0 : ℝ) < z.im from hz)) (Metric.ball_subset_ball (min_le_left _ _) hzb), ?_⟩
      have := ((MoT.Pf.S18_N4e.chart_plane hFW hpW).1 z hz)
      rw [this.1]
      exact hWA this.2
    -- the half-disk lies in one side
    set O : Set ℂ := QH ∩ Metric.ball (x : ℂ) r with hOdef
    have hOc : IsPreconnected ((fun z => F (pt z)) '' O) := by
      have hconv : Convex ℝ O := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
      refine hconv.isPreconnected.image _ (hFW.2.comp OnePoint.continuous_coe.continuousOn ?_)
      exact fun z hz => subset_closure ⟨z, hz.1, rfl⟩
    have hz₁ : (x : ℂ) + (r / 2 : ℝ) * Complex.I ∈ O := by
      refine ⟨show (0 : ℝ) < ((x : ℂ) + (r / 2 : ℝ) * Complex.I).im by simp; linarith, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hOs : (fun z => F (pt z)) '' O ⊆ half \ A.trace := by
      rintro _ ⟨z, hz, rfl⟩
      exact hW' z hz.1 hz.2
    obtain ⟨s, hsV⟩ := hcov _ (hW' _ hz₁.1 hz₁.2).1 (hW' _ hz₁.1 hz₁.2).2
    have hin : ∀ z ∈ QH, z ∈ Metric.ball (x : ℂ) r → F (pt z) ∈ V s := fun z hz hzb =>
      side_absorbs (hs s) hOc hOs (mem_image_of_mem _ hz₁) hsV (mem_image_of_mem _ ⟨hz, hzb⟩)
    have hedge : ∀ y ∈ Ioo (x - r) (x + r), F (realPt y) ∈ half ∧ F (realPt y) ∉ V s := by
      intro y hy
      refine ⟨?_, fun h => ?_⟩
      · rw [hF.value y (hIJ hy)]; exact (hopen_trace _ (hF.maps (hIJ hy))).1
      · exact disjoint_left.1 (hs s).off h (by
          rw [hF.value y (hIJ hy)]; exact (hopen_trace _ (hF.maps (hIJ hy))).2)
    obtain ⟨g, hgc, hgm, hgF, ψ, hψd, hψi, hψm, hψF, hψt⟩ := transition (hs s) hFW hpW hr hin hedge
    set I : Set ℝ := Ioo (x - r) (x + r) with hI
    have hxI : x ∈ I := ⟨by linarith, by linarith⟩
    set J₀ : Set ℝ := g '' I with hJ₀
    set ginv : ℝ → ℝ := Function.invFunOn g I with hginv
    set u₀ : ℝ → ℝ := u ∘ ginv with hu₀
    have hleft : ∀ y ∈ I, ginv (g y) = y := fun y hy => hgm.injOn.leftInvOn_invFunOn hy
    have he : EqOn u (u₀ ∘ g) I := fun y hy => by
      simp only [hu₀, Function.comp_apply, hleft y hy]
    have hJo : IsOpen J₀ ∧ J₀.OrdConnected := by
      refine ⟨?_, ((isPreconnected_Ioo.image g hgc).ordConnected)⟩
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hay⟩ := exists_between hy.1
      obtain ⟨b, hyb, hb⟩ := exists_between hy.2
      have haI : a ∈ I := ⟨ha, hay.trans hy.2⟩
      have hbI : b ∈ I := ⟨hy.1.trans hyb, hb⟩
      refine mem_of_superset (Ioo_mem_nhds (hgm haI hy hay) (hgm hy hbI hyb)) ?_
      have hsub : Icc a b ⊆ I := fun t ht => ⟨haI.1.trans_le ht.1, ht.2.trans_lt hbI.2⟩
      intro t ht
      obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc (hay.trans hyb).le (hgc.mono hsub) (Ioo_subset_Icc_self ht)
      exact mem_image_of_mem g (hsub hc)
    have hgic : ContinuousOn ginv J₀ := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := ht
      refine ContinuousAt.continuousWithinAt ?_
      have hmono : StrictMonoOn ginv J₀ := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        rw [hleft a ha, hleft b hb]
        exact (hgm.lt_iff_lt ha hb).1 hab
      refine hmono.continuousAt_of_image_mem_nhds (hJo.1.mem_nhds (mem_image_of_mem g hy)) ?_
      rw [hleft y hy]
      refine mem_of_superset (isOpen_Ioo.mem_nhds hy) fun a ha => ⟨g a, mem_image_of_mem g ha, hleft a ha⟩
    have hmaps : MapsTo ginv J₀ I := by
      rintro _ ⟨y, hy, rfl⟩
      rwa [hleft y hy]
    have hchart : HalfChart A i (f s) J₀ u₀ := by
      refine ⟨⟨V s, (hs s).comp, (hs s).ext⟩, hJo.1, hJo.2, ?_, ?_, ?_, ?_⟩
      · exact (hF.cont.mono hIJ).comp hgic hmaps
      · refine select_comp (i := i) (u := u) (g := g) (I := I) ?_ hgm he (mapsTo_image g I) hJ₀
        have h := hF.mono
        cases i
        · rw [sel_l] at h ⊢; exact h.mono hIJ
        · rw [sel_r] at h ⊢; exact h.mono hIJ
      · exact fun t ht => hF.maps (hIJ (hmaps ht))
      · rintro _ ⟨y, hy, rfl⟩
        rw [← hgF y hy, hF.value y (hIJ hy), he hy]
        rfl
    have hVp : points (halfBallW x r) = O := by
      rw [hOdef, inter_comm]
      rfl
    have hHp : points hWin = QH := rfl
    refine ⟨f s, J₀, u₀, hchart, halfBallW x r, ψ, I, g, hxI, hIJ, ?_, ?_, hgc, hgm, he, ?_⟩
    · rw [hVp]; exact inter_subset_left
    · refine ⟨⟨by rw [hVp]; exact hψd, by rw [hVp]; exact hψi, by rw [hVp, hHp]; exact hψm⟩,
        ⟨isOpen_Ioo, fun y hy => ?_⟩, fun y hy => ⟨mem_image_of_mem g hy, by rw [hVp]; exact hψt y hy⟩⟩
      have h3 : 0 < min (y - (x - r)) (x + r - y) := lt_min (by linarith [hy.1]) (by linarith [hy.2])
      refine ⟨min (y - (x - r)) (x + r - y), h3, ?_⟩
      have hb : Metric.ball (y : ℂ) (min (y - (x - r)) (x + r - y)) ⊆ Metric.ball (x : ℂ) r := by
        refine Metric.ball_subset_ball' ?_
        rw [Complex.dist_of_im_eq (by simp), Real.dist_eq]
        simp only [Complex.ofReal_re]
        rcases le_total y x with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith [min_le_left (y - (x - r)) (x + r - y)]
        · rw [abs_of_nonneg (by linarith)]; linarith [min_le_right (y - (x - r)) (x + r - y)]
      rw [hVp]
      ext z
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hb h.1⟩, h.1⟩⟩
    · intro z hz
      rw [hVp] at hz
      show value (F (pt z)) = value (f s (pt (ψ z)))
      rw [hψF z hz]
  · intro i t ht
    obtain ⟨F₀, J₀, u₀, hC, y, hy, rfl⟩ := ht
    obtain ⟨U, hU, hF₀⟩ := hC.comp
    have htI : u₀ y ∈ Ioo (0 : ℝ) 1 := hC.maps hy
    have hp := hopen_trace _ htI
    -- `U` is one of the two sides, and `F₀` is its chart after a real Moebius map
    obtain ⟨z₁, hz₁, hUz⟩ := hU
    have hz₁U : z₁ ∈ U := hUz ▸ mem_connectedComponentIn hz₁
    obtain ⟨s, hsV⟩ := hcov z₁ hz₁.1 hz₁.2
    have hUV : U = V s := by
      obtain ⟨z₂, -, hVz⟩ := (hs s).comp
      rw [hVz] at hsV ⊢
      rw [hUz, connectedComponentIn_eq hsV]
    rw [hUV] at hF₀
    obtain ⟨a, b, c, e, hdet, hab⟩ := MoT.Pf.S18_N4e.two_charts hF₀ (hs s).ext (hpV s)
    have hce : c * y + e ≠ 0 := by
      intro h0
      -- the pole of the Moebius map goes to `∞`
      have h1 : F₀ (realPt y) = pole := by
        have hc0 : c ≠ 0 := by
          rintro rfl
          have : e = 0 := by linarith
          subst this
          simp at hdet
        have hnum : a * y + b ≠ 0 := by
          intro h
          have : c * (a * y + b) - a * (c * y + e) = -(a * e - b * c) := by ring
          rw [h, h0] at this
          linarith
        set l : Filter ℂ := 𝓝[QH] (y : ℂ) with hl
        haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
          rw [show QH = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; simp)
        have hptcl : Tendsto pt l (𝓝[closure half] (realPt y)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
          exact eventually_mem_nhdsWithin.mono fun w hw => subset_closure ⟨w, hw, rfl⟩
        have h2 : Tendsto (fun w => F₀ (pt w)) l (𝓝 (F₀ (realPt y))) := (hF₀.2 _ (realPt_mem y)).tendsto.comp hptcl
        have h3 : Tendsto (fun w : ℂ => pt (realMobius a b c e w)) l (𝓝 pole) := by
          refine OnePoint.tendsto_coe_infty.comp ?_
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have hn : Tendsto (fun w : ℂ => ‖(a : ℂ) * w + b‖) l (𝓝 ‖(a : ℂ) * y + b‖) :=
            ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds)
          have hd : Tendsto (fun w : ℂ => ‖(c : ℂ) * w + e‖) l (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have hzero : ‖(c : ℂ) * y + e‖ = 0 := by
                rw [norm_eq_zero]; exact_mod_cast h0
              rw [← hzero]
              exact ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds)
            · refine eventually_mem_nhdsWithin.mono fun w hw => norm_pos_iff.2 fun h => ?_
              have h4 := congrArg Complex.im h
              simp at h4
              rcases h4 with h4 | h4
              · exact hc0 h4
              · exact (show (0 : ℝ) < w.im from hw).ne' h4
          have hpos : 0 < ‖(a : ℂ) * y + b‖ := norm_pos_iff.2 (by exact_mod_cast hnum)
          refine (hn.pos_mul_atTop hpos hd.inv_tendsto_nhdsGT_zero).congr fun w => ?_
          rw [realMobius, norm_div, div_eq_mul_inv]
          rfl
        have hmob : ∀ w ∈ QH, pt (realMobius a b c e w) ∈ closure half := by
          intro w hw
          refine subset_closure ⟨_, ?_, rfl⟩
          have hden : (c : ℂ) * w + e ≠ 0 := by
            intro h
            have h4 := congrArg Complex.im h
            simp at h4
            rcases h4 with h4 | h4
            · exact hc0 h4
            · exact (show (0 : ℝ) < w.im from hw).ne' h4
          show 0 < (realMobius a b c e w).im
          have him : (realMobius a b c e w).im = (a * e - b * c) * w.im / Complex.normSq ((c : ℂ) * w + e) := by
            rw [realMobius, Complex.div_im]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]
            ring
          rw [him]
          exact div_pos (mul_pos hdet hw) (Complex.normSq_pos.2 hden)
        have h5 : Tendsto (fun w : ℂ => f s (pt (realMobius a b c e w))) l (𝓝 (f s pole)) := by
          have hpc : pole ∈ closure half := IGBlueprint.Lib.N17_2Chart.pole_mem
          refine ((hs s).emb.cont pole hpc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
          exact eventually_mem_nhdsWithin.mono hmob
        have h6 : Tendsto (fun w => F₀ (pt w)) l (𝓝 (f s pole)) :=
          h5.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hab w hw).symm)
        rw [tendsto_nhds_unique h2 h6, (hs s).emb.inf]
      rw [hC.value y hy] at h1
      exact IGBlueprint.Lib.N17_2Comp.pole_not_mem_half (h1 ▸ hp.1)
    set m : ℝ → ℝ := fun t => (a * t + b) / (c * t + e) with hm
    have hbv : ∀ t : ℝ, c * t + e ≠ 0 → F₀ (realPt t) = f s (realPt (m t)) := fun t ht =>
      MoT.Pf.S18_N4e.boundary_value hF₀.2 (hs s).emb.cont hdet hab ht
    -- a chart of the whole complement, and a point of its edge over `F₀ y`
    have hsimple := hA.simple
    have hconn := IGBlueprint.Lib.N74_1Full.isConnected_compl_trace hsimple
    obtain ⟨F, hF⟩ : ∃ F, ChordChart F A.traceᶜ (pt 0) pole := by
      obtain ⟨q, hq⟩ := hconn.nonempty
      have h0A : pt 0 ∈ A.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, hA.start⟩
      have hbd : ∀ p ∈ A.trace, p ∈ closure A.traceᶜ \ A.traceᶜ := fun p hp =>
        ⟨by rw [IGBlueprint.Lib.N74_1Full.closure_compl_trace hsimple]; exact mem_univ _, fun h => h hp⟩
      exact IGBlueprint.Lib.N77_3Fin.exists_chordChart IGBlueprint.Lib.N74_1Full.isCompact_trace
        IGBlueprint.Lib.N74_1Full.isConnected_trace (IGBlueprint.Lib.N74_1Full.trace_nontrivial hsimple)
        (IGBlueprint.Lib.N77_3Fin.locConn_trace A)
        ⟨q, hq, (hconn.isPreconnected.connectedComponentIn hq).symm⟩ (hbd _ h0A) (hbd _ hpA)
        (OnePoint.coe_ne_infty 0)
    obtain ⟨hFW, -, hFpole⟩ := hF
    have hpW : pole ∉ A.traceᶜ := fun h => h hpA
    set p : Sph := F₀ (realPt y) with hpdef
    have hpt : p = A.run (u₀ y) := hC.value y hy
    have hFimg : F '' half = A.traceᶜ := hFW.1.2.2.1.image_eq
    -- the points of `F₀` near `y` are values of `F`; their preimages cluster at a point of the edge over `F₀ y`
    set l : Filter ℂ := 𝓝[QH] (y : ℂ) with hl
    haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [show QH = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; simp)
    have h2 : Tendsto (fun w => F₀ (pt w)) l (𝓝 p) := by
      refine (hF₀.2 _ (realPt_mem y)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
      exact eventually_mem_nhdsWithin.mono fun w hw => subset_closure ⟨w, hw, rfl⟩
    have hVF : ∀ w ∈ QH, F₀ (pt w) ∈ V s := fun w hw => hF₀.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
    have hpre : ∀ w : ℂ, ∃ q : Sph, w ∈ QH → q ∈ half ∧ F q = F₀ (pt w) := by
      intro w
      by_cases hw : w ∈ QH
      · have h6 : F₀ (pt w) ∈ A.traceᶜ := fun h => disjoint_left.1 (hs s).off (hVF w hw) h
        rw [← hFimg] at h6
        obtain ⟨q, hq, e'⟩ := h6
        exact ⟨q, fun _ => ⟨hq, e'⟩⟩
      · exact ⟨pole, fun h => absurd h hw⟩
    choose φ hφ using hpre
    have hφh : map φ l ≤ 𝓟 (closure half) :=
      le_principal_iff.2 (eventually_mem_nhdsWithin.mono fun w hw => subset_closure (hφ w hw).1)
    obtain ⟨q, hq, hcp⟩ := isClosed_closure.isCompact.exists_clusterPt hφh
    have hFq : F q = p := by
      haveI : (𝓝 q ⊓ map φ l).NeBot := hcp
      have h3 : Tendsto F (𝓝 q ⊓ map φ l) (𝓝 (F q)) :=
        (hFW.2 q hq).tendsto.mono_left (inf_le_inf_left _ (le_principal_iff.2
          (eventually_mem_nhdsWithin.mono fun w hw => subset_closure (hφ w hw).1 : ∀ᶠ z in map φ l, z ∈ closure half)))
      have h4 : Tendsto F (𝓝 q ⊓ map φ l) (𝓝 p) := by
        refine (tendsto_map'_iff.2 (h2.congr' ?_)).mono_left inf_le_right
        exact eventually_mem_nhdsWithin.mono fun w hw => (hφ w hw).2.symm
      exact tendsto_nhds_unique h3 h4
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, q = realPt x := by
      rcases closed_cases hq with h | rfl | h
      · have h1 : p ∈ A.traceᶜ := hFimg ▸ hFq ▸ mem_image_of_mem F h
        exact absurd (hpt ▸ hp.2) h1
      · rw [hFpole] at hFq
        exact absurd (hFq ▸ (hpt ▸ hp.1 : p ∈ half)) IGBlueprint.Lib.N17_2Comp.pole_not_mem_half
      · exact h
    have hxh : F (realPt x) ∈ half := by rw [hFq, hpt]; exact hp.1
    obtain ⟨r, hr, h1⟩ := near_half hFW hxh
    set O : Set ℂ := QH ∩ Metric.ball (x : ℂ) r with hOdef
    have hOs : (fun z => F (pt z)) '' O ⊆ half \ A.trace := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨h1 z (le_of_lt (show (0 : ℝ) < z.im from hz.1)) hz.2, ?_⟩
      have := ((MoT.Pf.S18_N4e.chart_plane hFW hpW).1 z hz.1)
      show F (pt z) ∉ A.trace
      rw [this.1]
      exact this.2
    have hOc : IsPreconnected ((fun z => F (pt z)) '' O) := by
      have hconv : Convex ℝ O := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
      refine hconv.isPreconnected.image _ (hFW.2.comp OnePoint.continuous_coe.continuousOn ?_)
      exact fun z hz => subset_closure ⟨z, hz.1, rfl⟩
    -- the half-disk at `x` meets the side `V s`
    obtain ⟨z, hzO, hzV⟩ : ∃ z ∈ O, F (pt z) ∈ V s := by
      have h3 : ∃ᶠ w in map φ l, w ∈ pt '' Metric.ball (x : ℂ) r :=
        hcp.frequently ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
          (show realPt x ∈ pt '' Metric.ball (x : ℂ) r from ⟨_, Metric.mem_ball_self hr, rfl⟩))
      obtain ⟨w, hwb, hwH⟩ := ((frequently_map.1 h3).and_eventually (eventually_mem_nhdsWithin (s := QH))).exists
      obtain ⟨z, hzb, hzw⟩ := hwb
      obtain ⟨hφ1, hφ2⟩ := hφ w hwH
      have hzH : z ∈ QH := by
        rw [← hzw] at hφ1
        obtain ⟨z', hz', e'⟩ := hφ1
        exact OnePoint.coe_injective e' ▸ hz'
      refine ⟨z, ⟨hzH, hzb⟩, ?_⟩
      rw [show (pt z : Sph) = φ w from hzw, hφ2]
      exact hVF w hwH
    have hin : ∀ z' ∈ QH, z' ∈ Metric.ball (x : ℂ) r → F (pt z') ∈ V s := fun z' hz' hzb =>
      side_absorbs (hs s) hOc hOs (mem_image_of_mem _ hzO) hzV (mem_image_of_mem _ ⟨hz', hzb⟩)
    have hedge : ∀ y' ∈ Ioo (x - r) (x + r), F (realPt y') ∈ half ∧ F (realPt y') ∉ V s := by
      intro y' hy'
      refine ⟨h1 _ (pt_bar hy').1 (pt_bar hy').2, fun h => ?_⟩
      have h2 : F (realPt y') ∈ A.traceᶜ := fun h' => disjoint_left.1 (hs s).off h h'
      rw [← hFimg] at h2
      obtain ⟨_, ⟨z', hz', rfl⟩, e'⟩ := h2
      exact boundary_not_value hFW hpW hz' e'.symm
    obtain ⟨g, hgc, hgm, hgF, -⟩ := transition (hs s) hFW hpW hr hin hedge
    have hxI : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have hgx : g x = m y := by
      refine realPt_inj ((hs s).emb.inj (realPt_mem _) (realPt_mem _) ?_)
      rw [← hgF x hxI, hFq, hpdef, hbv y hce]
    -- the inverse of the Moebius map near `m y`
    set n : ℝ → ℝ := fun q => (e * q - b) / (a - c * q) with hn
    have haq : a - c * m y ≠ 0 := by
      have : a - c * m y = (a * e - b * c) / (c * y + e) := by
        have h1 : m y * (c * y + e) = a * y + b := div_mul_cancel₀ _ hce
        rw [eq_div_iff hce]
        linear_combination (-c) * h1
      rw [this]
      exact div_ne_zero hdet.ne' hce
    have hny : n (m y) = y := by
      simp only [hn]
      rw [div_eq_iff haq]
      have h1 : m y * (c * y + e) = a * y + b := div_mul_cancel₀ _ hce
      linear_combination h1
    have hmn : ∀ q, a - c * q ≠ 0 → c * n q + e ≠ 0 ∧ m (n q) = q := by
      intro q hq
      have h2 : c * n q + e = (a * e - b * c) / (a - c * q) := by
        have h1 : n q * (a - c * q) = e * q - b := div_mul_cancel₀ _ hq
        rw [eq_div_iff hq]
        linear_combination c * h1
      have h3 : c * n q + e ≠ 0 := by rw [h2]; exact div_ne_zero hdet.ne' hq
      refine ⟨h3, ?_⟩
      have h4 : a * n q + b = q * (c * n q + e) := by
        have h1 : n q * (a - c * q) = e * q - b := div_mul_cancel₀ _ hq
        linear_combination h1
      simp only [hm]
      rw [h4, mul_div_assoc, div_self h3, mul_one]
    have hnm : ∀ q₁ q₂, 0 < (a - c * q₁) * (a - c * q₂) → q₁ < q₂ → n q₁ < n q₂ := by
      intro q₁ q₂ hpos hlt
      have h1' : a - c * q₁ ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
      have h2' : a - c * q₂ ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
      have h3 : n q₂ - n q₁ = (a * e - b * c) * (q₂ - q₁) / ((a - c * q₁) * (a - c * q₂)) := by
        have k1 : n q₁ * (a - c * q₁) = e * q₁ - b := div_mul_cancel₀ _ h1'
        have k2 : n q₂ * (a - c * q₂) = e * q₂ - b := div_mul_cancel₀ _ h2'
        rw [eq_div_iff (mul_ne_zero h1' h2')]
        linear_combination (a - c * q₁) * k2 - (a - c * q₂) * k1
      have h4 := div_pos (mul_pos hdet (sub_pos.2 hlt)) hpos
      rw [← h3] at h4
      linarith
    -- shrink the edge
    have hgc' : ContinuousAt g x := hgc.continuousAt (isOpen_Ioo.mem_nhds hxI)
    have hev1 : ∀ᶠ y' in 𝓝 x, 0 < (a - c * g y') * (a - c * m y) := by
      have h2 : ContinuousAt (fun y' => (a - c * g y') * (a - c * m y)) x :=
        (continuousAt_const.sub (continuousAt_const.mul hgc')).mul continuousAt_const
      refine h2.eventually (lt_mem_nhds ?_)
      show 0 < (a - c * g x) * (a - c * m y)
      rw [hgx]
      exact mul_self_pos.2 haq
    have hev2 : ∀ᶠ y' in 𝓝 x, n (g y') ∈ J₀ := by
      have h2 : ContinuousAt (fun y' => n (g y')) x := by
        refine ((continuousAt_const.mul hgc').sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul hgc')) ?_
        show a - c * g x ≠ 0
        rw [hgx]; exact haq
      refine h2.eventually (hC.isOpen.mem_nhds ?_)
      show n (g x) ∈ J₀
      rw [hgx, hny]; exact hy
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1
      (hev1.and (hev2.and (show ∀ᶠ y' in 𝓝 x, y' ∈ Ioo (x - r) (x + r) from isOpen_Ioo.mem_nhds hxI)))
    set J : Set ℝ := Metric.ball x ρ with hJ
    have hsign : ∀ y' ∈ J, a - c * g y' ≠ 0 := fun y' hy' h => by
      have := (hρs y' hy').1
      rw [h, zero_mul] at this
      exact lt_irrefl _ this
    have hsame : ∀ y₁ ∈ J, ∀ y₂ ∈ J, 0 < (a - c * g y₁) * (a - c * g y₂) := by
      intro y₁ hy₁ y₂ hy₂
      have h1' := (hρs y₁ hy₁).1
      have h2' := (hρs y₂ hy₂).1
      have h3 := mul_pos h1' h2'
      have h4 : 0 < (a - c * m y) * (a - c * m y) := mul_self_pos.2 haq
      refine pos_of_mul_pos_left (b := (a - c * m y) * (a - c * m y)) ?_ h4.le
      linear_combination (norm := (ring_nf; exact le_rfl)) h3
    have hGm : StrictMonoOn (fun y' => n (g y')) J := by
      intro y₁ hy₁ y₂ hy₂ hlt
      exact hnm _ _ (hsame y₁ hy₁ y₂ hy₂) (hgm (hρs y₁ hy₁).2.2 (hρs y₂ hy₂).2.2 hlt)
    have hGc : ContinuousOn (fun y' => n (g y')) J := by
      have h2 : ContinuousOn g J := hgc.mono fun y' hy' => (hρs y' hy').2.2
      exact ((continuousOn_const.mul h2).sub continuousOn_const).div
        (continuousOn_const.sub (continuousOn_const.mul h2)) hsign
    have hxJ : x ∈ J := Metric.mem_ball_self hρ
    refine ⟨F, J, fun y' => u₀ (n (g y')), ?_, x, hxJ, ?_⟩
    · refine ⟨⟨A.traceᶜ, ?_, hFW⟩, Metric.isOpen_ball, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hconn.nonempty
        exact ⟨q, hq, (hconn.isPreconnected.connectedComponentIn hq).symm⟩
      · rw [hJ, Real.ball_eq_Ioo]; exact ordConnected_Ioo
      · exact hC.cont.comp hGc fun y' hy' => (hρs y' hy').2.1
      · have hmaps : MapsTo (fun y' => n (g y')) J J₀ := fun y' hy' => (hρs y' hy').2.1
        have h := hC.mono
        cases i
        · rw [sel_l] at h ⊢
          exact fun y₁ h₁ y₂ h₂ hlt => h (hmaps h₁) (hmaps h₂) (hGm h₁ h₂ hlt)
        · rw [sel_r] at h ⊢
          exact fun y₁ h₁ y₂ h₂ hlt => h (hmaps h₁) (hmaps h₂) (hGm h₁ h₂ hlt)
      · exact fun y' hy' => hC.maps (hρs y' hy').2.1
      · intro y' hy'
        obtain ⟨-, h2, h3⟩ := hρs y' hy'
        obtain ⟨h4, h5⟩ := hmn (g y') (hsign y' hy')
        show F (realPt y') = A.run (u₀ (n (g y')))
        rw [← hC.value _ h2, hbv _ h4, h5]
        exact hgF y' h3
    · show u₀ (n (g x)) = u₀ y
      rw [hgx, hny]

end MoT.N23.Piece
