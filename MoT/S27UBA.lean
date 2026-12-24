import MoT.SkBDef
import MoT.Sk26Def
import MoT.Pf.S19_N19_Ub
import MoT.S34J1G

/-!
# 27.U2, part A: a bead inside a gap is read from the timed disk of the gap

`Read` collects what is known of a bead `E` of the past at the time `r` which lies in the component of a gap `(a,b)` with timed disk `q`.
`Read.chart`: the chart of the bead factors through the chart of the gap. `Read.unique`: two samples with the same gap, the same timed
disk and the same `r`, whose beads contain the curve at a common time, have the same traversal interval and the same bead as a surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical unitInterval
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26

variable {D : Set ℂ} {f : SphereMap}

/-- A chart of a plane domain is open on the half-plane. -/
theorem isOpen_img (hf : Extended f half (pt '' D)) {O : Region} (hO : IsOpen O) (h : O ⊆ half) : IsOpen (f '' O) := by
  obtain ⟨k, l⟩ := S34J1.chart_local hf
  have h0 : ∀ z, pt z ∈ O → z ∈ IGBlueprint.H := fun z hz => by
    obtain ⟨w, hw, e⟩ := h hz
    exact OnePoint.coe_injective e ▸ hw
  have e : f '' O = pt '' (localCoord f '' (pt ⁻¹' O)) := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h hp
      exact ⟨_, ⟨z, hp, rfl⟩, (l z hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, hz, l z (h0 z hz)⟩
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf (hO.preimage OnePoint.continuous_coe)
    (k.1.mono h0) (k.2.injOn.mono h0))

/-- A connected part of the domain has a connected preimage. -/
theorem pre_conn (hf : Extended f half (pt '' D)) {T : Region} (hT : IsPreconnected T) (hTD : T ⊆ pt '' D) :
    IsPreconnected (half ∩ f ⁻¹' T) := by
  have hb : BijOn f half (pt '' D) := hf.1.2.2.1
  have h := hT.preimage_of_isOpenMap (f := fun p : half => f p)
    (fun p q e => Subtype.ext (hb.injOn p.2 q.2 e)) (fun U hU => by
      have e : (fun p : half => f p) '' U = f '' (Subtype.val '' U) := by rw [image_image]
      rw [e]
      exact isOpen_img hf (N17_2Far.isOpen_half.isOpenMap_subtype_val _ hU) (Subtype.coe_image_subset _ _))
    (fun y hy => by
      obtain ⟨p, hp, e⟩ := hb.surjOn (hTD hy)
      exact ⟨⟨p, hp⟩, e⟩)
  have e : half ∩ f ⁻¹' T = Subtype.val '' ((fun p : half => f p) ⁻¹' T) := by
    rw [show (fun p : half => f p) ⁻¹' T = Subtype.val ⁻¹' (f ⁻¹' T) from rfl, Subtype.image_preimage_coe]
  rw [e]
  exact h.image _ continuous_subtype_val.continuousOn

/-- A component of the cut domain is, in the chart, a component of the cut half-plane. -/
theorem comp_pull (hf : Extended f half (pt '' D)) {K K' : Set Sph} {E : Region} (hE : IsComp (pt '' D \ K) E)
    (hK : ∀ p ∈ half, p ∈ K' ↔ f p ∈ K) {p : Sph} (hp : p ∈ half) (hpE : f p ∈ E) :
    half ∩ f ⁻¹' E = connectedComponentIn (half \ K') p := by
  obtain ⟨e, he, rfl⟩ := hE
  have hs := connectedComponentIn_subset (pt '' D \ K) e
  have hb : BijOn f half (pt '' D) := hf.1.2.2.1
  refine Subset.antisymm ?_ ?_
  · refine (pre_conn hf isPreconnected_connectedComponentIn (hs.trans sdiff_subset)).subset_connectedComponentIn ⟨hp, hpE⟩ ?_
    exact fun w hw => ⟨hw.1, fun h => (hs hw.2).2 ((hK w hw.1).1 h)⟩
  · have h1 := connectedComponentIn_subset (half \ K') p
    have hpK : p ∈ half \ K' := ⟨hp, fun h => (hs hpE).2 ((hK p hp).1 h)⟩
    have h2 : f '' connectedComponentIn (half \ K') p ⊆ connectedComponentIn (pt '' D \ K) (f p) := by
      refine (isPreconnected_connectedComponentIn.image _ (hf.2.mono fun w hw => subset_closure (h1 hw).1)).subset_connectedComponentIn
        ⟨p, mem_connectedComponentIn hpK, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hb.mapsTo (h1 hw).1, fun h => (h1 hw).2 ((hK w (h1 hw).1).2 h)⟩
    rw [connectedComponentIn_eq hpE]
    exact fun w hw => ⟨(h1 hw).1, h2 ⟨w, hw, rfl⟩⟩

/-- A bead `E` of the past at the time `r` in the component of the interval `(a,b)` with timed disk `q`: the component without the curve on
`[r,b]` has `E` as a component; the traversal is after `a`; `p, F, B` are the surface of the bead, its chart and its timed curve. -/
structure Read (γ : ℝ) (h : PlaneField) (c : Contour) (a b r : ℝ) (q : TDisk) (E : Region) (p : Dec hWin 1) (F : SphereMap)
    (B : ℝ → Sph) : Prop where
  timed : IsTimedDisk γ h c a b q
  ar : a < r
  rb : r < b
  comp : IsComp (onSphere (win (c.interval a b)) \ (fun u => pt (c.η u)) '' Icc r b) E
  times : beadTimes c r .left E ⊆ Icc 0 (r - a)
  lift : BeadLift γ h c r .left E p F B
  thin : ∃ o d, o < d ∧ beadTimes c r .left E = Icc o d
  opening : ∀ u ∈ beadTimes c r .left E, IsLeast (beadTimes c r .left E) u → B u = pt 0
  closing : ∀ u ∈ beadTimes c r .left E, IsGreatest (beadTimes c r .left E) u → B u = pole
  untimed : ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ τ '' Ioo 0 1 = interior (beadTimes c r .left E) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, (p.2 0).run s = B (τ s)

/-- The part of the half-plane cut out by the timed curve of `q` on `[r - a, b - a]` which has the point of time `w`. -/
def cell (q : TDisk) (a b r : ℝ) (w : ℝ≥0) : Set Sph :=
  connectedComponentIn (half \ q.2 '' {u : ℝ≥0 | r - a ≤ u ∧ (u : ℝ) ≤ b - a}) (q.2 w)

variable {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {a b r : ℝ} {q : TDisk} {E E' : Region} {p p' : Dec hWin 1} {F F' : SphereMap}
  {B B' : ℝ → Sph}

theorem Read.sub (R : Read γ h c a b r q E p F B) : E ⊆ pt '' points (win (c.interval a b)) := by
  obtain ⟨e, -, he⟩ := R.comp
  exact he ▸ (connectedComponentIn_subset _ _).trans sdiff_subset

theorem pole_not_pt (D : Set ℂ) : pole ∉ pt '' D := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

/-- **The bead in the chart of the gap.** With a time `w` at which the curve is in the bead: the curve is in the bead at the outward time `u`
if and only if the timed disk is in `cell`; and the chart of the bead is a chart `φ` of `cell` in the half-plane followed by the chart of the gap. -/
theorem Read.chart (R : Read γ h c a b r q E p F B) {w : ℝ≥0} (hw : (w : ℝ) ≤ b - a) (hwE : pt (c.η (a + w)) ∈ E) :
    (∀ u ∈ Icc 0 (r - a), outPath c r .left u ∈ E ↔ q.2 (r - u - a).toNNReal ∈ cell q a b r w) ∧
    ∃ φ : ℂ → ℂ, IsConformalBijection φ QuantumZipper.H (pt ⁻¹' cell q a b r w) ∧ (∀ z ∈ QuantumZipper.H, φ z ∈ QuantumZipper.H) ∧
      p.1 = chg γ hWin φ q.1 ∧
      ∀ u ∈ beadTimes c r .left E, outPath c r .left u ∈ E → ∃ z ∈ QuantumZipper.H, B u = pt z ∧ pt (φ z) = q.2 (r - u - a).toNNReal := by
  obtain ⟨G, hG, hqf, hc⟩ := R.timed.chart
  set U : Set ℂ := points (win (c.interval a b)) with hU
  have hG1 : Extended G half (pt '' U) := hG
  have hcl : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ closure half := fun u hu => R.timed.onto ▸ mem_image_of_mem _ hu
  have hin : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → G (q.2 u) ∈ pt '' U → q.2 u ∈ half := fun u hu h1 => by
    by_contra hn
    exact Pf.S19_N19_U.chart_outside hG1 (pole_not_pt U) (hcl u hu) hn h1
  have hwG : G (q.2 w) ∈ E := by rw [hc w hw]; exact hwE
  have hwh := hin w hw (R.sub hwG)
  have hcell : half ∩ G ⁻¹' E = cell q a b r w := by
    refine comp_pull hG1 R.comp (fun x hx => ?_) hwh hwG
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨a + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, (hc u hu.2).symm⟩
    · rintro ⟨t, ht, e⟩
      have h1 : ((t - a).toNNReal : ℝ) = t - a := Real.coe_toNNReal _ (by linarith [ht.1, R.ar])
      have h2 : ((t - a).toNNReal : ℝ) ≤ b - a := by rw [h1]; linarith [ht.2]
      have h3 : G (q.2 (t - a).toNNReal) = G x := by
        rw [hc _ h2, h1, ← e]
        simp
      have h4 := hin _ h2 (h3 ▸ hG1.1.2.2.1.mapsTo hx)
      exact ⟨_, ⟨by rw [h1]; linarith [ht.1], h2⟩, hG1.1.2.2.1.injOn h4 hx h3⟩
  have hout : ∀ u ∈ Icc 0 (r - a), outPath c r .left u = G (q.2 (r - u - a).toNNReal) := fun u hu => by
    have h1 : ((r - u - a).toNNReal : ℝ) = r - u - a := Real.coe_toNNReal _ (by linarith [hu.2])
    rw [hc _ (by rw [h1]; linarith [hu.1, R.rb]), h1]
    show pt (c.η (r + -1 * u)) = _
    congr 2; ring
  have hle : ∀ u ∈ Icc 0 (r - a), ((r - u - a).toNNReal : ℝ) ≤ b - a := fun u hu => by
    rw [Real.coe_toNNReal _ (by linarith [hu.2])]; linarith [hu.1, R.rb]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [hout u hu, ← hcell]
    exact ⟨fun h1 => ⟨hin _ (hle u hu) (R.sub h1), h1⟩, fun h1 => h1.2⟩
  obtain ⟨x, y, hF⟩ := R.lift.chart
  have hE0 : pt '' (pt ⁻¹' E) = E := by
    refine image_preimage_eq_of_subset fun e he => ?_
    obtain ⟨z, -, rfl⟩ := R.sub he
    exact mem_range_self z
  have hF1 : Extended F half (pt '' (pt ⁻¹' E)) := by rw [hE0]; exact hF.1
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  obtain ⟨k', l'⟩ := S34J1.chart_local hF1
  have hEU : pt ⁻¹' E ⊆ U := fun z hz => by
    obtain ⟨w, hw, e⟩ := R.sub hz
    exact OnePoint.coe_injective e ▸ hw
  set g := localCoord G with hg
  set i := Function.invFunOn g QuantumZipper.H with hi
  have hib : IsConformalBijection i U QuantumZipper.H := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H k
  have hgi : ∀ z ∈ U, g (i z) = z := fun z hz => Function.invFunOn_eq (k.2.surjOn hz)
  have hfU : MapsTo (localCoord F) QuantumZipper.H U := fun z hz => hEU (k'.2.mapsTo hz)
  have hGφ : ∀ z ∈ QuantumZipper.H, G (pt (i (localCoord F z))) = F (pt z) := fun z hz => by
    rw [l _ (hib.2.mapsTo (hfU hz)), l' z hz]
    exact congrArg pt (hgi _ (hfU hz))
  have hφH : ∀ z ∈ QuantumZipper.H, i (localCoord F z) ∈ QuantumZipper.H := fun z hz => hib.2.mapsTo (hfU hz)
  refine ⟨i ∘ localCoord F, ⟨hib.1.comp k'.1 hfU, ?_, ?_, ?_⟩, hφH, ?_, ?_⟩
  · intro z hz
    show pt (i (localCoord F z)) ∈ cell q a b r w
    rw [← hcell]
    refine ⟨mem_image_of_mem pt (hφH z hz), ?_⟩
    show G _ ∈ E
    rw [hGφ z hz]
    exact hF.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  · intro z hz z' hz' e
    exact k'.2.injOn hz hz' (hib.2.injOn (hfU hz) (hfU hz') e)
  · intro ζ hζ
    have h1 : pt ζ ∈ half ∩ G ⁻¹' E := by rw [hcell]; exact hζ
    obtain ⟨⟨ζ', hζ', e⟩, h2⟩ := h1
    obtain rfl : ζ' = ζ := OnePoint.coe_injective e
    obtain ⟨z, hz, hze⟩ := k'.2.surjOn (show g ζ' ∈ pt ⁻¹' E by
      show pt (g ζ') ∈ E
      rw [← l ζ' hζ']; exact h2)
    refine ⟨z, hz, ?_⟩
    show i (localCoord F z) = ζ'
    rw [hze]
    exact k.2.injOn.leftInvOn_invFunOn hζ'
  · have hφc : Conf (i ∘ localCoord F) hWin hWin := ⟨hib.1.comp k'.1 hfU, fun z hz z' hz' e =>
      k'.2.injOn hz hz' (hib.2.injOn (hfU hz) (hfU hz') e), hφH⟩
    have hgc : Conf g hWin ⊤ := ⟨k.1, k.2.injOn, fun _ _ => trivial⟩
    rw [R.lift.field, hqf, chg_comp γ hgc hφc]
    have he : EqOn (localCoord F) (g ∘ (i ∘ localCoord F)) (points hWin) := fun z hz => (hgi _ (hfU hz)).symm
    have hd := he.deriv hWin.isOpen
    exact N21_2Fin.pullAdd_congr_window h he fun z hz => by simp only [corr, hd hz]
  · intro u hu huE
    obtain ⟨h1, h2⟩ := R.lift.maps u hu
    have h3 : B u ∈ half := by
      by_contra hn
      exact Pf.S19_N19_U.chart_outside hF1 (pole_not_pt _) h1 hn (by rw [hE0, h2]; exact huE)
    obtain ⟨z, hz, e⟩ := h3
    refine ⟨z, hz, e.symm, ?_⟩
    have hu' := R.times hu
    have h4 : G (pt (i (localCoord F z))) = G (q.2 (r - u - a).toNNReal) := by
      rw [hGφ z hz, ← hout u hu', ← h2, e]
    refine hG1.1.2.2.1.injOn (mem_image_of_mem pt (hφH z hz)) (hin _ (hle u hu') (R.sub ?_)) h4
    rw [← hout u hu']; exact huE

end MoT.S27UB
