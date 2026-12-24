import MoT.ForBase
import MoT.LevRegen
import MoT.LevCone
import MoT.Anc3Def
import MoT.Anc13Def
import MoT.SfcTree
import MoT.Pf.S24_N10
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N26_1FinPlate
import QuantumZipper.Proofs.LQG.VagueUniqueOn
import QuantumZipper.Proofs.LQG.LocalRule
import InteractingSLE.Spec.Sec7.FlowReflect

/-!
# Node 26.rdisk: rooted disk with timed filling, reflection, clockwise length, gap excursion

Words 7 to 10, 12 and 14 of the reading of Sections 25 and 26.

* `TimedDisk`: a field on `ℍ`, a curve in the sphere and a duration. A standard Borel space, without any quotient.
  `IsFilledDisk`: the curve runs for the duration from the root `pole` to the root and covers the closed half-plane.
  A node which wants a surface of `Srf 1` takes the domain `hWin`, this field and the mark at `∞`.
* **The centred chart is the median chart of node 24.N10** (half of the area in `{Re < 0}`, half in `{Im < 1}`, root at `∞`), in
  place of "area centre 0, root 1" of word 10. `recentre` moves a disk into it; the field stays the same surface (`SameRooted`).
  That the result is centred uses the rule of the area `MoT.Anc.AreaRule` and `IsHalfArea` of the area; that the disk of
  `diskAt` satisfies both almost surely is not proved here.
* `reflect`: the mirror `z ↦ -z̄` (field `MoT.Anc.flip`, curve composed with the mirror). It is proved here that the mirror carries
  quantum area and boundary length to their images, for every field, so that the centred chart is kept and the boundary is run the
  other way round.
* `cwLen`, `cwPt`: clockwise length from the root (`bdryPt` of `ForBase` is counterclockwise).
* `gapExc`: `(e, ζ)`; `Jumps`, `jumpSize`, `rLevel`, `tauLevel`. The colours are `Side` with `MoT.Sfc.coord`; the gaps are
  `MoT.Lev.IsGap`, the excursion path is `MoT.Lev.piece`.
* `diskAt γ 2 l` with its uniform root is in `SrfLaws` and `ForBase` (`diskAt`, `rootedAt`): no new word.

No law on a product space over all times occurs: the curve is in `C(ℝ≥0, Sph)`, the excursion in `C(ℝ≥0, ℝ × ℝ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open MoT.For MoT.Pf.S24_N10
open scoped NNReal ENNReal ContDiff

namespace MoT.Sec26Disk

/-! ## The space -/

/-- A rooted disk with timed filling: field, filling curve, duration. -/
abbrev TimedDisk : Type := HField × C(ℝ≥0, Sph) × ℝ≥0

theorem standardBorel_fill : StandardBorelSpace C(ℝ≥0, Sph) := by
  letI := IGBlueprint.Lib.CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have h1 : SecondCountableTopology C(ℝ≥0, Sph) := inferInstance
  letI := UniformSpace.metricSpace C(ℝ≥0, Sph)
  have h2 : IsCompletelyMetrizableSpace C(ℝ≥0, Sph) := MetricSpace.toIsCompletelyMetrizableSpace
  haveI : PolishSpace C(ℝ≥0, Sph) := { }
  infer_instance

theorem standardBorel_timedDisk : StandardBorelSpace TimedDisk := by
  haveI := standardBorel_fill
  infer_instance

/-- The curve fills the closed disk in the time `ζ > 0`, from the root to the root. -/
structure IsFilledDisk (D : TimedDisk) : Prop where
  dur_pos : 0 < D.2.2
  range : D.2.1 '' Icc 0 D.2.2 = closure half
  start : D.2.1 0 = pole
  stop : D.2.1 D.2.2 = pole
  after : ∀ t, D.2.2 ≤ t → D.2.1 t = pole

/-- The centred chart: the area is that of a disk, and it is balanced. -/
def Centred (γ : ℝ) (D : TimedDisk) : Prop := IsHalfArea (qArea γ D.1) ∧ IsBalanced (qArea γ D.1)

/-! ## Maps of the plane, on curves -/

/-- The curve moved by a homeomorphism of the plane, the point at infinity fixed. -/
def moveFill (e : ℂ ≃ₜ ℂ) (c : C(ℝ≥0, Sph)) : C(ℝ≥0, Sph) :=
  (e.onePointCongr : C(Sph, Sph)).comp c

theorem moveFill_pole (e : ℂ ≃ₜ ℂ) {c : C(ℝ≥0, Sph)} {t : ℝ≥0} (h : c t = pole) : moveFill e c t = pole := by
  show e.onePointCongr (c t) = pole
  rw [h]; rfl

/-- A map of the plane which keeps `ℍ` keeps the fillings. -/
theorem isFilledDisk_move (e : ℂ ≃ₜ ℂ) (he : e '' H = H) {D : TimedDisk} (hD : IsFilledDisk D) (h' : HField) :
    IsFilledDisk (h', moveFill e D.2.1, D.2.2) := by
  refine ⟨hD.dur_pos, ?_, moveFill_pole e hD.start, moveFill_pole e hD.stop, fun t ht => moveFill_pole e (hD.after t ht)⟩
  have h1 : moveFill e D.2.1 '' Icc 0 D.2.2 = e.onePointCongr '' (D.2.1 '' Icc 0 D.2.2) := by
    rw [image_image]; rfl
  have h2 : e.onePointCongr '' half = half := by
    have : e.onePointCongr '' half = pt '' (e '' H) := by
      unfold half
      rw [image_image, image_image]; rfl
    rw [this, he]; rfl
  show moveFill e D.2.1 '' Icc 0 D.2.2 = closure half
  rw [h1, hD.range, e.onePointCongr.image_closure, h2]

/-! ## The centred chart -/

/-- `z ↦ a z + t` as a homeomorphism. -/
def chartHomeo (a t : ℝ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.2 ha)).trans (Homeomorph.addRight (t : ℂ))

theorem chartHomeo_apply (a t : ℝ) (ha : a ≠ 0) (z : ℂ) : chartHomeo a t ha z = chart a t z := rfl

theorem chart_mem_H {a t : ℝ} (ha : 0 < a) (z : ℂ) : chart a t z ∈ H ↔ z ∈ H := by
  show 0 < (chart a t z).im ↔ 0 < z.im
  rw [chart_im]
  exact mul_pos_iff_of_pos_left ha

theorem chart_inverse {a t : ℝ} (ha : a ≠ 0) (z : ℂ) : chart a t (chart a⁻¹ (-t / a) z) = z := by
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  simp only [chart]; push_cast; field_simp; ring

theorem chart_inverse' {a t : ℝ} (ha : a ≠ 0) (z : ℂ) : chart a⁻¹ (-t / a) (chart a t z) = z := by
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  simp only [chart]; push_cast; field_simp; ring

theorem chartHomeo_image_H {a t : ℝ} (ha : 0 < a) : chartHomeo a t ha.ne' '' H = H := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (chart_mem_H ha w).2 hw
  · refine ⟨chart a⁻¹ (-t / a) z, (chart_mem_H (inv_pos.2 ha) z).2 hz, ?_⟩
    exact chart_inverse ha.ne' z

/-- The disk in its centred chart: the field pulled back by the inverse of the median chart `g`, the curve pushed by `g`. A disk whose
area has no positive median height is left as it is. -/
def recentre (γ : ℝ) (D : TimedDisk) : TimedDisk :=
  if h : 0 < medIm (qArea γ D.1) then
    (chg γ hWin (affChart (medIm (qArea γ D.1)) (medRe (qArea γ D.1))) D.1,
      moveFill (chartHomeo (medIm (qArea γ D.1))⁻¹ (-(medRe (qArea γ D.1)) / medIm (qArea γ D.1))
        (inv_ne_zero h.ne')) D.2.1,
      D.2.2)
  else D

theorem sameRooted_recentre (γ : ℝ) {D : TimedDisk} (hm : IsHalfArea (qArea γ D.1)) :
    SameRooted γ D.1 (recentre γ D).1 := by
  refine ⟨_, medRe (qArea γ D.1), medIm_pos hm, ?_⟩
  rw [recentre, dite_eq_left (medIm_pos hm)]

theorem isFilledDisk_recentre (γ : ℝ) {D : TimedDisk} (hD : IsFilledDisk D) : IsFilledDisk (recentre γ D) := by
  unfold recentre
  split
  · rename_i h
    exact isFilledDisk_move _ (chartHomeo_image_H (inv_pos.2 h)) hD _
  · exact hD

/-- The area of the field in another chart, from the rule of the area. -/
theorem qArea_affChart {γ a t : ℝ} (ha : 0 < a) {h : HField} (R : MoT.Anc.AreaRule γ hWin h) (hm : IsHalfArea (qArea γ h)) :
    qArea γ (chg γ hWin (affChart a t) h) = (qArea γ h).map (chart a⁻¹ (-t / a)) := by
  have hzero : regular hWin (fun _ => (0 : ℝ)) = 0 := by
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    rw [IGBlueprint.Lib.N25_2.regular_apply ((continuous_const).locallyIntegrable.locallyIntegrableOn _)]
    simp
  have hmaps : ∀ z, affChart a t z ∈ points hWin ↔ z ∈ points hWin := fun z => chart_mem_H ha z
  have hconf : Conf (affChart a t) hWin hWin := by
    refine ⟨?_, ?_, fun z hz => (hmaps z).2 hz⟩
    · exact (Differentiable.add (by fun_prop) (by fun_prop)).differentiableOn
    · intro x _ y _ hxy
      exact (chartHomeo a t ha.ne').injective hxy
  have H := R (fun _ => 0) continuousOn_const hWin (affChart a t) hconf
  rw [hzero, add_zero] at H
  obtain ⟨hv, -, hB⟩ := H
  ext B hBm
  have hc : Measurable (chart a⁻¹ (-t / a)) := (continuous_chart_map _ _).measurable
  have hU : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have h1 : qArea γ (chg γ hWin (affChart a t) h) B
      = qArea γ (chg γ hWin (affChart a t) h) (B ∩ points hWin) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc qArea γ (chg γ hWin (affChart a t) h) B
        ≤ qArea γ (chg γ hWin (affChart a t) h) (B ∩ points hWin)
          + qArea γ (chg γ hWin (affChart a t) h) (B \ points hWin) := measure_le_inter_add_sdiff _ _ _
      _ = _ := by
        have : qArea γ (chg γ hWin (affChart a t) h) (B \ points hWin) = 0 := measure_mono_null (fun z hz => hz.2) hv.1
        rw [this, add_zero]
  have h2 : affChart a t '' (B ∩ points hWin) = chart a⁻¹ (-t / a) ⁻¹' B ∩ points hWin := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, ⟨hwB, hwU⟩, rfl⟩
      refine ⟨?_, (hmaps w).2 hwU⟩
      show chart a⁻¹ (-t / a) (chart a t w) ∈ B
      rwa [chart_inverse' ha.ne']
    · exact ⟨chart a⁻¹ (-t / a) z, ⟨hz.1, (chart_mem_H (inv_pos.2 ha) z).2 hz.2⟩, chart_inverse ha.ne' z⟩
  have h3 : qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B ∩ points hWin) = qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B) := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B)
        ≤ qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B ∩ points hWin)
          + qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B \ points hWin) := measure_le_inter_add_sdiff _ _ _
      _ = _ := by
        have : qArea γ h (chart a⁻¹ (-t / a) ⁻¹' B \ points hWin) = 0 := measure_mono_null (fun z hz => hz.2) hm.2.1
        rw [this, add_zero]
  rw [h1, hB _ inter_subset_right (hBm.inter hU), Measure.map_apply hc hBm, h2]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one]
  exact h3

/-- **`recentre` puts the disk into the centred chart.** -/
theorem centred_recentre {γ : ℝ} {D : TimedDisk} (R : MoT.Anc.AreaRule γ hWin D.1) (hm : IsHalfArea (qArea γ D.1)) :
    Centred γ (recentre γ D) := by
  have hd := medIm_pos hm
  have e1 : (recentre γ D).1 = chg γ hWin (affChart (medIm (qArea γ D.1)) (medRe (qArea γ D.1))) D.1 := by
    rw [recentre, dite_eq_left hd]
  have e2 : qArea γ (recentre γ D).1 = (qArea γ D.1).map (medianChart (qArea γ D.1)) := by
    rw [e1, qArea_affChart hd R hm]; rfl
  unfold Centred
  rw [e2]
  exact ⟨isHalfArea_map hm (inv_pos.2 hd), (existsUnique_chart _ hm).2.1⟩

/-! ## Reflection -/

/-- `z ↦ -z̄`. -/
def mirrorPlane : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

theorem mirrorPlane_apply (z : ℂ) : mirrorPlane z = -star z := rfl

/-- **The reflected disk.** The duration does not change; the sides, and clockwise and counterclockwise, are exchanged. -/
def reflect (D : TimedDisk) : TimedDisk := (MoT.Anc.flip D.1, moveFill mirrorPlane D.2.1, D.2.2)

theorem mirrorPlane_image_H : mirrorPlane '' H = H := by
  have hmem : ∀ z : ℂ, mirrorPlane z ∈ H ↔ z ∈ H := fun z => by
    show 0 < (-star z).im ↔ 0 < z.im
    simp
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (hmem w).2 hw
  · refine ⟨-star z, (hmem z).2 hz, ?_⟩
    rw [mirrorPlane_apply]; simp

theorem isFilledDisk_reflect {D : TimedDisk} (hD : IsFilledDisk D) : IsFilledDisk (reflect D) :=
  isFilledDisk_move mirrorPlane mirrorPlane_image_H hD _

open InteractingSLE.Sec7.FlowReflect in
/-- The word `flip` is the field tested against the mirrored test functions. -/
theorem flip_eq (h : HField) : MoT.Anc.flip h = h.comp reflTest := by
  have hex : ∃ k : HField, ∀ φ : Test hWin, k φ = h (asTest hWin fun z => φ (-star z)) := by
    refine ⟨h.comp reflTest, fun φ => ?_⟩
    have : asTest hWin (fun z => φ (-star z)) = reflTest φ :=
      IGBlueprint.Lib.N26_1Fin.asTest_eq (reflTest φ) fun z => rfl
    rw [this]; rfl
  refine DFunLike.ext _ _ fun φ => ?_
  have h1 : MoT.Anc.flip h φ = h (asTest hWin fun z => φ (-star z)) := Classical.epsilon_spec hex φ
  have h2 : asTest hWin (fun z => φ (-star z)) = reflTest φ :=
    IGBlueprint.Lib.N26_1Fin.asTest_eq (reflTest φ) fun z => rfl
  rw [h1, h2]; rfl

theorem radialMollifier_contDiff : ContDiff ℝ ∞ radialMollifier := by
  have e : radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) := by
    funext z
    unfold radialMollifier expNegInvGlue
    have hn := norm_nonneg z
    by_cases h : ‖z‖ < 1
    · rw [ite_eq_left h, ite_eq_right (by nlinarith)]
    · rw [ite_eq_right h, ite_eq_left (by nlinarith)]
  rw [e]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialMollifier_eq_zero {z : ℂ} (h : 1 ≤ ‖z‖) : radialMollifier z = 0 := by
  unfold radialMollifier
  exact ite_eq_right (not_lt.2 h)

/-- A bump whose support lies in the unit disk, scaled to a disk inside `ℍ`, is a test function. -/
theorem asTest_atScale {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {K : Set ℂ} (hK : IsCompact K) (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K)
    {x : ℂ} {s : ℝ} (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points hWin) (z : ℂ) :
    asTest hWin (atScale ρ x s) z = atScale ρ x s z := by
  set L : ℂ → ℂ := fun w => x + (Real.exp (-s) : ℂ) * w
  have hL : IsCompact (L '' K) := hK.image (by fun_prop)
  have hmem : ∀ w, atScale ρ x s w ≠ 0 → w ∈ L '' K := fun w hw => by
    refine ⟨(Real.exp s : ℂ) * (w - x), hsupp _ fun h0 => hw (by rw [atScale, h0, mul_zero]), ?_⟩
    have he : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    show x + (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * (w - x)) = w
    rw [← mul_assoc, he]; ring
  have hts : tsupport (atScale ρ x s) ⊆ L '' K := closure_minimal hmem hL.isClosed
  refine IGBlueprint.Lib.N4_7Inv.asTest_apply_of _ ?_ (HasCompactSupport.of_support_subset_isCompact hL hmem)
    (hts.trans ?_) z
  · have hlin : ContDiff ℝ ∞ fun w : ℂ => (Real.exp s : ℂ) * (w - x) := contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul (hρ.comp hlin)
  · rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw

theorem atScale_mirror {ρ : ℂ → ℝ} (hρ : ∀ w, ρ (-star w) = ρ w) (x : ℂ) (s : ℝ) (w : ℂ) :
    atScale ρ x s (-star w) = atScale ρ (-star x) s w := by
  unfold atScale
  rw [← hρ ((Real.exp s : ℂ) * (w - -star x))]
  congr 2
  rw [star_mul', star_sub, star_neg, star_star]
  have : star (Real.exp s : ℂ) = Real.exp s := Complex.conj_ofReal _
  rw [this]; ring

open InteractingSLE.Sec7.FlowReflect in
theorem flip_asTest_atScale {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hsym : ∀ w, ρ (-star w) = ρ w) {K : Set ℂ} (hK : IsCompact K)
    (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K) {x : ℂ} {s : ℝ} (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points hWin) (h : HField) :
    MoT.Anc.flip h (asTest hWin (atScale ρ x s)) = h (asTest hWin (atScale ρ (-star x) s)) := by
  rw [flip_eq]
  show h (reflTest (asTest hWin (atScale ρ x s))) = _
  congr 1
  refine (IGBlueprint.Lib.N26_1Fin.asTest_eq _ fun z => ?_).symm
  show asTest hWin (atScale ρ x s) (-star z) = atScale ρ (-star x) s z
  rw [asTest_atScale hρ hK hsupp hsub, atScale_mirror hsym]

theorem bulkBump_contDiff : ContDiff ℝ ∞ bulkBump :=
  (radialMollifier_contDiff.comp (contDiff_const.mul contDiff_id)).div_const _

theorem bulkBump_supp (w : ℂ) (h : bulkBump w ≠ 0) : w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_contra hw
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
  refine h ?_
  rw [bulkBump, radialMollifier_eq_zero (by rw [norm_mul]; simp; linarith), zero_div]

theorem bulkBump_mirror (w : ℂ) : bulkBump (-star w) = bulkBump w := by
  have : radialMollifier (2 * -star w) = radialMollifier (2 * w) := by
    unfold radialMollifier
    rw [norm_mul, norm_mul, norm_neg, norm_star]
  rw [bulkBump, this, bulkBump]

theorem ball_mirror (z : ℂ) (r : ℝ) :
    Metric.closedBall (-star z) r ⊆ points hWin ↔ Metric.closedBall z r ⊆ points hWin := by
  have key : ∀ z : ℂ, Metric.closedBall z r ⊆ points hWin → Metric.closedBall (-star z) r ⊆ points hWin := by
    intro z h w hw
    have hd : -star w ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall] at hw ⊢
      have : dist (-star w) z = dist w (-star z) := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_star (w - -star z), ← norm_neg (star (w - -star z))]
        congr 1
        rw [star_sub, star_neg, star_star]; ring
      rwa [this]
    have := h hd
    change 0 < (-star w).im at this
    show 0 < w.im
    simpa using this
  refine ⟨fun h => ?_, key z⟩
  simpa using key _ h

theorem areaDens_flip (γ : ℝ) (h : HField) (s : ℝ) (z : ℂ) :
    areaDens γ (MoT.Anc.flip h) s z = areaDens γ h s (-star z) := by
  unfold areaDens
  by_cases hz : Metric.closedBall z (Real.exp (-s)) ⊆ points hWin
  · rw [ite_eq_left hz, ite_eq_left ((ball_mirror z _).2 hz),
      flip_asTest_atScale bulkBump_contDiff bulkBump_mirror (isCompact_closedBall 0 1) bulkBump_supp]
    intro w hw
    refine hz ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact mul_le_of_le_one_right (Real.exp_pos _).le hw
  · rw [ite_eq_right hz, ite_eq_right (mt (ball_mirror z _).1 hz)]

theorem mirror_preserving : MeasurePreserving (fun z : ℂ => -star z) (volume.restrict (points hWin))
    (volume.restrict (points hWin)) := by
  have h1 : MeasurePreserving (fun z : ℂ => -star z) volume volume :=
    (Measure.measurePreserving_neg volume).comp Complex.conjLIE.measurePreserving
  have h2 : (fun z : ℂ => -star z) ⁻¹' points hWin = points hWin := by
    ext z
    show 0 < (-star z).im ↔ 0 < z.im
    simp
  have := h1.restrict_preimage hWin.isOpen.measurableSet (s := points hWin)
  rwa [h2] at this

/-- A density mirrored over a mirror invariant measure gives the image measure. -/
theorem withDensity_mirror {α : Type*} [MeasurableSpace α] {μ : Measure α} (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    (inv : ∀ x, e (e x) = x) (f : α → ℝ≥0∞) : μ.withDensity (fun x => f (e x)) = (μ.withDensity f).map e := by
  ext B hB
  rw [e.map_apply, withDensity_apply _ hB, withDensity_apply _ (e.measurable hB)]
  have h := he.setLIntegral_comp_preimage_emb e.measurableEmbedding f (e ⁻¹' B)
  have hBB : e ⁻¹' (e ⁻¹' B) = B := by
    ext x; simp [inv]
  rwa [hBB] at h

/-- `-z̄` as a measurable equivalence. -/
def mirrorM : ℂ ≃ᵐ ℂ := mirrorPlane.toMeasurableEquiv

theorem areaApp_flip (γ : ℝ) (h : HField) (n : ℕ) :
    areaApp γ (MoT.Anc.flip h) n = (areaApp γ h n).map mirrorM := by
  unfold areaApp
  simp only [areaDens_flip]
  exact withDensity_mirror mirrorM mirror_preserving (fun z => by show -star (-star z) = z; simp)
    fun z => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), areaDens γ h s z)

theorem flip_flip (h : HField) : MoT.Anc.flip (MoT.Anc.flip h) = h := by
  rw [flip_eq, flip_eq]
  refine DFunLike.ext _ _ fun φ => ?_
  show h (InteractingSLE.Sec7.FlowReflect.reflTest (InteractingSLE.Sec7.FlowReflect.reflTest φ)) = h φ
  rw [InteractingSLE.Sec7.FlowReflect.reflTest_reflTest]

theorem vague_flip {γ : ℝ} {h : HField} {μ : Measure ℂ} (H : QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) μ) :
    QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (MoT.Anc.flip h)) (μ.map mirrorM) := by
  have hU : ∀ z, mirrorM z ∈ points hWin ↔ z ∈ points hWin := fun z => by
    show 0 < (-star z).im ↔ 0 < z.im
    simp
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfs => ?_⟩
  · rw [mirrorM.map_apply]
    have : mirrorM ⁻¹' (points hWin)ᶜ = (points hWin)ᶜ := by
      ext z; exact not_congr (hU z)
    rw [this]; exact H.1
  · rw [mirrorM.map_apply]
    have e : mirrorM ⁻¹' K = mirrorPlane.symm '' K := (mirrorPlane.image_symm ▸ rfl)
    rw [e]
    refine H.2.1 _ (hK.image mirrorPlane.symm.continuous) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine (hU _).1 ?_
    show mirrorPlane (mirrorPlane.symm w) ∈ points hWin
    rw [mirrorPlane.apply_symm_apply]
    exact hKU hw
  · have hg : Continuous (f ∘ mirrorPlane) := hf.comp mirrorPlane.continuous
    have hgc : HasCompactSupport (f ∘ mirrorPlane) := hfc.comp_homeomorph mirrorPlane
    have hgs : tsupport (f ∘ mirrorPlane) ⊆ points hWin := fun z hz => by
      rw [tsupport_comp_eq_preimage f mirrorPlane] at hz
      exact (hU z).1 (hfs hz)
    have key := H.2.2 _ hg hgc hgs
    have e1 : (fun k => ∫ z, f z ∂(areaSeq γ (MoT.Anc.flip h) k)) = fun k => ∫ z, (f ∘ mirrorPlane) z ∂(areaSeq γ h k) := by
      funext k
      rw [areaSeq, areaApp_flip, integral_map_equiv]
      rfl
    have e2 : ∫ z, f z ∂(μ.map mirrorM) = ∫ z, (f ∘ mirrorPlane) z ∂μ := by
      rw [integral_map_equiv]; rfl
    rw [e1, e2]; exact key

theorem eq_of_vague {ν ν' : Measure ℂ} {μs : ℕ → Measure ℂ} (h1 : QuantumZipper.IsVagueLimitOn (points hWin) μs ν)
    (h2 : QuantumZipper.IsVagueLimitOn (points hWin) μs ν') : ν = ν' :=
  QuantumZipper.isVagueLimitOn_unique hWin.isOpen h1 h2

/-- **The area of the mirrored field is the mirror image of the area.** -/
theorem qArea_flip (γ : ℝ) (h : HField) : qArea γ (MoT.Anc.flip h) = (qArea γ h).map mirrorM := by
  unfold qArea
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) μ
  · have H' : ∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (MoT.Anc.flip h)) μ :=
      ⟨_, vague_flip H.choose_spec⟩
    rw [dite_eq_left H, dite_eq_left H']
    exact eq_of_vague H'.choose_spec (vague_flip H.choose_spec)
  · have H' : ¬∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ (MoT.Anc.flip h)) μ := by
      rintro ⟨μ, hμ⟩
      have := vague_flip hμ
      rw [flip_flip] at this
      exact H ⟨_, this⟩
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

/-- **The reflected disk is in the centred chart again.** -/
theorem centred_reflect {γ : ℝ} {D : TimedDisk} (hD : Centred γ D) : Centred γ (reflect D) := by
  obtain ⟨⟨hfin, hH, hpos, hre, him⟩, hb1, hb2⟩ := hD
  set m := qArea γ D.1 with hm
  have e : qArea γ (reflect D).1 = m.map mirrorM := qArea_flip γ D.1
  have app : ∀ S : Set ℂ, m.map mirrorM S = m ((fun z => -star z) ⁻¹' S) := fun S => by
    rw [mirrorM.map_apply]; rfl
  have huniv : m.map mirrorM univ = m univ := by rw [app, preimage_univ]
  unfold Centred
  rw [e]
  refine ⟨⟨⟨by rw [huniv]; exact measure_lt_top m _⟩, ?_, fun B hB hBo hBne => ?_, fun c => ?_, fun c => ?_⟩, ?_, ?_⟩
  · have : (fun z : ℂ => -star z) ⁻¹' QuantumZipper.Hᶜ = QuantumZipper.Hᶜ := by
      ext z
      show ¬ 0 < (-star z).im ↔ ¬ 0 < z.im
      simp
    rw [app, this]; exact hH
  · rw [app]
    refine hpos _ (fun z hz => ?_) (hBo.preimage mirrorPlane.continuous) ?_
    · have := hB hz
      change 0 < (-star z).im at this
      show 0 < z.im
      simpa using this
    · obtain ⟨w, hw⟩ := hBne
      exact ⟨-star w, by simpa using hw⟩
  · have : (fun z : ℂ => -star z) ⁻¹' {z | z.re = c} = {z | z.re = -c} := by
      ext z
      show (-star z).re = c ↔ z.re = -c
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      constructor <;> intro <;> linarith
    rw [app, this]; exact hre _
  · have : (fun z : ℂ => -star z) ⁻¹' {z | z.im = c} = {z | z.im = c} := by
      ext z
      show (-star z).im = c ↔ z.im = c
      simp
    rw [app, this]; exact him _
  · have h1 : (fun z : ℂ => -star z) ⁻¹' {z | z.re < 0} = {z | 0 < z.re} := by
      ext z
      show (-star z).re < 0 ↔ 0 < z.re
      simp
    rw [app, h1, huniv]
    have hc : {z : ℂ | 0 < z.re} = ({z | z.re < 0} ∪ {z | z.re = 0})ᶜ := by
      ext z
      show 0 < z.re ↔ ¬(z.re < 0 ∨ z.re = 0)
      rw [not_or, not_lt]
      exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩
    have hmeas : MeasurableSet ({z : ℂ | z.re < 0} ∪ {z | z.re = 0}) :=
      (measurableSet_lt Complex.measurable_re measurable_const).union
        (measurableSet_eq_fun Complex.measurable_re measurable_const)
    have hu : m ({z | z.re < 0} ∪ {z | z.re = 0}) = m univ / 2 := by
      refine le_antisymm ?_ (hb1 ▸ measure_mono subset_union_left)
      calc m ({z | z.re < 0} ∪ {z | z.re = 0}) ≤ m {z | z.re < 0} + m {z | z.re = 0} := measure_union_le _ _
        _ = m univ / 2 := by rw [hre 0, add_zero, hb1]
    rw [hc, measure_compl hmeas (measure_ne_top _ _), hu]
    exact ENNReal.sub_half (measure_ne_top _ _)
  · have h1 : (fun z : ℂ => -star z) ⁻¹' {z | z.im < 1} = {z | z.im < 1} := by
      ext z
      show (-star z).im < 1 ↔ z.im < 1
      simp
    rw [app, h1, huniv]; exact hb2

/-! ## The boundary in the mirror -/

theorem edgeBump_contDiff : ContDiff ℝ ∞ edgeBump :=
  (radialMollifier_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _

/-- The support of `edgeBump` lies in this compact set inside `ℍ`. -/
def edgeSupp : Set ℂ := Metric.closedBall (Complex.I / 2) (1 / 4)

theorem edgeBump_supp (w : ℂ) (h : edgeBump w ≠ 0) : w ∈ edgeSupp := by
  by_contra hw
  rw [edgeSupp, Metric.mem_closedBall, dist_eq_norm, not_le] at hw
  refine h ?_
  rw [edgeBump, radialMollifier_eq_zero (by rw [norm_mul]; simp; linarith), zero_div]

theorem edgeBump_mirror (w : ℂ) : edgeBump (-star w) = edgeBump w := by
  have hn : ‖-star w - Complex.I / 2‖ = ‖w - Complex.I / 2‖ := by
    rw [← norm_star (w - Complex.I / 2), ← norm_neg (star (w - Complex.I / 2))]
    congr 1
    have : star (Complex.I / 2) = -(Complex.I / 2) := by
      rw [Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [star_sub, this]; ring
  have : radialMollifier (4 * (-star w - Complex.I / 2)) = radialMollifier (4 * (w - Complex.I / 2)) := by
    unfold radialMollifier
    rw [norm_mul, norm_mul, hn]
  rw [edgeBump, this, edgeBump]

theorem lenDens_flip (γ : ℝ) (h : HField) (s x : ℝ) : lenDens γ (MoT.Anc.flip h) s x = lenDens γ h s (-x) := by
  unfold lenDens
  have e : (-star (x : ℂ)) = ((-x : ℝ) : ℂ) := by simp
  rw [flip_asTest_atScale edgeBump_contDiff edgeBump_mirror (isCompact_closedBall _ _) edgeBump_supp, e]
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have him : (1 : ℝ) / 4 ≤ w.im := by
    have h1 := (Complex.abs_im_le_norm (w - Complex.I / 2)).trans hw
    have h2 : (w - Complex.I / 2).im = w.im - 1 / 2 := by simp
    rw [h2, abs_le] at h1
    linarith [h1.1]
  show 0 < ((x : ℂ) + (Real.exp (-s) : ℂ) * w).im
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem lenApp_flip (γ : ℝ) (h : HField) (n : ℕ) :
    lenApp γ (MoT.Anc.flip h) n = (lenApp γ h n).map (MeasurableEquiv.neg ℝ) := by
  unfold lenApp
  simp only [lenDens_flip]
  exact withDensity_mirror (MeasurableEquiv.neg ℝ) (Measure.measurePreserving_neg volume) (fun x => neg_neg x)
    fun x => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x)

theorem vagueR_flip {γ : ℝ} {h : HField} {ν : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR univ (lenSeq γ h) ν) :
    QuantumZipper.IsVagueLimitOnR univ (lenSeq γ (MoT.Anc.flip h)) (ν.map (MeasurableEquiv.neg ℝ)) := by
  refine ⟨by simp, fun K hK _ => ?_, fun f hf hfc _ => ?_⟩
  · rw [(MeasurableEquiv.neg ℝ).map_apply]
    have e : (MeasurableEquiv.neg ℝ) ⁻¹' K = (Homeomorph.neg ℝ) '' K := by
      show Neg.neg ⁻¹' K = Neg.neg '' K
      rw [image_neg_eq_neg]; rfl
    rw [e]
    exact H.2.1 _ (hK.image (Homeomorph.neg ℝ).continuous) (subset_univ _)
  · have key := H.2.2 (f ∘ Homeomorph.neg ℝ) (hf.comp (Homeomorph.neg ℝ).continuous)
      (hfc.comp_homeomorph (Homeomorph.neg ℝ)) (subset_univ _)
    have e1 : (fun k => ∫ x, f x ∂(lenSeq γ (MoT.Anc.flip h) k))
        = fun k => ∫ x, (f ∘ Homeomorph.neg ℝ) x ∂(lenSeq γ h k) := by
      funext k
      rw [lenSeq, lenApp_flip, integral_map_equiv]
      rfl
    have e2 : ∫ x, f x ∂(ν.map (MeasurableEquiv.neg ℝ)) = ∫ x, (f ∘ Homeomorph.neg ℝ) x ∂ν := by
      rw [integral_map_equiv]; rfl
    rw [e1, e2]; exact key

/-- **The length of the mirrored field is the mirror image of the length**: the boundary is run the other way round. -/
theorem rootLen_flip (γ : ℝ) (h : HField) : rootLen γ (MoT.Anc.flip h) = (rootLen γ h).map (MeasurableEquiv.neg ℝ) := by
  unfold rootLen qLenOn
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ h) ν
  · have H' : ∃ ν, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ (MoT.Anc.flip h)) ν := ⟨_, vagueR_flip H.choose_spec⟩
    rw [dite_eq_left H, dite_eq_left H']
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_univ H'.choose_spec (vagueR_flip H.choose_spec)
  · have H' : ¬∃ ν, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ (MoT.Anc.flip h)) ν := by
      rintro ⟨ν, hν⟩
      have := vagueR_flip hν
      rw [flip_flip] at this
      exact H ⟨_, this⟩
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

/-! ## Clockwise length from the root -/

/-- The length of the clockwise arc from the root to the boundary point `x`: the half line to the right of `x`. -/
def cwLen (γ : ℝ) (h : HField) (x : ℝ) : ℝ≥0∞ := rootLen γ h (Ioi x)

/-- The boundary point at clockwise length `u` from the root; the root for `u ≤ 0` and for `u` at least the perimeter. -/
def cwPt (γ : ℝ) (h : HField) (u : ℝ) : Sph := bdryPt γ h ((rootLen γ h univ).toReal - u)

/-- **`cwPt` is the point at clockwise length `u`**, where the boundary measure is finite and has no atoms. -/
theorem cwPt_spec {γ : ℝ} {h : HField} [IsFiniteMeasure (rootLen γ h)] [NullSingletonClass (rootLen γ h)]
    {u : ℝ} (hu0 : 0 < u) (hu : u < (rootLen γ h univ).toReal) :
    ∃ x : ℝ, cwPt γ h u = realPt x ∧ cwLen γ h x = ENNReal.ofReal u := by
  set ν := rootLen γ h with hν
  set T := (ν univ).toReal with hT
  have hTf : ν univ = ENNReal.ofReal T := (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
  set v := T - u with hv
  have hv0 : 0 < v := sub_pos.2 hu
  have hvT : ENNReal.ofReal v < ν univ := by
    rw [hTf]; exact (ENNReal.ofReal_lt_ofReal_iff (hv0.trans (by linarith))).2 (by linarith)
  set S : Set ℝ := {x : ℝ | ENNReal.ofReal v ≤ ν (Iic x)} with hS
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_measure_Iic_atTop ν).eventually (eventually_gt_nhds hvT)).exists
    exact ⟨x, hx.le⟩
  have hbdd : BddBelow S := by
    have h0 : Tendsto (fun x => ν (Iic x)) atBot (𝓝 0) := by
      have := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
        (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h) ⟨0, measure_ne_top _ _⟩
      have e : ⋂ x : ℝ, Iic x = ∅ :=
        eq_empty_of_forall_notMem fun y hy => by
          have := mem_iInter.1 hy (y - 1)
          simp only [mem_Iic] at this; linarith
      rwa [e, measure_empty] at this
    obtain ⟨y, hy⟩ := (h0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hv0))).exists
    refine ⟨y, fun x hx => le_of_lt (lt_of_not_ge fun hxy => ?_)⟩
    exact absurd (hx.trans (measure_mono (Iic_subset_Iic.2 hxy))) (not_le.2 hy)
  set x := sInf S with hx
  have hge : ENNReal.ofReal v ≤ ν (Iic x) := by
    have ht : Tendsto (fun n : ℕ => ν (Iic (x + 1 / (n + 1)))) atTop (𝓝 (ν (⋂ n : ℕ, Iic (x + 1 / (n + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet) (fun a b hab => ?_)
        ⟨0, measure_ne_top _ _⟩
      refine Iic_subset_Iic.2 (by gcongr)
    have e : ⋂ n : ℕ, Iic (x + 1 / (n + 1) : ℝ) = Iic x := by
      ext y
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun hy => ?_, fun hy n => hy.trans (le_add_of_nonneg_right (by positivity))⟩
      have := ge_of_tendsto' (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat) hy
      simpa using this
    rw [e] at ht
    refine ge_of_tendsto' ht fun n => ?_
    obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hne (show sInf S < x + 1 / (n + 1) from
      lt_add_of_pos_right x (by positivity))
    exact hz.trans (measure_mono (Iic_subset_Iic.2 hzx.le))
  have hle : ν (Iic x) ≤ ENNReal.ofReal v := by
    have hlt : ∀ y < x, ν (Iic y) ≤ ENNReal.ofReal v := fun y hy =>
      le_of_lt (not_le.1 fun hc => absurd (csInf_le hbdd hc) (not_le.2 hy))
    rw [← measure_congr (Iio_ae_eq_Iic (μ := ν) (a := x))]
    have e : Iio x = ⋃ n : ℕ, Iic (x - 1 / (n + 1)) := by
      ext y
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
    have hm : Monotone fun n : ℕ => Iic (x - 1 / (n + 1)) := fun a b hab => Iic_subset_Iic.2 (by
      have := Nat.one_div_le_one_div (α := ℝ) hab; linarith)
    rw [e, hm.measure_iUnion]
    exact iSup_le fun n => hlt _ (sub_lt_self x (by positivity))
  have heq : ν (Iic x) = ENNReal.ofReal v := le_antisymm hle hge
  refine ⟨x, ?_, ?_⟩
  · show bdryPt γ h v = realPt x
    unfold bdryPt
    rw [ite_eq_left ⟨hv0, hvT⟩]
  · show ν (Ioi x) = ENNReal.ofReal u
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), heq, hTf, ← ENNReal.ofReal_sub _ hv0.le]
    congr 1
    linarith

/-! ## The gap excursion -/

/-- **The excursion of a gap `(a, b)`**: `e(u) = Z_{a+u} - Z_a` stopped at `ζ`, and `ζ = b - a`. The gap is `MoT.Lev.IsGap`; its
label is its local time. -/
def gapExc (z : ℝ≥0 → ℝ × ℝ) (hz : Continuous z) (a b : ℝ≥0) : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 :=
  (⟨MoT.Lev.piece z a b, by
    unfold MoT.Lev.piece
    exact (hz.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const⟩, b - a)

theorem gapExc_end {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {a b : ℝ≥0} (h : a ≤ b) :
    (gapExc z hz a b).1 (gapExc z hz a b).2 = z b - z a := by
  show MoT.Lev.piece z a b (b - a) = z b - z a
  unfold MoT.Lev.piece
  rw [min_self, add_tsub_cancel_of_le h]

/-- **`j` is the jumping colour**: at its end the excursion has colour `j` positive, and the other colour zero. -/
def Jumps (x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) (j : Side) : Prop :=
  0 < MoT.Sfc.coord j (x.1 x.2) ∧ MoT.Sfc.coord j.opp (x.1 x.2) = 0

/-- The size `l` of the jump. -/
def jumpSize (x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) (j : Side) : ℝ := MoT.Sfc.coord j (x.1 x.2)

theorem jumps_unique {x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0} {i j : Side} (hi : Jumps x i) (hj : Jumps x j) : i = j := by
  cases i <;> cases j <;> first
    | rfl
    | exact absurd (hj.1.trans_eq (show _ = (0 : ℝ) from hi.2)) (lt_irrefl _)

theorem continuous_coord (j : Side) : Continuous (MoT.Sfc.coord j) := by
  cases j
  · exact continuous_fst
  · exact continuous_snd

/-- **`r(h)`**: the last time of the excursion at which the jumping colour is `h`. -/
def rLevel (x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) (j : Side) (h : ℝ) : ℝ≥0 := sSup {u | u ≤ x.2 ∧ MoT.Sfc.coord j (x.1 u) = h}

theorem rLevel_spec {x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0} {j : Side} {h : ℝ} (h0 : x.1 0 = 0) (hh : 0 ≤ h) (hl : h ≤ jumpSize x j) :
    rLevel x j h ≤ x.2 ∧ MoT.Sfc.coord j (x.1 (rLevel x j h)) = h ∧
      ∀ u ≤ x.2, MoT.Sfc.coord j (x.1 u) = h → u ≤ rLevel x j h := by
  set S := {u | u ≤ x.2 ∧ MoT.Sfc.coord j (x.1 u) = h} with hS
  have hc : Continuous fun u => MoT.Sfc.coord j (x.1 u) := (continuous_coord j).comp x.1.continuous
  have hne : S.Nonempty := by
    have hz : MoT.Sfc.coord j (x.1 0) = 0 := by rw [h0]; cases j <;> rfl
    have : h ∈ Icc (MoT.Sfc.coord j (x.1 0)) (MoT.Sfc.coord j (x.1 x.2)) := ⟨hz ▸ hh, hl⟩
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ x.2) hc.continuousOn this
    exact ⟨u, hu.2, hue⟩
  have hbdd : BddAbove S := ⟨x.2, fun u hu => hu.1⟩
  have hcl : IsClosed S := (isClosed_le continuous_id continuous_const).inter (isClosed_eq hc continuous_const)
  have hmem := hcl.csSup_mem hne hbdd
  exact ⟨hmem.1, hmem.2, fun u hu he => le_csSup hbdd ⟨hu, he⟩⟩

/-- **`τ(h)`**: the infimum of the times from `b` on at which colour `j` of the path is strictly below `Z^j_a + h` (absolute time);
`0` if there is no such time. -/
def tauLevel (z : ℝ≥0 → ℝ × ℝ) (a b : ℝ≥0) (j : Side) (h : ℝ) : ℝ≥0 :=
  sInf {t | b ≤ t ∧ MoT.Sfc.coord j (z t) < MoT.Sfc.coord j (z a) + h}

/-- Before `τ(h)` and after `b` the level is kept. -/
theorem le_coord_of_lt_tauLevel {z : ℝ≥0 → ℝ × ℝ} {a b t : ℝ≥0} {j : Side} {h : ℝ} (hbt : b ≤ t) (ht : t < tauLevel z a b j h) :
    MoT.Sfc.coord j (z a) + h ≤ MoT.Sfc.coord j (z t) :=
  not_lt.1 fun hc => absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | b ≤ t ∧ MoT.Sfc.coord j (z t) < MoT.Sfc.coord j (z a) + h} from ⟨hbt, hc⟩)) (not_le.2 ht)

end MoT.Sec26Disk
