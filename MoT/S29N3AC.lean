import MoT.S29N3AB
import MoT.S34J1J

/-!
# Piece 29.N3a, part C: the boundary of a disk of the welding, read along its circle (deterministic)

`Pre`: what is known on one sample before 29.N3a. For the disk of the jump `v`, with the rooted disk `g₀` of the forest, the boundary point `y` is on the
circle at the height `J - z y`. `tau_place`: at the passage time of this height the contour is at the boundary point `y`. `good_ae`: for length almost every
`y` this time is visited once and the point is inside the bead. `good_once`: there the chord visits its point once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-! ## One rooted disk -/

section Disk
variable {γ : ℝ} {g₀ : HField}

theorem bdry_at (H : S34J1.Nice γ g₀) (y : ℝ) : bdryPt γ g₀ (rootLen γ g₀ (Iic y)).toReal = realPt y := by
  have : IsFiniteMeasure (rootLen γ g₀) := ⟨H.fin⟩
  have e : ENNReal.ofReal (rootLen γ g₀ (Iic y)).toReal = rootLen γ g₀ (Iic y) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h1 : rootLen γ g₀ (Iic y) < rootLen γ g₀ univ :=
    (S34J1.dist_lt H.diffuse (lt_add_one y)).trans_le (measure_mono (subset_univ _))
  unfold bdryPt
  rw [ite_eq_left ⟨S34J1.dist_pos H.diffuse y, by rw [e]; exact h1⟩]
  have h2 : {x : ℝ | ENNReal.ofReal (rootLen γ g₀ (Iic y)).toReal ≤ rootLen γ g₀ (Iic x)} = Ici y := by
    ext w
    rw [mem_ofPred_eq, e, mem_Ici]
    exact ⟨fun h => not_lt.1 fun h3 => not_lt.2 h (S34J1.dist_lt H.diffuse h3), fun h => measure_mono (Iic_subset_Iic.2 h)⟩
  rw [h2, csInf_Ici]

/-- The circle is read along the line. -/
theorem circle_at {s : Side} (F : Forest γ s) {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) (H : S34J1.Nice γ (F.disk v).rep)
    (hJ : perim γ (F.disk v).rep = Lev.jump F.path v) (y : ℝ) :
    F.onCircle v (Lev.jump F.path v - zCoord γ s (F.disk v).rep y) = realPt y := by
  have : IsFiniteMeasure (rootLen γ (F.disk v).rep) := ⟨H.fin⟩
  rw [Forest.onCircle, ite_eq_left hv, ← bdry_at H y]
  congr 1
  cases s
  · show Lev.jump F.path v - (Lev.jump F.path v - _) = _
    rw [sub_sub_cancel, zCoord]
    congr 2; ext w; simp only [mem_ofPred_eq, along_left, mem_Iic]
  · show Lev.jump F.path v - _ = _
    rw [← hJ, perim, zCoord, sub_eq_iff_eq_add]
    have e : {w | along .right w ≤ along .right y} = Ici y := by ext w; simp only [mem_ofPred_eq, along_right, mem_Ici, neg_le_neg_iff]
    have h1 : rootLen γ (F.disk v).rep univ = rootLen γ (F.disk v).rep (Iic y) + rootLen γ (F.disk v).rep (Ici y) := by
      have h2 : rootLen γ (F.disk v).rep (Ici y) = rootLen γ (F.disk v).rep (Ioi y) := by
        have : NullSingletonClass (rootLen γ (F.disk v).rep) := ⟨H.diffuse.1⟩
        exact measure_congr Ioi_ae_eq_Ici.symm
      rw [h2, ← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi]
    rw [e, h1, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- Almost every property holds at a point whose coordinate is in a given interval. -/
theorem pick {e : Side} (H : S34J1.Nice γ g₀) {a c : ℝ} (hac : a < c) (ha : 0 ≤ a) (hc : c ≤ perim γ g₀) {Q : ℝ → Prop} (hQ : ∀ᵐ y ∂rootLen γ g₀, Q y) :
    ∃ y, zCoord γ e g₀ y ∈ Ioo a c ∧ Q y := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := H.z_map (e := e)
  have h3 : rootLen γ g₀ (zCoord γ e g₀ ⁻¹' Ioo a c) = 0 := measure_mono_null (fun y hy hy' => hno y hy hy') hQ
  rw [← Measure.map_apply h1 measurableSet_Ioo, h2, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo ha hc), Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

theorem ae_reflect {J : ℝ} {Q : ℝ → Prop} (h : ∀ᵐ u ∂volume.restrict (Ioo 0 J), Q u) : ∀ᵐ z ∂volume.restrict (Ioo 0 J), Q (J - z) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at h ⊢
  filter_upwards [(Measure.measurePreserving_sub_left volume J).quasiMeasurePreserving.ae h] with z hz hz'
  exact hz ⟨by linarith [hz'.2], by linarith [hz'.1]⟩

end Disk

/-! ## One sample -/

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}
  {U : Region} {s : Side} {v : ℝ≥0} {G : SphereMap}

variable (S : Pre γ x t N d φ)
include S

omit S in
theorem forest_path (γ : ℝ) (x : HField × Curve) (e : Side) : Lev.IsGoodPath (forestOf γ x e).path := S31B4.forest_good γ x e

theorem Pre.mono : StrictMono N := fun a c h => by
  by_contra h1
  have h2 := S.glue.time.mono.monotone (not_lt.1 h1)
  rw [S.right, S.right] at h2; exact not_lt.2 h2 h

theorem Pre.surj : Function.Surjective t := fun q => ⟨_, S.right q⟩

theorem zed_mem (hv : v ∈ Lev.jumps (forestOf γ x s).path) (y : ℝ) : zed γ x s v y ∈ Ioo 0 (Lev.jump (forestOf γ x s).path v) := by
  rw [← S.per s v hv]; exact (S.nice s v hv).z_mem y

theorem zed_lt (hv : v ∈ Lev.jumps (forestOf γ x s).path) {y y' : ℝ} (h : along s y < along s y') : zed γ x s v y < zed γ x s v y' :=
  (S.nice s v hv).z_lt h

theorem zed_lt_iff (hv : v ∈ Lev.jumps (forestOf γ x s).path) {y y' : ℝ} : zed γ x s v y < zed γ x s v y' ↔ along s y < along s y' := by
  refine ⟨fun h => ?_, zed_lt S hv⟩
  by_contra h1
  rcases (not_lt.1 h1).lt_or_eq with h2 | h2
  · exact lt_asymm h (zed_lt S hv h2)
  · rw [S34J1.along_inj h2] at h; exact lt_irrefl _ h

theorem tau_lt (hv : v ∈ Lev.jumps (forestOf γ x s).path) {y y' : ℝ} (h : along s y < along s y') : tau γ x s v y < tau γ x s v y' := by
  have h1 := zed_mem S hv y
  have h2 := zed_mem S hv y'
  exact circle_anti (S.core s) hv ⟨by linarith [h2.2], by linarith [h2.1]⟩ ⟨by linarith [h1.2], by linarith [h1.1]⟩ (by linarith [zed_lt S hv h])

theorem tau_inj (hv : v ∈ Lev.jumps (forestOf γ x s).path) {y y' : ℝ} (h : tau γ x s v y = tau γ x s v y') : y = y' := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h1 => hne (S34J1.along_inj (e := s) h1)) with h1 | h1
  · exact (tau_lt S hv h1).ne h
  · exact (tau_lt S hv h1).ne' h

/-- **At the passage time the contour is at the boundary point.** -/
theorem tau_place (I : Idx γ x d φ U s v n l g b G) (y : ℝ) : place γ x φ (tau γ x s v y) = beadPt (forget (mid γ (one x))) n (G (realPt y)) := by
  have hv := I.jump
  set F := forestOf γ x s
  have h1 := zed_mem S hv y
  have h2 : contourPt γ bare F (tau γ x s v y) = diskPt γ bare F v (realPt y) := by
    rw [tau, circle_contour (forest_path γ x s).cadlag (S.core s) hv ⟨by linarith [h1.2], by linarith [h1.1]⟩]
    congr 1
    exact circle_at F hv (S.nice s v hv) (S.per s v hv) y
  rw [place, ← S.glue.both _ s, h2]
  -- continuity of the gluing at this point
  let z : ℕ → ℂ := fun k => (y : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hzim : ∀ k, 0 < (z k).im := fun k => by
    have : (z k).im = 1 / ((k : ℝ) + 1) := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [this]; positivity
  have hz : Tendsto z atTop (𝓝 (y : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (h1.mul_const Complex.I).const_add (y : ℂ)
    simpa [z] using h2
  have hG : Tendsto (fun k => G (pt (z k))) atTop (𝓝 (G (realPt y))) :=
    (I.chart.2 (realPt y) (N9_8.realPt_mem_closure_half y)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto _).comp hz, Eventually.of_forall fun k => subset_closure ⟨z k, hzim k, rfl⟩⟩)
  have hB := ((continuous_beadPt (forget (mid γ (one x))) n).tendsto _).comp hG
  have hD : Tendsto (fun k => diskPt γ bare F v (pt (z k))) atTop (𝓝 (diskPt γ bare F v (realPt y))) :=
    ((continuous_diskPt F v).tendsto _).comp ((OnePoint.continuous_coe.tendsto _).comp hz)
  have hm : diskPt γ bare F v (realPt y) ∈ filled F := h2 ▸ contour_mem F _
  have h3 := (S.glue.weld.cont s _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hD, Eventually.of_forall fun k => disk_mem F hv (hzim k)⟩)
  exact tendsto_nhds_unique h3 (hB.congr fun k => (I.disk _ (hzim k)).symm)

theorem tau_coord (I : Idx γ x d φ U s v n l g b G) (y : ℝ) : (place γ x φ (tau γ x s v y)).2.1 n = G (realPt y) := by
  rw [tau_place S I]; simp [beadPt]

/-- **Almost every boundary point is good.** -/
theorem good_ae (I : Idx γ x d φ U s v n l g b G) : ∀ᵐ y ∂rootLen γ ((forestOf γ x s).disk v).rep, Fine γ x s v G y := by
  have hv := I.jump
  have H := S.nice s v hv
  have h1 := ae_reflect (S.circ s v hv)
  rw [← S.per s v hv] at h1
  have h2 := H.z_ae (e := s) h1
  rw [S.per s v hv] at h2
  have key : ∀ P : Sph, ∀ᵐ y ∂rootLen γ ((forestOf γ x s).disk v).rep, OneVisit (forestOf γ x) (tau γ x s v y) → G (realPt y) ≠ P := fun P => by
    have hs : {y | OneVisit (forestOf γ x) (tau γ x s v y) ∧ G (realPt y) = P}.Subsingleton := by
      rintro y ⟨hy, hyP⟩ y' ⟨hy', hyP'⟩
      refine (tau_inj S hv (one_visit S.glue hy ?_)).symm
      rw [tau_place S I, tau_place S I, hyP, hyP']
    have h0 : rootLen γ ((forestOf γ x s).disk v).rep {y | OneVisit (forestOf γ x) (tau γ x s v y) ∧ G (realPt y) = P} = 0 := by
      rcases hs.eq_empty_or_singleton with h | ⟨y, h⟩
      · rw [h, measure_empty]
      · rw [h]; exact H.diffuse.1 y
    refine measure_mono_null (fun y hy => ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_not] at hy
    exact hy
  filter_upwards [h2, key (pt 0), key pole] with y hy h3 h4
  exact ⟨hy.1, hy.2, h3 hy.1, h4 hy.1⟩

/-- **At a good boundary point the chord is once.** -/
theorem good_once (I : Idx γ x d φ U s v n l g b G) {y : ℝ} (hy : Fine γ x s v G y) :
    OnceAt (capOf x.2) (t (tau γ x s v y)) := by
  have e := tau_coord S I y
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [← e] at h3 h4
  exact once_at S.glue S.cont S.surj S.dense I.bead h1 (inside S.glue S.fin h1 h2 h3 h4)

theorem good_run (I : Idx γ x d φ U s v n l g b G) {y : ℝ} (hy : Fine γ x s v G y) :
    ((d.piece n).F ∘ G) (realPt y) = pt ((capOf x.2).η (t (tau γ x s v y))) := by
  have e := tau_coord S I y
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [← e] at h3 h4
  rw [place_run S.glue I.bead h3 h4, e]; rfl

end MoT.S29N3A
