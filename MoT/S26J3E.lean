import MoT.S26J3D
import MoT.Sk26Def
import MoT.S13XC

/-!
# 26.J3, part E: the timed disk of an interval in the mirror

`disk_mir`: the mirror image of the timed disk of `[a,b]` is the timed disk of `[a,b]` for the mirrored field and curve. A statement about one field and one
curve, without probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26J3

open MoT.Sfc MoT.S13X MoT.Sk26 IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Mi (fM lc_fM)

variable {γ : ℝ}

theorem flip_fst (q : TDisk) : q.flip.1 = Anc.flip q.1 := rfl

theorem flip_snd (q : TDisk) (u : ℝ≥0) : q.flip.2 u = mirror (q.2 u) := by
  have H : Continuous (mirror ∘ q.2) := mir_cont.comp q.2.continuous
  have e : q.flip.2 = ⟨mirror ∘ q.2, H⟩ := dite_eq_left H
  rw [e]; rfl

/-! ## The component -/

theorem mirror_pt (z : ℂ) : mirror (pt z) = pt (sg z) := rfl

theorem sphere_mir (c : Contour) (a b : ℝ) :
    onSphere (win ((mc c).interval a b)) = mirror '' onSphere (win (c.interval a b)) := by
  have e : interior ((mc c).interval a b) = sg '' interior (c.interval a b) := by
    rw [mc_interval]; exact (sgH.image_interior _).symm
  show pt '' interior _ = mirror '' (pt '' interior _)
  rw [e, image_image, image_image]; rfl

theorem pole_plane (U : Window) : pole ∉ onSphere U := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

/-! ## The area -/

theorem half_mir {m : Measure ℂ} (h : Pf.S24_N10.IsHalfArea m) : Pf.S24_N10.IsHalfArea (m.map sg) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨inferInstance, ?_, fun B hB hO hn => ?_, fun c => ?_, fun c => ?_⟩
  · rw [sg_map_apply, ← h2]; congr 1; ext z
    exact not_congr (mi_half z).symm
  · rw [sg_map_apply]
    refine h3 _ (fun z hz => (mi_half z).2 (hB hz)) (hO.preimage sg_cont) ?_
    obtain ⟨z, hz⟩ := hn
    exact ⟨sg z, by rwa [mem_preimage, sg_sg]⟩
  · rw [sg_map_apply, ← h4 (-c)]; congr 1; ext z
    show (sg z).re = c ↔ z.re = -c
    simp [sg, neg_eq_iff_eq_neg]
  · rw [sg_map_apply, ← h5 c]; congr 1; ext z
    show (sg z).im = c ↔ z.im = c
    rw [sg_im]

theorem balanced_mir {m : Measure ℂ} (h : Pf.S24_N10.IsHalfArea m) (hb : Pf.S24_N10.IsBalanced m) : Pf.S24_N10.IsBalanced (m.map sg) := by
  have := h.1
  have hu : m.map sg univ = m univ := by rw [sg_map_apply, preimage_univ]
  refine ⟨?_, ?_⟩
  · rw [hu, sg_map_apply]
    have e : sg ⁻¹' {z | z.re < 0} = {z | 0 < z.re} := by ext z; show (sg z).re < 0 ↔ 0 < z.re; simp [sg]
    have hm : MeasurableSet {z : ℂ | z.re < 0} := measurableSet_lt Complex.measurable_re measurable_const
    have hc : m {z : ℂ | z.re < 0}ᶜ = m univ / 2 := by
      rw [measure_compl hm (measure_ne_top _ _), hb.1]
      exact ENNReal.sub_half (measure_ne_top _ _)
    rw [e, ← hc]
    refine le_antisymm (measure_mono fun z (hz : 0 < z.re) => not_lt.2 hz.le) ?_
    have hs : {z : ℂ | z.re < 0}ᶜ ⊆ {z | 0 < z.re} ∪ {z | z.re = 0} := fun z hz =>
      (not_lt.1 (show ¬ z.re < 0 from hz)).lt_or_eq.imp id Eq.symm
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [h.2.2.2.1 0, add_zero]
  · rw [hu, sg_map_apply, ← hb.2]; congr 1; ext z
    show (sg z).im < 1 ↔ z.im < 1
    rw [sg_im]

/-! ## The disk -/

theorem mirror_half {x : Sph} : mirror x ∈ half ↔ x ∈ half := N5_4.mirror_mem_half_iff x

theorem img_closure : mirror '' closure half = closure half := by
  have := N5_4.mirrorHomeo.image_closure half
  refine Eq.trans this ?_
  congr 1
  exact (N72_8Fin.Mi.img_pre half).trans N5_4.preimage_mirror_half

theorem img_frontier : mirror '' frontier half = frontier half := by
  have := N5_4.mirrorHomeo.image_frontier half
  refine Eq.trans this ?_
  congr 1
  exact (N72_8Fin.Mi.img_pre half).trans N5_4.preimage_mirror_half

/-- **The timed disk in the mirror.** -/
theorem disk_mir {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk} (H : IsTimedDisk γ h η a b q) :
    IsTimedDisk γ (pm h) (mc η) a b q.flip where
  lt := H.lt
  chart := by
    obtain ⟨G, h1, h2, h3⟩ := H.chart
    refine ⟨fM G, ?_, ?_, fun u hu => ?_⟩
    · rw [sphere_mir]; exact ext_mir h1 (pole_plane _)
    · rw [flip_fst]
      refine Mir.ext mi_half (mir_flip _) ?_
      rw [h2]; exact chg_mir γ h1 (pole_plane _) h
    · rw [flip_snd]
      show mirror (G (mirror (mirror (q.2 u)))) = _
      rw [N1_1.mirror_mirror, h3 u hu]; rfl
  start := by rw [flip_snd, H.start]; exact N1_1.mirror_pole
  stop u hu := by rw [flip_snd, flip_snd, H.stop u hu]
  onto := by
    have e : (q.flip.2 : ℝ≥0 → Sph) = fun u => mirror (q.2 u) := funext (flip_snd q)
    rw [e, ← image_image mirror q.2, H.onto, img_closure]
  last := by
    rw [flip_snd, ← img_frontier]; exact mem_image_of_mem _ H.last
  area := by rw [flip_fst, qArea_flip]; exact half_mir H.area
  centred := by rw [flip_fst, qArea_flip]; exact balanced_mir H.area H.centred
  occ B hB hm := by
    rw [flip_fst, qArea_flip, sg_map_apply, ← H.occ (S13X.sg ⁻¹' B) (fun z hz => (mi_half z).2 (hB hz)) (sg_meas hm)]
    congr 1; ext u
    refine and_congr_right fun _ => ?_
    rw [flip_snd]
    constructor
    · rintro ⟨z, hz, e⟩
      refine ⟨sg z, by rwa [mem_preimage, sg_sg], ?_⟩
      rw [← mirror_pt, e, N1_1.mirror_mirror]
    · rintro ⟨z, hz, e⟩
      exact ⟨sg z, hz, by rw [← mirror_pt, e]⟩
  bdry := by
    rw [← H.bdry]; congr 1; ext u
    refine and_congr_right fun _ => ?_
    rw [flip_snd, mirror_half]

end MoT.S26J3
