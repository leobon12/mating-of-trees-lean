import MoT.S27OBB
import MoT.S27OBDef
import MoT.S27OAF
import MoT.S27OADDef
import MoT.S35S4BB
import MoT.SRO5A

/-!
# Piece 27.O1b, part C: an equivalence of two records on the bare line keeps the disks, their places and their order (deterministic)

`Iso2 F F' Φ T`: the homeomorphism `Φ` of the glued spaces keeps the initial point and carries the disk `q` conformally onto the disk `T q`. Then the closed
disks go to closed disks, the projections and the roots are kept, the charts differ by `z ↦ a z + b`, and the line goes to the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27
open MoT.S27OA (Retr filled_cases high high_mem high_pole affine_of_tendsto)

variable {γ : ℝ} {F F' : (s : Side) → Forest γ s} {Φ : X F ≃ₜ X F'} {T : Dsk → Dsk} {q q' a : Dsk}

def ori (F : (s : Side) → Forest γ s) : X F := ⟨origin, mem_insert _ _⟩

structure Iso2 (F F' : (s : Side) → Forest γ s) (Φ : X F ≃ₜ X F') (T : Dsk → Dsk) : Prop where
  start : Φ (ori F) = ori F'
  bij : BijOn T (Jm (pa F)) (Jm (pa F'))
  chart : ∀ q ∈ Jm (pa F), ∃ ψ : ℂ → ℂ, ConfOnto ψ hWin hWin ∧ ((F q.1).disk q.2).rep = chg γ hWin ψ ((F' (T q).1).disk (T q).2).rep ∧
    ∀ z ∈ points hWin, ∀ h, (Φ ⟨diskPt γ bare (F q.1) q.2 (pt z), h⟩ : Pos) = diskPt γ bare (F' (T q).1) (T q).2 (pt (ψ z))

/-- The closed disk of `q` in the glued space. -/
def cD (F : (s : Side) → Forest γ s) (q : Dsk) : Set (X F) := Subtype.val ⁻¹' closedDisk (F q.1) q.2
def oD (F : (s : Side) → Forest γ s) (q : Dsk) : Set (X F) := {p | ∃ z ∈ points hWin, p.1 = diskPt γ bare (F q.1) q.2 (pt z)}

theorem open_X (H : ∀ s, Reg (F s)) (hq : q ∈ Jm (pa F)) {z : ℂ} (hz : z ∈ points hWin) : diskPt γ bare (F q.1) q.2 (pt z) ∈ X F :=
  disk_X H hq (S27OA.open_mem _ _ hz)

theorem closure_oD (H : ∀ s, Reg (F s)) (hq : q ∈ Jm (pa F)) : closure (oD F q) = cD F q := by
  apply Subset.antisymm
  · refine closure_minimal ?_ ((closedDisk_compact (F q.1) q.2).isClosed.preimage continuous_subtype_val)
    rintro p ⟨z, hz, h⟩
    show p.1 ∈ closedDisk (F q.1) q.2
    rw [h]; exact S27OA.open_mem _ _ hz
  · rintro ⟨p, hp⟩ ⟨w, hw, rfl⟩
    rw [closure_subtype]
    refine closure_mono ?_ (image_closure_subset_closure_image (diskPt_cont (F q.1) q.2) (mem_image_of_mem _ hw))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨⟨_, open_X H hq hz⟩, ⟨z, hz, rfl⟩, rfl⟩

theorem Iso2.disk (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) : Φ '' cD F q = cD F' (T q) := by
  obtain ⟨ψ, h1, -, h2⟩ := I.chart q hq
  rw [← closure_oD H hq, ← closure_oD H' (I.bij.mapsTo hq), Φ.image_closure]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨⟨p, hp⟩, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ψ z, h1.2.mapsTo hz, h2 z hz hp⟩
  · rintro ⟨p, hp⟩ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h1.2.surjOn hz
    exact ⟨⟨_, open_X H hq hy⟩, ⟨y, hy, rfl⟩, Subtype.ext (h2 y hy _)⟩

theorem Iso2.proj (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) (z : X F) :
    prD H' (I.bij.mapsTo hq) (Φ z) = Φ (prD H hq z) :=
  (disk_retr H hq).equi (disk_retr H' (I.bij.mapsTo hq)) Φ (I.disk H H' hq) z

/-! ## The roots -/

/-- The root of the disk `q`. -/
def rt (H : ∀ s, Reg (F s)) (q : Dsk) : X F := ⟨contourPt γ bare (F q.1) q.2, contour_X H q.1 q.2⟩

theorem contour_root (H : ∀ s, Reg (F s)) (hq : q ∈ Jm (pa F)) : contourPt γ bare (F q.1) q.2 = diskPt γ bare (F q.1) q.2 pole := by
  rw [S27OA.disk_pole (H q.1) hq]
  exact (contourPt_inj (H q.1)).2 (S27OA.root_eq (H q.1).path hq)

theorem rt_eq (H : ∀ s, Reg (F s)) (hq : q ∈ Jm (pa F)) : prD H hq (ori F) = rt H q := Subtype.ext (contour_root H hq).symm

theorem Iso2.root (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) : Φ (rt H q) = rt H' (T q) := by
  rw [← rt_eq H hq, ← rt_eq H' (I.bij.mapsTo hq), ← I.proj H H' hq, I.start]

/-- The charts differ by an affine map. -/
theorem Iso2.affine (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) :
    ∃ a b : ℝ, 0 < a ∧ ((F q.1).disk q.2).rep = chg γ hWin (affChart a b) ((F' (T q).1).disk (T q).2).rep ∧
      ∀ w (hw : w ∈ closure (pt '' {z : ℂ | 0 < z.im})), (Φ ⟨diskPt γ bare (F q.1) q.2 w, disk_X H hq (mem_image_of_mem _ hw)⟩ : Pos) =
        diskPt γ bare (F' (T q).1) (T q).2 (atInfinity (affChart a b) w) := by
  obtain ⟨ψ, h1, h2, h3⟩ := I.chart q hq
  set C := closure (pt '' {z : ℂ | 0 < z.im}) with hC
  let f : C → Pos := fun w => Φ ⟨diskPt γ bare (F q.1) q.2 w, disk_X H hq (mem_image_of_mem _ w.2)⟩
  have hf : Continuous f := continuous_subtype_val.comp (Φ.continuous.comp
    (((diskPt_cont (F q.1) q.2).comp continuous_subtype_val).subtype_mk _))
  let hi : ℕ → C := fun n => ⟨pt (high n), subset_closure (mem_image_of_mem pt (high_mem n))⟩
  have hhi : Tendsto hi atTop (𝓝 ⟨pole, pole_mem⟩) := tendsto_subtype_rng.2 high_pole
  have hr : f ⟨pole, pole_mem⟩ = diskPt γ bare (F' (T q).1) (T q).2 pole := by
    rw [← contour_root H' (I.bij.mapsTo hq)]
    have h4 := congrArg Subtype.val (I.root H H' hq)
    refine Eq.trans (congrArg (fun z => (Φ z : Pos)) (Subtype.ext ?_)) h4
    exact (contour_root H hq).symm
  have ht : Tendsto (fun n => pt (ψ (high n))) atTop (𝓝 pole) := by
    have k2 := ((cont_side (T q).1 (T q).2).tendsto _).comp ((hf.tendsto _).comp hhi)
    rw [hr, diskPt_at] at k2
    refine k2.congr fun n => ?_
    show (f (hi n)).2.2 _ _ = _
    rw [show f (hi n) = _ from h3 _ (high_mem n) _, diskPt_at]
  obtain ⟨a, b, ha, he⟩ := affine_of_tendsto h1 ht
  refine ⟨a, b, ha, h2.trans (SRO5.chg_congr γ _ he), fun w hw => ?_⟩
  have hg : Continuous fun w : C => diskPt γ bare (F' (T q).1) (T q).2 (atInfinity (affChart a b) w) :=
    ((diskPt_cont _ _).comp (S35S4B.continuous_affSph b ha)).comp continuous_subtype_val
  have hd : closure {w : C | (w : Sph) ∈ pt '' {z : ℂ | 0 < z.im}} = univ := by
    refine eq_univ_of_forall fun w => ?_
    rw [closure_subtype]
    refine closure_mono ?_ w.2
    intro y hy
    exact ⟨⟨y, subset_closure hy⟩, hy, rfl⟩
  have key : f = fun w : C => diskPt γ bare (F' (T q).1) (T q).2 (atInfinity (affChart a b) w) := by
    refine Continuous.ext_on (dense_iff_closure_eq.2 hd) hf hg ?_
    rintro ⟨_, hw'⟩ ⟨z, hz, rfl⟩
    show f _ = diskPt γ bare (F' (T q).1) (T q).2 (pt (affChart a b z))
    rw [show f _ = _ from h3 z hz _, he hz]
  exact congrFun key ⟨w, hw⟩

theorem Iso2.eq_disk (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) :
    (F q.1).disk q.2 = (F' (T q).1).disk (T q).2 := by
  obtain ⟨a, b, ha, h1, -⟩ := I.affine H H' hq
  rw [← RDisk.mk_rep ((F q.1).disk q.2), ← RDisk.mk_rep ((F' (T q).1).disk (T q).2)]
  exact (Quot.sound ⟨a, b, ha, h1⟩ : RDisk.mk γ ((F' (T q).1).disk (T q).2).rep = RDisk.mk γ ((F q.1).disk q.2).rep).symm

theorem Iso2.eq_siz (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (hq : q ∈ Jm (pa F)) : siz (pa F) q = siz (pa F') (T q) := by
  have h1 := ((H q.1).disk _ hq).mass
  have h2 := ((H' (T q).1).disk _ (I.bij.mapsTo hq)).mass
  rw [← I.eq_disk H H' hq, h1] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff ((H q.1).path.up _) ((H' (T q).1).path.up _)).1 h2

/-! ## The line -/

theorem coord_off {p : Pos} (hp : p ∈ X F) (ha : a ∉ Jm (pa F)) : p.2.2 a.1 a.2 = pole := by
  have ha' : a.2 ∉ jumps (F a.1).path := ha
  rcases side_cases (s := a.1) (G := F a.1) rfl hp with ⟨t, rfl⟩ | ⟨v', hv', w, hw, rfl⟩ | h
  · rw [contourPt_side, vec_off ha']
  · rw [diskPt_ne (fun h1 => ha' (by rw [h1]; exact hv')), vec_off ha']
  · rw [h]

theorem mem_Line (H : ∀ s, Reg (F s)) (z : X F) : z.1 ∈ Line ↔ ∀ a, ∀ ha : a ∈ Jm (pa F), prD H ha z = rt H a := by
  constructor
  · intro h a ha
    refine Subtype.ext ?_
    show diskPt γ bare (F a.1) a.2 (z.1.2.2 a.1 a.2) = contourPt γ bare (F a.1) a.2
    rw [h, contour_root H ha]
  · intro h e v
    by_cases ha : (e, v) ∈ Jm (pa F)
    · have h1 := congrArg Subtype.val (h _ ha)
      have h2 : diskPt γ bare (F e) v (z.1.2.2 e v) = contourPt γ bare (F e) v := h1
      rw [contour_root (q := (e, v)) H ha] at h2
      exact S27OA.diskPt_inj h2
    · exact coord_off z.2 ha

theorem Iso2.lines (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) :
    Φ '' (Subtype.val ⁻¹' Line) = Subtype.val ⁻¹' Line := by
  have key : ∀ z, (Φ z).1 ∈ Line ↔ z.1 ∈ Line := fun z => by
    rw [mem_Line H, mem_Line H']
    constructor
    · intro h a ha
      have := h (T a) (I.bij.mapsTo ha)
      rw [I.proj H H' ha, ← I.root H H' ha] at this
      exact Φ.injective this
    · intro h a' ha'
      obtain ⟨a, ha, rfl⟩ := I.bij.surjOn ha'
      rw [I.proj H H' ha, h a ha, I.root H H' ha]
  ext w
  obtain ⟨z, rfl⟩ := Φ.surjective w
  rw [Φ.injective.mem_set_image]
  exact (key z).symm

theorem lam_cont : Continuous lam := continuous_id.prodMk continuous_const

theorem bas_nonneg (H : ∀ s, Reg (F s)) (q : Dsk) : 0 ≤ bas (pa F) q := lineCoord_nonneg (H q.1).path q.2

theorem prL_rt (H : ∀ s, Reg (F s)) (q : Dsk) : prL H (rt H q) = ⟨lam (bas (pa F) q), lam_X H (bas_nonneg H q)⟩ :=
  Subtype.ext (by show lam (contourPt γ bare (F q.1) q.2).1 = _; rw [contourPt_fst]; rfl)

/-- The map of the line is increasing. -/
theorem Iso2.exists_mono (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ici 0) ∧ ∀ q ∈ Jm (pa F), bas (pa F') (T q) = g (bas (pa F) q) := by
  let l : ℝ → X F := fun y => ⟨lam (max y 0), lam_X H (le_max_right _ _)⟩
  let g : ℝ → ℝ := fun y => (Φ (l y)).1.1
  have hl : Continuous l := (lam_cont.comp (continuous_id.max continuous_const)).subtype_mk _
  have hg : Continuous g := continuous_fst.comp (continuous_subtype_val.comp (Φ.continuous.comp hl))
  have hL : ∀ y, (Φ (l y)).1 = lam (g y) := fun y => by
    have h1 : Φ (l y) ∈ (Subtype.val ⁻¹' Line : Set (X F')) := by
      rw [← I.lines H H']; exact mem_image_of_mem Φ fun _ _ => rfl
    exact (congrArg Subtype.val ((line_retr H').fix _ h1)).symm
  have hi : InjOn g (Ici 0) := fun y hy y' hy' h => by
    have h1 : l y = l y' := Φ.injective (Subtype.ext (by rw [hL, hL, h]))
    have h2 : max y 0 = max y' 0 := congrArg (fun z : X F => z.1.1) h1
    rwa [max_eq_left hy, max_eq_left hy'] at h2
  have g0 : g 0 = 0 := by
    have h1 : l 0 = ori F := Subtype.ext (by show lam (max 0 0) = origin; rw [max_self]; rfl)
    show (Φ (l 0)).1.1 = 0
    rw [h1, I.start]; rfl
  have gn : ∀ y, 0 ≤ g y := fun y => (X_coord H' (Φ (l y)).2).1
  refine ⟨g, fun y hy y' hy' h => ?_, fun q hq => ?_⟩
  · have hy0 : (0 : ℝ) ≤ y := hy
    have hy0' : (0 : ℝ) < y' := hy0.trans_lt h
    rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' hy0'.le (hi.mono Icc_subset_Ici_self) with hm | hm
    · exact hm ⟨hy, h.le⟩ ⟨hy0'.le, le_rfl⟩ h
    · have := hm ⟨le_rfl, hy0'.le⟩ ⟨hy0'.le, le_rfl⟩ hy0'
      rw [g0] at this
      exact absurd (gn _) (not_le.2 this)
  · have h1 := (line_retr H).equi (line_retr H') Φ (I.lines H H') (rt H q)
    rw [I.root H H' hq, prL_rt, prL_rt] at h1
    have h2 := congrArg (fun z : X F' => z.1.1) h1
    refine h2.trans (congrArg (fun z : X F => (Φ z).1.1) (Subtype.ext ?_))
    show lam _ = lam (max _ 0)
    rw [max_eq_left (bas_nonneg H q)]

end MoT.S27OB
