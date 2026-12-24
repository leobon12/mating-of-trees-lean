import MoT.S27OAE

/-!
# 27.O3, part S: two records with the same surface code have the same surface

`Twin F F' E E'`: the jumps correspond, with equal line coordinates, equal disks, and equal places of all roots on all circles. The coordinates of
`Pos` are then only renamed. Contour points at other times are limits of roots of disks, and the compact stages are closed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27O3

open MoT.Lev MoT.For MoT.S27F6 MoT.S27OA

variable {γ : ℝ} {s s' : Side} {F : Forest γ s} {F' : Forest γ s'} {E E' : ℝ≥0 → ℝ≥0} {v : ℝ≥0}

structure Twin (F : Forest γ s) (F' : Forest γ s') (E E' : ℝ≥0 → ℝ≥0) : Prop where
  maps : ∀ v ∈ jumps F.path, E v ∈ jumps F'.path ∧ E' (E v) = v
  maps' : ∀ v ∈ jumps F'.path, E' v ∈ jumps F.path ∧ E (E' v) = v
  coord : ∀ v ∈ jumps F.path, lineCoord F'.path (E v) = lineCoord F.path v
  disk : ∀ v ∈ jumps F.path, F'.disk (E v) = F.disk v
  vec : ∀ v ∈ jumps F.path, ∀ r ∈ jumps F.path, F'.vec (E v) (E r) = F.vec v r

theorem Twin.symm (T : Twin F F' E E') : Twin F' F E' E := by
  refine ⟨T.maps', T.maps, fun v hv => ?_, fun v hv => ?_, fun v hv r hr => ?_⟩
  · rw [← T.coord _ (T.maps' v hv).1, (T.maps' v hv).2]
  · rw [← T.disk _ (T.maps' v hv).1, (T.maps' v hv).2]
  · rw [← T.vec _ (T.maps' v hv).1 _ (T.maps' r hr).1, (T.maps' v hv).2, (T.maps' r hr).2]

/-- The renaming of the coordinates. -/
def Ps (_F : Forest γ s) (F' : Forest γ s') (E' : ℝ≥0 → ℝ≥0) (p : Pos) : Pos :=
  (p.1, p.2.1, Function.update (fun _ _ => pole) s' fun r => if r ∈ jumps F'.path then p.2.2 s (E' r) else pole)

theorem Ps_cont (F : Forest γ s) (F' : Forest γ s') (E' : ℝ≥0 → ℝ≥0) : Continuous (Ps F F' E') := by
  refine continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk (continuous_pi fun e => continuous_pi fun r => ?_))
  by_cases he : e = s'
  · subst he
    simp only [Function.update_self]
    by_cases hr : r ∈ jumps F'.path
    · simp only [hr, ite_true]
      exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_snd.comp continuous_snd))
    · simp only [hr, ite_false]; exact continuous_const
  · simp only [Function.update_of_ne he]; exact continuous_const

theorem vec_off (F : Forest γ s) (t : ℝ≥0) {r : ℝ≥0} (hr : r ∉ jumps F.path) : F.vec t r = pole := ite_eq_right hr

theorem Ps_origin : Ps F F' E' origin = origin := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun e => funext fun r => ?_))
  show Function.update (fun _ _ => pole) s' (fun r => if r ∈ jumps F'.path then pole else pole) e r = pole
  by_cases he : e = s'
  · subst he; simp
  · rw [Function.update_of_ne he]

namespace Twin
variable (T : Twin F F' E E')
include T

theorem contour (hv : v ∈ jumps F.path) : Ps F F' E' (contourPt γ bare F v) = contourPt γ bare F' (E v) := by
  rw [contourPt_eq, contourPt_eq]
  refine pos_ext.2 ⟨(T.coord v hv).symm, fun r => ?_⟩
  simp only [Function.update_self]
  split_ifs with hr
  · obtain ⟨h1, h2⟩ := T.maps' r hr
    rw [← T.vec v hv _ h1, h2]
  · exact (vec_off F' _ hr).symm

theorem disk_pt (hv : v ∈ jumps F.path) (w : Sph) : Ps F F' E' (diskPt γ bare F v w) = diskPt γ bare F' (E v) w := by
  rw [diskPt_eq, diskPt_eq]
  refine pos_ext.2 ⟨(T.coord v hv).symm, fun r => ?_⟩
  simp only [Function.update_self]
  obtain ⟨h3, h4⟩ := T.maps v hv
  split_ifs with hr
  · obtain ⟨h1, h2⟩ := T.maps' r hr
    by_cases he : r = E v
    · subst he; rw [h4, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne he, Function.update_of_ne fun h => he (by rw [← h, h2]), ← T.vec v hv _ h1, h2]
  · rw [Function.update_of_ne fun h => hr (by rw [h]; exact h3), vec_off F' _ hr]

/-- The contour goes to the contour. -/
theorem contour_all (H : Reg F) (H' : Reg F') (hd : ∀ t, t ∈ closure (jumps F.path)) (t : ℝ≥0) :
    ∃ t', Ps F F' E' (contourPt γ bare F t) = contourPt γ bare F' t' := by
  have hc := contourPt_cont H
  have hl : Continuous (lineCoord F.path) := (continuous_fst.comp hc).congr fun t => contourPt_fst t
  set n := lineCoord F.path t + 1 with hn
  have hO : IsOpen {u : ℝ≥0 | lineCoord F.path u < n} := isOpen_lt hl continuous_const
  have h1 : t ∈ closure ({u : ℝ≥0 | lineCoord F.path u < n} ∩ jumps F.path) := hO.inter_closure ⟨show lineCoord F.path t < n by linarith, hd t⟩
  have h2 : Ps F F' E' (contourPt γ bare F t) ∈ closure (contourPt γ bare F' '' {u : ℝ≥0 | lineCoord F'.path u ≤ n}) := by
    refine map_mem_closure (f := fun u => Ps F F' E' (contourPt γ bare F u)) ((Ps_cont F F' E').comp hc) h1 fun u hu => ?_
    exact ⟨E u, (T.coord u hu.2).trans_le (le_of_lt hu.1), (T.contour hu.2).symm⟩
  rw [(stage_compact H' n).isClosed.closure_eq] at h2
  obtain ⟨t', -, h3⟩ := h2
  exact ⟨t', h3.symm⟩

theorem mapsTo (H : Reg F) (H' : Reg F') (hd : ∀ t, t ∈ closure (jumps F.path)) : MapsTo (Ps F F' E') (filled F) (filled F') := by
  intro p hp
  rcases filled_cases H hp with ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩
  · obtain ⟨t', h⟩ := T.contour_all H H' hd t
    rw [h]; exact contour_sub H' t'
  · rw [T.disk_pt hv]
    exact disk_sub H' (T.maps v hv).1 (open_mem F' _ hz)

theorem inv_form (a : ℝ) {f : ℝ≥0 → Sph} (hf : ∀ r ∉ jumps F.path, f r = pole) :
    Ps F' F E (Ps F F' E' (a, (fun _ => pt 0), Function.update (fun _ _ => pole) s f)) = (a, (fun _ => pt 0), Function.update (fun _ _ => pole) s f) := by
  refine pos_ext.2 ⟨rfl, fun r => ?_⟩
  simp only [Ps, Function.update_self]
  split_ifs with h1 h2
  · rw [(T.maps r h1).2]
  · exact absurd (T.maps r h1).1 h2
  · exact (hf r h1).symm

theorem left_inv (H : Reg F) {p : Pos} (hp : p ∈ filled F) : Ps F' F E (Ps F F' E' p) = p := by
  rcases filled_cases H hp with ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩
  · rw [contourPt_eq]; exact T.inv_form _ fun r hr => vec_off F t hr
  · rw [diskPt_eq]
    refine T.inv_form _ fun r hr => ?_
    rw [Function.update_of_ne fun h => hr (by rw [h]; exact hv), vec_off F _ hr]

end Twin

/-! ## The disks as indices -/

theorem only_self (F : Forest γ s) : only s F s = some F := Function.update_self _ _ _

def ix (F : Forest γ s) (v : {v // v ∈ jumps F.path}) : (glued γ bare (only s F)).ι := Sum.inr ⟨(s, v.1), by rw [only_self]; exact v.2⟩

theorem ix_bij (F : Forest γ s) : Function.Bijective (ix F) := by
  refine ⟨fun v v' h => ?_, ?_⟩
  · have h1 := congrArg Subtype.val (Sum.inr.inj h)
    exact Subtype.ext (congrArg Prod.snd h1)
  · rintro (⟨i, hi⟩ | ⟨⟨e, v⟩, hv⟩)
    · exact absurd hi (by simp [bare])
    · by_cases h : e = s
      · subst h
        have hv' : v ∈ jumps F.path := by rw [only_self] at hv; exact hv
        exact ⟨⟨v, hv'⟩, rfl⟩
      · have h1 : only s F e = none := Function.update_of_ne h _ _
        rw [h1] at hv; exact absurd hv (notMem_empty v)

theorem ix_field (F : Forest γ s) (v) : (glued γ bare (only s F)).field (ix F v) = (F.disk v.1).rep := by
  show (only s F s).elim 0 (fun G => (G.disk v.1).rep) = _
  rw [only_self]; rfl

theorem disk_mem (F : Forest γ s) {v : ℝ≥0} {z : ℂ} (hv : v ∈ jumps F.path) (hz : z ∈ points hWin) :
    diskPt γ bare F v (pt z) ∈ pts γ bare (only s F) := Or.inr (Or.inr ⟨s, F, v, z, only_self F, hv, hz, rfl⟩)

theorem ix_chart (F : Forest γ s) (v) {z : ℂ} (hz : z ∈ points hWin) :
    ((glued γ bare (only s F)).chart (ix F v) z : pts γ bare (only s F)) = ⟨diskPt γ bare F v.1 (pt z), disk_mem F v.2 hz⟩ := by
  have h1 : (only s F s).elim origin (fun G => diskPt γ bare G v.1 (pt z)) = diskPt γ bare F v.1 (pt z) := by rw [only_self]; rfl
  show (if h : (only s F s).elim origin (fun G => diskPt γ bare G v.1 (pt z)) ∈ pts γ bare (only s F) then
    (⟨_, h⟩ : pts γ bare (only s F)) else ⟨origin, mem_insert _ _⟩) = _
  rw [dite_eq_left (by rw [h1]; exact disk_mem F v.2 hz)]
  exact Subtype.ext h1

/-- Regular disks and jumps in every interval of times: the bare line with this forest is a well-formed record. -/
theorem wellFormed (H : Reg F) (hd : ∀ t, t ∈ closure (jumps F.path)) : WellFormed (default, only s F) := by
  have hp : Proper F := ⟨H.path, fun u w h => by
      obtain ⟨m, h1, h2⟩ := exists_between h
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (hd m) (Ioo u w) isOpen_Ioo ⟨h1, h2⟩
      exact ⟨v, hv', hv.1.le, hv.2⟩, fun v hv => (H.disk v hv).mass, fun v hv => (H.disk v hv).diffuse⟩
  refine ⟨fun e G h => ?_, .inl rfl⟩
  by_cases he : e = s
  · subst he
    have h : only e F e = some G := h
    rw [only_self] at h; obtain rfl := Option.some.inj h; exact hp
  · have h : only s F e = some G := h
    simp [only, noForest, Function.update_of_ne he] at h

/-- **The same code gives the same surface.** -/
theorem Twin.same (T : Twin F F' E E') (H : Reg F) (H' : Reg F') (hd : ∀ t, t ∈ closure (jumps F.path)) (hd' : ∀ t, t ∈ closure (jumps F'.path)) :
    lineSurf F = lineSurf F' := by
  refine Quot.sound ⟨wellFormed H hd, wellFormed H' hd', bare, bare, rfl, rfl, ?_⟩
  let Φ : filled F ≃ₜ filled F' :=
    { toFun := fun p => ⟨Ps F F' E' p, T.mapsTo H H' hd p.2⟩
      invFun := fun p => ⟨Ps F' F E p, T.symm.mapsTo H' H hd' p.2⟩
      left_inv := fun p => Subtype.ext (T.left_inv H p.2)
      right_inv := fun p => Subtype.ext (T.symm.left_inv H' p.2)
      continuous_toFun := ((Ps_cont F F' E').comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((Ps_cont F' F E).comp continuous_subtype_val).subtype_mk _ }
  let ε : {v // v ∈ jumps F.path} ≃ {v // v ∈ jumps F'.path} :=
    { toFun := fun v => ⟨E v, (T.maps v v.2).1⟩
      invFun := fun v => ⟨E' v, (T.maps' v v.2).1⟩
      left_inv := fun v => Subtype.ext (T.maps v v.2).2
      right_inv := fun v => Subtype.ext (T.maps' v v.2).2 }
  let I := Equiv.ofBijective _ (ix_bij F)
  let I' := Equiv.ofBijective _ (ix_bij F')
  refine ⟨Φ, (I.symm.trans ε).trans I', Subtype.ext (Ps_origin (F := F)), fun i => ⟨id, confOnto_id, ?_, fun z hz => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := I.surjective i
    have h1 : ((I.symm.trans ε).trans I') (I v) = ix F' (ε v) := by simp [I, I']
    rw [chg_id, h1]
    show (glued γ bare (only s F)).field (ix F v) = _
    rw [ix_field, ix_field]
    exact congrArg RDisk.rep (T.disk v v.2).symm
  · obtain ⟨v, rfl⟩ := I.surjective i
    have h1 : ((I.symm.trans ε).trans I') (I v) = ix F' (ε v) := by simp [I, I']
    rw [h1]
    refine (congrArg Φ (ix_chart F v hz)).trans (Eq.trans ?_ (ix_chart F' (ε v) hz).symm)
    exact Subtype.ext (T.disk_pt v.2 (pt z))

end MoT.S27O3
