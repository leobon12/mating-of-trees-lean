import MoT.S27F6H

/-!
# Piece 27.O1, part E: an equivalence of the surfaces as a map of the filled forests (deterministic)

`Iso F F' φ φ' E`: `φ` maps the filled forest of `F` homeomorphically onto that of `F'` (inverse `φ'`), and the open disk of `v` conformally onto that
of `E v`. `iso_of_same`: this is what `SameBeaded` says. `Iso.disk`: closed disks go to closed disks. `Iso.contour`: the contour goes to the contour.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.For MoT.S27F6

variable {γ : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {v t : ℝ≥0}

structure Iso (F F' : Forest γ s) (φ φ' : Pos → Pos) (E : ℝ≥0 → ℝ≥0) : Prop where
  maps : MapsTo φ (filled F) (filled F')
  maps' : MapsTo φ' (filled F') (filled F)
  left : ∀ p ∈ filled F, φ' (φ p) = p
  right : ∀ p ∈ filled F', φ (φ' p) = p
  cont : ContinuousOn φ (filled F)
  cont' : ContinuousOn φ' (filled F')
  start : φ origin = origin
  bij : BijOn E (jumps F.path) (jumps F'.path)
  chart : ∀ v ∈ jumps F.path, ∃ ψ : ℂ → ℂ, ConfOnto ψ hWin hWin ∧ (F.disk v).rep = chg γ hWin ψ (F'.disk (E v)).rep ∧
    ∀ z ∈ points hWin, φ (diskPt γ bare F v (pt z)) = diskPt γ bare F' (E v) (pt (ψ z))

/-! ## The parts of a filled forest -/

theorem disk_sub (H : Reg F) (hv : v ∈ jumps F.path) : closedDisk F v ⊆ filled F := by
  rw [filled_eq H]
  exact fun p hp => Or.inr (mem_iUnion₂.2 ⟨v, hv, hp⟩)

theorem contour_sub (H : Reg F) (t : ℝ≥0) : contourPt γ bare F t ∈ filled F := by
  rw [filled_eq H]; exact Or.inl (mem_range_self t)

theorem open_mem (F : Forest γ s) (v : ℝ≥0) {z : ℂ} (hz : z ∈ points hWin) : diskPt γ bare F v (pt z) ∈ closedDisk F v :=
  mem_image_of_mem _ (subset_closure (mem_image_of_mem pt hz))

theorem diskPt_inj {w w' : Sph} (h : diskPt γ bare F v w = diskPt γ bare F v w') : w = w' := by
  rw [diskPt_eq, diskPt_eq, pos_ext] at h
  simpa using h.2 v

theorem open_off (H : Reg F) (hv : v ∈ jumps F.path) {z : ℂ} (hz : z ∈ points hWin) (t : ℝ≥0) :
    diskPt γ bare F v (pt z) ≠ contourPt γ bare F t := by
  intro h
  have h1 : diskPt γ bare F v (pt z) ∈ closedDisk F v ∩ range (contourPt γ bare F) := ⟨open_mem F v hz, t, h.symm⟩
  rw [disk_circle H hv] at h1
  obtain ⟨u, hu, he⟩ := h1
  dsimp only at he
  rw [← diskPt_circle H hv hu] at he
  have h2 := mem_image_of_mem (F.onCircle v) hu
  rw [onCircle_image H hv, diskPt_inj he] at h2
  have hz' : (0 : ℝ) < z.im := hz
  rcases h2 with h2 | ⟨y, hy⟩
  · exact OnePoint.coe_ne_infty z h2
  · have h3 : (y : ℂ) = z := OnePoint.coe_injective hy
    rw [← h3, Complex.ofReal_im] at hz'
    exact lt_irrefl _ hz'

theorem filled_cases (H : Reg F) {p : Pos} (hp : p ∈ filled F) :
    (∃ t, p = contourPt γ bare F t) ∨ ∃ v ∈ jumps F.path, ∃ z ∈ points hWin, p = diskPt γ bare F v (pt z) := by
  rw [filled_eq H] at hp
  rcases hp with ⟨t, rfl⟩ | hp
  · exact Or.inl ⟨t, rfl⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_iUnion₂.1 hp
  rcases closure_cases hw with h | ⟨z, hz, rfl⟩
  · rw [← onCircle_image H hv] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact Or.inl ⟨_, diskPt_circle H hv hu⟩
  · exact Or.inr ⟨v, hv, z, hz, rfl⟩

/-! ## The images -/

theorem clos_maps {f : Pos → Pos} {S D : Set Pos} (hf : ContinuousOn f S) (hS : closedDisk F v ⊆ S) (hD : IsClosed D)
    (h : ∀ z ∈ points hWin, f (diskPt γ bare F v (pt z)) ∈ D) : MapsTo f (closedDisk F v) D := by
  rintro _ ⟨w, hw, rfl⟩
  have h1 : MapsTo (fun w => f (diskPt γ bare F v w)) (closure (pt '' {z : ℂ | 0 < z.im})) (closure D) := by
    refine MapsTo.closure_of_continuousOn (s := pt '' {z : ℂ | 0 < z.im}) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact h z hz
    · exact hf.comp (diskPt_cont F v).continuousOn fun w hw => hS (mem_image_of_mem _ hw)
  exact hD.closure_eq ▸ h1 hw

theorem Iso.disk (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F') (hv : v ∈ jumps F.path) :
    MapsTo φ (closedDisk F v) (closedDisk F' (E v)) ∧ MapsTo φ' (closedDisk F' (E v)) (closedDisk F v) := by
  obtain ⟨ψ, h1, -, h2⟩ := I.chart v hv
  refine ⟨clos_maps I.cont (disk_sub H hv) (closedDisk_compact F' _).isClosed fun z hz => ?_,
    clos_maps I.cont' (disk_sub H' (I.bij.mapsTo hv)) (closedDisk_compact F _).isClosed fun z hz => ?_⟩
  · rw [h2 z hz]; exact open_mem F' _ (h1.2.mapsTo hz)
  · obtain ⟨y, hy, rfl⟩ := h1.2.surjOn hz
    rw [← h2 y hy, I.left _ (disk_sub H hv (open_mem F v hy))]
    exact open_mem F v hy

theorem Iso.contour (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F') (t : ℝ≥0) :
    (∃ t', φ (contourPt γ bare F t) = contourPt γ bare F' t') ∧ ∃ t', φ' (contourPt γ bare F' t) = contourPt γ bare F t' := by
  constructor
  · rcases filled_cases H' (I.maps (contour_sub H t)) with h | ⟨v', hv', z', hz', h⟩
    · exact h
    obtain ⟨v, hv, rfl⟩ := I.bij.surjOn hv'
    obtain ⟨ψ, h1, -, h2⟩ := I.chart v hv
    obtain ⟨z, hz, rfl⟩ := h1.2.surjOn hz'
    have h3 := congrArg φ' (h.trans (h2 z hz).symm)
    rw [I.left _ (contour_sub H t), I.left _ (disk_sub H hv (open_mem F v hz))] at h3
    exact absurd h3.symm (open_off H hv hz t)
  · rcases filled_cases H (I.maps' (contour_sub H' t)) with h | ⟨v, hv, z, hz, h⟩
    · exact h
    obtain ⟨ψ, h1, -, h2⟩ := I.chart v hv
    have h3 := congrArg φ h
    rw [I.right _ (contour_sub H' t), h2 z hz] at h3
    exact absurd h3.symm (open_off H' (I.bij.mapsTo hv) (h1.2.mapsTo hz) t)

/-- The homeomorphism of the looptrees. -/
theorem Iso.loop (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F') : ∃ Θ : Looptree F.path ≃ₜ Looptree F'.path, ∀ t t',
    Θ (Lev.contour F.path t) = Lev.contour F'.path t' ↔ φ (contourPt γ bare F t) = contourPt γ bare F' t' := by
  obtain ⟨e, he, h⟩ := embeds H
  obtain ⟨e', he', h'⟩ := embeds H'
  have k : ∀ z, ∃ z', e' z' = φ (e z) := fun z => by
    obtain ⟨t, rfl⟩ := contour_surj z
    obtain ⟨t', ht⟩ := (I.contour H H' t).1
    exact ⟨Lev.contour F'.path t', by rw [h, h', ht]⟩
  have k' : ∀ z, ∃ z', e z' = φ' (e' z) := fun z => by
    obtain ⟨t, rfl⟩ := contour_surj z
    obtain ⟨t', ht⟩ := (I.contour H H' t).2
    exact ⟨Lev.contour F.path t', by rw [h, h', ht]⟩
  have m : ∀ z, e z ∈ filled F := fun z => by obtain ⟨t, rfl⟩ := contour_surj z; rw [h]; exact contour_sub H t
  have m' : ∀ z, e' z ∈ filled F' := fun z => by obtain ⟨t, rfl⟩ := contour_surj z; rw [h']; exact contour_sub H' t
  choose θ hθ using k
  choose θ' hθ' using k'
  refine ⟨⟨⟨θ, θ', fun z => he.injective ?_, fun z => he'.injective ?_⟩, ?_, ?_⟩, fun t t' => ?_⟩
  · rw [hθ', hθ, I.left _ (m z)]
  · rw [hθ, hθ', I.right _ (m' z)]
  · refine he'.isInducing.continuous_iff.2 ?_
    rw [show e' ∘ θ = φ ∘ e from funext hθ]
    exact I.cont.comp_continuous he.continuous m
  · refine he.isInducing.continuous_iff.2 ?_
    rw [show e ∘ θ' = φ' ∘ e' from funext hθ']
    exact I.cont'.comp_continuous he'.continuous m'
  · show θ _ = _ ↔ _
    rw [← he'.injective.eq_iff, hθ, h, h']

/-! ## From the equivalence of beaded surfaces -/

theorem bare_of {r : RawChain HField} (h : plainBeads γ r = default) : r = bare := by
  obtain ⟨e, -, -⟩ : SameChain (r.map (Bead.of γ)) (fun _ => none) := Quotient.exact h
  funext n
  by_contra hn
  have h1 : (r.map (Bead.of γ) n).isSome := by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hn
    simp [RawChain.map, hq]
  have := (e ⟨n, h1⟩).2
  simp at this

theorem iso_of_same (h : SameBeaded γ (glued γ bare (only s F)) (glued γ bare (only s F'))) : ∃ φ φ' E, Iso F F' φ φ' E := by
  obtain ⟨Φ, e, hm, hc⟩ := h
  have hs : ∀ G : Forest γ s, only s G s = some G := fun G => Function.update_self _ _ _
  -- the disks as indices
  let ix : (G : Forest γ s) → {v // v ∈ jumps G.path} → (glued γ bare (only s G)).ι := fun G v =>
    Sum.inr ⟨(s, v.1), by rw [hs]; exact v.2⟩
  have ix_surj : ∀ (G : Forest γ s) i, ∃ v, ix G v = i := by
    rintro G (⟨i, hi⟩ | ⟨⟨s', v⟩, hv⟩)
    · exact absurd hi (by simp [bare])
    · by_cases h : s' = s
      · subst h
        have hv' : v ∈ jumps G.path := by rw [hs] at hv; exact hv
        exact ⟨⟨v, hv'⟩, rfl⟩
      · have h1 : only s G s' = none := Function.update_of_ne h _ _
        rw [h1] at hv; exact absurd hv (notMem_empty v)
  have ix_inj : ∀ (G : Forest γ s) v v', ix G v = ix G v' → v = v' := fun G v v' h => by
    have h1 := congrArg Subtype.val (Sum.inr.inj h)
    exact Subtype.ext (congrArg Prod.snd h1)
  have ix_field : ∀ (G : Forest γ s) v, (glued γ bare (only s G)).field (ix G v) = (G.disk v.1).rep := fun G v => by
    show (only s G s).elim 0 (fun G => (G.disk v.1).rep) = _
    rw [hs]; rfl
  have mem : ∀ (G : Forest γ s) v z, v ∈ jumps G.path → z ∈ points hWin → diskPt γ bare G v (pt z) ∈ pts γ bare (only s G) :=
    fun G v z hv hz => Or.inr (Or.inr ⟨s, G, v, z, hs G, hv, hz, rfl⟩)
  have ix_chart : ∀ (G : Forest γ s) v z (hz : z ∈ points hWin),
      ((glued γ bare (only s G)).chart (ix G v) z : pts γ bare (only s G)) = ⟨diskPt γ bare G v.1 (pt z), mem G _ z v.2 hz⟩ := fun G v z hz => by
    have h1 : (only s G s).elim origin (fun G => diskPt γ bare G v.1 (pt z)) = diskPt γ bare G v.1 (pt z) := by rw [hs]; rfl
    show (if h : (only s G s).elim origin (fun G => diskPt γ bare G v.1 (pt z)) ∈ pts γ bare (only s G) then
      (⟨_, h⟩ : pts γ bare (only s G)) else ⟨origin, mem_insert _ _⟩) = _
    rw [dite_eq_left (by rw [h1]; exact mem G _ z v.2 hz)]
    exact Subtype.ext h1
  choose T hT using fun v => ix_surj F' (e (ix F v))
  let Ψ : filled F ≃ₜ filled F' := Φ
  refine ⟨fun p => if h : p ∈ filled F then Ψ ⟨p, h⟩ else p, fun p => if h : p ∈ filled F' then Ψ.symm ⟨p, h⟩ else p,
    fun v => if h : v ∈ jumps F.path then (T ⟨v, h⟩).1 else v, ?_⟩
  have e1 : ∀ p (h : p ∈ filled F), (if h : p ∈ filled F then (Ψ ⟨p, h⟩ : Pos) else p) = Ψ ⟨p, h⟩ := fun p h => dite_eq_left h
  have e2 : ∀ p (h : p ∈ filled F'), (if h : p ∈ filled F' then (Ψ.symm ⟨p, h⟩ : Pos) else p) = Ψ.symm ⟨p, h⟩ := fun p h => dite_eq_left h
  have e3 : ∀ v (h : v ∈ jumps F.path), (if h : v ∈ jumps F.path then (T ⟨v, h⟩).1 else v) = (T ⟨v, h⟩).1 := fun v h => dite_eq_left h
  constructor
  · intro p hp; dsimp only; rw [e1 p hp]; exact (Ψ _).2
  · intro p hp; dsimp only; rw [e2 p hp]; exact (Ψ.symm _).2
  · intro p hp; rw [e1 p hp, e2 _ (Ψ _).2]; simp
  · intro p hp; rw [e2 p hp, e1 _ (Ψ.symm _).2]; simp
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp Ψ.continuous).congr fun p => ?_)
    exact (e1 p.1 p.2).symm
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp Ψ.symm.continuous).congr fun p => ?_)
    exact (e2 p.1 p.2).symm
  · rw [e1 origin (mem_insert _ _)]
    exact congrArg Subtype.val hm
  · refine ⟨fun v hv => ?_, fun v hv v' hv' he => ?_, fun v' hv' => ?_⟩
    · dsimp only; rw [e3 v hv]; exact (T ⟨v, hv⟩).2
    · dsimp only at he
      rw [e3 v hv, e3 v' hv'] at he
      have h1 : e (ix F ⟨v, hv⟩) = e (ix F ⟨v', hv'⟩) := by rw [← hT, ← hT, Subtype.ext he]
      exact congrArg Subtype.val (ix_inj F _ _ (e.injective h1))
    · obtain ⟨v, hv⟩ := ix_surj F (e.symm (ix F' ⟨v', hv'⟩))
      refine ⟨v.1, v.2, ?_⟩
      dsimp only
      rw [e3 v.1 v.2]
      have h1 : ix F' (T v) = ix F' ⟨v', hv'⟩ := by rw [hT, hv, e.apply_symm_apply]
      exact congrArg Subtype.val (ix_inj F' _ _ h1)
  · intro v hv
    obtain ⟨ψ, h1, h2, h3⟩ := hc (ix F ⟨v, hv⟩)
    refine ⟨ψ, h1, ?_, fun z hz => ?_⟩
    · rw [e3 v hv]
      rwa [← hT, ix_field, ix_field] at h2
    · rw [e3 v hv, e1 _ (mem F v z hv hz)]
      have h4 := h3 z hz
      rw [← hT, ix_chart F' _ _ (h1.2.mapsTo hz), ix_chart F _ _ hz] at h4
      exact congrArg Subtype.val h4

end MoT.S27OA
