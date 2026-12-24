import MoT.S27GAA

/-!
# Piece 27.G2: the map from the two filled forests to the wedge (`40-forest` 660-757), deterministic

Main theorem `S27GA.n27_G2`, of.
`welding`: *every* map with the formulas `Glues` and with the right fibres is a `Welding`; so 27.G3 may take any such map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk27 MoT.Sec27 MoT.S27F6 MoT.Pf.S27_G1
open MoT.Sec27G1 (Linked recPath IsCut)

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {z : ℝ≥0 → ℝ × ℝ} {ℓ : ℝ≥0 → ℝ≥0} {b : ℝ≥0 → Pos}
  {α : ℝ≥0 → ℝ≥0 → Sph} {idx : ℝ≥0 → ℕ} {emb : ℝ≥0 → SphereMap} {s : Side} {v u : ℝ≥0} {φ : Side → Pos → Pos}

/-- **Proper.** Bounded visits have bounded labels. -/
theorem glue_proper (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (s : Side) {K : Set Pos}
    (hK : K ⊆ pts γ (forget m) (noForest γ)) (hc : IsCompact K) : IsCompact (filled (F s) ∩ φ s ⁻¹' K) := by
  obtain ⟨M, hM⟩ := (C.trace.proper K hK hc).bddAbove
  refine (filled_stage (C.reg s) (lineCoord (F s).path (ℓ M))).of_isClosed_subset
    ((glue_cont C G s).preimage_isClosed_of_isClosed (filled_closed (C.reg s)) hc.isClosed) ?_
  rintro p ⟨hp, hpK⟩
  obtain ⟨u, hu⟩ := cases_time C hp
  refine ⟨hp, at_stage C hu (hM ?_)⟩
  show b u ∈ K
  rw [← glue_at G hu]; exact hpK

/-- **The banks.** `T_{τ-}` is a record of depth `y`, for `τ` the passage time of the line. -/
theorem glue_line (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (s : Side) {y : ℝ} (hy : 0 ≤ y) :
    φ s (linePos γ bare (F s) y) = (0, bankVec γ (forget m) s y, fun _ _ => pole) := by
  have hx := (C.reg s).path
  obtain ⟨-, h1, h2⟩ := Pf.S27_F5.lineTime_spec hx hy
  unfold linePos
  rw [G.contour]
  set τ := lineTime (F s).path y
  have hL : ∀ v, Function.leftLim (F s).path v = coord s (z (invL ℓ v)) := fun v => by rw [C.path s]; exact leftLim_rec C.cut s v
  have hlow : ∀ v ≤ τ, -y ≤ coord s (z (invL ℓ v)) := fun v hv => by
    rw [← hL, ← h2]; exact Pf.S27_F5.infOn_zero_le_leftLim hx hv
  rw [← ends C]
  refine C.trace.bank s _ y hy (le_antisymm ?_ (hlow τ le_rfl)) fun u hu => ?_
  · rw [← hL, ← h1]; exact Pf.S27_F5.leftLim_le hx τ
  · refine (hlow (ℓ u) ?_).trans (opening_le C.cut s u)
    exact (C.cut.clock.mono hu).trans_eq (clock_invL C.cut.clock τ)

/-- The open disk of a jump goes to the component filled in this gap. -/
theorem glue_disk (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (hv : v ∈ jumps (F s).path) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    φ s (diskPt γ bare (F s) v (pt w)) = beadPt (forget m) (idx v) (emb v (pt w)) := by
  have hg := gap C hv
  obtain ⟨u, hu, e⟩ : pt w ∈ α v '' Icc (invL ℓ v) (invR ℓ v) := by
    rw [C.disks.onto v hg]; exact subset_closure (mem_image_of_mem pt hw)
  rw [← e, G.disk s v hv u hu, C.disks.lift v hg u hu]

theorem glue_disk_image (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (hv : v ∈ jumps (F s).path) :
    (fun w => φ s (diskPt γ bare (F s) v (pt w))) '' IGBlueprint.H = beadPt (forget m) (idx v) '' (emb v '' half) := by
  unfold half
  rw [image_image, image_image]
  exact image_congr fun w hw => glue_disk C G hv hw

/-- An inner point of a bead determines the bead and the point. -/
theorem beadPt_inj {r : RawChain HField} {i j : ℕ} {w w' : Sph} (hw : w ∈ half) (_hw' : w' ∈ half) (h : beadPt r i w = beadPt r j w') :
    i = j ∧ w = w' := by
  have h1 : w = if i = j then w' else if (r i).isSome ∧ lab r i < lab r j then pole else pt 0 := by
    have := congrFun (congrArg (fun p : Pos => p.2.1) h) i
    simpa [beadPt] using this
  by_cases e : i = j
  · rw [ite_eq_left e] at h1; exact ⟨e, h1⟩
  · rw [ite_eq_right e] at h1
    obtain ⟨x, hx, rfl⟩ := hw
    exfalso
    split_ifs at h1
    · exact OnePoint.coe_ne_infty _ h1
    · obtain rfl : x = 0 := OnePoint.coe_injective h1
      exact lt_irrefl (0 : ℝ) hx

theorem beadPt_image {r : RawChain HField} {i j : ℕ} {U V : Set Sph} (hU : U ⊆ half) (hV : V ⊆ half) (hne : U.Nonempty)
    (h : beadPt r i '' U = beadPt r j '' V) : i = j ∧ U = V := by
  have key : ∀ {i j : ℕ} {U V : Set Sph}, U ⊆ half → V ⊆ half → beadPt r i '' U = beadPt r j '' V → ∀ w ∈ U, i = j ∧ w ∈ V := by
    intro i j U V hU hV h w hw
    obtain ⟨w', hw', e⟩ : beadPt r i w ∈ beadPt r j '' V := h ▸ mem_image_of_mem _ hw
    obtain ⟨h1, rfl⟩ := beadPt_inj (hU hw) (hV hw') e.symm
    exact ⟨h1, hw'⟩
  obtain ⟨w, hw⟩ := hne
  exact ⟨(key hU hV h w hw).1, Subset.antisymm (fun w hw => (key hU hV h w hw).2) fun w hw => (key hV hU h.symm w hw).2⟩

theorem comp_sub {A U : Set Sph} (h : IsComp A U) : U ⊆ A ∧ U.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨connectedComponentIn_subset _ _, x, mem_connectedComponentIn hx⟩

/-- **Every map with the formulas `Glues` and the right fibres is a welding.** -/
theorem welding (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (hφ : Fibres γ F φ) : Welding γ m F φ where
  maps s p hp := by
    obtain ⟨u, hu⟩ := cases_time C hp
    rw [glue_at G hu]; exact C.trace.maps u
  cont := glue_cont C G
  proper s _ hK hc := glue_proper C G s hK hc
  onto w hw := by
    obtain ⟨u, rfl⟩ := C.trace.onto w hw
    obtain ⟨s, p, hp⟩ := time_cases C u
    exact ⟨s, p, at_filled C hp, glue_at G hp⟩
  fibres := hφ
  line s _ hy := glue_line C G s hy
  disks s v hv := by
    obtain ⟨l, h, c, h1, h2, h3, h4⟩ := C.disks.face v (gap C hv)
    exact ⟨idx v, l, h, c, h1, emb v '' half, emb v, h2, h3, h4 s hv, fun w hw => glue_disk C G hv hw⟩
  once i l h c hi U hU := by
    obtain ⟨v, ⟨hv, rfl, rfl⟩, huniq⟩ := C.disks.once i l h c hi U hU
    obtain ⟨s, hs⟩ := side_exists C hv
    refine ⟨(s, v), ⟨hs, glue_disk_image C G hs⟩, ?_⟩
    rintro ⟨s', v'⟩ ⟨hs', he⟩
    have hg := gap C hs'
    obtain ⟨l', h', c', -, h2, -⟩ := C.disks.face v' hg
    have he' := (glue_disk_image C G hs').symm.trans he
    obtain ⟨e1, e2⟩ := beadPt_image ((comp_sub h2).1.trans sdiff_subset) ((comp_sub hU).1.trans sdiff_subset) (comp_sub h2).2 he'
    obtain rfl : v' = v := huniq v' ⟨hg, e1, e2⟩
    obtain rfl : s' = s := side_unique C hs hs'
    rfl
  chord i l h c hi := by
    obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := C.trace.chord i l h c hi
    exact ⟨θ, h1, h2, h3, h4, h5, fun v => by rw [G.contour]; exact h6 v⟩

/-- **27.G2, the map from the two forests to the wedge** (`40-forest` 660-757), deterministic. There is a map with the formulas `Glues`, and
it has every property of `Welding` except possibly the fibres: continuous, proper, onto, banks by length, disks, chord. -/
theorem n27_G2 (H : HalfCut γ m F z ℓ b α idx emb) : ∃ φ, Glues γ F ℓ b α φ ∧ (Fibres γ F φ → Welding γ m F φ) := by
  obtain ⟨φ, G⟩ := exists_glues H
  exact ⟨φ, G, welding H G⟩

end MoT.S27GA
