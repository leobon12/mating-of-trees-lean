import MoT.S28C3B
import MoT.Sk28Def

/-!
# Pieces 29.N3c, 33.J1, part B: the disks of the welding (deterministic)

`Glue γ x t d φ`: the data of 29.N1 (contour time `t`, list `d` of the middle, gluing `φ`). `Idx … U s v`: the component `U` is the disk of the jump `v` of
the forest of side `s` in the gluing. `exists_idx`: every component which is not outside the walls has an index; `Idx.unique`: only one component has a given
index; `Idx.touch`: if a boundary point of `U` is visited once, at the capacity time `t u₀`, then the contour is at the time `u₀` at the point of the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem one_some {i : ℕ} {l : ℝ} {h' : HField} {c' : Fin 1 → Curve} (H : one x i = some (l, h', c')) : i = 0 ∧ h' = x.1 ∧ c' = fun _ => x.2 := by
  by_cases hi : i = 0
  · subst hi
    have h1 : one x 0 = some ((0 : ℝ), x.1, fun _ : Fin 1 => x.2) := by simp [one, RawChain.single]
    rw [h1] at H; simp only [Option.some.injEq, Prod.mk.injEq] at H; exact ⟨rfl, H.2.1.symm, H.2.2.symm⟩
  · simp [one, RawChain.single, hi] at H

/-- The data of 29.N1 on one sample. -/
structure Glue (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) : Prop where
  drives : Drives (capOf x.2) x.2
  shape : WallShape x.2
  time : ContourTime γ x t
  list : d.Of γ half midWalls (one x)
  out : forget (mid γ (one x)) = d.out
  weld : Welding γ (mid γ (one x)) (forestOf γ x) φ
  bead : ∀ n l g b, mid γ (one x) n = some (l, g, b) →
    (IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = x.2.inBlock (d.piece n).U) ∧
    ∀ v, let y := (φ .left (contourPt γ bare (forestOf γ x .left) v)).2.1 n
      y ≠ pt 0 → y ≠ pole → pt ((capOf x.2).η (t v)) = (d.piece n).F y

theorem exists_glue (hd : Drives (capOf x.2) x.2) (hs : WallShape x.2) (ht : ContourTime γ x t) : ∃ d φ, Glue γ x t d φ := by
  obtain ⟨d, φ, h1, h2, h3, h4⟩ := ht.run
  exact ⟨d, φ, ⟨hd, hs, ht, h1, h2, h3, h4⟩⟩

variable (W : Glue γ x t d φ) {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve}
include W

theorem Glue.piece (hn : mid γ (one x) n = some (l, g, b)) :
    IsPiece half (wall x.2) (d.piece n) ∧ g = chg γ hWin (localCoord (d.piece n).F) x.1 := by
  have h1 : d.out n = some (l, g) := by rw [← W.out, forget, RawChain.map, hn]; rfl
  obtain ⟨l', h', c', h2, h3, h4⟩ := W.list.1 n l g h1
  obtain ⟨-, rfl, rfl⟩ := one_some h2
  exact ⟨h3, h4⟩

omit W in
theorem bead_some (hn : mid γ (one x) n = some (l, g, b)) : (forget (mid γ (one x)) n).isSome := by
  rw [forget, RawChain.map, hn]; rfl

omit W in
theorem piece_closed {p : Piece} (hp : IsPiece half (wall x.2) p) : p.U ⊆ half := by
  obtain ⟨⟨z, -, e⟩, -⟩ := hp; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- The curve of a bead is the part of the chord, read in the chart. -/
theorem Glue.trace (hn : mid γ (one x) n = some (l, g, b)) : (b 0).trace = (pieceRead (d.piece n) x.2).trace := by
  obtain ⟨hp, -⟩ := W.piece hn
  obtain ⟨⟨h1, h2⟩, -⟩ := W.bead n l g b hn
  have hi := S28C3.piece_inj W.shape hp
  have hE := (hp.2 .left).1.1
  have h3 : (x.2.inBlock (d.piece n).U).trace = (d.piece n).F '' (b 0).trace := by
    rw [← h2]; exact N61_3Fin.map_trace (hE.2.mono h1.2.2)
  have hcl := N77_3Fin.closure_eq hE
  have hinv : ContinuousOn (InverseOn (d.piece n).F (closure half)) (closure (d.piece n).U) := by
    rw [hcl]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hE.2 hi
  obtain ⟨-, -, -, hsub⟩ := W.shape.through _ hp
  have h4 : (pieceRead (d.piece n) x.2).trace = InverseOn (d.piece n).F (closure half) '' (x.2.inBlock (d.piece n).U).trace :=
    N61_3Fin.map_trace (hinv.mono hsub)
  rw [h4, h3, image_image]
  have h5 : ∀ y ∈ (b 0).trace, InverseOn (d.piece n).F (closure half) ((d.piece n).F y) = y := fun y hy => by
    obtain ⟨k1, k2⟩ := N14_1.inverseOn_spec (f := (d.piece n).F) (K := closure half) ⟨y, h1.2.2 hy, rfl⟩
    exact hi k1 (h1.2.2 hy) k2
  exact (image_congr h5).trans (image_id' _) |>.symm

/-- **The component `U` is the disk of the jump `v` of the forest of side `s`.** `n` is the bead of the middle, `G` the chart of `U` read in this bead. -/
structure Idx (γ : ℝ) (x : HField × Curve) (d : CutData) (φ : Side → Pos → Pos) (U : Region) (s : Side) (v : ℝ≥0) (n : ℕ) (l : ℝ) (g : HField)
    (b : Fin 1 → Curve) (G : SphereMap) : Prop where
  jump : v ∈ Lev.jumps (forestOf γ x s).path
  bead : mid γ (one x) n = some (l, g, b)
  sub : U ⊆ (d.piece n).U
  comp : IsComp (half \ (b 0).trace) (half ∩ (d.piece n).F ⁻¹' U)
  chart : Extended G half (half ∩ (d.piece n).F ⁻¹' U)
  rep : ((forestOf γ x s).disk v).rep = chg γ hWin (localCoord G) g
  disk : ∀ z ∈ IGBlueprint.H, φ s (diskPt γ bare (forestOf γ x s) v (pt z)) = beadPt (forget (mid γ (one x))) n (G (pt z))

omit W in
theorem beadPt_inj {r : RawChain HField} {i j : ℕ} {w w' : Sph} (h : beadPt r i w = beadPt r j w') (h0 : w ≠ pt 0) (h1 : w ≠ pole) : i = j ∧ w = w' := by
  have h2 := congrFun (congrArg (fun q : Pos => q.2.1) h) i
  have h3 : w = if i = j then w' else if (r i).isSome ∧ lab r i < lab r j then pole else pt 0 := by simpa [beadPt] using h2
  by_cases hij : i = j
  · rw [ite_eq_left hij] at h3; exact ⟨hij, h3⟩
  · rw [ite_eq_right hij] at h3
    split_ifs at h3
    · exact absurd h3 h1
    · exact absurd h3 h0

omit W in
theorem half_ne {w : Sph} (hw : w ∈ half) : w ≠ pt 0 ∧ w ≠ pole := by
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨fun h => ?_, OnePoint.coe_ne_infty z⟩
  rw [pt_inj h] at hz
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

theorem exists_idx {U : Region} (hU : IsComp (half \ x.2.trace) U) (hO : ∀ s, ¬ Outer x.2 s U) :
    ∃ s v n l g b G, Idx γ x d φ U s v n l g b G := by
  obtain ⟨h1, -, -⟩ := S28C3.kinds W.shape hU
  obtain ⟨p, hp, hUp⟩ := (h1.resolve_left (hO _)).resolve_left (hO _)
  obtain ⟨n, h2, -, h3⟩ := W.list.2.2.1 0 0 x.1 (fun _ => x.2) (by simp [one, RawChain.single]) p hp
  have h4 : (mid γ (one x) n).isSome := by rw [← W.out, forget, RawChain.map] at h2; simpa using h2
  obtain ⟨⟨l, g, b⟩, hn⟩ := Option.isSome_iff_exists.1 h4
  obtain ⟨hq, -⟩ := W.piece hn
  have hsub : U ⊆ (d.piece n).U := h3.symm ▸ hUp
  have hC : IsComp (half \ (b 0).trace) (half ∩ (d.piece n).F ⁻¹' U) := by
    rw [W.trace hn]; exact (S28C3.inner W.shape hq hsub).1 hU
  obtain ⟨⟨s, v⟩, ⟨hv, himg⟩, -⟩ := W.weld.once n l g b hn _ hC
  obtain ⟨i, l', g', b', hi, U', G, hU', hG, hrep, hdisk⟩ := W.weld.disks s v hv
  have hGi : G '' half = U' := hG.1.2.2.1.image_eq
  have h5 : beadPt (forget (mid γ (one x))) i '' U' = beadPt (forget (mid γ (one x))) n '' (half ∩ (d.piece n).F ⁻¹' U) := by
    rw [← himg, ← hGi]
    ext q
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨z, hz, hdisk z hz⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (hdisk z hz).symm⟩
  have hU'h : U' ⊆ half := by obtain ⟨z, -, e⟩ := hU'; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hin : i = n := by
    obtain ⟨z, hz, e⟩ := hU'
    have hz' : z ∈ U' := e ▸ mem_connectedComponentIn hz
    obtain ⟨w, -, hw⟩ := h5 ▸ mem_image_of_mem (beadPt (forget (mid γ (one x))) i) hz'
    exact (beadPt_inj hw.symm (half_ne (hU'h hz')).1 (half_ne (hU'h hz')).2).1
  subst hin
  have h6 : U' = half ∩ (d.piece i).F ⁻¹' U := by
    refine Subset.antisymm (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨w, hw, e⟩ := h5 ▸ mem_image_of_mem (beadPt (forget (mid γ (one x))) i) hq
      rw [(beadPt_inj e.symm (half_ne (hU'h hq)).1 (half_ne (hU'h hq)).2).2]; exact hw
    · obtain ⟨w, hw, e⟩ := h5.symm ▸ mem_image_of_mem (beadPt (forget (mid γ (one x))) i) hq
      rw [(beadPt_inj e.symm (half_ne hq.1).1 (half_ne hq.1).2).2]; exact hw
  rw [hn] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl, rfl⟩ := hi
  exact ⟨s, v, i, l, g, b, G, hv, hn, hsub, hC, h6 ▸ hG, hrep, hdisk⟩

variable {U U' : Region} {s : Side} {v : ℝ≥0} {G : SphereMap}

theorem Idx.image (I : Idx γ x d φ U s v n l g b G) : (d.piece n).F '' (half ∩ (d.piece n).F ⁻¹' U) = U := by
  have hb := (W.piece I.bead).1.2 .left |>.1.1.1.2.2.1
  refine Subset.antisymm (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) fun q hq => ?_
  obtain ⟨w, hw, rfl⟩ := hb.surjOn (I.sub hq)
  exact ⟨w, ⟨hw, hq⟩, rfl⟩

/-- **One index, one component.** -/
theorem Idx.unique {n' : ℕ} {l' : ℝ} {g' : HField} {b' : Fin 1 → Curve} {G' : SphereMap} (I : Idx γ x d φ U s v n l g b G)
    (I' : Idx γ x d φ U' s v n' l' g' b' G') : U = U' := by
  have key : ∀ z ∈ IGBlueprint.H, n = n' ∧ G (pt z) = G' (pt z) := fun z hz => by
    have h1 := (I.disk z hz).symm.trans (I'.disk z hz)
    have h2 := half_ne (I.chart.1.2.2.1.mapsTo ⟨z, hz, rfl⟩).1
    exact beadPt_inj h1 h2.1 h2.2
  obtain rfl := (key Complex.I (by show (0 : ℝ) < Complex.I.im; simp)).1
  rw [← I.image W, ← I'.image W, ← I.chart.1.2.2.1.image_eq, ← I'.chart.1.2.2.1.image_eq]
  congr 1
  exact image_congr (by rintro _ ⟨z, hz, rfl⟩; exact (key z hz).2)

/-- The chart of `U` in the plane of the chord. -/
theorem Idx.extended (I : Idx γ x d φ U s v n l g b G) (hU : IsRegion U) : Extended ((d.piece n).F ∘ G) half U := by
  have hE := ((W.piece I.bead).1.2 .left).1.1
  have hG := I.chart
  have hm : MapsTo G half half := fun q hq => (hG.1.2.2.1.mapsTo hq).1
  have hcl : MapsTo G (closure half) (closure half) := fun q hq => by
    have h1 : G q ∈ closure (half ∩ (d.piece n).F ⁻¹' U) := by rw [N77_3Fin.closure_eq hG]; exact mem_image_of_mem _ hq
    exact closure_mono inter_subset_left h1
  have hb : BijOn (d.piece n).F (half ∩ (d.piece n).F ⁻¹' U) U := by
    refine ⟨fun q hq => hq.2, hE.1.2.2.1.injOn.mono inter_subset_left, ?_⟩
    have := I.image W
    intro q hq; rw [← this] at hq; exact hq
  refine ⟨⟨hG.1.1, hU, hb.comp hG.1.2.2.1, hE.1.2.2.2.1.comp hG.1.2.2.2.1 hm, fun z hz hne => ?_⟩, hE.2.comp hG.2 hcl⟩
  obtain ⟨w, hw, e⟩ := hm hz
  have h1 : DifferentiableAt ℂ (localCoord G) z := hG.1.2.2.2.2 z hz (e ▸ OnePoint.coe_ne_infty w)
  have h2 : localCoord G z = w := by simp only [localCoord, Function.comp_apply, ← e]; rfl
  have h3 : DifferentiableAt ℂ (localCoord (d.piece n).F) (localCoord G z) := by
    rw [h2]; exact hE.1.2.2.2.2 w ⟨w, hw, rfl⟩ (by rw [e]; exact hne)
  refine (h3.comp z h1).congr_of_eventuallyEq ?_
  have ho : IsOpen (pt ⁻¹' half) := hG.1.1.1.preimage OnePoint.continuous_coe
  filter_upwards [ho.mem_nhds hz] with z' hz'
  obtain ⟨w', hw', e'⟩ := hm hz'
  simp only [localCoord, Function.comp_apply, ← e']; rfl

end MoT.S33J1
