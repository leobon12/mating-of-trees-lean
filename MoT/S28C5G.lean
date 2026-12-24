import IGBlueprint.Lib.N76_7Fin
import MoT.S28C5E
import MoT.GEN
import MoT.S16C3BA
import MoT.S16C6A

/-!
# Piece 28.K2, part G: the lists do not matter for the matching; the background

* `scales_wedge`: every representative of almost every wedge has bank lengths which follow the dilations.
* `list_same`, `matched_lists`: two lists of one cut have the same positions on the banks, so matching does not depend on the lists.
* `rest_iff`: the pieces of the background are the pieces of the plane between the walls in the other order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.S13C0 MoT.S28K1 MoT.S16C6

variable {γ : ℝ} {q : Dec ⊤ 1} {A A' : (Fin 1 → Curve) → Side → Curve} {d d' e e' : CutData} {K K' : Region}

theorem scales_wedge (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    ∀ᵐ C ∂wedge γ W, ∀ r, plainBeads γ r = C → ∀ m, (r m).isSome → Scales γ (fieldAt r m) := by
  have h1 : ∀ᵐ r ∂rawWedge γ W, ∀ i, (r i).isSome → Scales γ (fieldAt r i) := by
    filter_upwards [MoT.GEN.ae_wedge_area_length hγ hW] with r hr i hi
    obtain ⟨⟨l, k⟩, hk⟩ := Option.isSome_iff_exists.1 hi
    have e : fieldAt r i = k := by simp [fieldAt, hk]
    rw [e]
    exact scales_of_readings (hr i l k hk).2.1
  filter_upwards [S16C3B.ae_wedge_rep hγ hW h1] with C ⟨r, hr, hrC⟩ r' hr' m hm
  obtain ⟨e, he, -⟩ := S16C3B.sameBeads (hrC.trans hr'.symm)
  obtain ⟨i, hi⟩ := e.surjective ⟨m, hm⟩
  obtain ⟨a, ha, h3⟩ := he i
  rw [hi] at h3
  rw [h3]
  exact (hr i i.2).dil ha

theorem fieldAt_entry (hd : d.Of γ planeRegion A (RawChain.single q)) {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) q.1 := by
  rw [fieldAt, (entry hd hm).2.2]; rfl

/-- **Two lists of one cut** have the same positions on their banks. -/
theorem list_same (hW : GoodWalls (A q.2)) (hd : d.Of γ planeRegion A (RawChain.single q)) (hd' : d'.Of γ planeRegion A (RawChain.single q))
    (hs : ∀ m, (d.out m).isSome → Scales γ (fieldAt d.out m)) {m : ℕ} (hm : (d'.out m).isSome) :
    ∃ m' α, (d.out m').isSome ∧ 0 < α ∧ (d.piece m').U = (d'.piece m).U ∧ ∀ s x, 0 < x → (d'.piece m).u s x = (d.piece m').u s (α * x) ∧
      bankPos γ d'.out s m x = bankPos γ d.out s m' (α * x) := by
  have ex : ∀ {d d' : CutData}, d.Of γ planeRegion A (RawChain.single q) → d'.Of γ planeRegion A (RawChain.single q) →
      ∀ m : {m // (d.out m).isSome}, ∃ m' : {m // (d'.out m).isSome}, (d'.piece m').U = (d.piece m).U := fun hd hd' m => by
    obtain ⟨m', h1, h2⟩ := list_cover hd' (entry hd m.2).2.1
    exact ⟨⟨m', h1⟩, h2⟩
  choose f hf using ex hd hd'
  choose g hg using ex hd' hd
  let e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome} :=
    { toFun := f
      invFun := g
      left_inv := fun m => Subtype.ext (list_inj hd (g (f m)).2 m.2 ((hg _).trans (hf _)))
      right_inv := fun m => Subtype.ext (list_inj hd' (f (g m)).2 m.2 ((hf _).trans (hg _))) }
  have hdet := fun m : {m // (d.out m).isSome} => determined hW (entry hd' (f m).2).2.1 (entry hd m.2).2.1 (hf m) pole_off
  choose α hα h1 _ h2 h3 _ using hdet
  have key := bankPos_same (γ := γ) e hα (fun m => ?_) (fun m m' => ?_) fun m => hs m m.2
  · obtain ⟨m', hm'⟩ := e.surjective ⟨m, hm⟩
    obtain rfl : (f m').1 = m := congrArg Subtype.val hm'
    refine ⟨m'.1, α m', m'.2, hα m', (hf m').symm, fun s x hx => ⟨h2 m' s x hx, ?_⟩⟩
    have := key s m' (α m' * x)
    rwa [inv_mul_cancel_left₀ (hα m').ne'] at this
  · show fieldAt d'.out (f m).1 = _
    obtain ⟨-, d1, b1⟩ := chart_fin ((entry hd m.2).2.1.2 .left).1 (piece_off pole_off (entry hd m.2).2.1)
    have hc : Conf (localCoord (d.piece m).F) hWin ⊤ := ⟨d1, b1.injOn, fun z _ => mem_univ _⟩
    rw [fieldAt_entry hd' (f m).2, fieldAt_entry hd m.2, chg_comp γ hc (conf_mul_half (hα m))]
    exact chg_congr q.1 fun z hz => congrArg value (h1 m z hz)
  · rw [list_order hd m.2 m'.2]
    refine Iff.trans ?_ (list_order hd' (f m).2 (f m').2).symm
    rw [h3, h3]

/-- **Matching does not depend on the lists.** -/
theorem matched_lists (hW : GoodWalls (A q.2)) (hW' : GoodWalls (A' q.2)) (hd : d.Of γ planeRegion A (RawChain.single q))
    (hd' : d'.Of γ planeRegion A (RawChain.single q)) (he : e.Of γ planeRegion A' (RawChain.single q)) (he' : e'.Of γ planeRegion A' (RawChain.single q))
    (hs : ∀ m, (d.out m).isSome → Scales γ (fieldAt d.out m)) (hs' : ∀ m, (e.out m).isSome → Scales γ (fieldAt e.out m)) {s t : Side}
    (H : Matched γ d s e t) : Matched γ d' s e' t := by
  refine ⟨fun m x hm hx => ?_, fun m x hm hx => ?_, fun m m' x y hm hm' hx hy => ?_⟩
  · obtain ⟨n, α, hn, hα, -, h⟩ := list_same hW hd hd' hs hm
    rw [(h s x hx).2]; exact H.1 n _ hn (mul_pos hα hx)
  · obtain ⟨n, α, hn, hα, -, h⟩ := list_same hW' he he' hs' hm
    rw [(h t x hx).2]; exact H.2.1 n _ hn (mul_pos hα hx)
  · obtain ⟨n, α, hn, hα, -, h⟩ := list_same hW hd hd' hs hm
    obtain ⟨n', α', hn', hα', -, h'⟩ := list_same hW' he he' hs' hm'
    rw [(h s x hx).2, (h' t y hy).2, (h s x hx).1, (h' t y hy).1, (entry hd' hm).1, (entry he' hm').1]
    have := H.2.2 n n' _ _ hn hn' (mul_pos hα hx) (mul_pos hα' hy)
    rwa [(entry hd hn).1, (entry he hn').1] at this

theorem matched_flip {s t : Side} (H : Matched γ d s e t) : Matched γ e t d s :=
  ⟨H.2.1, H.1, fun m m' x y hm hm' hx hy => ⟨fun h => ((H.2.2 m' m y x hm' hm hy hx).1 ⟨h.1.symm, h.2.symm⟩).symm,
    fun h => by have := (H.2.2 m' m y x hm' hm hy hx).2 h.symm; exact ⟨this.1.symm, this.2.symm⟩⟩⟩

/-! ## The background -/

/-- Lists for two regions with the same pieces. -/
theorem of_pieces (h : ∀ p, IsPiece K (A q.2) p ↔ IsPiece K' (A' q.2) p) (d : CutData) :
    d.Of γ K A (RawChain.single q) → d.Of γ K' A' (RawChain.single q) := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨fun m l' g hg => ?_, h2, fun i l k c hi p hp => ?_, h4⟩
  · obtain ⟨l, k, c, hi, hp, e⟩ := h1 m l' g hg
    obtain ⟨-, rfl⟩ := single_eq hi
    exact ⟨l, _, _, hi, (h _).1 hp, e⟩
  · obtain ⟨-, rfl⟩ := single_eq hi
    exact h3 i l _ _ hi p ((h p).2 hp)

/-- **The pieces of the background** are the pieces of the plane with the two walls in the other order. -/
theorem rest_iff {c : Curve} (hc : ConeCut c) (hne : ∀ p p', IsPiece planeRegion (fun t => coneWall c t.opp) p → IsPiece planeRegion (coneWall c) p' → p.U ≠ p'.U)
    (p : Piece) : IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p ↔ IsPiece planeRegion (fun t => coneWall c t.opp) p := by
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  · have := (hc.rest p h).1
    rw [union_comm] at this; exact this
  · have h1 := h.1
    rw [union_comm] at h1
    rcases hc.mid_or_rest p.U h1 with ⟨p', hp', e⟩ | ⟨p', hp', e⟩
    · exact absurd e.symm (hne p p' h hp')
    · rw [← e]; exact hp'.1

end MoT.S28C5
