import MoT.S16C3AH

/-!
# Piece 28.K2, part F: the pieces of a cut in a cut, as one list in the plane

The plane is cut along `A` (list `d`), the beads along the parts `b` of `B` (lists `e`). `glueList`: the pieces of `e s`, seen in the plane, with the
same fields and labels. `glueList_of`: they are a list of the pieces of the plane with the walls `AB s A B`, if the order along the two walls is the same.
`seam_glue`: the matching of the two lists along the seam `B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S16C3A
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S28C5

variable {γ : ℝ} {h : PlaneField} {A B : Curve} {d : CutData} {b : ℕ → Fin 1 → Curve} {e : Side → CutData} {s : Side}

/-- The pieces of the second cut in the plane; `κ m s`, `θ m` are the times of the ray `s` and of the chord of the bead `m` on `A` and `B`. -/
def glueList (d : CutData) (e : Side → CutData) (s : Side) (κ : ℕ → Side → ℝ → ℝ) (θ : ℕ → ℝ → ℝ) : CutData where
  idx _ := 0
  piece j := glue (d.piece ((e s).idx j)) ((e s).piece j) s (κ ((e s).idx j) s) (θ ((e s).idx j))
  out := (e s).out

theorem glue_a (κ : ℕ → Side → ℝ → ℝ) (θ : ℕ → ℝ → ℝ) (j : ℕ) (t : Side) :
    ((glueList d e s κ θ).piece j).a t = (if t = s then κ ((e s).idx j) s else θ ((e s).idx j)) (((e s).piece j).a t) := rfl

/-- The clocks of the rays and of the chords. -/
structure Clocks (A B : Curve) (d : CutData) (b : ℕ → Fin 1 → Curve) (κ : ℕ → Side → ℝ → ℝ) (θ : ℕ → ℝ → ℝ) : Prop where
  ray : ∀ m, (d.out m).isSome → ∀ s, Tm (d.piece m).F (rayCurve s) A (κ m s) ∧
    ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x > 0, (rayCurve s).run v = realPt (s.sign * x) → κ m s v = (d.piece m).u s x
  chord : ∀ m, (d.out m).isSome → Tm (d.piece m).F (b m 0) B (θ m)

theorem exists_clocks (X : Cfg γ h A B d fun m => b m 0) : ∃ κ θ, Clocks A B d b κ θ := by
  have h1 : ∀ m s, ∃ κ, (d.out m).isSome → Tm (d.piece m).F (rayCurve s) A κ ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x > 0, (rayCurve s).run v = realPt (s.sign * x) → κ v = (d.piece m).u s x := fun m s => by
    by_cases hm : (d.out m).isSome
    · obtain ⟨κ, hκ⟩ := X.ray hm s; exact ⟨κ, fun _ => hκ⟩
    · exact ⟨id, fun h => absurd h hm⟩
  have h2 : ∀ m, ∃ θ, (d.out m).isSome → Tm (d.piece m).F (b m 0) B θ := fun m => by
    by_cases hm : (d.out m).isSome
    · obtain ⟨θ, hθ⟩ := X.chord hm; exact ⟨θ, fun _ => hθ⟩
    · exact ⟨id, fun h => absurd h hm⟩
  choose κ hκ using h1
  choose θ hθ using h2
  exact ⟨κ, θ, fun m hm s => hκ m s hm, hθ⟩

section glued

variable (X : Cfg γ h A B d fun m => b m 0) (he : IsCut γ (attach (d.out, b)) e) {κ : ℕ → Side → ℝ → ℝ} {θ : ℕ → ℝ → ℝ} (K : Clocks A B d b κ θ)
include X he K

theorem glue_isPiece {j : ℕ} (hj : ((e s).out j).isSome) : IsPiece planeRegion (AB s A B) ((glueList d e s κ θ).piece j) := by
  obtain ⟨o1, p1, -⟩ := S16C3A.entry he hj
  exact X.glue o1 p1 (K.ray _ o1 s).1 (K.chord _ o1)

theorem glue_field {j : ℕ} (hj : ((e s).out j).isSome) :
    fieldAt (e s).out j = chg γ hWin (localCoord ((glueList d e s κ θ).piece j).F) h := by
  obtain ⟨o1, p1, f1⟩ := S16C3A.entry he hj
  obtain ⟨g1, g2⟩ := half_fin p1
  rw [f1, X.field o1, chg_comp γ (conf_bead (X.bead o1)) g2]
  refine S13C0.chg_congr h fun z hz => ?_
  show _ = value ((d.piece _).F (((e s).piece j).F (pt z)))
  rw [g1 z hz]; rfl

theorem glue_inj {j j' : ℕ} (hj : ((e s).out j).isSome) (hj' : ((e s).out j').isSome)
    (hU : ((glueList d e s κ θ).piece j).U = ((glueList d e s κ θ).piece j').U) : j = j' := by
  have o1 := S16C3A.entry he hj
  have o2 := S16C3A.entry he hj'
  have hU : (d.piece ((e s).idx j)).F '' ((e s).piece j).U = (d.piece ((e s).idx j')).F '' ((e s).piece j').U := hU
  have b1 := ((X.bead o1.1).2 .left).1.1.1.2.2.1
  have b2 := ((X.bead o2.1).2 .left).1.1.1.2.2.1
  have s1 := piece_half o1.2.1
  have s2 := piece_half o2.2.1
  obtain ⟨z, hz⟩ := (o1.2.1.2 .left).1.1.1.2.1.2.nonempty
  have h4 := mem_image_of_mem (d.piece ((e s).idx j)).F hz
  have h5 := h4
  rw [hU] at h5
  obtain ⟨z', hz', e1⟩ := h5
  have hi : (e s).idx j = (e s).idx j' := X.bead_unique o1.1 o2.1 (b1.mapsTo (s1 hz)) (e1 ▸ b2.mapsTo (s2 hz'))
  rw [← hi] at hU
  exact (he s).2.1 j j' hj hj' hi ((b1.injOn.image_eq_image_iff s1 (piece_half (s := s) o2.2.1)).1 hU)

theorem glue_all {p : Piece} (hp : IsPiece planeRegion (AB s A B) p) : ∃ j, ((e s).out j).isSome ∧ ((glueList d e s κ θ).piece j).U = p.U := by
  have h1 := hp.1
  rw [AB_union] at h1
  obtain ⟨m, σ, w, hm, hw, e1⟩ := X.place h1
  have hσ : σ = s := by
    by_contra hne
    obtain rfl : σ = s.opp := by cases σ <;> cases s <;> simp_all [Side.opp]
    exact one_side X.two hp (X.glue hm hw (K.ray _ hm _).1 (K.chord _ hm)) e1.symm
  subst hσ
  obtain ⟨⟨l, k⟩, h2⟩ := Option.isSome_iff_exists.1 hm
  have h3 : (fun _ : Fin 1 => b m 0) = b m := funext fun i => by rw [Subsingleton.elim i 0]
  obtain ⟨j, hj, hi, hU⟩ := (he σ).2.2.1 m l k (b m) (by simp [attach, h2]) w (h3 ▸ hw)
  refine ⟨j, hj, ?_⟩
  show (d.piece ((e σ).idx j)).F '' ((e σ).piece j).U = p.U
  rw [hi, hU, e1]

omit he X K in
theorem low_end {F : SphereMap} {C D : Curve} {κ : ℝ → ℝ} (T : Tm F C D κ) {v c : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) (hc : ∀ w ∈ Ioo v 1, c ≤ κ w) : c ≤ κ v := by
  have : (𝓝[Ioo v 1] v).NeBot := left_nhdsWithin_Ioo_neBot h1
  have h2 := (T.cont v ⟨h0, h1.le⟩).mono (show Ioo v 1 ⊆ Icc 0 1 from fun w hw => ⟨h0.trans hw.1.le, hw.2.le⟩)
  exact ge_of_tendsto h2.tendsto (by filter_upwards [self_mem_nhdsWithin] with w hw using hc w hw)

/-- An entry in an earlier bead opens earlier on the wall `A`. -/
theorem glue_before {j j' : ℕ} (hj : ((e s).out j).isSome) (hj' : ((e s).out j').isSome) (hl : lab d.out ((e s).idx j) < lab d.out ((e s).idx j')) :
    ((glueList d e s κ θ).piece j).a s < ((glueList d e s κ θ).piece j').a s := by
  obtain ⟨o1, p1, -⟩ := S16C3A.entry he hj
  obtain ⟨o2, p2, -⟩ := S16C3A.entry he hj'
  have hap := X.geo.apart _ _ o1 o2 hl s
  have inn : ∀ {m : ℕ} (hm : (d.out m).isSome), ∀ v ∈ Ioo (0 : ℝ) 1, κ m s v ∈ Ioo ((d.piece m).a s) ((d.piece m).b s) := fun {m} hm v hv => by
    obtain ⟨x, hx, hxe⟩ := of_physical (s := s) (S12E1.ray_open s ▸ mem_image_of_mem _ hv)
    rw [(K.ray m hm s).2 v hv x hx hxe]; exact X.time hm s hx
  obtain ⟨-, l0, l1, l2, -⟩ := p1.2 s
  obtain ⟨-, r0, r1, r2, -⟩ := p2.2 s
  have e1 : ∀ i, ((glueList d e s κ θ).piece i).a s = κ ((e s).idx i) s (((e s).piece i).a s) := fun i => by
    rw [glue_a, ite_eq_left rfl]
  rw [e1, e1]
  obtain ⟨v, hv1, hv2⟩ := exists_between (l1.trans_le l2)
  have T1 := (K.ray _ o1 s).1
  have T2 := (K.ray _ o2 s).1
  have k1 := T1.mono ⟨l0, (l1.trans_le l2).le⟩ ⟨l0.trans hv1.le, hv2.le⟩ hv1
  refine k1.trans_le (low_end T2 r0 (r1.trans_le r2) fun w hw => ?_)
  exact ((inn o1 v ⟨l0.trans_lt hv1, hv2⟩).2.le.trans hap).trans (inn o2 w ⟨r0.trans_lt hw.1, hw.2⟩).1.le

/-- **The pieces of the second cut are a list of the pieces of the plane**, if their orders along the two walls agree. -/
theorem glueList_of {q : Dec ⊤ 1} (hq : q.1 = h) {W : (Fin 1 → Curve) → Side → Curve} (hW : W q.2 = AB s A B)
    (hord : ∀ p p', IsPiece planeRegion (AB s A B) p → IsPiece planeRegion (AB s A B) p' → (p.a s < p'.a s → p.a .left < p'.a .left)) :
    (glueList d e s κ θ).Of γ planeRegion W (RawChain.single q) := by
  have key : ∀ {j j' : ℕ} (hj : ((e s).out j).isSome) (hj' : ((e s).out j').isSome), (lab d.out ((e s).idx j) < lab d.out ((e s).idx j') ∨
      ((e s).idx j = (e s).idx j' ∧ ((e s).piece j).a .left < ((e s).piece j').a .left)) →
      ((glueList d e s κ θ).piece j).a .left < ((glueList d e s κ θ).piece j').a .left := by
    rintro j j' hj hj' (hl | ⟨hi, hl⟩)
    · exact hord _ _ (glue_isPiece X he K hj) (glue_isPiece X he K hj') (glue_before X he K hj hj' hl)
    · obtain ⟨o1, p1, -⟩ := S16C3A.entry he hj
      obtain ⟨o2, p2, -⟩ := S16C3A.entry he hj'
      have m1 : ((e s).piece j).a .left ∈ Icc (0 : ℝ) 1 := by obtain ⟨-, l0, l1, l2, -⟩ := p1.2 .left; exact ⟨l0, l1.le.trans l2⟩
      have m2 : ((e s).piece j').a .left ∈ Icc (0 : ℝ) 1 := by obtain ⟨-, l0, l1, l2, -⟩ := p2.2 .left; exact ⟨l0, l1.le.trans l2⟩
      have hm : StrictMonoOn (if Side.left = s then κ ((e s).idx j) s else θ ((e s).idx j)) (Icc 0 1) := by
        split_ifs
        exacts [(K.ray _ o1 s).1.mono, (K.chord _ o1).mono]
      rw [glue_a, glue_a, ← hi]
      exact hm m1 m2 hl
  refine ⟨fun j l' g hg => ?_, fun j j' hj hj' _ hU => glue_inj X he K hj hj' hU, fun i l h' c hi p hp => ?_, fun j j' hj hj' => ?_⟩
  · have hj : ((e s).out j).isSome := by rw [show (e s).out j = _ from hg]; rfl
    refine ⟨0, q.1, q.2, rfl, hW ▸ glue_isPiece X he K hj, ?_⟩
    rw [← S16C3B.fieldAt_eq (show (e s).out j = _ from hg), glue_field X he K hj, hq]
  · obtain ⟨rfl, rfl⟩ := S13C0.single_eq hi
    obtain ⟨j, h1, h2⟩ := glue_all X he K (hW ▸ hp)
    exact ⟨j, h1, rfl, h2⟩
  · show lab (e s).out j < lab (e s).out j' ↔ (lab (RawChain.single q) 0 < lab (RawChain.single q) 0 ∨ (0 = 0 ∧ _))
    have h1 := (he s).2.2.2 j j' hj hj'
    simp only [S16C3A.lab_attach] at h1
    rw [h1]
    refine ⟨fun h2 => Or.inr ⟨rfl, key hj hj' h2⟩, fun h2 => ?_⟩
    have h2 := (h2.resolve_left (lt_irrefl _)).2
    obtain ⟨o1, p1, -⟩ := S16C3A.entry he hj
    obtain ⟨o2, p2, -⟩ := S16C3A.entry he hj'
    rcases lt_trichotomy (lab d.out ((e s).idx j)) (lab d.out ((e s).idx j')) with h3 | h3 | h3
    · exact Or.inl h3
    · have hi := X.geo.labels _ _ o1 o2 h3
      refine Or.inr ⟨hi, ?_⟩
      by_contra! h4
      rcases h4.lt_or_eq with h4 | h4
      · exact lt_asymm h2 (key hj' hj (Or.inr ⟨hi.symm, h4⟩))
      · have h5 : ((glueList d e s κ θ).piece j).a .left = ((glueList d e s κ θ).piece j').a .left := by
          rw [glue_a, glue_a, hi, h4]
        exact h2.ne h5
    · exact absurd h2 (key hj' hj (Or.inl h3)).not_gt

omit he in
/-- Interior times of chords of different beads are different times of `B`. -/
theorem chord_times {i i' : ℕ} (o : (d.out i).isSome) (o' : (d.out i').isSome) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : θ i x = θ i' y) : i = i' ∧ x = y := by
  have T := K.chord i o
  have T' := K.chord i' o'
  have opn : ∀ {f : ℝ → ℝ} {l r : ℝ}, ContinuousOn f (Icc 0 1) → StrictMonoOn f (Icc 0 1) → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, z ∈ Ioo (f 0) (f 1) → z ∈ f '' Ioo 0 1 :=
    fun {f} _ _ hc hm t ht z hz => by
      obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hc ⟨hz.1.le, hz.2.le⟩
      refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, e⟩
      · rintro rfl; exact hz.1.ne e
      · rintro rfl; exact hz.2.ne e.symm
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a1 : θ i x ∈ Ioo (θ i 0) (θ i 1) := ⟨T.mono i0 (Ioo_subset_Icc_self hx) hx.1, T.mono (Ioo_subset_Icc_self hx) i1 hx.2⟩
  have a2 : θ i x ∈ Ioo (θ i' 0) (θ i' 1) := hxy ▸ ⟨T'.mono i0 (Ioo_subset_Icc_self hy) hy.1, T'.mono (Ioo_subset_Icc_self hy) i1 hy.2⟩
  -- a time in both blocks at which `B` is off `A`
  obtain ⟨t, ht, hoff⟩ := X.two.offB (θ i x) (min (θ i 1) (θ i' 1)) ((T.maps (Ioo_subset_Icc_self hx)).1) (lt_min a1.2 a2.2)
    ((min_le_left _ _).trans (T.maps i1).2)
  have dom : ∀ {m : ℕ} (hm : (d.out m).isSome), t ∈ Ioo (θ m 0) (θ m 1) → B.run t ∈ (d.piece m).U := fun {m} hm hmt => by
    obtain ⟨u, hu, rfl⟩ := opn (l := 0) (r := 0) (K.chord m hm).cont (K.chord m hm).mono t (by
      have : t ∈ Ioo (0 : ℝ) 1 := ⟨((K.chord m hm).maps i0).1.trans_lt hmt.1, hmt.2.trans_le ((K.chord m hm).maps i1).2⟩
      exact this) _ hmt
    rw [← (K.chord m hm).run u (Ioo_subset_Icc_self hu)] at hoff ⊢
    have hcl := (X.good m hm).2.2.2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    have hb := (X.bead hm)
    have hbij := (hb.2 .left).1.1.1.2.2.1
    by_contra hn
    refine hoff ?_
    have hnh : (b m 0).run u ∉ half := fun h => hn (hbij.mapsTo h)
    rcases Lib.N5_3Fin.closed_half_cases hcl with h1 | ⟨z, hz, h1⟩
    · rw [h1, (hb.2 .left).1.2.2]; exact Lib.N9_8.run_mem_trace A _
    · have h0 : z.im = 0 := le_antisymm (not_lt.1 fun h2 => hnh (h1 ▸ ⟨z, h2, rfl⟩)) hz
      have ez : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
      rcases lt_trichotomy z.re 0 with h2 | h2 | h2
      · have h3 : (b m 0).run u = realPt (Side.left.sign * (-z.re)) := by
          rw [h1, ez]; show pt _ = pt _; congr 1; simp [Side.sign]
        rw [h3, (hb.2 .left).2.2.2.2.2.2.2 _ (show -z.re > 0 by linarith)]; exact Lib.N9_8.run_mem_trace A _
      · have h3 : (b m 0).run u = pt 0 := by rw [h1, ez, h2]; rfl
        rw [h3, (hb.2 .left).1.2.1]; exact Lib.N9_8.run_mem_trace A _
      · have h3 : (b m 0).run u = realPt (Side.right.sign * z.re) := by
          rw [h1, ez]; show pt _ = pt _; congr 1; simp [Side.sign]
        rw [h3, (hb.2 .right).2.2.2.2.2.2.2 _ h2]; exact Lib.N9_8.run_mem_trace A _
  have hi : i = i' := X.bead_unique o o' (dom o ⟨a1.1.trans ht.1, ht.2.trans_le (min_le_left _ _)⟩) (dom o' ⟨a2.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩)
  subst hi
  exact ⟨rfl, T.mono.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy⟩

/-- **The matching along the seam `B`.** -/
theorem seam_glue (hM : Matched γ (e .left) .right (e .right) .left) :
    Matched γ (glueList d e .left κ θ) .right (glueList d e .right κ θ) .left := by
  refine ⟨hM.1, hM.2.1, fun m m' x y hm hm' hx hy => ?_⟩
  refine Iff.trans ?_ (hM.2.2 m m' x y hm hm' hx hy)
  obtain ⟨o1, p1, -⟩ := S16C3A.entry (σ := .left) he hm
  obtain ⟨o2, p2, -⟩ := S16C3A.entry (σ := .right) he hm'
  have t1 : ((e .left).piece m).u .right x ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨l0, -, l2, -, -, ui, -⟩ := (p1.2 .right).2
    have h1 : ((e .left).piece m).u .right x ∈ Ioo _ _ := ui ▸ mem_image_of_mem _ hx
    exact ⟨l0.trans_lt h1.1, h1.2.trans_le l2⟩
  have t2 : ((e .right).piece m').u .left y ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨l0, -, l2, -, -, ui, -⟩ := (p2.2 .left).2
    have h1 : ((e .right).piece m').u .left y ∈ Ioo _ _ := ui ▸ mem_image_of_mem _ hy
    exact ⟨l0.trans_lt h1.1, h1.2.trans_le l2⟩
  have u1 : ((glueList d e .left κ θ).piece m).u .right x = θ ((e .left).idx m) (((e .left).piece m).u .right x) := rfl
  have u2 : ((glueList d e .right κ θ).piece m').u .left y = θ ((e .right).idx m') (((e .right).piece m').u .left y) := rfl
  rw [u1, u2]
  refine ⟨fun h1 => chord_times X K o1 o2 t1 t2 h1.2, fun ⟨h1, h2⟩ => ⟨rfl, by rw [h1, h2]⟩⟩

end glued

end MoT.S28C5
