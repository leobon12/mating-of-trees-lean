import MoT.S29N3BG

/-!
# Piece 29.N3b, part H: every sweep of an exterior piece; the statement on one sample (deterministic)

`Smp.facts`: a disk with sweep of side `e` with an opening mark is a piece of the list, and its chart differs from the chart of the piece by an affine map.
`Smp.sum`: the glued lengths of the pieces which are disconnected before have the sum `A`. `Smp.exterior`: the statement of 29.N3b for one side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S28C1 MoT.S29N0

variable {γ : ℝ} {e : Side} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d E : CutData} {φ : Side → Pos → Pos} {i j : ℕ} {b : Sweep} {U : Set ℂ}

variable (S : Smp γ x t d φ e E)
include S

/-- Every component outside the wall is a piece of the list. -/
theorem Smp.piece_of (hU : Outer x.2 e (pt '' U)) : ∃ i, (E.out i).isSome ∧ S33P4.dom E i = U := by
  obtain ⟨p, hp, hpU⟩ := (S28C3.outer_piece S.glue.shape e _).1 hU
  obtain ⟨m, h1, -, h2⟩ := S.list.2.2.1 0 _ _ _ (S33P4.one_zero x.1 x.2) p hp
  exact ⟨m, h1, by unfold S33P4.dom; rw [h2, hpU]; exact preimage_image_eq _ fun _ _ => S33P4.pt_inj⟩

theorem Smp.index (hb : IsBubble (capOf x.2) e U b) (ho : b.op ≠ ⊥) : ∃ i, (E.out i).isSome ∧ S33P4.dom E i = U :=
  S.piece_of (S33J1.open_outer S.glue.drives hb ho)

theorem Smp.dom_inj (hi : (E.out i).isSome) (hj : (E.out j).isSome) (h : S33P4.dom E i = S33P4.dom E j) : i = j := by
  have key : ∀ {m}, (E.out m).isSome → pt '' S33P4.dom E m = (E.piece m).U := fun hm => (S33P4.comp_plane S.glue.drives (S.entry hm).1.outer.1).1
  exact S.list.2.1 i j hi hj ((S.entry hi).2.1.trans (S.entry hj).2.1.symm) (by rw [← key hi, ← key hj, h])

/-- In every interval of the boundary there is a point which is visited in `ℍ` if it is swept. -/
theorem Smp.inside (hi : (E.out i).isSome) (hb : IsBubble (capOf x.2) e (S33P4.dom E i) b) (B : Set ℝ) (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ y ∈ B, b.op < (along e y : ℝ) → (capOf x.2).η (b.T y) ∈ IGBlueprint.H := by
  have hE := (S.entry hi).1
  have hd := S.glue.drives
  have hU := (S33P4.comp_plane hd hE.outer.1).1
  have hc2 : ChordChart b.F (E.piece i).U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
  obtain ⟨m, n, k, l, hdet, -, key⟩ := S13C0.exists_mobius hc2 (hE.piece.2 e).1 hE.no_pole
  have hinf : B.Infinite := by
    obtain ⟨y, hy⟩ := hne
    exact infinite_of_mem_nhds y (hB.mem_nhds hy)
  obtain ⟨y, hy, hy'⟩ := (hinf.sdiff (toFinite ({-l / k, -n / m} : Set ℝ))).nonempty
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy'
  have h1 : k * y + l ≠ 0 := fun h => by
    rcases eq_or_ne k 0 with rfl | hk
    · have : l = 0 := by linarith
      subst this; simp at hdet
    · exact hy'.1 (by rw [eq_div_iff hk]; linarith)
  have h2 : m * y + n ≠ 0 := fun h => by
    rcases eq_or_ne m 0 with rfl | hm
    · have : n = 0 := by linarith
      subst this; simp at hdet
    · exact hy'.2 (by rw [eq_div_iff hm]; linarith)
  refine ⟨y, hy, fun hop => ?_⟩
  have h3 := (hb.swept y hop).symm.trans (key y h1)
  set r := (m * y + n) / (k * y + l) with hr
  have hr0 : r ≠ 0 := div_ne_zero h2 h1
  rcases lt_trichotomy (along e r) 0 with h4 | h4 | h4
  · exfalso
    have h5 : -e.sign * r < 0 := h4
    obtain ⟨v, -, h6, h7⟩ := real_free hd hE (z := e.sign * r) (by linarith)
    rw [S33P4.sign_cancel] at h6
    exact h7 ⟨_, S33P4.pt_inj (h3.trans h6)⟩
  · exfalso
    have h5 := along_back e r
    rw [h4, mul_zero] at h5; exact hr0 h5.symm
  · rw [S33P4.pt_inj (h3.trans (S.swept hi h4))]; exact S.swept_in hi h4

/-- The affine map between the charts. -/
theorem Smp.facts (hi : (E.out i).isSome) (hb : IsBubble (capOf x.2) e (S33P4.dom E i) b) (ho : b.op ≠ ⊥) :
    ∃ α o : ℝ, 0 < α ∧ b.op = (o : EReal) ∧ (∀ y : ℝ, b.F (realPt (α * y + -e.sign * o)) = (E.piece i).F (realPt y)) ∧
      rootLen γ (bubbleField γ x.1 b) = (rootLen γ (fieldAt E.out i)).map (fun y => α * y + -e.sign * o) ∧
      openLen γ e x.1 b = bankD γ e (fieldAt E.out i) := by
  obtain ⟨hE, -, hg⟩ := S.entry hi
  have hd := S.glue.drives
  have hG := S.good.bead i hi
  lift b.op to ℝ using ⟨hb.op_lt.ne, ho⟩ with o hop
  obtain ⟨α, hα, hF⟩ := S33P4.charts hd hE hb hop.symm (S.inside hi hb)
  refine ⟨α, o, hα, rfl, fun y => ?_, ?_, ?_⟩
  · exact ((hF (N9_8.realPt_mem_closure_half _)).trans (congrArg b.F (congrArg pt (S35S4B.aff_real _ _ _)))).symm
  · set x₀ := -e.sign * o
    have hU := (S33P4.comp_plane hd hE.outer.1).1
    have hc2 : ChordChart b.F (E.piece i).U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
    obtain ⟨-, f2, f3⟩ := S13C0.chart_fin hc2 hE.no_pole
    have hconf : Conf (localCoord b.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => S13C0.pt_mem.1 (hE.sub (f3.mapsTo hz))⟩
    have h1 : fieldAt E.out i = chg γ hWin (affChart α x₀) (bubbleField γ x.1 b) := by
      rw [hg]
      unfold bubbleField
      rw [chg_comp γ hconf (S35S4B.confOnto_aff x₀ hα).conf]
      exact S13C0.chg_congr x.1 fun z hz => congrArg value (hF (subset_closure ⟨z, hz, rfl⟩))
    rw [S35S4B.same_symm hα h1, hG.chart _ _ (inv_pos.2 hα)]
    congr 1; funext y; field_simp; ring
  · rw [hg]; exact S33P4.openLen_eq hd hE hb hop.symm hα hF (hg ▸ hG)

theorem Smp.glued (hi : (E.out i).isSome) (hb : IsBubble (capOf x.2) e (S33P4.dom E i) b) (ho : b.op ≠ ⊥) :
    gluedLen γ e x.1 b = bankA γ e (fieldAt E.out i) := by
  obtain ⟨α, o, -, -, -, h1, h2⟩ := S.facts hi hb ho
  have h3 : perim γ (bubbleField γ x.1 b) = perim γ (fieldAt E.out i) := by
    unfold perim; rw [h1, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  unfold gluedLen
  rw [h2, h3, S33J1.good_perim (e := e) (S.good.bead i hi), add_sub_cancel_right]

theorem Smp.bankA_pos (hi : (E.out i).isSome) : 0 < bankA γ e (fieldAt E.out i) :=
  ENNReal.toReal_pos ((S.good.bead i hi).banks e.opp).1.ne' ((S.good.bead i hi).banks e.opp).2.ne

/-- The glued intervals lie in the order of the labels. -/
theorem Smp.end_lt (hi : (E.out i).isSome) (hj : (E.out j).isSome) : gluedEnd γ e E.out j < gluedEnd γ e E.out i ↔ lab E.out j < lab E.out i := by
  have key : ∀ {i j}, (E.out i).isSome → (E.out j).isSome → lab E.out j < lab E.out i → gluedEnd γ e E.out j < gluedEnd γ e E.out i :=
    fun {i j} hi hj h => by
      have h1 : gluedEnd γ e E.out j ≤ (before γ E.out e.opp i).toReal := by
        unfold gluedEnd; rw [pos_sup]; exact ENNReal.toReal_mono (S.before_fin hi).ne (before_le hj h)
      rw [S.end_eq hi]; linarith [S.bankA_pos hi]
  refine ⟨fun h => ?_, key hi hj⟩
  rcases lt_trichotomy (lab E.out j) (lab E.out i) with h1 | h1 | h1
  · exact h1
  · rw [S.good.labels j i hj hi h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (key hj hi h1))

theorem Smp.clock (hN : ∀ u, N (t u) = u) (hi : (E.out i).isSome) :
    N (closeCap (capOf x.2) (S33P4.dom E i)) = Lev.lineTime (forestOf γ x e).path (gluedEnd γ e E.out i) := by
  unfold S33P4.dom; rw [S.time hi, hN]

theorem Smp.clock_lt (hN : ∀ u, N (t u) = u) (hi : (E.out i).isSome) (hj : (E.out j).isSome) :
    N (closeCap (capOf x.2) (S33P4.dom E j)) < N (closeCap (capOf x.2) (S33P4.dom E i)) ↔ lab E.out j < lab E.out i := by
  rw [S.clock hN hi, S.clock hN hj, ← S.end_lt hi hj]
  exact (line_strict (S31B4.forest_good γ x e)).lt_iff_lt ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **The sum of the glued banks which are disconnected before.** -/
theorem Smp.sum (hN : ∀ u, N (t u) = u) (hi : (E.out i).isSome) :
    HasSum (fun q : {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧
      N (closeCap (capOf x.2) V) < N (closeCap (capOf x.2) (S33P4.dom E i))} => gluedLen γ e x.1 q.2.1.choose) (before γ E.out e.opp i).toReal := by
  have hbub : ∀ {j}, (E.out j).isSome → ∃ b', IsBubble (capOf x.2) e (S33P4.dom E j) b' ∧ b'.op ≠ ⊥ := fun hj => ⟨_, S.bubble hj, EReal.coe_ne_bot _⟩
  let Φ : {j // (E.out j).isSome ∧ lab E.out j < lab E.out i} → {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧
      N (closeCap (capOf x.2) V) < N (closeCap (capOf x.2) (S33P4.dom E i))} :=
    fun j => ⟨S33P4.dom E j, hbub j.2.1, (S.clock_lt hN hi j.2.1).2 j.2.2⟩
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun j j' h => Subtype.ext (S.dom_inj j.2.1 j'.2.1 (congrArg Subtype.val h)), fun ⟨V, ⟨b', hb', ho'⟩, hV⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := S.index hb' ho'
    exact ⟨⟨j, hj, (S.clock_lt hN hi hj).1 hV⟩, rfl⟩
  rw [← (Equiv.ofBijective Φ hΦ).hasSum_iff]
  have h1 : (∑' j : {j // (E.out j).isSome ∧ lab E.out j < lab E.out i}, bankTotal γ (fieldAt E.out j) e.opp) = before γ E.out e.opp i := by
    unfold before
    refine Eq.trans (tsum_congr fun j => ?_) (tsum_subtype_eq_of_support_subset (s := {j | (E.out j).isSome ∧ lab E.out j < lab E.out i})
      (f := fun j => if (E.out j).isSome ∧ lab E.out j < lab E.out i then bankTotal γ (fieldAt E.out j) e.opp else 0) fun j hj => by
        by_contra h2; exact hj (ite_eq_right h2))
    exact (ite_eq_left (show (E.out j).isSome ∧ lab E.out j < lab E.out i from j.2)).symm
  have h2 := ENNReal.hasSum_toReal (h1.trans_ne (S.before_fin hi).ne)
  rw [← ENNReal.tsum_toReal_eq fun j : {j // (E.out j).isSome ∧ lab E.out j < lab E.out i} => ((S.good.bead j.1 j.2.1).banks e.opp).2.ne, h1] at h2
  convert h2 using 1
  funext j
  have h3 := (hbub j.2.1).choose_spec
  exact S.glued j.2.1 h3.1 h3.2

/-- **29.N3b for one side, on one sample.** -/
theorem Smp.exterior (hN : ∀ u, N (t u) = u) : ExteriorSweepBy γ N x e := by
  intro U b hb ho
  obtain ⟨i, hi, rfl⟩ := S.index hb ho
  have hg := S.good.bead i hi
  obtain ⟨α, o, hα, hop, h1, h2, h3⟩ := S.facts hi hb ho
  have h4 := S.glued hi hb ho
  refine ⟨?_, h4 ▸ S.bankA_pos hi, _, S.sum hN hi, ?_, ?_⟩
  · rw [h3]; exact ENNReal.toReal_pos (hg.banks e).1.ne' (hg.banks e).2.ne
  · rw [S.clock hN hi, h4, S.end_eq hi]
  · have hs : e.sign * e.sign = 1 := sign_sq e
    let L : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ α hα.ne').trans (Homeomorph.addRight (-e.sign * o))
    have hL : (fun y => α * y + -e.sign * o) = L := rfl
    have hal : ∀ y, along e (α * y + -e.sign * o) = α * along e y + o := fun y => by unfold along; linear_combination o * hs
    have hz : ∀ y, zCoord γ e (bubbleField γ x.1 b) (α * y + -e.sign * o) = zCoord γ e (fieldAt E.out i) y := fun y => by
      unfold zCoord
      rw [h2, Measure.map_apply (by fun_prop) (measurableSet_le (S34J1.along_cont e).measurable measurable_const)]
      congr 2; ext y'
      simp only [mem_preimage, mem_ofPred_eq, hal]
      constructor <;> intro h
      · exact le_of_mul_le_mul_left (by linarith) hα
      · have := mul_le_mul_of_nonneg_left h hα.le; linarith
    rw [h2, hL, L.measurableEmbedding.ae_map_iff]
    filter_upwards [S.once_ae hi] with y hy hop'
    have hop' : b.op < (along e (α * y + -e.sign * o) : ℝ) := hop'
    have h5 : 0 < along e y := by
      rw [hop, EReal.coe_lt_coe_iff, hal] at hop'
      by_contra h; have := mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.1 h); linarith
    have h6 : b.T (L y) = sweepT γ x t e E i y := by
      refine (hy h5).2 _ (S33P4.pt_inj ?_)
      rw [← S.swept hi h5, ← h1 y]; exact (hb.swept _ hop').symm
    rw [h6]
    refine ⟨hy h5, ?_⟩
    show _ = Lev.lineTime (forestOf γ x e).path (_ + (zCoord γ e (bubbleField γ x.1 b) (α * y + -e.sign * o) - _))
    rw [sweepT, hN, hz, h3, ← S.pos_z hi h5]; rfl

/-- **Every component outside the wall is a disk with an opening mark.** -/
theorem Smp.all (hO : Outer x.2 e (pt '' U)) : ∃ b, IsBubble (capOf x.2) e U b ∧ b.op ≠ ⊥ := by
  obtain ⟨i, hi, rfl⟩ := S.piece_of hO
  exact ⟨_, S.bubble hi, EReal.coe_ne_bot _⟩

end MoT.S29N3B
