import MoT.S33P4D
import MoT.Sk33b

/-!
# Piece 33.P4, part E: the sum over the beads on one sample (deterministic)

The intervals `W m` under the real banks of the pieces are disjoint, free of the chord and fill the ray up to points of the wall. Those of the pieces
which are disconnected by the time `t` lie before the outermost visit, the others beyond it. The pieces and the entries of the list are matched
through the disks with sweep (33.J1); the entry matched to a piece has the same length of the real bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.S29N0 MoT.Zip MoT.Sk33 MoT.S28C1

variable {γ : ℝ} {c : Curve} {e : Side} {h : HField} {d : CutData} {F : Forest γ e}

theorem one_zero (h : HField) (c : Curve) : one (h, c) 0 = some ((0 : ℝ), h, fun _ : Fin 1 => c) := by simp [one, RawChain.single]

theorem one_some {i : ℕ} {l : ℝ} {h' : HField} {c' : Fin 1 → Curve} (H : one (h, c) i = some (l, h', c')) :
    i = 0 ∧ h' = h ∧ c' = fun _ => c := by
  by_cases hi : i = 0
  · subst hi; rw [one_zero] at H; simp only [Option.some.injEq, Prod.mk.injEq] at H; exact ⟨rfl, H.2.1.symm, H.2.2.symm⟩
  · simp [one, RawChain.single, hi] at H

/-- What is known on one sample. -/
structure Sample (γ : ℝ) (h : HField) (c : Curve) (e : Side) (d : CutData) (F : Forest γ e) : Prop where
  drives : Drives (capOf c) c
  shape : WallShape c
  list : IsExtList γ (h, c) e d
  good : ∀ i, (d.out i).isSome → GoodBead γ (fieldAt d.out i)
  len : ∀ m, (d.out m).isSome → bankTotal γ (fieldAt d.out m) e = qLen γ h (seen (d.piece m) e)
  wall : qLen γ h (wall c e).realTrace = 0
  chart : ∀ U b b', IsBubble (capOf c) e U b → IsBubble (capOf c) e U b' →
    RDisk.mk γ (bubbleField γ h b) = RDisk.mk γ (bubbleField γ h b') ∧ openLen γ e h b = openLen γ e h b'
  close : ∀ U U' b b', IsBubble (capOf c) e U b → IsBubble (capOf c) e U' b' → closeNat γ (h, c) U = closeNat γ (h, c) U' → U = U'
  mat : Matches γ (h, c) e d.out F
  swept : ∀ U b, IsBubble (capOf c) e U b → b.op ≠ ⊥ →
    ∀ᵐ y ∂rootLen γ (bubbleField γ h b), b.op < (along e y : ℝ) → (capOf c).η (b.T y) ∈ IGBlueprint.H
  bubble : ∀ U, IsComp (IGBlueprint.H \ range (capOf c).η) U → Outer c e (pt '' U) → ∃ b, IsBubble (capOf c) e U b ∧ b.op ≠ ⊥
  clock : ∀ s u, natClock γ (h, c) s ≤ u ↔ s ≤ qnt γ (h, c) u
  inj : ∀ i j, (d.out i).isSome → (d.out j).isSome →
    Lev.lineTime F.path (gluedEnd γ e d.out i) = Lev.lineTime F.path (gluedEnd γ e d.out j) → i = j

/-- The domain of the piece `m`, in the plane. -/
def dom (d : CutData) (m : ℕ) : Set ℂ := pt ⁻¹' (d.piece m).U

theorem Sample.entry (S : Sample γ h c e d F) {m : ℕ} (hm : (d.out m).isSome) :
    Ext c e (d.piece m) ∧ d.idx m = 0 ∧ fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', h1, h2, h3⟩ := S.list.1 m l g hq
  obtain ⟨h4, rfl, rfl⟩ := one_some h1
  exact ⟨⟨S.shape, h2⟩, h4, by unfold fieldAt; rw [hq]; exact h3⟩

/-- **The piece `m` and its entry `i` in the list.** -/
theorem Sample.facts (S : Sample γ h c e d F) {m : ℕ} (hm : (d.out m).isSome) :
    IsComp (IGBlueprint.H \ range (capOf c).η) (dom d m) ∧ (∃ b, IsBubble (capOf c) e (dom d m) b) ∧
    (∃ i, (d.out i).isSome ∧ closeNat γ (h, c) (dom d m) = Lev.lineTime F.path (gluedEnd γ e d.out i) ∧
      bankD γ e (fieldAt d.out i) = bankD γ e (fieldAt d.out m)) ∧
    ∀ v ∈ seen (d.piece m) e, (v : ℂ) ∉ range (capOf c).η ∧
      ∃ β, 0 ≤ β ∧ e.sign * v < β ∧ ((e.sign * β : ℝ) : ℂ) = (capOf c).η (closeCap (capOf c) (dom d m)) := by
  obtain ⟨hE, -, hg⟩ := S.entry hm
  obtain ⟨hU, hV⟩ := comp_plane S.drives hE.outer.1
  obtain ⟨b, hb, hop⟩ := S.bubble _ hV (hU.symm ▸ hE.outer)
  obtain ⟨i, hi, ht⟩ := (S.mat.all _ b hb).2 hop
  obtain ⟨U', b', hb', -, ht', hmk, -, hl⟩ := S.mat.bead i hi
  obtain rfl := S.close _ _ _ _ hb' hb (ht'.trans ht.symm)
  obtain ⟨j1, j2⟩ := S.chart _ _ _ hb hb'
  lift b.op to ℝ using ⟨hb.op_lt.ne, hop⟩ with o ho
  obtain ⟨α, hα, hF⟩ := charts S.drives hE hb ho.symm (swept_inside (S.good i hi) (j1.trans hmk) (S.swept _ b hb (ho ▸ hop)))
  refine ⟨hV, ⟨b, hb⟩, ⟨i, hi, ht, ?_⟩, fun v hv => ⟨bank_free hb ho.symm hα hF hv, bank_close hE hb hF hv⟩⟩
  rw [← hl, ← j2, hg]
  exact openLen_eq S.drives hE hb ho.symm hα hF (hg ▸ S.good m hm)

theorem Sample.dom_inj (S : Sample γ h c e d F) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome)
    (hU : (d.piece m).U = (d.piece m').U) : m = m' :=
  S.list.2.1 m m' hm hm' ((S.entry hm).2.1.trans (S.entry hm').2.1.symm) hU

theorem Sample.dom_eq (S : Sample γ h c e d F) {m : ℕ} (hm : (d.out m).isSome) : pt '' dom d m = (d.piece m).U :=
  (comp_plane S.drives (S.entry hm).1.outer.1).1

theorem Sample.exists_piece (S : Sample γ h c e d F) {U : Region} (hU : Outer c e U) : ∃ m, (d.out m).isSome ∧ (d.piece m).U = U := by
  obtain ⟨p, hp, rfl⟩ := (S28C3.outer_piece S.shape e U).1 hU
  obtain ⟨m, h1, -, h2⟩ := S.list.2.2.1 0 _ _ _ (one_zero h c) p hp
  exact ⟨m, h1, h2⟩

/-- Every entry belongs to a piece. -/
theorem Sample.onto (S : Sample γ h c e d F) {i : ℕ} (hi : (d.out i).isSome) :
    ∃ m, (d.out m).isSome ∧ closeNat γ (h, c) (dom d m) = Lev.lineTime F.path (gluedEnd γ e d.out i) := by
  obtain ⟨U, b, hb, hop, ht, -⟩ := S.mat.bead i hi
  lift b.op to ℝ using ⟨hb.op_lt.ne, hop⟩ with o ho
  have hs : e.sign * e.sign = 1 := sign_sq e
  obtain ⟨y, hy, hy', hn⟩ := hb.bank (-e.sign * (o - 1)) (ho ▸ along_lt.2.2 (by
    have : -e.sign * (-e.sign * (o - 1)) = o - 1 := by linear_combination (o - 1) * hs
    rw [this]; linarith))
  have h1 : realPt y ∈ closure (pt '' U) := by
    rw [← hy', ← hb.chart.1.2.2.1.image_eq]
    exact hb.chart.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half _))
  obtain ⟨m, hm, hU⟩ := S.exists_piece (outer_of (comp_sphere S.drives hb.comp) hy (fun h2 => hn ((real_trace S.drives).1 h2)) h1)
  refine ⟨m, hm, ?_⟩
  have : dom d m = U := by unfold dom; rw [hU]; exact preimage_image_eq _ fun _ _ => pt_inj
  rw [this]; exact ht

/-! ## The intervals -/

theorem Sample.off_wall (S : Sample γ h c e d F) {m : ℕ} (hm : (d.out m).isSome) {v : ℝ} (hv : v ∈ seen (d.piece m) e) :
    realPt v ∉ c.trace := fun h1 => ((S.facts hm).2.2.2 v hv).1 ((real_trace S.drives).1 h1)

theorem Sample.meas (S : Sample γ h c e d F) {m : ℕ} (hm : (d.out m).isSome) : MeasurableSet (seen (d.piece m) e) := by
  have hE := (S.entry hm).1
  have e1 : seen (d.piece m) e = {v | 0 < e.sign * v} ∩ (realPt ⁻¹' closure (d.piece m).U ∩ (realPt ⁻¹' (For.wall c e).trace)ᶜ) := by
    ext v
    refine ⟨fun hv => ⟨(hE.seen_ray hv).1, (hE.seen_ray hv).2, fun h1 => S.off_wall hm hv (S.shape.inside e h1)⟩, fun hv => hE.seen_of hv.2.2 hv.2.1⟩
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  rw [e1]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter ((isClosed_closure.preimage hc).measurableSet.inter
    ((N9_8.isClosed_trace _).preimage hc).measurableSet.compl)

theorem Sample.disj (S : Sample γ h c e d F) {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) (hne : m ≠ m') :
    Disjoint (seen (d.piece m) e) (seen (d.piece m') e) := by
  refine disjoint_left.2 fun v hv hv' => hne (S.dom_inj hm hm' ?_)
  exact comp_unique (N9_8.isClosed_trace c) (S.entry hm).1.outer.1 (S.entry hm').1.outer.1 (S.off_wall hm hv)
    ((S.entry hm).1.seen_ray hv).2 ((S.entry hm').1.seen_ray hv').2

/-- The pieces which are disconnected by the time `t`. -/
def Done (c : Curve) (d : CutData) (t : ℝ≥0) (m : ℕ) : Prop := (d.out m).isSome ∧ closeCap (capOf c) (dom d m) ≤ t

/-- **The ray up to the outermost visit is the union of the completed real banks, up to a null set.** -/
theorem Sample.fill (S : Sample γ h c e d F) (t : ℝ≥0) :
    bankLen γ h e (Ioc 0 (outer (capOf c) e t)) = ∑' m, if Done c d t m then ENNReal.ofReal (bankD γ e (fieldAt d.out m)) else 0 := by
  let W : ℕ → Set ℝ := fun m => if Done c d t m then seen (d.piece m) e else ∅
  have hsub : ∀ m, ∀ v ∈ W m, Done c d t m ∧ v ∈ seen (d.piece m) e := fun m v hv => by
    by_cases hD : Done c d t m
    · exact ⟨hD, by simpa only [W, hD, ite_true] using hv⟩
    · simp only [W, hD, ite_false] at hv; exact absurd hv (notMem_empty v)
  have hW : ∀ m, MeasurableSet (W m) := fun m => by
    by_cases hD : Done c d t m
    · simp only [W, hD, ite_true]; exact S.meas hD.1
    · simp only [W, hD, ite_false]; exact MeasurableSet.empty
  have hdis : Pairwise (Function.onFun Disjoint W) := fun m m' hne => disjoint_left.2 fun v hv hv' =>
    disjoint_left.1 (S.disj (hsub _ _ hv).1.1 (hsub _ _ hv').1.1 hne) (hsub _ _ hv).2 (hsub _ _ hv').2
  have hm : Measurable fun x : ℝ => e.sign * x := measurable_const_mul _
  have h1 : bankLen γ h e (Ioc 0 (outer (capOf c) e t)) = qLen γ h ((fun x : ℝ => e.sign * x) ⁻¹' Ioc 0 (outer (capOf c) e t)) := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Measure.map_apply hm measurableSet_Ioc]
  have h2 : ⋃ m, W m ⊆ (fun x : ℝ => e.sign * x) ⁻¹' Ioc 0 (outer (capOf c) e t) := iUnion_subset fun m v hv => by
    obtain ⟨hD, hv⟩ := hsub m v hv
    obtain ⟨β, h0, h3, h4⟩ := ((S.facts hD.1).2.2.2 v hv).2
    exact ⟨((S.entry hD.1).1.seen_ray hv).1, h3.le.trans (le_outer S.drives e t h0 (h4 ▸ mem_image_of_mem _ ⟨zero_le, hD.2⟩))⟩
  have h3 : (fun x : ℝ => e.sign * x) ⁻¹' Ioc 0 (outer (capOf c) e t) ⊆ (⋃ m, W m) ∪ (For.wall c e).realTrace := by
    rintro v ⟨hv, hv'⟩
    by_cases hw : realPt v ∈ (For.wall c e).trace
    · exact .inr hw
    obtain ⟨U, hU, hc⟩ := exists_outer (A := For.wall c e) (s := e) hv hw
    obtain ⟨m, hm, rfl⟩ := S.exists_piece (((S.shape.isWall e).2.2.2 U).1 hU)
    have hs := (S.entry hm).1.seen_of hw hc
    have hD : Done c d t m := ⟨hm, by
      by_contra hn
      refine not_lt.2 hv' (off_outer S.drives (S.facts hm).1 hn hv ?_ ?_)
      · rw [sign_cancel]; exact closure_plane (by rw [S.dom_eq hm]; exact hc)
      · rw [sign_cancel]; exact ((S.facts hm).2.2.2 v hs).1⟩
    exact .inl (mem_iUnion.2 ⟨m, by simp only [W, hD, ite_true]; exact hs⟩)
  have h4 : qLen γ h ((fun x : ℝ => e.sign * x) ⁻¹' Ioc 0 (outer (capOf c) e t)) = qLen γ h (⋃ m, W m) :=
    le_antisymm ((measure_mono h3).trans ((measure_union_le _ _).trans (by rw [S.wall, add_zero]))) (measure_mono h2)
  rw [h1, h4, measure_iUnion hdis hW]
  refine tsum_congr fun m => ?_
  by_cases hD : Done c d t m
  · simp only [W, hD, ite_true]
    rw [← S.len m hD.1]
    exact (ENNReal.ofReal_toReal ((S.good m hD.1).banks e).2.ne).symm
  · simp only [W, hD, ite_false, measure_empty]

/-- **The length removed is the sum of the real banks of the completed beads.** -/
theorem one_sample (S : Sample γ h c e d F) (u : ℝ≥0) :
    bankLen γ h e (Ioc 0 (outer (capOf c) e (qnt γ (h, c) u))) =
      ∑' i, if (d.out i).isSome ∧ Lev.lineTime F.path (gluedEnd γ e d.out i) ≤ u then ENNReal.ofReal (bankD γ e (fieldAt d.out i)) else 0 := by
  rw [S.fill]
  let f : ℕ → ℝ≥0∞ := fun m => if Done c d (qnt γ (h, c) u) m then ENNReal.ofReal (bankD γ e (fieldAt d.out m)) else 0
  let g : ℕ → ℝ≥0∞ := fun i =>
    if (d.out i).isSome ∧ Lev.lineTime F.path (gluedEnd γ e d.out i) ≤ u then ENNReal.ofReal (bankD γ e (fieldAt d.out i)) else 0
  have key : ∀ m : {m // (d.out m).isSome}, ∃ i : {i // (d.out i).isSome},
      closeNat γ (h, c) (dom d m) = Lev.lineTime F.path (gluedEnd γ e d.out i) ∧
        bankD γ e (fieldAt d.out i) = bankD γ e (fieldAt d.out m) := fun m => by
    obtain ⟨-, -, ⟨i, hi, h1⟩, -⟩ := S.facts m.2
    exact ⟨⟨i, hi⟩, h1⟩
  choose φ hφ hφ' using key
  have hbij : Function.Bijective φ := by
    refine ⟨fun m m' hmm => Subtype.ext (S.dom_inj m.2 m'.2 ?_), fun i => ?_⟩
    · obtain ⟨-, ⟨b, hb⟩, -⟩ := S.facts m.2
      obtain ⟨-, ⟨b', hb'⟩, -⟩ := S.facts m'.2
      have h1 := S.close _ _ _ _ hb hb' (by rw [hφ m, hφ m', hmm])
      rw [← S.dom_eq m.2, ← S.dom_eq m'.2, h1]
    · obtain ⟨m, hm, h1⟩ := S.onto i.2
      exact ⟨⟨m, hm⟩, Subtype.ext (S.inj _ _ (φ ⟨m, hm⟩).2 i.2 ((hφ ⟨m, hm⟩).symm.trans h1))⟩
  have hsub : ∀ k : ℕ → ℝ≥0∞, (∀ n, ¬ (d.out n).isSome → k n = 0) → ∑' n, k n = ∑' n : {n // (d.out n).isSome}, k n := fun k hk =>
    (tsum_subtype_eq_of_support_subset (s := {n | (d.out n).isSome}) fun n hn => by
      by_contra h1; exact hn (hk n h1)).symm
  show ∑' m, f m = ∑' i, g i
  rw [hsub f fun n hn => ite_eq_right fun h1 => hn h1.1, hsub g fun n hn => ite_eq_right fun h1 => hn h1.1,
    ← (Equiv.ofBijective φ hbij).tsum_eq fun i : {n // (d.out n).isSome} => g i]
  refine tsum_congr fun m => ?_
  have h1 : Done c d (qnt γ (h, c) u) m ↔ (d.out (φ m)).isSome ∧ Lev.lineTime F.path (gluedEnd γ e d.out (φ m)) ≤ u := by
    rw [← hφ m]
    exact ⟨fun h2 => ⟨(φ m).2, (S.clock _ u).2 h2.2⟩, fun h2 => ⟨m.2, (S.clock _ u).1 h2.2⟩⟩
  show f m = g (φ m)
  simp only [f, g, h1, hφ' m]

end MoT.S33P4
