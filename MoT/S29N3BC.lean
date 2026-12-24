import MoT.S29N3BA
import MoT.S29N3BB
import MoT.S31B4D
import MoT.S33J1B

/-!
# Piece 29.N3b, part C: the chord on the glued bank of an exterior piece (deterministic)

`dense_mid`: every open arc of the wall `e` contains a bank point of a piece between the walls. `SideS`: one side of the figure on one sample: the
list `E` of the exterior, whose bank has the same lengths as the middle. `SideS.point`: the point of the glued bank of the entry `i` at the distance
`x` in the chart is the point of the chord at the contour time `τ`, at the position `pos i x`. `SideS.pos_lt`: `pos i` is strictly increasing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33P4 MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d E : CutData} {φ : Side → Pos → Pos} {e : Side} {i j n : ℕ}

theorem mem_walls {c : Curve} {s : Side} {z : Sph} (h : z ∈ (wall c s).trace) : z ∈ (wall c .left).trace ∪ (wall c .right).trace := by
  cases s
  · exact .inl h
  · exact .inr h

theorem walls_mem {c : Curve} {z : Sph} (s : Side) (h : z ∈ (wall c .left).trace ∪ (wall c .right).trace) :
    z ∈ (wall c s).trace ∪ (wall c s.opp).trace := by
  cases s
  · exact h
  · exact h.symm

/-- **The banks of the pieces between the walls are dense on each wall.** -/
theorem dense_mid {c : Curve} (h : WallShape c) (e : Side) {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ < u₂) (h1 : u₂ ≤ 1) :
    ∃ p, IsPiece half (wall c) p ∧ ∀ p', IsPiece half (wall c) p' → p'.U = p.U → ∃ z : ℝ, 0 < z ∧ p'.u e z ∈ Ioo u₁ u₂ := by
  have hg := S28C3.wall_good h e
  have hg' := S28C3.wall_good h e.opp
  obtain ⟨f1, f2, f3⟩ := S31B4.arc_facts hg.1 h0 h12 h1
  obtain ⟨z, hz, hev⟩ := S31B4.two_walls hg.1 hg'.1 f1 f2 f3
  have hzp : z ≠ pole := by
    rintro rfl
    obtain ⟨u, hu, e1⟩ := hz
    have h2 : (wall c e).run 1 = pole := hg.2.2.1
    have := hg.1 ⟨h0.trans hu.1.le, hu.2.le.trans h1⟩ ⟨zero_le_one, le_rfl⟩ (e1.trans h2.symm)
    linarith [hu.2]
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hzp
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((OnePoint.continuous_coe.tendsto w).eventually hev)
  have hop : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  obtain ⟨p, hp, hp'⟩ := S31B4.bank_near h (mem_walls (f3 hz)) (hop.isOpenMap _ (Metric.isOpen_ball (x := w) (ε := δ)))
    ((convex_ball w δ).isPreconnected.image _ hop.continuous.continuousOn) (mem_image_of_mem _ (Metric.mem_ball_self hδ))
  refine ⟨p, hp, fun q hq hU => ?_⟩
  obtain ⟨s, r, hr, w', hw', e1⟩ := hp' q hq hU
  obtain ⟨-, a0, -, b1, -, -, him, hf⟩ := hq.2 s
  have hu : q.u s r ∈ Ioo (q.a s) (q.b s) := him ▸ mem_image_of_mem _ hr
  have hmu : q.u s r ∈ Icc (0 : ℝ) 1 := ⟨a0.trans hu.1.le, hu.2.le.trans b1⟩
  have m1 : q.F (realPt (s.sign * r)) ∈ (wall c s).trace := by rw [hf r hr]; exact ⟨_, hmu, rfl⟩
  have m2 : q.F (realPt (s.sign * r)) ∈ (wall c e).run '' Ioo u₁ u₂ := by
    rw [← e1] at m1 ⊢
    exact hb w' hw' (walls_mem e (mem_walls m1))
  by_cases hs : s = e
  · subst hs
    refine ⟨r, hr, ?_⟩
    obtain ⟨u, hu', e2⟩ := m2
    rw [hf r hr] at e2
    rwa [← hg.1 ⟨h0.trans hu'.1.le, hu'.2.le.trans h1⟩ hmu e2]
  · have hs' : e = s.opp := by cases s <;> cases e <;> simp_all [Side.opp]
    exact absurd (hs' ▸ f3 m2) (mid_off h hq s hr)

/-! ## One side of the figure -/

/-- One side of the figure on one sample. -/
structure SideS (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) (e : Side) (E : CutData) : Prop where
  glue : Glue γ x t d φ
  list : IsExtList γ x e E
  matched : Matched γ E e.opp d e

/-- The position on the line of the forest of the bank point at the distance `y` in the chart of the entry `i`. -/
def pos (γ : ℝ) (e : Side) (E : CutData) (i : ℕ) (y : ℝ) : ℝ := (bankPos γ E.out e.opp i y).toReal

/-- The contour time of this point. -/
def bankTime (γ : ℝ) (x : HField × Curve) (e : Side) (E : CutData) (i : ℕ) (y : ℝ) : ℝ≥0 := Lev.lineTime (forestOf γ x e).path (pos γ e E i y)

variable (S : SideS γ x t d φ e E)
include S

theorem SideS.entry (hi : (E.out i).isSome) :
    Ext x.2 e (E.piece i) ∧ E.idx i = 0 ∧ fieldAt E.out i = chg γ hWin (localCoord (E.piece i).F) x.1 := by
  obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨l', h', c', h1, h2, h3⟩ := S.list.1 i l g hq
  obtain ⟨h4, rfl, rfl⟩ := S33J1.one_some h1
  exact ⟨⟨S.glue.shape, h2⟩, h4, by unfold fieldAt; rw [hq]; exact h3⟩

theorem SideS.mid_entry (hn : (d.out n).isSome) : ∃ l g b, mid γ (one x) n = some (l, g, b) := by
  rw [← S.glue.out, forget, RawChain.map] at hn
  have : (mid γ (one x) n).isSome := by simpa using hn
  obtain ⟨⟨l, g, b⟩, h⟩ := Option.isSome_iff_exists.1 this
  exact ⟨l, g, b, h⟩

theorem SideS.mid_piece (hn : (d.out n).isSome) : IsPiece half (wall x.2) (d.piece n) ∧ d.idx n = 0 := by
  obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨l', h', c', h1, h2, h3⟩ := S.glue.list.1 n l g hq
  obtain ⟨h4, rfl, rfl⟩ := S33J1.one_some h1
  exact ⟨h2, h4⟩

theorem SideS.run_wall (hi : (E.out i).isSome) : RunsAlong (E.piece i).F e.opp (wall x.2 e) ((E.piece i).a e.opp) ((E.piece i).b e.opp) ((E.piece i).u e.opp) := by
  have := ((S.entry hi).1.piece.2 e.opp).2
  rwa [ext_opp] at this

/-- Between two points of the glued bank there is one which is also on the bank of a piece between the walls. -/
theorem SideS.dense (hi : (E.out i).isSome) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ < y₂) :
    ∃ y ∈ Ioo y₁ y₂, ∃ n z, (d.out n).isSome ∧ 0 < z ∧ (d.piece n).u e z = (E.piece i).u e.opp y := by
  obtain ⟨a0, -, b1, -, hm, him, -⟩ := S.run_wall hi
  have m1 : (E.piece i).u e.opp y₁ ∈ Ioo _ _ := him ▸ mem_image_of_mem _ h1
  have m2 : (E.piece i).u e.opp y₂ ∈ Ioo _ _ := him ▸ mem_image_of_mem _ (h1.trans h12)
  obtain ⟨p, hp, h⟩ := dense_mid S.glue.shape e (a0.trans m1.1.le) (hm h1 (h1.trans h12) h12) (m2.2.le.trans b1)
  obtain ⟨n, hn, -, hU⟩ := S.glue.list.2.2.1 0 0 x.1 (fun _ => x.2) (by simp [one, RawChain.single]) p hp
  obtain ⟨z, hz, hz'⟩ := h _ (S.mid_piece hn).1 hU
  obtain ⟨y, hy, e1⟩ : (d.piece n).u e z ∈ (E.piece i).u e.opp '' Ioi 0 := him ▸ ⟨m1.1.trans hz'.1, hz'.2.trans m2.2⟩
  rw [← e1] at hz'
  exact ⟨y, ⟨(hm.lt_iff_lt h1 hy).1 hz'.1, (hm.lt_iff_lt hy (h1.trans h12)).1 hz'.2⟩, n, z, hn, hz, e1.symm⟩

/-- The lengths up to one point of the wall agree. -/
theorem SideS.same (hi : (E.out i).isSome) (hn : (d.out n).isSome) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (d.piece n).u e z = (E.piece i).u e.opp y ↔ bankPos γ E.out e.opp i y = bankPos γ d.out e n z := by
  rw [← S.matched.2.2 i n y z hi hn hy hz, (S.entry hi).2.1, (S.mid_piece hn).2]
  exact ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩

theorem SideS.pos_lt (hi : (E.out i).isSome) : StrictMonoOn (pos γ e E i) (Ioi 0) := by
  intro y₁ h1 y₂ h2 h12
  obtain ⟨-, -, -, -, hm, -, -⟩ := S.run_wall hi
  obtain ⟨y, hy, n, z, hn, hz, e1⟩ := S.dense hi h1 h12
  have hy0 : 0 < y := lt_trans h1 hy.1
  obtain ⟨y', hy', n', z', hn', hz', e2⟩ := S.dense hi hy0 hy.2
  have hy0' : 0 < y' := hy0.trans hy'.1
  refine (ENNReal.toReal_lt_toReal (S.matched.1 i _ hi h1).ne (S.matched.1 i _ hi h2).ne).2 ?_
  refine lt_of_le_of_ne (S31B4.bankPos_mono _ _ _ h12.le) fun h3 => ?_
  have h4 : bankPos γ E.out e.opp i y = bankPos γ E.out e.opp i y' := le_antisymm (S31B4.bankPos_mono _ _ _ hy'.1.le)
    ((S31B4.bankPos_mono _ _ _ hy'.2.le).trans (h3 ▸ S31B4.bankPos_mono _ _ _ hy.1.le))
  have h5 := (S.same hi hn' hy0 hz').2 (h4.trans ((S.same hi hn' hy0' hz').1 e2))
  exact absurd (hm hy0 hy0' hy'.1) (by rw [← h5, ← e2]; exact lt_irrefl _)

omit S in
theorem bankVec_at {r : RawChain HField} {s : Side} (hn : (r n).isSome) {z : ℝ} (hz : 0 < z) (hf : bankPos γ r s n z < ⊤)
    (hs : ∀ z', 0 < z' → z' < z → bankPos γ r s n z' < bankPos γ r s n z) : bankVec γ r s (bankPos γ r s n z).toReal n = realPt (s.sign * z) := by
  have h0 : bankPos γ r s n 0 < bankPos γ r s n z := (S31B4.bankPos_mono r s n (half_pos hz).le).trans_lt (hs _ (half_pos hz) (half_lt_self hz))
  unfold bankVec
  rw [ite_eq_left hn, ENNReal.ofReal_toReal hf.ne, ite_eq_right (not_le.2 h0), ite_eq_left ⟨z, hz, le_rfl⟩]
  have : IsLeast {x | 0 < x ∧ bankPos γ r s n z ≤ bankPos γ r s n x} z :=
    ⟨⟨hz, le_rfl⟩, fun x hx => by by_contra h; exact not_le.2 (hs x hx.1 (not_le.1 h)) hx.2⟩
  rw [this.csInf_eq]

/-- The bead coordinate of the contour at a common point. -/
theorem SideS.coord (hi : (E.out i).isSome) (hn : (d.out n).isSome) {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : (d.piece n).u e z = (E.piece i).u e.opp y) :
    (φ .left (contourPt γ bare (forestOf γ x .left) (bankTime γ x e E i y))).2.1 n = realPt (e.sign * z) := by
  have h1 := (S31B4.welded_bank (fun s => S31B4.forest_good γ x s) S.glue.weld e n).2 (pos γ e E i y) ENNReal.toReal_nonneg
  refine h1.trans ?_
  obtain ⟨-, -, -, -, -, hm, -, -⟩ := (S.mid_piece hn).1.2 e
  have hp := (S.same hi hn hy hz).1 h
  rw [S.glue.out, pos, hp]
  refine bankVec_at hn hz (S.matched.2.1 n z hn hz) fun z' hz' hlt => ?_
  refine lt_of_le_of_ne (S31B4.bankPos_mono _ _ _ hlt.le) fun h3 => ?_
  have h4 := (S.same hi hn hy hz').2 (hp.trans h3.symm)
  exact absurd (hm hz' hz hlt) (by rw [h4, h]; exact lt_irrefl _)

omit S in
theorem real_ne {s : Side} {z : ℝ} (hz : 0 < z) : realPt (s.sign * z) ≠ pt 0 ∧ realPt (s.sign * z) ≠ pole := by
  refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
  have h1 : realPt (s.sign * z) = realPt 0 := by rw [h]; simp [realPt]
  have h2 := realPt_inj h1
  have h3 := sign_cancel s z
  rw [h2, mul_zero] at h3
  exact hz.ne h3

theorem SideS.point_dense (hi : (E.out i).isSome) (hn : (d.out n).isSome) {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : (d.piece n).u e z = (E.piece i).u e.opp y) :
    pt ((capOf x.2).η (t (bankTime γ x e E i y))) = (E.piece i).F (realPt (e.opp.sign * y)) := by
  obtain ⟨l, g, b, hb⟩ := S.mid_entry hn
  have h1 := (S.glue.bead n l g b hb).2 (bankTime γ x e E i y)
  simp only [S.coord hi hn hy hz h] at h1
  obtain ⟨-, -, -, -, -, -, -, hf⟩ := (S.mid_piece hn).1.2 e
  obtain ⟨-, -, -, -, -, -, hf'⟩ := S.run_wall hi
  rw [h1 (real_ne hz).1 (real_ne hz).2, hf z hz, hf' y hy]
  exact congrArg _ h

omit S in
/-- The position is continuous from the right. -/
theorem pos_right (hf : ∀ y, 0 < y → bankPos γ E.out e.opp i y < ⊤) {y : ℝ} (hy : 0 < y) : Tendsto (pos γ e E i) (𝓝[>] y) (𝓝 (pos γ e E i y)) := by
  refine (ENNReal.tendsto_toReal (hf y hy).ne).comp ?_
  have h1 : bankLen γ (fieldAt E.out i) e.opp (Ioc 0 (y + 1)) ≠ ⊤ := ((le_add_left le_rfl).trans_lt (hf (y + 1) (by linarith))).ne
  have h2 : Ioc 0 y = ⋂ r > y, Ioc (0 : ℝ) r := by
    ext z
    simp only [mem_Ioc, mem_iInter]
    exact ⟨fun h r hr => ⟨h.1, h.2.trans (le_of_lt hr)⟩, fun h => ⟨(h (y + 1) (by show y < y + 1; linarith)).1,
      le_of_forall_gt_imp_ge_of_dense fun r hr => (h r hr).2⟩⟩
  have h3 := tendsto_measure_biInter_gt (μ := bankLen γ (fieldAt E.out i) e.opp) (s := fun r : ℝ => Ioc 0 r) (a := y)
    (fun r _ => measurableSet_Ioc.nullMeasurableSet) (fun i j _ hij => Ioc_subset_Ioc_right hij) ⟨y + 1, by linarith, h1⟩
  rw [← h2] at h3
  exact tendsto_const_nhds.add h3

/-- **The glued bank and the chord.** -/
theorem SideS.point (hi : (E.out i).isSome) {y : ℝ} (hy : 0 < y) :
    pt ((capOf x.2).η (t (bankTime γ x e E i y))) = (E.piece i).F (realPt (e.opp.sign * y)) := by
  have hx := S31B4.forest_good γ x e
  -- points of the dense set to the right
  have key : ∃ᶠ y' in 𝓝[>] y, pt ((capOf x.2).η (t (bankTime γ x e E i y'))) = (E.piece i).F (realPt (e.opp.sign * y')) := by
    refine (nhdsGT_basis y).frequently_iff.2 fun b hb => ?_
    obtain ⟨y', hy', n, z, hn, hz, h⟩ := S.dense hi hy hb
    exact ⟨y', hy', S.point_dense hi hn (hy.trans hy'.1) hz h⟩
  have h1 : Tendsto (fun y' => bankTime γ x e E i y') (𝓝[>] y) (𝓝 (bankTime γ x e E i y)) := by
    refine (line_right hx ENNReal.toReal_nonneg).comp (tendsto_nhdsWithin_iff.2 ⟨pos_right (fun y hy => S.matched.1 i y hi hy) hy, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with y' hy'
    exact S.pos_lt hi hy (hy.trans hy') hy'
  have h2 : Tendsto (fun y' => pt ((capOf x.2).η (t (bankTime γ x e E i y')))) (𝓝[>] y) (𝓝 (pt ((capOf x.2).η (t (bankTime γ x e E i y))))) :=
    (OnePoint.continuous_coe.tendsto _).comp (((S29N0.eta_cont S.glue.drives).tendsto _).comp ((S.glue.time.cont.tendsto _).comp h1))
  have h3 : Tendsto (fun y' : ℝ => (E.piece i).F (realPt (e.opp.sign * y'))) (𝓝[>] y) (𝓝 ((E.piece i).F (realPt (e.opp.sign * y)))) := by
    have hc := ((S.entry hi).1.piece.2 e).1.1.2
    refine (hc _ (N9_8.realPt_mem_closure_half _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun _ => N9_8.realPt_mem_closure_half _⟩)
    exact ((N8_1Fin.continuous_realPt.comp (continuous_const.mul continuous_id)).tendsto y).mono_left nhdsWithin_le_nhds
  by_contra hne
  exact key ((h2.prodMk_nhds h3).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne) |>.mono fun _ h h' => h h')

end MoT.S29N3B
