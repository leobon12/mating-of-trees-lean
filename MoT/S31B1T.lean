import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S29N1L

/-!
# Piece 31.B1, part T: two times at which the chord is at the same point (deterministic)

`same_iff`: for a good sample the chord is at the times `t v`, `t w` at the same point exactly when finitely many meetings of the contours of its two
forests join `v` and `w`. Inside a bead this is `Glue.inj`. A time which is inside no bead is on the left wall, behind the beads before and in front of the
beads after it (`wall_low`, `wall_high`), and the wall is simple.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1 MoT.S29N1

/-! ## The left wall -/

section Wall
variable {c : Curve} {p₀ : Piece} {r r' : ℝ}

theorem wall_compact (s : Side) (a b : ℝ) : IsClosed ((wall c s).run '' Icc a b) :=
  (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed

theorem at_first (S : WallShape c) (hp : IsPiece half (wall c) p₀) : c.run (c.firstIn p₀.U) = (wall c .left).run (p₀.a .left) := by
  obtain ⟨-, k1, -, -⟩ := S.through _ hp
  rwa [(block_ends _ _).1, (hp.2 .left).1.2.1] at k1

theorem at_last (S : WallShape c) (hp : IsPiece half (wall c) p₀) : c.run (c.lastIn p₀.U) = (wall c .left).run (p₀.b .left) := by
  obtain ⟨-, -, k1, -⟩ := S.through _ hp
  rwa [(block_ends _ _).2, (hp.2 .left).1.2.2] at k1

/-- A time inside no piece, before the piece `p₀`. -/
theorem wall_low (S : WallShape c) (h0 : 0 ≤ r) (h1 : r < 1) (hn : ∀ p, IsPiece half (wall c) p → r ∉ Ioo (c.firstIn p.U) (c.lastIn p.U))
    (hp : IsPiece half (wall c) p₀) (h : r ≤ c.firstIn p₀.U) : c.run r ∈ (wall c .left).run '' Icc 0 (p₀.a .left) := by
  by_contra hcon
  have ho : IsOpen (c.run ⁻¹' ((wall c .left).run '' Icc 0 (p₀.a .left))ᶜ) := (wall_compact .left _ _).isOpen_compl.preimage (N17_2Window.continuous_run c)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho r hcon
  have ball : ∀ q, r ≤ q → q < r + δ → q ∈ Metric.ball r δ := fun q h2 h3 => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  by_cases h5 : c.firstIn p₀.U < r + δ
  · exact hb (ball _ h h5) ⟨_, ⟨(hp.2 .left).2.1, le_rfl⟩, (at_first S hp).symm⟩
  obtain ⟨p, hp', q, hq, hq'⟩ := S.dense r (min 1 (r + δ)) h0 (lt_min h1 (by linarith)) (min_le_left _ _)
  have h2 : r ≤ c.firstIn p.U := not_lt.1 fun h3 => hn p hp' ⟨h3, hq.1.trans hq'.2⟩
  have h3 : c.firstIn p.U < r + δ := hq'.1.trans (hq.2.trans_le (min_le_right _ _))
  refine hb (ball _ h2 h3) ⟨p.a .left, ⟨(hp'.2 .left).2.1, ?_⟩, (at_first S hp').symm⟩
  rcases S.ordered _ _ hp' hp (fun he => h5 (he ▸ h3)) with h6 | h6
  · exact ((hp'.2 .left).2.2.1.le).trans (h6.2 .left)
  · have h7 := (S.through _ hp).1
    exact absurd (h7.trans_le (h6.1.trans h3.le)) (by linarith [not_lt.1 h5])

/-- A time inside no piece, after the piece `p₀`. -/
theorem wall_high (S : WallShape c) (h1 : r ≤ 1) (hn : ∀ p, IsPiece half (wall c) p → r ∉ Ioo (c.firstIn p.U) (c.lastIn p.U))
    (hp : IsPiece half (wall c) p₀) (h : c.lastIn p₀.U ≤ r) (h0 : 0 < r) : c.run r ∈ (wall c .left).run '' Icc (p₀.b .left) 1 := by
  by_contra hcon
  have ho : IsOpen (c.run ⁻¹' ((wall c .left).run '' Icc (p₀.b .left) 1)ᶜ) := (wall_compact .left _ _).isOpen_compl.preimage (N17_2Window.continuous_run c)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho r hcon
  have ball : ∀ q, q ≤ r → r - δ < q → q ∈ Metric.ball r δ := fun q h2 h3 => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  by_cases h5 : r - δ < c.lastIn p₀.U
  · exact hb (ball _ h h5) ⟨_, ⟨le_rfl, (hp.2 .left).2.2.2.1⟩, (at_last S hp).symm⟩
  obtain ⟨p, hp', q, hq, hq'⟩ := S.dense (max 0 (r - δ)) r (le_max_left _ _) (max_lt h0 (by linarith)) h1
  have h2 : c.lastIn p.U ≤ r := not_lt.1 fun h3 => hn p hp' ⟨hq'.1.trans hq.2, h3⟩
  have h3 : r - δ < c.lastIn p.U := (le_max_right _ _).trans_lt (hq.1.trans hq'.2)
  refine hb (ball _ h2 h3) ⟨p.b .left, ⟨?_, (hp'.2 .left).2.2.2.1⟩, (at_last S hp').symm⟩
  rcases S.ordered _ _ hp' hp (fun he => h5 (he ▸ h3)) with h6 | h6
  · have h7 := (S.through _ hp).1
    exact absurd (h6.1.trans_lt h7) (by linarith [not_lt.1 h5])
  · exact (h6.2 .left).trans (hp'.2 .left).2.2.1.le

/-- **Two times inside no piece are at different points.** -/
theorem off_ne (S : WallShape c) (h0 : 0 ≤ r) (hr : r < r') (h1 : r' ≤ 1) (hn : ∀ p, IsPiece half (wall c) p → r ∉ Ioo (c.firstIn p.U) (c.lastIn p.U))
    (hn' : ∀ p, IsPiece half (wall c) p → r' ∉ Ioo (c.firstIn p.U) (c.lastIn p.U)) : c.run r ≠ c.run r' := fun e => by
  obtain ⟨p, hp, q, hq, hq'⟩ := S.dense r r' h0 hr h1
  obtain ⟨α, ⟨a1, a2⟩, a3⟩ := wall_low S h0 (hr.trans_le h1) hn hp (not_lt.1 fun h3 => hn p hp ⟨h3, hq.1.trans hq'.2⟩)
  obtain ⟨β, ⟨b1, b2⟩, b3⟩ := wall_high S h1 hn' hp (not_lt.1 fun h3 => hn' p hp ⟨hq'.1.trans hq.2, h3⟩) (h0.trans_lt hr)
  have hab := (hp.2 .left).2.2.1
  have := (S.isWall .left).2.1 (show α ∈ unitInterval from ⟨a1, by linarith⟩) (show β ∈ unitInterval from ⟨by linarith, b2⟩) (a3.trans (e.trans b3.symm))
  linarith

end Wall

/-! ## The times of the beads -/

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}

/-- The time `T r` of the parameter `r`, and for every bead `n` the interval `I n` of contour times at which the chord is in the bead. -/
structure Times (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) (T : ℝ → ℝ≥0) (I : ℕ → Set ℝ≥0) : Prop where
  mono : StrictMonoOn T (Ico 0 1)
  onto : T '' Ico 0 1 = univ
  run : ∀ r ∈ Ico (0 : ℝ) 1, x.2.run r = pt ((capOf x.2).η (T r))
  bead : ∀ n, (mid γ (one x) n).isSome →
    BeadTimes γ x φ (d.piece n).F n (I n) (T '' Ioo (x.2.firstIn (d.piece n).U) (x.2.lastIn (d.piece n).U)) t
  dense : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, ∃ n, (mid γ (one x) n).isSome ∧ q ∈ I n

theorem exists_times (W : Glue γ x t d φ) (F : Fine γ x) : ∃ T I, Times γ x t d φ T I := by
  have P := W.pre F.rough
  obtain ⟨T, t0, I, f, T1, T2, T3, hB, hd⟩ := P.beads F.dense
  have h0 : ContourTime γ x t0 := by
    refine ⟨t0.continuous, t0.strictMono, t0.map_bot, t0.tendsto_atTop, d, φ, W.list, W.out, W.weld, fun n l g b hn => ⟨P.cross n l g b hn, fun v => ?_⟩⟩
    intro y h0 h1
    have hs : (mid γ (one x) n).isSome := by rw [hn]; rfl
    obtain ⟨B, h2⟩ := hB n hs
    have hv : v ∈ I n := by
      by_contra hv
      rcases B.off v hv with h | h
      · exact h0 h.1
      · exact h1 h.1
    rw [h2 v hv]; exact B.val v hv
  have ht : (t0 : ℝ≥0 → ℝ≥0) = t := time_unique F h0 W.time
  refine ⟨T, I, T1, T2, T3, fun n hn => ?_, hd⟩
  obtain ⟨B, h2⟩ := hB n hn
  have e : EqOn (f n) t (I n) := fun v hv => by rw [← h2 v hv, ht]
  exact ⟨B.ne, B.op, B.conn, B.cont, B.mono.congr e, by rw [← B.img]; exact (image_congr e).symm, fun v hv => by rw [← e hv]; exact B.val v hv, B.mark, B.off⟩

end MoT.S31B1
