import MoT.Num.N23_5e_Chord
import MoT.Num.N23_5_lenA

/-! # 23.5, step e: the length of a bank is the length of the chord on its own time

`AtLength` in the zipper speaks of the length of a bank in the chart of a piece of the complement of the chord. `HalfLength` gives one measure
`ν` on the time of the curve which is the length in every chart on either side. In the chart of a piece the length up to a point is the
`ν`-mass up to the time of that point (`bank_piece`); so "at quantum length `s`" means `ν (0, ρ] = s` (`at_iff`), and the pieces are gone. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib MoT.N23.Piece MoT.Sk11

namespace MoT.N23.ChordChaos

/-- `S v` is the curve time of the capacity time `v`. -/
structure CurveTime (c : Curve) (S : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono S
  zero : S 0 = 0
  mem : ∀ v, S v ∈ Ico (0 : ℝ) 1
  onto : ∀ r ∈ Ico (0 : ℝ) 1, ∃ v, S v = r
  run : ∀ v, c.run (S v) = pt (tip c v)
  inj : Function.Injective (tip c)
  up : ∀ v : ℝ≥0, 0 < v → tip c v ∈ IGBlueprint.H

theorem exists_time {c : Curve} (hd : ∃ a, Zip.Drives a c) (hn : S13K.Nice c) : ∃ S, CurveTime c S := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := cap_time (Zip.capOf_spec hd) hn
  have h : ∀ v, ∃ r ∈ Ico (0 : ℝ) 1, T r = v := fun v => by
    have : v ∈ T '' Ico 0 1 := h2 ▸ mem_univ v
    exact this
  choose S hS hT using h
  have hST : ∀ r ∈ Ico (0 : ℝ) 1, S (T r) = r := fun r hr => h1.injOn (hS _) hr (hT _)
  refine ⟨S, fun v w hvw => ?_, ?_, hS, fun r hr => ⟨T r, hST r hr⟩, fun v => ?_, h5, h6⟩
  · exact (h1.lt_iff_lt (hS v) (hS w)).1 (by rwa [hT, hT])
  · rw [← h3]; exact hST 0 ⟨le_rfl, one_pos⟩
  · rw [h4 _ (hS v), hT]

theorem CurveTime.pos {c : Curve} {S : ℝ≥0 → ℝ} (h : CurveTime c S) {v : ℝ≥0} (hv : 0 < v) : S v ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.mono hv, (h.mem v).2⟩

/-- A curve time is read off its point. -/
theorem CurveTime.eq_of_run {c : Curve} {S : ℝ≥0 → ℝ} (h : CurveTime c S) (hn : S13K.Nice c) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : ℝ≥0}
    (e : c.run r = pt (tip c v)) : r = S v :=
  hn.good.1 hr ⟨(h.mem v).1, (h.mem v).2.le⟩ (e.trans (h.run v).symm)

theorem CurveTime.trace {c : Curve} {S : ℝ≥0 → ℝ} (h : CurveTime c S) (hn : S13K.Nice c) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    pt z ∈ c.trace ↔ ∃ v, 0 < v ∧ tip c v = z := by
  constructor
  · rintro ⟨r, hr, e⟩
    have hr1 : r ≠ 1 := fun h1 => by
      have h2 : c.run 1 = pole := hn.good.2.2.1
      rw [h1, h2] at e
      exact OnePoint.infty_ne_coe z e
    obtain ⟨v, rfl⟩ := h.onto r ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
    have e2 : tip c v = z := OnePoint.coe_injective ((h.run v).symm.trans e)
    refine ⟨v, pos_iff_ne_zero.2 fun h0 => ?_, e2⟩
    have h2 : c.run 0 = pt 0 := hn.good.2.1
    rw [h0, h.zero, h2] at e
    have h3 : (0 : ℂ) = z := OnePoint.coe_injective e
    rw [← h3] at hz
    exact lt_irrefl (0 : ℝ) hz
  · rintro ⟨v, -, rfl⟩
    exact ⟨S v, ⟨(h.mem v).1, (h.mem v).2.le⟩, h.run v⟩

theorem ray_props (i : Side) : IsOpen i.ray ∧ i.ray ⊆ {0}ᶜ :=
  ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id), fun x hx h0 => by
    have h1 : 0 < i.sign * x := hx
    rw [mem_singleton_iff.1 h0, mul_zero] at h1
    exact lt_irrefl _ h1⟩

/-- **The bank length in a chart on a whole ray** is the length of the chord between the times read. -/
theorem bank_half {γ : ℝ} {h : HField} {c : Curve} {ν : Measure ℝ} (H : HalfLength γ h c ν) {e : Side} {F : SphereMap} {u : ℝ → ℝ}
    (hh : HalfChart c e F e.opp.ray u) (hd : diffuseSupport (Ioi 0) (bankLen γ (chg γ hWin (localCoord F) h) e.opp)) (r : ℝ) :
    bankLen γ (chg γ hWin (localCoord F) h) e.opp (Ioc 0 r) = ν ((fun y => u (e.opp.sign * y)) '' Ioc 0 r) := by
  set g := chg γ hWin (localCoord F) h
  have hray : QuantumZipper.IsVagueLimitOnR e.opp.ray (lenSeq γ g) (qLenOn γ e.opp.ray g) := by
    obtain ⟨ρ, hρ⟩ := S13O.innerLimit_of_diffuse hd e
    rw [S13P1.qLenOn_eq (ray_props _).1 hρ]
    exact hρ
  rw [S13O.bankLen_eq hray (S13O.innerLimit_of_diffuse hd e.opp) (fun y hy => hy.1) measurableSet_Ioc]
  have himg : (fun y => u (e.opp.sign * y)) '' Ioc 0 r = u '' ((fun y => e.opp.sign * y) '' Ioc 0 r) := by rw [image_image]
  rw [himg]
  set K := (fun y => e.opp.sign * y) '' Ioc 0 r
  have hsg : Function.Injective fun y : ℝ => e.opp.sign * y := fun y z hyz => by
    have := congrArg (fun w => e.opp.sign * w) hyz
    simpa only [sign_mul_sign] using this
  have hK : K ⊆ e.opp.ray := by
    rintro _ ⟨y, hy, rfl⟩
    show 0 < e.opp.sign * (e.opp.sign * y)
    rw [sign_mul_sign]; exact hy.1
  have hKm : MeasurableSet K := measurableSet_Ioc.image_of_continuousOn_injOn (by fun_prop) hsg.injOn
  have hinj : InjOn u e.opp.ray := by
    cases e
    · exact (show StrictMonoOn u _ from hh.mono).injOn
    · exact (show StrictAntiOn u _ from hh.mono).injOn
  have huK : MeasurableSet (u '' K) := hKm.image_of_continuousOn_injOn (hh.cont.mono hK) (hinj.mono hK)
  have h1 := congrArg (fun μ : Measure ℝ => μ (u '' K)) (H.chart _ _ _ _ hh)
  rw [Measure.restrict_apply huK, inter_eq_left.2 (image_mono hK),
    Measure.map_apply_of_aemeasurable (hh.cont.aemeasurable hh.isOpen.measurableSet) huK,
    Measure.restrict_apply' hh.isOpen.measurableSet] at h1
  rw [h1]
  congr 1
  ext y
  constructor
  · exact fun hy => ⟨mem_image_of_mem _ hy, hK hy⟩
  · rintro ⟨⟨z, hz, e'⟩, hy⟩
    rwa [← hinj (hK hz) hy e']

/-- The chart of a piece read on its ray. -/
theorem piece_half {c : Curve} (hc : S13K.Nice c) {q : Side → Piece} (hq : PiecesOf c q) (i : Side) :
    HalfChart c i (q i).F i.opp.ray fun x => (q i).u i.opp (i.opp.sign * x) := by
  have hB := bank_of_piece hc (hq i)
  obtain ⟨z, hz⟩ := (hc.region i).2.nonempty
  refine ⟨⟨_, ⟨z, S13K.part_sub c i hz, (comp_part hc hz).symm⟩, hB.chart⟩, (ray_props _).1, ?_, ?_, ?_, ?_, ?_⟩
  · cases i
    · have e : (Side.left).opp.ray = Ioi 0 := by ext; simp [Side.opp, Side.ray, Side.sign]
      rw [e]; exact ordConnected_Ioi
    · have e : (Side.right).opp.ray = Iio 0 := by ext; simp [Side.opp, Side.ray, Side.sign]
      rw [e]; exact ordConnected_Iio
  · exact hB.cont.comp (continuous_const.mul continuous_id).continuousOn fun x hx => hx
  · cases i
    · show StrictMonoOn _ _
      intro x hx y hy hxy
      exact hB.mono hx hy (by simpa [Side.opp, Side.sign] using hxy)
    · show StrictAntiOn _ _
      intro x hx y hy hxy
      exact hB.mono hy hx (by simpa [Side.opp, Side.sign] using hxy)
  · exact fun x hx => hB.image ▸ mem_image_of_mem _ (show i.opp.sign * x ∈ Ioi 0 from hx)
  · intro x hx
    have := hB.run (i.opp.sign * x) hx
    rwa [sign_mul_sign] at this

theorem diffuse_bank {γ : ℝ} {h : HField} {q : Side → Piece} (hm : PieceMatch γ h q) (i : Side) :
    diffuseSupport (Ioi 0) (bankLen γ (pieceField γ h (q i)) i.opp) := by
  cases i
  · exact hm.diffuseL
  · exact hm.diffuseR

/-- In the chart of a piece: the length up to the distance `r` is the length of the chord up to the time read there. -/
theorem bank_piece {γ : ℝ} {h : HField} {c : Curve} (hc : S13K.Nice c) {ν : Measure ℝ} (H : HalfLength γ h c ν) {q : Side → Piece}
    (hq : PiecesOf c q) (hm : PieceMatch γ h q) (i : Side) {r : ℝ} (hr : 0 < r) :
    bankLen γ (pieceField γ h (q i)) i.opp (Ioc 0 r) = ν (Ioc 0 ((q i).u i.opp r)) := by
  have hB := bank_of_piece hc (hq i)
  refine (bank_half H (piece_half hc hq i) (diffuse_bank hm i) r).trans (congrArg ν ?_)
  simp only [sign_mul_sign]
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(hB.image ▸ mem_image_of_mem _ hy.1 : (q i).u i.opp y ∈ Ioo (0 : ℝ) 1).1, hB.mono.monotoneOn hy.1 hr hy.2⟩
  · intro hs
    have h1 : (q i).u i.opp r ∈ Ioo (0 : ℝ) 1 := hB.image ▸ mem_image_of_mem _ hr
    obtain ⟨y, hy, rfl⟩ : s ∈ (q i).u i.opp '' Ioi 0 := hB.image ▸ ⟨hs.1, hs.2.trans_lt h1.2⟩
    exact ⟨y, ⟨hy, (hB.mono.le_iff_le hy hr).1 hs.2⟩, rfl⟩

/-- Every nice chord has its two pieces. -/
theorem exists_pieces {c : Curve} (hN : S13K.Nice c) : ∃ q, PiecesOf c q := by
  have hex : ∀ t, ∃ p', IsPiece half (walls (sideOf t) fun _ : Fin 1 => c) p' := fun t => by
    obtain ⟨r, hr, hs, -⟩ := hN.one t
    obtain ⟨p', hp', -⟩ := S13C1.pocket_piece_times hN.good hr
    exact ⟨p', by rwa [hs] at hp'⟩
  choose q hq using hex
  exact ⟨q, hq⟩

theorem fin_bank {γ : ℝ} {h : HField} {q : Side → Piece} (hm : PieceMatch γ h q) (i : Side) (r : ℝ) :
    bankLen γ (pieceField γ h (q i)) i.opp (Ioc 0 r) < ⊤ := by
  cases i
  · exact hm.finL r
  · exact hm.finR r

/-- **At the length `s`**: on the time of the chord. -/
theorem at_iff {γ : ℝ} {x : HField × Curve} {q : Side → Piece} (hc : S13K.Nice x.2) (hq : PiecesOf x.2 q) (hm : PieceMatch γ x.1 q)
    {ν : Measure ℝ} (hν : HalfLength γ x.1 x.2 ν) (s : ℝ) (t : ℝ≥0) :
    AtLength γ s x t ↔ ∃ ρ ∈ Ioo (0 : ℝ) 1, x.2.run ρ = pt ((Zip.capOf x.2).η t) ∧ ν (Ioc 0 ρ) = ENNReal.ofReal s := by
  constructor
  · rintro ⟨q', hq', hm', H⟩
    obtain ⟨r, hr, h1, h2⟩ := H .left
    refine ⟨_, ?_, h2, ?_⟩
    · exact (bank_of_piece hc (hq' .left)).image ▸ mem_image_of_mem _ hr
    · rw [← bank_piece hc hν hq' hm' .left hr]; exact h1
  · rintro ⟨ρ, hρ, h1, h2⟩
    refine ⟨q, hq, hm, fun e => ?_⟩
    rw [← (bank_of_piece hc (hq e)).image] at hρ
    obtain ⟨r, hr, rfl⟩ := hρ
    exact ⟨r, hr, (bank_piece hc hν hq hm e hr).trans h2, h1⟩

end MoT.N23.ChordChaos
