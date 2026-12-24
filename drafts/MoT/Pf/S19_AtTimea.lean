import MoT.SrfCut
import MoT.Pf.S19_N19_3c
import MoT.Pf.S18_N4
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N67_1FinClk
import MoT.Pf.S19_N19_3g

/-!
# Curves, charts and pieces under a similarity of the plane

`Φ` is a homeomorphism of the sphere and `e` a change of the time of the curve `A` with
`(A.map Φ).run (e t) = Φ (A.run t)`; `MoT.Pf.S18_N4.exists_time` gives such an `e` when `A.start ≠ A.finish`.
Then the parts, the times in a region, the block in a region, the tails shared with another curve, the merger, a chord
chart and a piece of a sector move with `Φ` and `e`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint OnePoint
open IGBlueprint.Lib.N60_4Fin (run_cont)
open MoT.Sfc
open scoped Topology

namespace MoT.Pf.S19_AtTime
open MoT MoT.Pf.S18_N4

/-- `e` is the time of `A` read on `A.map Φ`. -/
structure Timed (A : Curve) (Φ : Sph ≃ₜ Sph) (e : ℝ ≃o ℝ) : Prop where
  zero : e 0 = 0
  one : e 1 = 1
  run : ∀ t, (A.map Φ).run (e t) = Φ (A.run t)

theorem exists_timed {A : Curve} (hA : A.start ≠ A.finish) (Φ : Sph ≃ₜ Sph) : ∃ e, Timed A Φ e := by
  obtain ⟨e, h0, h1, h2⟩ := exists_time A hA Φ
  exact ⟨e, ⟨h0, h1, h2⟩⟩

variable {A B : Curve} {Φ : Sph ≃ₜ Sph} {e eB : ℝ ≃o ℝ}

theorem map_symm_map (X : Curve) (Φ : Sph ≃ₜ Sph) : (X.map Φ).map Φ.symm = X := by
  rw [IGBlueprint.Lib.N67_1Fin.map_map' Φ.continuous.continuousOn Φ.symm.continuous.continuousOn]
  have h : (Φ.symm ∘ Φ : Sph → Sph) = (Homeomorph.refl Sph : Sph → Sph) := funext fun z => Φ.symm_apply_apply z
  obtain ⟨p, hp⟩ := Quot.exists_rep X
  have hX : Curve.ofRaw p = X := hp
  conv_lhs => rw [h, ← hX, MoT.Pf.S19_N19_3.map_univ]
  exact hX

theorem map_cancel {X Y : Curve} (Φ : Sph ≃ₜ Sph) (h : X.map Φ = Y.map Φ) : X = Y := by
  rw [← map_symm_map X Φ, h, map_symm_map]

theorem Timed.mem_iff (H : Timed A Φ e) (t : ℝ) : e t ∈ unitInterval ↔ t ∈ unitInterval := by
  have himI : e '' unitInterval = unitInterval := by
    show e '' Icc 0 1 = Icc 0 1
    rw [e.image_Icc, H.zero, H.one]
  conv_lhs => rw [← himI]
  exact e.injective.mem_set_image

theorem Timed.Icc_mem (H : Timed A Φ e) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : e p ∈ Ioo (0 : ℝ) 1 := by
  rw [← H.zero, ← H.one]
  exact ⟨e.strictMono hp.1, e.strictMono hp.2⟩

theorem Timed.Ioo_iff (H : Timed A Φ e) (p : ℝ) : e p ∈ Ioo (0 : ℝ) 1 ↔ p ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, H.Icc_mem⟩
  have h0 : e 0 < e p := by rw [H.zero]; exact h.1
  have h1 : e p < e 1 := by rw [H.one]; exact h.2
  exact ⟨e.lt_iff_lt.1 h0, e.lt_iff_lt.1 h1⟩

theorem Timed.trace (H : Timed A Φ e) : (A.map Φ).trace = Φ '' A.trace := by
  have himI : e '' unitInterval = unitInterval := by
    show e '' Icc 0 1 = Icc 0 1
    rw [e.image_Icc, H.zero, H.one]
  unfold Curve.trace
  conv_lhs => rw [← himI]
  rw [image_image, image_image]
  exact image_congr fun t _ => H.run t

theorem Timed.times (H : Timed A Φ e) (z : Sph) : (A.map Φ).times (Φ z) = e '' A.times z := by
  ext t
  constructor
  · rintro ⟨ht, hr⟩
    refine ⟨e.symm t, ⟨(H.mem_iff _).1 (by rwa [e.apply_symm_apply]), ?_⟩, e.apply_symm_apply t⟩
    have h := H.run (e.symm t)
    rw [e.apply_symm_apply, hr] at h
    exact (Φ.injective h).symm
  · rintro ⟨s, ⟨hs, hr⟩, rfl⟩
    exact ⟨(H.mem_iff s).2 hs, by rw [H.run, hr]⟩

theorem Timed.part (H : Timed A Φ e) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (A.map Φ).part (e a) (e b) = (A.part a b).map Φ := by
  rw [IGBlueprint.Lib.N47_2Fin.part_of (d := A.map Φ) (G := fun t => Φ (A.run t)) (σ := e) hab
    e.continuous.continuousOn (e.monotone.monotoneOn _) (fun t _ => H.run t),
    IGBlueprint.Lib.N60_4Fin.part_map ha hab hb Φ.continuous.continuousOn]

/-! ### The block of a curve in a region -/

theorem Timed.inRegion (H : Timed A Φ e) (U : Set Sph) : (A.map Φ).inRegion (Φ '' U) = e '' A.inRegion U := by
  ext t
  constructor
  · rintro ⟨ht, hr⟩
    refine ⟨e.symm t, ⟨(H.mem_iff _).1 (by rwa [e.apply_symm_apply]), ?_⟩, e.apply_symm_apply t⟩
    have h := H.run (e.symm t)
    rw [e.apply_symm_apply] at h
    rw [h] at hr
    exact Φ.injective.mem_set_image.1 hr
  · rintro ⟨s, ⟨hs, hr⟩, rfl⟩
    exact ⟨(H.mem_iff s).2 hs, by rw [H.run]; exact mem_image_of_mem _ hr⟩

private theorem sInf_time (H : Timed A Φ e) {S : Set ℝ} (hS : S ⊆ unitInterval) :
    sInf (e '' S) = e (sInf S) ∧ sSup (e '' S) = e (sSup S) := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, image_empty, Real.sInf_empty, Real.sSup_empty, H.zero]
    exact ⟨rfl, rfl⟩
  · have hb : BddBelow S := ⟨0, fun x hx => (hS hx).1⟩
    have ha : BddAbove S := ⟨1, fun x hx => (hS hx).2⟩
    exact ⟨(e.monotone.map_csInf_of_continuousAt e.continuous.continuousAt h hb).symm,
      (e.monotone.map_csSup_of_continuousAt e.continuous.continuousAt h ha).symm⟩

theorem Timed.firstIn (H : Timed A Φ e) (U : Set Sph) :
    (A.map Φ).firstIn (Φ '' U) = e (A.firstIn U) ∧ (A.map Φ).lastIn (Φ '' U) = e (A.lastIn U) := by
  unfold Curve.firstIn Curve.lastIn
  rw [H.inRegion]
  exact sInf_time H fun x hx => hx.1

private theorem first_le_last (A : Curve) (U : Set Sph) :
    0 ≤ A.firstIn U ∧ A.firstIn U ≤ A.lastIn U ∧ A.lastIn U ≤ 1 := by
  unfold Curve.firstIn Curve.lastIn
  have hS : A.inRegion U ⊆ unitInterval := fun x hx => hx.1
  rcases (A.inRegion U).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty, Real.sSup_empty]
    exact ⟨le_rfl, le_rfl, zero_le_one⟩
  · have hb : BddBelow (A.inRegion U) := ⟨0, fun x hx => (hS hx).1⟩
    have ha : BddAbove (A.inRegion U) := ⟨1, fun x hx => (hS hx).2⟩
    exact ⟨le_csInf h fun x hx => (hS hx).1, csInf_le_csSup h hb ha, csSup_le h fun x hx => (hS hx).2⟩

/-- **The block in a region moves.** -/
theorem Timed.inBlock (H : Timed A Φ e) (U : Set Sph) : (A.map Φ).inBlock (Φ '' U) = (A.inBlock U).map Φ := by
  have h := first_le_last A U
  unfold Curve.inBlock
  rw [(H.firstIn U).1, (H.firstIn U).2]
  exact H.part h.1 h.2.1 h.2.2

/-! ### Common tails and the merger -/

theorem Timed.part_one (H : Timed A Φ e) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (A.map Φ).part (e p) 1 = (A.part p 1).map Φ := by
  conv_lhs => rw [← H.one]
  exact H.part hp.1.le hp.2.le le_rfl

theorem tail_iff (H : Timed A Φ e) (HB : Timed B Φ eB) (p q : ℝ) :
    (e p, eB q) ∈ (A.map Φ).tailPairs (B.map Φ) ↔ (p, q) ∈ A.tailPairs B := by
  show e p ∈ Ioo (0 : ℝ) 1 ∧ eB q ∈ Ioo (0 : ℝ) 1 ∧ (A.map Φ).part (e p) 1 = (B.map Φ).part (eB q) 1 ↔
    p ∈ Ioo (0 : ℝ) 1 ∧ q ∈ Ioo (0 : ℝ) 1 ∧ A.part p 1 = B.part q 1
  rw [H.Ioo_iff, HB.Ioo_iff]
  refine and_congr_right fun hp => and_congr_right fun hq => ?_
  rw [H.part_one hp, HB.part_one hq]
  exact ⟨map_cancel Φ, fun h => by rw [h]⟩

/-- **The merger moves**, where there is one. -/
theorem merger_move (H : Timed A Φ e) (HB : Timed B Φ eB) (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    (A.map Φ).merger (B.map Φ) = (e (A.merger B).1, eB (A.merger B).2) := by
  have h : IsLeast ((A.map Φ).tailPairs (B.map Φ)) (e (A.merger B).1, eB (A.merger B).2) := by
    refine ⟨(tail_iff H HB _ _).2 hm.1, fun q hq => ?_⟩
    have h1 : (e.symm q.1, eB.symm q.2) ∈ A.tailPairs B := by
      rw [← tail_iff H HB, e.apply_symm_apply, eB.apply_symm_apply]
      exact hq
    have h2 := hm.2 h1
    refine ⟨?_, ?_⟩
    · have := e.monotone h2.1
      rwa [e.apply_symm_apply] at this
    · have := eB.monotone h2.2
      rwa [eB.apply_symm_apply] at this
  exact (Classical.epsilon_spec (p := IsLeast ((A.map Φ).tailPairs (B.map Φ))) ⟨_, h⟩).unique h

/-! ### Components, chord charts, pieces -/

theorem isComp_move (Φ : Sph ≃ₜ Sph) {K U : Set Sph} (h : IsComp K U) : IsComp (Φ '' K) (Φ '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨Φ z, mem_image_of_mem _ hz, Φ.image_connectedComponentIn hz⟩

theorem chordChart_move {a v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (a * z + v)) (hpole : Φ pole = pole)
    {f : SphereMap} {V : Region} {x y : Sph} (h : ChordChart f V x y) :
    ChordChart (Φ ∘ f) (Φ '' V) (Φ x) (Φ y) := by
  obtain ⟨⟨⟨hh, hUr, hbij, hcF, hd⟩, hcl⟩, h0, h1⟩ := h
  refine ⟨⟨⟨hh, ⟨Φ.isOpenMap _ hUr.1, hUr.2.image _ Φ.continuous.continuousOn⟩, ?_, ?_, ?_⟩,
    Φ.continuous.comp_continuousOn hcl⟩, congrArg Φ h0, congrArg Φ h1⟩
  · exact (Φ.injective.injOn.bijOn_image).comp hbij
  · exact Φ.continuous.comp_continuousOn hcF
  · intro z hz hne
    have hne' : f (pt z) ≠ pole := fun h => hne (by rw [Function.comp_apply, h, hpole])
    have hev : ∀ᶠ w in 𝓝 z, localCoord (Φ ∘ f) w = a * localCoord f w + v := by
      have hopen : IsOpen (pt ⁻¹' (half : Set Sph)) := hh.1.preimage OnePoint.continuous_coe
      have hcont : ContinuousAt (fun w => f (pt w)) z :=
        (hcF.continuousAt (hh.1.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
      filter_upwards [hcont.eventually_ne hne'] with w hw
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hw
      show value (Φ (f (pt w))) = a * value (f (pt w)) + v
      rw [← hy]
      show value (Φ (pt y)) = a * value (pt y) + v
      rw [hΦ]
      rfl
    exact (((hd z hz hne').const_mul a).add_const v).congr_of_eventuallyEq hev

/-- `BlockChart A V f b` of Section 19, written out: the chart `f` of the block of `A` in `V` in which it is `b`. -/
theorem blockChart_move {a v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (a * z + v)) (hpole : Φ pole = pole)
    (H : Timed A Φ e) {V : Region} {f : SphereMap} {b : Curve}
    (h : (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
      b.map f = A.inBlock V) :
    (∃ x y, ChordChart (Φ ∘ f) (Φ '' V) x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
      b.map (Φ ∘ f) = (A.map Φ).inBlock (Φ '' V) := by
  obtain ⟨⟨x, y, hf⟩, hs, hfin, htr, hm⟩ := h
  refine ⟨⟨_, _, chordChart_move hΦ hpole hf⟩, hs, hfin, htr, ?_⟩
  have hc : ContinuousOn f b.trace := by
    rw [htr]
    exact hf.1.2
  rw [H.inBlock, ← hm, IGBlueprint.Lib.N67_1Fin.map_map' hc Φ.continuous.continuousOn]

/-- The piece moved by `Φ`, with the times of the walls changed by `e`. -/
def movePiece (Φ : Sph ≃ₜ Sph) (e : Side → ℝ ≃o ℝ) (p : Piece) : Piece :=
  ⟨Φ '' p.U, Φ ∘ p.F, fun s => e s (p.a s), fun s => e s (p.b s), fun s x => e s (p.u s x)⟩

theorem isPiece_move {a v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (a * z + v)) (hpole : Φ pole = pole) {K : Region}
    {W : Side → Curve} {e : Side → ℝ ≃o ℝ} (H : ∀ s, Timed (W s) Φ (e s)) {p : Piece} (h : IsPiece K W p) :
    IsPiece (Φ '' K) (fun s => (W s).map Φ) (movePiece Φ e p) := by
  obtain ⟨hc, h⟩ := h
  refine ⟨?_, fun s => ?_⟩
  · have := isComp_move Φ hc
    rw [image_diff Φ.injective, image_union, ← (H .left).trace, ← (H .right).trace] at this
    exact this
  obtain ⟨hf, h0, hab, h1, hc, hm, him, hv⟩ := h s
  refine ⟨?_, ?_, (e s).strictMono hab, ?_, (e s).continuous.comp_continuousOn hc,
    (e s).strictMono.comp_strictMonoOn hm, ?_, fun x hx => ?_⟩
  · have := chordChart_move hΦ hpole hf
    rwa [← (H s).run, ← (H s).run] at this
  · show 0 ≤ e s (p.a s)
    rw [← (H s).zero]
    exact (e s).monotone h0
  · show e s (p.b s) ≤ 1
    rw [← (H s).one]
    exact (e s).monotone h1
  · show (fun x => e s (p.u s x)) '' Ioi 0 = Ioo (e s (p.a s)) (e s (p.b s))
    rw [← (e s).image_Ioo, ← him, image_image]
  · show Φ (p.F (realPt (s.sign * x))) = ((W s).map Φ).run (e s (p.u s x))
    rw [hv x hx, (H s).run]

end MoT.Pf.S19_AtTime
