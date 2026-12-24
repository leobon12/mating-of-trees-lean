import MoT.S29N3BC
import MoT.S29N3AA

/-!
# Piece 29.N3b, part D: bank points which are visited once (deterministic)

`marks_both`: if at the contour time `u` every bead coordinate is a mark, then the chord is at a point of both walls. `once_bank`: a contour point of time
`u` which is an inner point of a bank of a bead and is visited once by the contour is visited once by the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33P4 MoT.S33J1
open MoT.S29N3A (place place_cont place_bead place_ext one_visit)

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {n m : ℕ} {u v : ℝ≥0} {s : Side}

/-- A bead coordinate which is a mark. -/
def Mark (w : Sph) : Prop := w = pt 0 ∨ w = pole

theorem mark_closed : IsClosed {w | Mark w} := by
  have : {w | Mark w} = ({pt 0, pole} : Set Sph) := by ext w; simp [Mark]
  rw [this]; exact (toFinite _).isClosed

theorem mark_wall {c : Curve} {p : Piece} (hp : IsPiece half (wall c) p) {w : Sph} (hw : Mark w) (s : Side) : p.F w ∈ (wall c s).trace := by
  obtain ⟨⟨-, h1, h2⟩, a0, ab, b1, -⟩ := hp.2 s
  rcases hw with rfl | rfl
  · rw [h1]; exact ⟨_, ⟨a0, ab.le.trans b1⟩, rfl⟩
  · rw [h2]; exact ⟨_, ⟨a0.trans ab.le, b1⟩, rfl⟩

/-- An element of the closed half-plane which is not a mark is inside, or on one of the two banks. -/
theorem closure_cases {w : Sph} (hw : w ∈ closure half) (hm : ¬ Mark w) : w ∈ half ∨ ∃ (s : Side) (z : ℝ), 0 < z ∧ w = realPt (s.sign * z) := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (fun h => hm (.inr h) : w ≠ pole)
  have h0 : 0 ≤ z.im := N1_1.mem_closure_half hw
  rcases h0.lt_or_eq with h1 | h1
  · exact .inl ⟨z, h1, rfl⟩
  · have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1.symm)
    have hr : z.re ≠ 0 := fun h => hm (.inl (by rw [hz, h]; simp; rfl))
    obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hr
    obtain ⟨y, hy, e⟩ := N47_2Fin.ray_sign hs
    exact .inr ⟨s, y, hy, by rw [e]; exact congrArg pt hz⟩

variable (W : Glue γ x t d φ)
include W

omit W in
theorem some_of (h : (forget (mid γ (one x)) n).isSome) : ∃ l g b, mid γ (one x) n = some (l, g, b) := by
  rw [forget, RawChain.map] at h
  have : (mid γ (one x) n).isSome := by simpa using h
  obtain ⟨⟨l, g, b⟩, h⟩ := Option.isSome_iff_exists.1 this
  exact ⟨l, g, b, h⟩

theorem chord_cont : Continuous fun u => pt ((capOf x.2).η (t u)) :=
  OnePoint.continuous_coe.comp ((S29N0.eta_cont W.drives).comp W.time.cont)

/-- Where the coordinate of the bead `n` is not a mark. -/
theorem at_bead (h : ¬ Mark ((place γ x φ u).2.1 n)) : IsPiece half (wall x.2) (d.piece n) ∧ (d.out n).isSome ∧ (place γ x φ u).2.1 n ∈ closure half ∧
    pt ((capOf x.2).η (t u)) = (d.piece n).F ((place γ x φ u).2.1 n) := by
  have h' := not_or.1 h
  obtain ⟨-, h1, h2⟩ := place_bead W h'.1 h'.2
  obtain ⟨l, g, b, hn⟩ := some_of h1
  exact ⟨(W.piece hn).1, W.out ▸ h1, h2, (W.bead n l g b hn).2 u h'.1 h'.2⟩

/-- **Only marks: the chord is on both walls.** -/
theorem marks_both (hQ : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q) (h : ∀ n, Mark ((place γ x φ u).2.1 n)) (s : Side) :
    pt ((capOf x.2).η (t u)) ∈ (wall x.2 s).trace := by
  have hcl := N9_8.isClosed_trace (wall x.2 s)
  -- in every interval after `u` there is a time at which the chord is at a mark
  have key : ∀ c, u < c → ∃ v ∈ Ico u c, pt ((capOf x.2).η (t v)) ∈ (wall x.2 s).trace := fun c hc => by
    obtain ⟨u', hu', n, hn⟩ : ∃ u' ∈ Ioo u c, ∃ n, ¬ Mark ((place γ x φ u').2.1 n) := by
      by_contra hno
      push Not at hno
      have hd : DiscreteTopology ({pt 0, pole} : Set Sph) := inferInstance
      obtain ⟨q, hq, hqO⟩ := hQ u c hc
      obtain ⟨q', hq', -⟩ := hQ u q hq.1
      have h5 := one_visit W hqO (place_ext W fun m => isPreconnected_Ioo.constant_of_mapsTo ⟨hd⟩ (place_cont W m).continuousOn
        (fun u' hu' => by simpa [Mark] using hno u' hu' m) ⟨hq'.1, hq'.2.trans hq.2⟩ hq)
      exact hq'.2.ne h5
    set A : Set ℝ≥0 := {v | v ∈ Icc u u' ∧ Mark ((place γ x φ v).2.1 n)} with hA
    have hAc : IsClosed A := isClosed_Icc.inter (mark_closed.preimage (place_cont W n))
    have hAb : BddAbove A := ⟨u', fun v hv => hv.1.2⟩
    have hv := hAc.csSup_mem ⟨u, ⟨le_rfl, hu'.1.le⟩, h n⟩ hAb
    set v := sSup A
    have hvu : v < u' := lt_of_le_of_ne hv.1.2 fun h1 => hn (h1 ▸ hv.2)
    refine ⟨v, ⟨hv.1.1, hvu.trans hu'.2⟩, ?_⟩
    obtain ⟨hp, -, -, -⟩ := at_bead W hn
    have hw : (place γ x φ v).2.1 n ∈ closure half := by
      rcases hv.2 with h1 | h1 <;> rw [h1]
      · simpa [realPt] using N9_8.realPt_mem_closure_half 0
      · exact N4_5.pole_mem_closure_half
    have hnear : ∀ᶠ w in 𝓝[>] v, ¬ Mark ((place γ x φ w).2.1 n) := by
      filter_upwards [Ioo_mem_nhdsGT hvu] with w hw hm
      exact not_lt.2 (le_csSup hAb ⟨⟨hv.1.1.trans hw.1.le, hw.2.le⟩, hm⟩) hw.1
    have h1 : Tendsto (fun w => (d.piece n).F ((place γ x φ w).2.1 n)) (𝓝[>] v) (𝓝 ((d.piece n).F ((place γ x φ v).2.1 n))) :=
      ((hp.2 .left).1.1.2 _ hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((place_cont W n).tendsto v).mono_left nhdsWithin_le_nhds,
        hnear.mono fun w hw => (at_bead W hw).2.2.1⟩)
    have hne : (𝓝[>] v).NeBot := nhdsGT_neBot_of_exists_gt ⟨u', hvu⟩
    have h2 := tendsto_nhds_unique (((chord_cont W).tendsto v).mono_left nhdsWithin_le_nhds) (h1.congr' (hnear.mono fun w hw => (at_bead W hw).2.2.2.symm))
    show pt ((capOf x.2).η (t v)) ∈ _
    rw [h2]; exact mark_wall hp hv.2 s
  by_contra hn
  have h1 : ∀ᶠ v in 𝓝 u, pt ((capOf x.2).η (t v)) ∉ (wall x.2 s).trace := (chord_cont W).tendsto u (hcl.isOpen_compl.mem_nhds hn)
  obtain ⟨c, hc, hc'⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨u + 1, lt_add_one u⟩
  obtain ⟨v, hv, hv'⟩ := key c hc
  exact hc' hv hv'

theorem idx_zero (hn : (d.out n).isSome) : d.idx n = 0 := by
  obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨l', h', c', h1, -⟩ := W.list.1 n l g hq
  exact (S33J1.one_some h1).1

/-- The walls run through different beads in disjoint intervals of time. -/
theorem ordered (hn : (d.out n).isSome) (hm : (d.out m).isSome) (hp : IsPiece half (wall x.2) (d.piece n)) (hq : IsPiece half (wall x.2) (d.piece m))
    (hne : n ≠ m) : (∀ s, (d.piece n).b s ≤ (d.piece m).a s) ∨ ∀ s, (d.piece m).b s ≤ (d.piece n).a s :=
  (W.shape.ordered _ _ hp hq fun h => hne (W.list.2.1 n m hn hm ((idx_zero W hn).trans (idx_zero W hm).symm) h)).imp And.right And.right

/-- **An inner point of a bank which the contour visits once is visited once by the chord.** -/
theorem once_bank (hQ : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q) (hO : OneVisit (forestOf γ x) u) {z : ℝ} (hz : 0 < z)
    (h : (place γ x φ u).2.1 n = realPt (s.sign * z)) {q : ℝ≥0} (hq : (capOf x.2).η q = (capOf x.2).η (t u)) : q = t u := by
  obtain ⟨v, rfl⟩ := S31B4.time_surj W.time q
  have hnm : ¬ Mark ((place γ x φ u).2.1 n) := by rw [h]; exact not_or.2 (real_ne hz)
  obtain ⟨hp, hn, -, h1⟩ := at_bead W hnm
  rw [h] at h1
  have h2 : pt ((capOf x.2).η (t v)) = (d.piece n).F (realPt (s.sign * z)) := by rw [hq, h1]
  obtain ⟨-, -, -, -, -, hmo, him, hf⟩ := hp.2 s
  have hur : (d.piece n).u s z ∈ Ioo _ _ := him ▸ mem_image_of_mem _ hz
  obtain ⟨m, hm⟩ : ∃ m, ¬ Mark ((place γ x φ v).2.1 m) := by
    by_contra hno
    push Not at hno
    exact mid_off W.shape hp s hz (h2 ▸ marks_both W hQ hno s.opp)
  obtain ⟨hp', hm', h3, h4⟩ := at_bead W hm
  have hon : pt ((capOf x.2).η (t v)) ∈ (wall x.2 s).trace := by
    rw [h2, hf z hz]; exact ⟨_, ⟨(hp.2 s).2.1.trans hur.1.le, hur.2.le.trans (hp.2 s).2.2.2.1⟩, rfl⟩
  rcases closure_cases h3 hm with h5 | ⟨s', z', hz', h5⟩
  · exfalso
    have h6 : (d.piece m).F ((place γ x φ v).2.1 m) ∈ (d.piece m).U := (hp'.2 .left).1.1.1.2.2.1.mapsTo h5
    obtain ⟨w, -, e⟩ := hp'.1
    rw [← h4, e] at h6
    exact (connectedComponentIn_subset _ _ h6).2 (mem_walls hon)
  · rw [h5] at h4
    by_cases hs : s' = s
    · subst hs
      obtain ⟨-, a0', -, b1', -, hmo', him', hf'⟩ := hp'.2 s'
      have hur' : (d.piece m).u s' z' ∈ Ioo _ _ := him' ▸ mem_image_of_mem _ hz'
      have e1 : (d.piece m).u s' z' = (d.piece n).u s' z := by
        refine (S28C3.wall_good W.shape s').1 ⟨a0'.trans hur'.1.le, hur'.2.le.trans b1'⟩
          ⟨(hp.2 s').2.1.trans hur.1.le, hur.2.le.trans (hp.2 s').2.2.2.1⟩ ?_
        rw [← hf' z' hz', ← hf z hz, ← h4, h2]
      have hnm' : n = m := by
        by_contra hne
        rcases ordered W hn hm' hp hp' hne with h6 | h6
        · linarith [h6 s', hur.2, hur'.1]
        · linarith [h6 s', hur.1, hur'.2]
      subst hnm'
      have hzz : z' = z := hmo.injOn hz' hz e1
      rw [hzz, ← h] at h5
      have := one_visit W hO (u' := v) (by
        rw [(place_bead W (not_or.1 hm).1 (not_or.1 hm).2).1, (place_bead W (not_or.1 hnm).1 (not_or.1 hnm).2).1, h5])
      rw [this]
    · have hs' : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
      subst hs'
      exfalso
      refine mid_off W.shape hp s hz ?_
      obtain ⟨-, a0', -, b1', -, -, him', hf'⟩ := hp'.2 s.opp
      have hur' : (d.piece m).u s.opp z' ∈ Ioo _ _ := him' ▸ mem_image_of_mem _ hz'
      rw [← h2, h4, hf' z' hz']
      exact ⟨_, ⟨a0'.trans hur'.1.le, hur'.2.le.trans b1'⟩, rfl⟩

end MoT.S29N3B
