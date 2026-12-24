import MoT.S29N3ADef
import MoT.S33J1C
import MoT.S31B4C
import MoT.S33P4A

/-!
# Piece 29.N3a, part A: the passage times of a circle, and the middle read by coordinates (deterministic)

* `circle_anti`, `circle_near`: the passage time of the height `u` on a circle falls strictly in `u` and is continuous from the left.
* `place γ x φ u`: the point of the common contour at the time `u` in the closed chain of the middle. `place_bead`: where it has a coordinate which is
  not a mark, it is a point of this bead. `place_cont`: each coordinate is continuous. `same_of_place`: equal places are one visit.
* `bank_full`: the bank vector runs through every point of a bank with finite lengths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-! ## One circle -/

section Path
variable {x : ℝ≥0 → ℝ} {v : ℝ≥0} {u u' : ℝ}

theorem circle_anti (hc : Lev.IsLooptreeCore x) (hv : v ∈ Lev.jumps x) (hu : u ∈ Icc 0 (Lev.jump x v)) (hu' : u' ∈ Icc 0 (Lev.jump x v)) (h : u < u') :
    Lev.circleTime x v u' < Lev.circleTime x v u := by
  have p := pass hc hv hu
  have p' := pass hc hv hu'
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h1 | h1
  · have := p'.above _ ⟨p.le, h1⟩
    rw [p.val] at this; linarith
  · have := p.val
    rw [h1, p'.val] at this; linarith

/-- Left continuity in the height. -/
theorem circle_near (hc : Lev.IsLooptreeCore x) (hv : v ∈ Lev.jumps x) (hu : u ∈ Ioo 0 (Lev.jump x v)) {T : ℝ≥0} (hT : Lev.circleTime x v u < T) :
    ∃ u' ∈ Ioo 0 u, Lev.circleTime x v u' < T := by
  obtain ⟨h1, -⟩ := hc.circle_passage v hv u ⟨hu.1.le, hu.2.le⟩
  obtain ⟨q, hq, hqT⟩ := exists_lt_of_csInf_lt h1 hT
  have hq2 : x q < Function.leftLim x v + u := hq.2
  obtain ⟨u', h2, h3⟩ := exists_between (max_lt (show x q - Function.leftLim x v < u by linarith) hu.1)
  have h4 : x q - Function.leftLim x v < u' := (le_max_left _ _).trans_lt h2
  have h5 : Lev.circleTime x v u' ≤ q :=
    csInf_le (OrderBot.bddBelow _) (show q ∈ {t | v ≤ t ∧ x t < Function.leftLim x v + u'} from ⟨hq.1, by linarith⟩)
  exact ⟨u', ⟨(le_max_right _ _).trans_lt h2, h3⟩, h5.trans_lt hqT⟩

end Path

/-! ## The points of a closed chain -/

theorem mem_cases {γ : ℝ} {r : RawChain HField} {q : Pos} (hq : q ∈ pts γ r (noForest γ)) :
    (q.1 = 0 ∧ q.2.2 = fun _ _ => pole) ∧ (∀ n, r n = none → q.2.1 n = pt 0) ∧
      ((∀ n, q.2.1 n = pt 0 ∨ q.2.1 n = pole) ∨ ∃ i, ∃ z : ℂ, (r i).isSome ∧ 0 ≤ z.im ∧ q = beadPt r i (pt z)) := by
  rcases hq with rfl | ((⟨i, z, hi, hz, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, h, -⟩) | ⟨s, G, v, z, h, -⟩
  · exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl, .inl fun _ => .inl rfl⟩
  · refine ⟨⟨rfl, rfl⟩, fun n hn => ?_, .inr ⟨i, z, hi, hz, rfl⟩⟩
    have h1 : n ≠ i := fun h => by rw [← h, hn] at hi; simp at hi
    simp [beadPt, h1, hn]
  · refine ⟨⟨rfl, rfl⟩, fun n hn => by simp [cutPt, hn], .inl fun n => ?_⟩
    simp only [cutPt]
    split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · simp [noForest] at h
  · simp [noForest] at h

theorem run_late (c : Curve) {r : ℝ} (h : 1 ≤ r) : c.run r = c.run 1 := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · have h1 : r ∉ unitInterval := fun h1 => not_lt.2 h1.2 h
    simp only [Curve.run, h1, dite_false, not_lt.2 (zero_le_one.trans h.le), ite_false, right_mem_Icc.2 (zero_le_one' ℝ), dite_true]
    rfl

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve} {u u' : ℝ≥0}

variable (W : Glue γ x t d φ)
include W

theorem place_mem (u : ℝ≥0) : place γ x φ u ∈ pts γ (forget (mid γ (one x))) (noForest γ) := W.weld.maps _ (contour_mem _ u)

theorem place_bead (h0 : (place γ x φ u).2.1 n ≠ pt 0) (h1 : (place γ x φ u).2.1 n ≠ pole) :
    place γ x φ u = beadPt (forget (mid γ (one x))) n ((place γ x φ u).2.1 n) ∧ (forget (mid γ (one x)) n).isSome ∧
      (place γ x φ u).2.1 n ∈ closure half := by
  obtain ⟨-, -, h | ⟨i, z, hi, hz, h⟩⟩ := mem_cases (place_mem W u)
  · rcases h n with h | h
    · exact absurd h h0
    · exact absurd h h1
  · have hn : n = i := by
      by_contra hne
      rw [h] at h0 h1
      simp only [beadPt, hne, ite_false] at h0 h1
      split_ifs at h0 h1
      · exact h1 rfl
      · exact h0 rfl
    subst hn
    have e : (place γ x φ u).2.1 n = pt z := by rw [h]; simp [beadPt]
    rw [e]
    exact ⟨h, hi, N9_4.pt_mem_closure_half.2 hz⟩

/-- Two times with the same coordinates have the same place. -/
theorem place_ext (h : ∀ n, (place γ x φ u).2.1 n = (place γ x φ u').2.1 n) : place γ x φ u = place γ x φ u' := by
  obtain ⟨⟨a1, a2⟩, -⟩ := mem_cases (place_mem W u)
  obtain ⟨⟨b1, b2⟩, -⟩ := mem_cases (place_mem W u')
  exact Prod.ext (a1.trans b1.symm) (Prod.ext (funext h) (a2.trans b2.symm))

/-- Each coordinate of the place is continuous. -/
theorem place_cont (n : ℕ) : Continuous fun u => (place γ x φ u).2.1 n := by
  rcases hn : mid γ (one x) n with _ | ⟨l, g, b⟩
  · have h : (fun u => (place γ x φ u).2.1 n) = fun _ => pt 0 := funext fun u =>
      (mem_cases (place_mem W u)).2.1 n (by rw [forget, RawChain.map, hn]; rfl)
    rw [h]; exact continuous_const
  · obtain ⟨θ, h1, h2, h3, -, -, h4⟩ := W.weld.chord n l g b hn
    have hrun : ∀ r, 0 ≤ r → (b 0).run r = (b 0).run (min r 1) := fun r hr => by
      rcases le_total r 1 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact run_late (b 0) h
    have h5 : Continuous fun u => (b 0).run (min (θ u) 1) :=
      (N1_2.continuousOn_run (b 0)).comp_continuous (h1.min continuous_const) fun u =>
        ⟨le_min (h3 ▸ h2 zero_le) zero_le_one, min_le_right _ _⟩
    refine h5.congr fun u => ?_
    rw [← hrun _ (h3 ▸ h2 zero_le)]
    exact (h4 u).symm

/-- Equal places are one visit. -/
theorem same_of_place (h : place γ x φ u = place γ x φ u') : Relation.EqvGen (SameVisit (forestOf γ x)) u u' := by
  have h1 := (W.weld.fibres (.left, contourPt γ bare (forestOf γ x .left) u) (.left, contourPt γ bare (forestOf γ x .left) u') (contour_mem _ u)
    (contour_mem _ u')).1 h
  have key : ∀ a c : Side × Pos, Relation.EqvGen (EqualTime (forestOf γ x)) a c →
      (∀ w, a.2 = contourPt γ bare (forestOf γ x a.1) w → ∃ w', c.2 = contourPt γ bare (forestOf γ x c.1) w' ∧ Relation.EqvGen (SameVisit (forestOf γ x)) w w') ∧
      ∀ w, c.2 = contourPt γ bare (forestOf γ x c.1) w → ∃ w', a.2 = contourPt γ bare (forestOf γ x a.1) w' ∧ Relation.EqvGen (SameVisit (forestOf γ x)) w w' := by
    intro a c hac
    induction hac with
    | rel a c hac =>
      obtain ⟨w₀, rfl, rfl⟩ := hac
      exact ⟨fun w hw => ⟨w₀, rfl, .rel _ _ ⟨_, hw.symm⟩⟩, fun w hw => ⟨w₀, rfl, .rel _ _ ⟨_, hw.symm⟩⟩⟩
    | refl a => exact ⟨fun w hw => ⟨w, hw, .refl _⟩, fun w hw => ⟨w, hw, .refl _⟩⟩
    | symm a c _ ih => exact ih.symm
    | trans a c e _ _ ih1 ih2 =>
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · obtain ⟨w', h2, h3⟩ := ih1.1 w hw
        obtain ⟨w'', h4, h5⟩ := ih2.1 w' h2
        exact ⟨w'', h4, h3.trans _ _ _ h5⟩
      · obtain ⟨w', h2, h3⟩ := ih2.2 w hw
        obtain ⟨w'', h4, h5⟩ := ih1.2 w' h2
        exact ⟨w'', h4, h3.trans _ _ _ h5⟩
  obtain ⟨w', h2, h3⟩ := (key _ _ h1).1 u rfl
  exact h3.trans _ _ _ (.rel _ _ ⟨_, h2.symm⟩)

theorem one_visit (hO : OneVisit (forestOf γ x) u) (h : place γ x φ u' = place γ x φ u) : u' = u := hO _ (same_of_place W h.symm)

omit W
/-! ## The bank -/

/-- The bank vector runs through every point of a bead with finite lengths, if it is continuous. -/
theorem bank_full {r : RawChain HField} {s : Side} (hn : (r n).isSome) (hf : ∀ y, 0 < y → bankPos γ r s n y < ⊤)
    (hc : ContinuousOn (fun y => bankVec γ r s y n) (Ici 0)) {x₀ : ℝ} (h0 : 0 < x₀) :
    ∃ y, 0 ≤ y ∧ bankVec γ r s y n = realPt (s.sign * x₀) := by
  -- compactness: the bank vector comes to every neighbourhood of the point, at bounded positions
  set Y : ℝ := (bankPos γ r s n (x₀ + 1)).toReal with hY
  have key : ∀ k : ℕ, ∃ y ∈ Icc 0 Y, ∃ z ∈ Ioo x₀ (x₀ + 1 / ((k : ℝ) + 1)), bankVec γ r s y n = realPt (s.sign * z) := fun k => by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨y, hy, -, z, hz, he⟩ := S31B4.bank_hit hn hf hc h0 (lt_add_of_pos_right x₀ hk) (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
    refine ⟨y, ⟨hy.le, ?_⟩, z, hz, he⟩
    by_contra hgt
    push Not at hgt
    have h1 : bankPos γ r s n (x₀ + 1) < ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_toReal (hf _ (by linarith)).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hy).2 hgt
    have hz0 : 0 < z := h0.trans hz.1
    -- beyond `Y` the vector is beyond `x₀ + 1`
    unfold bankVec at he
    rw [ite_eq_left hn, ite_eq_right (not_le.2 ((S31B4.bankPos_mono r s n (by linarith : (0 : ℝ) ≤ x₀ + 1)).trans_lt h1))] at he
    split_ifs at he with h2
    · have h3 : x₀ + 1 ≤ sInf {z | 0 < z ∧ ENNReal.ofReal y ≤ bankPos γ r s n z} := by
        obtain ⟨w, hw, hw'⟩ := h2
        refine le_csInf ⟨w, hw, hw'⟩ fun w hw => ?_
        by_contra hlt
        exact not_le.2 h1 (hw.2.trans (S31B4.bankPos_mono r s n (not_le.1 hlt).le))
      have h4 := congrArg (fun a => s.sign * a) (S33P4.realPt_inj he)
      simp only [S33P4.sign_cancel] at h4
      linarith [hz.2]
    · exact absurd he.symm (OnePoint.coe_ne_infty _)
  choose y hy z hz he using key
  obtain ⟨y₀, hy₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hy
  refine ⟨y₀, hy₀.1, ?_⟩
  have h1 : Tendsto (fun k => bankVec γ r s (y (ψ k)) n) atTop (𝓝 (bankVec γ r s y₀ n)) :=
    (hc y₀ hy₀.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => (hy (ψ k)).1⟩)
  have h2 : Tendsto z atTop (𝓝 x₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => (hz k).1.le) fun k => (hz k).2.le
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x₀
  have h3 : Tendsto (fun k => realPt (s.sign * z (ψ k))) atTop (𝓝 (realPt (s.sign * x₀))) :=
    ((N8_1Fin.continuous_realPt.comp (continuous_const.mul continuous_id)).tendsto x₀).comp (h2.comp hψ.tendsto_atTop)
  exact tendsto_nhds_unique h1 (h3.congr fun k => (he (ψ k)).symm)

end MoT.S29N3A
