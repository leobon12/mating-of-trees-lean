import MoT.S19BRAF
import MoT.S19BRAD
import MoT.Sec19N3
import MoT.SkBJoin

/-!
# S19BRA, part G: the clauses of `HalfRead` about the whole list

`Blk` is what 19.N19.3 of the other form (`S19.n19_3_blocks`) says of the times of the blocks. `halfRead` puts the clauses together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB MoT.Pf.S19_N19_U

/-- The order of the blocks in time, and the null set of the times in no block. -/
structure Blk (c : Contour) (a : ℝ) (e : Side) : Prop where
  disj : ∀ U U', IsComp (openHalf c a e) U → IsComp (openHalf c a e) U' → U ≠ U' →
    Disjoint (Ioo ((outward c a e).firstIn U) ((outward c a e).lastIn U)) (Ioo ((outward c a e).firstIn U') ((outward c a e).lastIn U'))
  order : ∀ U U', IsComp (openHalf c a e) U → IsComp (openHalf c a e) U' → (outward c a e).firstIn U < (outward c a e).firstIn U' →
    ∀ s, outPath c a e s ∈ U → ∀ s', outPath c a e s' ∈ U' → s < s'
  null : volume {s : ℝ | 0 < s ∧ ∀ U, IsComp (openHalf c a e) U → outPath c a e s ∉ U} = 0

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {b : ℕ → ℝ → Sph}

section chain

variable (G : Good γ h c a e) (B : Blk c a e) (L : HalfLift γ h c a e r V F b)
include L

theorem lift_at {n : ℕ} (hn : (r n).isSome) :
    ∃ p, r n = some (lab r n, p) ∧ lab r n = (outward c a e).firstIn (V n) ∧ BeadLift γ h c a e (V n) p (F n) (b n) := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have hl : lab r n = l := by simp [lab, hp]
  exact ⟨p, by rw [hl, hp], by rw [hl]; exact (L.entry n l p hp).1, (L.entry n l p hp).2⟩

include G

theorem shape_at {n : ℕ} (hn : (r n).isSome) : (∃ o d, 0 ≤ o ∧ o < d ∧ beadTimes c a e (V n) = Icc o d) ∨
    ∃ o, 0 ≤ o ∧ beadTimes c a e (V n) = Ici o := by
  obtain ⟨p, -, -, hL⟩ := lift_at L hn
  obtain ⟨ρ, T, H⟩ := G.timed hL
  rcases H.shape with ⟨o, d, h1, h2, h3, -⟩ | ⟨o, h1, h3, -, -⟩
  · exact Or.inl ⟨o, d, h1, h2, h3⟩
  · exact Or.inr ⟨o, h1, h3⟩

/-- Two different times of each interval. -/
theorem two_times {n : ℕ} (hn : (r n).isSome) : ∃ u ∈ beadTimes c a e (V n), ∃ v ∈ beadTimes c a e (V n), 0 ≤ u ∧ u < v := by
  rcases shape_at G L hn with ⟨o, d, h1, h2, h3⟩ | ⟨o, h1, h3⟩ <;> rw [h3]
  · exact ⟨o, ⟨le_rfl, h2.le⟩, d, ⟨h2.le, le_rfl⟩, h1, h2⟩
  · exact ⟨o, mem_Ici.2 le_rfl, o + 1, mem_Ici.2 (by linarith), h1, by linarith⟩

include B

/-- Different beads have different labels. -/
theorem lab_ne {n m : ℕ} (hn : (r n).isSome) (hm : (r m).isSome) (hnm : n ≠ m) : lab r n ≠ lab r m := by
  obtain ⟨p, -, h1, hL⟩ := lift_at L hn
  obtain ⟨p', -, h1', hL'⟩ := lift_at L hm
  intro he
  have hV : V n ≠ V m := fun hV => hnm ((L.all (V n) hL.comp).unique ⟨hn, rfl⟩ ⟨hm, hV.symm⟩)
  have h2 := (first_lt_last (comp_open hL.comp) (G.single _ hL.comp).1).2.2
  have h3 := (first_lt_last (comp_open hL'.comp) (G.single _ hL'.comp).1).2.2
  have h4 := B.disj _ _ hL.comp hL'.comp hV
  rw [← h1, he, h1'] at h4
  rw [← h1, he, h1'] at h2
  obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min h2 h3)
  exact Set.disjoint_left.1 h4 ⟨hz1, hz2.trans_le (min_le_left _ _)⟩ ⟨hz1, hz2.trans_le (min_le_right _ _)⟩

omit G in
/-- The closed intervals are in the weak order of the labels. -/
theorem times_le {n m : ℕ} (hn : (r n).isSome) (hm : (r m).isSome) (hlt : lab r n < lab r m) {u v : ℝ}
    (hu : u ∈ beadTimes c a e (V n)) (hv : v ∈ beadTimes c a e (V m)) : u ≤ v := by
  obtain ⟨p, -, h1, hL⟩ := lift_at L hn
  obtain ⟨p', -, h1', hL'⟩ := lift_at L hm
  rw [h1, h1'] at hlt
  have key := B.order _ _ hL.comp hL'.comp hlt
  have h2 : ∀ v', outPath c a e v' ∈ V m → u ≤ v' := fun v' hv' =>
    closure_minimal (t := Iic v') (fun u' hu' => (key u' hu' v' hv').le) isClosed_Iic hu
  exact closure_minimal (t := Ici u) (fun v' hv' => h2 v' hv') isClosed_Ici hv

/-- With another bead in between the order is strict. -/
theorem times_lt (hD : Dens r) {n m : ℕ} (hn : (r n).isSome) (hm : (r m).isSome) (hlt : lab r n < lab r m) {u v : ℝ}
    (hu : u ∈ beadTimes c a e (V n)) (hv : v ∈ beadTimes c a e (V m)) : u < v := by
  obtain ⟨j, hj, h1, h2⟩ := hD.between n m hn hm hlt
  obtain ⟨s, hs, t, ht, -, hst⟩ := two_times G L hj
  exact (times_le B L hn hj h1 hu hs).trans_lt (hst.trans_le (times_le B L hj hm h2 ht hv))

omit G in
/-- Every nonempty interval of positive times has a time in an open bead. -/
theorem exists_visit {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : ∃ u ∈ Ioo x y, ∃ n, (r n).isSome ∧ outPath c a e u ∈ V n := by
  by_contra hn
  push Not at hn
  have h1 : Ioo x y ⊆ {s : ℝ | 0 < s ∧ ∀ U, IsComp (openHalf c a e) U → outPath c a e s ∉ U} := fun u hu =>
    ⟨hx.trans_lt hu.1, fun U hU h2 => by
      obtain ⟨n, ⟨h3, h4⟩, -⟩ := L.all U hU
      exact hn u hu n h3 (by rw [h4]; exact h2)⟩
  have h2 := measure_mono_null h1 B.null
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- `HalfRead.thin`. -/
theorem read_thin (hD : Dens r) : (∀ n, (r n).isSome → ∃ o d, 0 < o ∧ o < d ∧ beadTimes c a e (V n) = Icc o d) ∧
    ∀ u > 0, {n | (r n).isSome ∧ beadTimes c a e (V n) ⊆ Iic u}.Infinite := by
  refine ⟨fun n hn => ?_, fun u hu hfin => ?_⟩
  · obtain ⟨m, hm, h1⟩ := hD.before n hn
    obtain ⟨m', hm', h2⟩ := hD.after n hn
    obtain ⟨s, hs, -, -, hs0, -⟩ := two_times G L hm
    obtain ⟨t, ht, -⟩ := two_times G L hm'
    rcases shape_at G L hn with ⟨o, d, -, h4, h5⟩ | ⟨o, h3, h5⟩
    · exact ⟨o, d, hs0.trans_lt (times_lt G B L hD hm hn h1 hs (by rw [h5]; exact ⟨le_rfl, h4.le⟩)), h4, h5⟩
    · exfalso
      have h6 : max o t ∈ beadTimes c a e (V n) := by rw [h5]; exact le_max_left o t
      exact absurd (times_lt G B L hD hn hm' h2 h6 ht) (not_lt.2 (le_max_right o t))
  · obtain ⟨v, hv, n, hn, hvn⟩ := exists_visit B L le_rfl hu
    have hvB : v ∈ beadTimes c a e (V n) := subset_closure hvn
    have step : ∀ m, (r m).isSome → lab r m < lab r n → beadTimes c a e (V m) ⊆ Iic u := fun m hm h1 s hs =>
      (times_le B L hm hn h1 hs hvB).trans hv.2.le
    set S := {n | (r n).isSome ∧ beadTimes c a e (V n) ⊆ Iic u} ∩ {m | lab r m < lab r n} with hS
    have hSf : S.Finite := hfin.subset inter_subset_left
    obtain ⟨m, hm, h1⟩ := hD.before n hn
    obtain ⟨k, hk, hmin⟩ := Set.exists_min_image S (lab r) hSf ⟨m, ⟨hm, step m hm h1⟩, h1⟩
    obtain ⟨j, hj, h2⟩ := hD.before k hk.1.1
    exact absurd (hmin j ⟨⟨hj, step j hj (h2.trans hk.2)⟩, h2.trans hk.2⟩) (not_le.2 h2)

/-- `HalfRead.thick`. -/
theorem read_thick (hO : One r) : ∃ n, (r n).isSome ∧ (∀ m, (r m).isSome → m = n) ∧ beadTimes c a e (V n) = Ici 0 := by
  obtain ⟨n, hn, h1⟩ := hO
  refine ⟨n, hn, h1, Subset.antisymm (fun u hu => ?_) fun u hu => ?_⟩
  · obtain ⟨p, -, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact times_nonneg H hu
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨v, hv, m, hm, h2⟩ := exists_visit B L (show (0 : ℝ) ≤ u from hu) (show u < u + ε by linarith)
    refine ⟨v, by rw [h1 m hm] at h2; exact h2, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2]

/-- **The reading of the half.** -/
theorem halfRead (hS : Shp (2 < γ ^ 2) (fun p : Dec hWin 1 => Ends (p.2 0)) r) : HalfRead γ h c a e r V b := by
  have hlt : ∀ n m, (r n).isSome → (r m).isSome → lab r n < lab r m → ∀ u ∈ beadTimes c a e (V n), ∀ v ∈ beadTimes c a e (V m), u < v := by
    intro n m hn hm hnm u hu v hv
    by_cases h2 : 2 < γ ^ 2
    · exact times_lt G B L (hS.1 h2).1 hn hm hnm hu hv
    · obtain ⟨k, -, hk⟩ := hS.2 h2
      rw [hk n hn, hk m hm] at hnm
      exact absurd hnm (lt_irrefl _)
  have hE : ∀ n, (r n).isSome → ∀ p, r n = some (lab r n, p) → Ends (p.2 0) ∨ beadTimes c a e (V n) = Ici 0 := by
    intro n hn p hp
    by_cases h2 : 2 < γ ^ 2
    · left
      have h3 := (hS.1 h2).2 ⟨n, hn⟩
      have h4 := S05M5.eq_some r ⟨n, hn⟩
      rw [show r ((⟨n, hn⟩ : S05M5.Occ r) : ℕ) = r n from rfl, hp] at h4
      have h5 : p = S05M5.ob r ⟨n, hn⟩ := (Prod.ext_iff.1 (Option.some.inj h4)).2
      rw [h5]; exact h3
    · right
      obtain ⟨m, -, h3, h4⟩ := read_thick G B L (hS.2 h2)
      rw [h3 n hn, h4]
  refine ⟨fun n m hn hm hnm => ?_, fun n m hn hm => ⟨hlt n m hn hm, fun H => ?_⟩, fun h2 => read_thin G B L (hS.1 h2).1,
    fun h2 => read_thick G B L (hS.2 (not_lt.2 h2)), fun n hn => ?_, ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn u hu => ?_,
    fun n hn u hu => ?_, fun n l p hp => ?_, fun n hn u hu => ?_, fun n l p hp => ?_⟩
  · rw [Set.disjoint_left]
    intro u hu hu'
    rcases lt_or_gt_of_ne (lab_ne G B L hn hm hnm) with h1 | h1
    · exact lt_irrefl _ (hlt n m hn hm h1 u hu u hu')
    · exact lt_irrefl _ (hlt m n hm hn h1 u hu' u hu)
  · obtain ⟨u, hu, -⟩ := two_times G L hn
    obtain ⟨v, hv, -⟩ := two_times G L hm
    by_contra hn'
    rcases lt_or_eq_of_le (not_lt.1 hn') with h1 | h1
    · exact lt_asymm (H u hu v hv) (hlt m n hm hn h1 v hv u hu)
    · by_cases hnm : n = m
      · subst hnm; exact lt_irrefl _ (H u hu u hu)
      · exact lab_ne G B L hn hm hnm h1.symm
  · obtain ⟨p, -, -, hL⟩ := lift_at L hn
    exact bead_visits G hL.comp
  · refine measure_mono_null (fun u hu => ?_ : _ ⊆ {0} ∪ {s : ℝ | 0 < s ∧ ∀ U, IsComp (openHalf c a e) U → outPath c a e s ∉ U})
      (measure_union_null (measure_singleton 0) B.null)
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u from hu.1) with h1 | h1
    · exact Or.inl h1.symm
    · refine Or.inr ⟨h1, fun U hU h2 => hu.2 ?_⟩
      obtain ⟨n, ⟨h3, rfl⟩, -⟩ := L.all U hU
      exact mem_iUnion₂.2 ⟨n, h3, bead_visits G hU h2⟩
  · obtain ⟨p, -, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_inside G hL H
  · obtain ⟨p, -, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_image hL H G
  · obtain ⟨p, -, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_full hL H
  · obtain ⟨p, hp, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    refine bead_opening G hL H ((hE n hn p hp).imp id fun h1 => ?_) hu
    have := T_zero_least H
    rw [h1] at this
    exact this.unique isLeast_Ici
  · obtain ⟨p, hp, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_closing hL H (hE n hn p hp) hu
  · have hL := (L.entry n l p hp).2
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_clock G hL H
  · obtain ⟨p, hp, -, hL⟩ := lift_at L hn
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_local G hL H hu
  · have hL := (L.entry n l p hp).2
    obtain ⟨ρ, T, H⟩ := G.timed hL
    exact bead_untimed hL H

end chain

/-! ## Almost surely -/

theorem ae_once {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, ∀ s, (quantumCurve γ (h x) (ξ x)).η s = (quantumCurve γ (h x) (ξ x)).η a → s = a := by
  have H := SkB.at_time hγ (E := fun _ c => ∀ s, c.η s = 0 → s = 0) (fun s hs h c hc t ht => ?_) (fun P h ξ hC => ?_) hC a
  · filter_upwards [H] with x hx s hs
    have := hx (s - a) (by show _ - _ = _; rw [add_sub_cancel, hs, sub_self])
    linarith
  · have h1 : (s : ℂ) * c.η t = 0 := ht
    exact hc t ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hs.ne'))
  · filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx s hs
    obtain ⟨-, -, -, h1, h2, -⟩ := hx
    have h3 : s ∈ (quantumCurve γ (h x) (ξ x)).η ⁻¹' {0} := hs
    have h4 : (0 : ℝ) ∈ (quantumCurve γ (h x) (ξ x)).η ⁻¹' {0} := h2
    rw [h1] at h3 h4
    exact h3.trans h4.symm

theorem ae_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, Good γ (h x) (quantumCurve γ (h x) (ξ x)) a e ∧ Blk (quantumCurve γ (h x) (ξ x)) a e := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, ae_once hγ hC a,
    clock_ae hγ hC a, S19.n19_3_blocks γ hγ P h ξ hC a] with x h1 h2 h3 h4 h5
  obtain ⟨k1, k2, k3, k4⟩ := h5 e
  refine ⟨⟨h1.2.1, h1.2.2.1, h2.2.1, h3, h2.1, h2.2.2.1, h2.2.2.2 a, fun U hU => (k1 U hU).1, h4⟩, k2, fun U U' hU hU' hlt s hs s' hs' => ?_, k4⟩
  exact k3 U U' hU hU' hlt s ⟨pos_of_mem h2.2.1 hU hs, hs⟩ s' ⟨pos_of_mem h2.2.1 hU' hs', hs'⟩

end MoT.S19BRA
