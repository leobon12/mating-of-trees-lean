import MoT.S25FL7A
import MoT.S31B1H
import MoT.Pf.S02_C4
import MoT.S21BT
import MoT.S25JB

/-!
# Piece 25.Fl7: every positive time outside `F` lies in a filling interval

Text `38-flats.tex` 163-191.

Proof. Let `s` be a strict ancestor of `t` and `b > t` the next return of a coordinate to its value at `s`. The times `s`, `b` are linked, so by
21.2 in the half they lie in the closed interval `[o, e]` of one bead and `β s = β b`. The opening is visited once, so `o < s`. A point of the open
half-plane which is visited both before and after `s`, but not from `b` on, would give a chain of links which passes over `s` before `b`; there
both coordinates are above their values at `s`. So the domain left over is the same at `s` and at `b`, and 25.J1 gives the component.

This is shorter than the plan: 22.C1 is not needed, since the link `(s, b)` itself says that both times are in one bead. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL7

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25 MoT.Pf.S21_H4

/-- A list of the half in which every bead has the curve of a `BeadPath`. -/
theorem exists_list {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h η a .right r)
    (hB : ∀ D p, IsComp (Sk25.openHalf η a) D → Sfc.IsBlock γ h (outward η a .right) D p → ∃ F o e β, BeadPath γ h η a D p F o e β) :
    ∃ (V : ℕ → Region) (F : ℕ → SphereMap) (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph),
      SkB.HalfLift γ h η a .right r V (fun n => F n ∘ exchange) (fun n => exchange ∘ β n) ∧
        ∀ n l p, r n = some (l, p) → BeadPath γ h η a (V n) p (F n) (o n) (e n) (β n) := by
  obtain ⟨V, h1, h2⟩ := hr
  have key : ∀ n, ∃ (F : SphereMap) (o e : ℝ≥0) (β : ℝ → Sph), ∀ l p, r n = some (l, p) → BeadPath γ h η a (V n) p F o e β := by
    intro n
    rcases hn : r n with _ | ⟨l, p⟩
    · exact ⟨id, 0, 0, fun _ => pole, fun l p h => by simp at h⟩
    · obtain ⟨F, o, e, β, H⟩ := hB (V n) p (h1 n l p hn).1 (h1 n l p hn).2.2
      refine ⟨F, o, e, β, fun l' p' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
      exact H
  choose F o e β H using key
  exact ⟨V, F, o, e, β, ⟨fun n l p hn => ⟨(h1 n l p hn).2.1, (H n l p hn).bead⟩, h2⟩, H⟩

theorem exchange_injective : Function.Injective exchange :=
  (show Function.Involutive exchange from IGBlueprint.Lib.N3_2.exchange_exchange).injective

/-- **25.Fl7 for one sample**: the pathwise argument. -/
theorem fl7_path {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} (z : C(ℝ, ℝ × ℝ))
    (hlow : ∀ c M : ℝ, ∃ N ≥ M, (z N).1 < c) {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h η a .right r)
    (hB : ∀ D p, IsComp (Sk25.openHalf η a) D → Sfc.IsBlock γ h (outward η a .right) D p → ∃ F o e β, BeadPath γ h η a D p F o e β)
    (hread : ∀ r V F b, SkB.HalfLift γ h η a .right r V F b → SkB.HalfRead γ h η a .right r V b)
    (hH3 : ∀ r V F b, SkB.HalfLift γ h η a .right r V F b → ∀ u ≥ 0, ∀ v ≥ 0,
      (SkB.SameHat η a .right r V b u v ↔ (a + Side.right.sign * u, a + Side.right.sign * v) ∈ linkRel z (SkB.sideTimes a .right)))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (hup : ∀ v ∈ Ioc s t, ∀ i, coord i (z (a + s)) < coord i (z (a + v))) :
    ∃ D p F o e β, BeadPath γ h η a D p F o e β ∧ ∃ b, (o : ℝ) < s ∧ t < b ∧ b ≤ e ∧ leftOver β s = leftOver β b := by
  obtain ⟨V, F, o, e, β, hL, hP⟩ := exists_list hr hB
  have hR := hread _ _ _ _ hL
  have hS : ∀ u ≥ 0, ∀ v ≥ 0, SkB.SameHat η a .right r V (fun n => exchange ∘ β n) u v ↔
      (a + u, a + v) ∈ linkRel z (SkB.sideTimes a .right) := by
    intro u hu v hv
    have := hH3 _ _ _ _ hL u hu v hv
    simpa only [Side.sign, one_mul] using this
  -- the next return
  obtain ⟨N, hN, hN'⟩ := hlow (z (a + s)).1 (a + t)
  obtain ⟨b, htb, hab, i, hi⟩ := exists_return (z := fun u => z (a + u)) (z.continuous.comp (continuous_const.add continuous_id)) hst hup
    ⟨N - a, by linarith, by simpa using hN'⟩
  have hsb : s < b := hst.trans htb
  have hb0 : 0 < b := hs.trans hsb
  have hI : ∀ u : ℝ, 0 ≤ u → a + u ∈ SkB.sideTimes a .right := fun u hu => show a ≤ a + u by linarith
  have hlink : (a + s, a + b) ∈ linkRel z (SkB.sideTimes a .right) := by
    refine mem_iUnion.2 ⟨1, Or.inr ⟨a + s, ⟨hI s hs.le, rfl⟩, hI s hs.le, hI b hb0.le, i, hi.1, fun u hu => ?_⟩⟩
    have hu' : u - a ∈ uIcc s b := by
      rw [uIcc_of_le hsb.le]
      rw [uIcc_of_le (by simpa using hsb.le : a + s ≤ a + b)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have := hi.2 (u - a) hu'
    simpa using this
  -- both times are in one bead
  obtain ⟨n, hn, hsn, hbn, hsbn⟩ := ((hS s hs.le b hb0.le).2 hlink).resolve_left hsb.ne
  obtain ⟨⟨l, p⟩, hnp⟩ := Option.isSome_iff_exists.1 hn
  have H := hP n l p hnp
  have hsn' : s ∈ Icc (o n : ℝ) (e n) := H.times ▸ hsn
  have hbn' : b ∈ Icc (o n : ℝ) (e n) := H.times ▸ hbn
  have hval : β n s = β n b := exchange_injective hsbn
  have hopen : ∀ u ∈ Icc (o n : ℝ) (e n), β n u = pole → u = o n := by
    intro u hu hup
    have h1 := (hR.opening n hn u (H.times ▸ hu)).1 (by
      show exchange (β n u) = pt 0
      rw [hup, IGBlueprint.Lib.N6_3.exchange_pole])
    rw [H.times] at h1
    exact h1.unique (isLeast_Icc (hu.1.trans hu.2))
  have hos : (o n : ℝ) < s := by
    refine lt_of_le_of_ne hsn'.1 fun h' => ?_
    have h1 : β n s = pole := H.before s h'.ge
    exact absurd (hopen b hbn' (hval ▸ h1)) (by rw [h']; exact hsb.ne')
  -- equal points of the open half-plane are equal points of the half
  have hin : ∀ u, β n u ∈ half → u ∈ Icc (o n : ℝ) (e n) := by
    intro u hu
    constructor
    · by_contra hc
      exact IGBlueprint.Lib.N17_2Comp.pole_not_mem_half (H.before u (not_le.1 hc).le ▸ hu)
    · by_contra hc
      obtain ⟨w, hw, he⟩ := H.after u (not_le.1 hc).le ▸ hu
      have : w = 0 := OnePoint.coe_injective he
      exact lt_irrefl (0 : ℝ) (by simpa [this] using (show 0 < w.im from hw))
  refine ⟨V n, p, F n, o n, e n, β n, H, b, hos, htb, hbn'.2, ?_⟩
  refine leftOver_eq hsb.le H.cont H.after ⟨o n, H.before⟩ (H.inside ▸ subset_closure) ?_ ?_
  · rintro ⟨u, hu, hup⟩
    have hue : u ≤ e n := by
      by_contra hc
      exact OnePoint.coe_ne_infty _ ((H.after u (not_le.1 hc).le).symm.trans hup)
    exact absurd (hopen u ⟨hos.le.trans hu, hue⟩ hup) (hos.trans_le hu).ne'
  · intro u hu v hv huv hhalf
    by_contra hnew
    have hu1 := hin u hhalf
    have hv1 := hin v (huv ▸ hhalf)
    have hu0 : 0 ≤ u := (o n).2.trans hu1.1
    have hs_new : β n s ∈ β n '' Ici b := ⟨b, self_mem_Ici, hval.symm⟩
    have hus : u < s := lt_of_le_of_ne hu fun h' => hnew (h' ▸ hs_new)
    -- all times of a chain from `u` are visits of the same point
    have hgood : ∀ w, (a + u, w) ∈ linkRel z (SkB.sideTimes a .right) → w < a + b ∧ w ≠ a + s := by
      intro w hw
      have hw0 : a ≤ w := by
        obtain ⟨m, hm⟩ := mem_iUnion.1 hw
        clear hw
        induction m with
        | zero => obtain ⟨-, h2⟩ := hm; exact (hI u hu0).trans_eq h2
        | succ m ih =>
          rcases hm with hm | ⟨t, -, -, h2, -⟩
          · exact ih hm
          · exact h2
      have hsame := (hS u hu0 (w - a) (by linarith)).2 (by rwa [add_sub_cancel])
      have hw1 : β n (w - a) = β n u := by
        rcases hsame with h' | ⟨m, hm, hum, -, he⟩
        · rw [← h']
        · obtain rfl : m = n := by
            by_contra hmn
            exact disjoint_left.1 (hR.disjoint m n hm hn hmn) hum (H.times ▸ hu1)
          exact (exchange_injective he).symm
      constructor
      · by_contra hc
        exact hnew ⟨w - a, by rw [mem_Ici]; linarith [not_lt.1 hc], hw1⟩
      · rintro rfl
        rw [add_sub_cancel_left] at hw1
        exact hnew (hw1 ▸ hs_new)
    have hv0 : 0 ≤ v := (o n).2.trans hv1.1
    have hsame : SkB.SameHat η a .right r V (fun n => exchange ∘ β n) u v :=
      Or.inr ⟨n, hn, H.times ▸ hu1, H.times ▸ hv1, congrArg exchange huv⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((hS u hu0 v hv0).1 hsame)
    have := chain_left (z := z) (s := a + s) (b := a + b) (by linarith) hgood (fun w hw i => by
      have := hab (w - a) ⟨by linarith [hw.1], by linarith [hw.2]⟩ i
      simpa using this) m (a + v) hm
    linarith [hv.1]

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- **25.Fl7** (`38-flats` 163-191). Almost surely every positive time outside the ancestor-free set `F` of the future half at `a`
lies in the open filling interval of a component of the chord of a bead. -/
theorem n25_Fl7 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ t : ℝ≥0, 0 < t → t ∉ ancFree (incrZ (lengthPair γ (h x) η) a) →
        ∃ D p F o e β, BeadPath γ (h x) η a D p F o e β ∧ ∃ V ∈ (inChord p).faces, (t : ℝ) ∈ Ioo (fillStart β V) (fillEnd β V) := by
  intro γ Ω _ hγ P h ξ hC a
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨σ, ρ, hσ, hρ, h19⟩ := MoT.SkB.thm19_3 γ hγ'
  obtain ⟨M, hH3⟩ := MoT.S21BT.n21_H3 γ hγ'
  obtain ⟨hZ, hpair, -⟩ := h19 P h ξ hC
  have := hZ.prob
  have hlow := MoT.Pf.S02_C0.ae_unbounded_below hσ (S31B1.planar_of_pair hZ (abs_le.2 ⟨hρ.1.le, hρ.2.le⟩))
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, MoT.S25J.n25_J1 hγ P h ξ hC a, MoT.S19BRA.n19_3_lift γ hγ' P h ξ hC a .right,
    MoT.S19BRA.n19_3_read γ hγ' P h ξ hC a .right, hH3 P h ξ hC a .right, hpair, hlow] with x hF2 hJ hlift hread hH hcont hbelow
  intro η t ht htF
  set z : C(ℝ, ℝ × ℝ) := ⟨lengthPair γ (h x) η, hcont.1⟩ with hz
  obtain ⟨s, hs0, hanc⟩ := MoT.Pf.S02_C4.exists_anc_of_notMem htF
  obtain ⟨r, hr⟩ := hlift.1
  have hlow' : ∀ c M : ℝ, ∃ N ≥ M, (z N).1 < c := by
    intro c M
    obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max M 0)).exists_isMinOn ⟨0, le_rfl, le_max_right _ _⟩
      z.continuous.fst.continuousOn
    rw [isMinOn_iff] at hm
    obtain ⟨N, hN⟩ := (hbelow (min c (z m).1)).1
    refine ⟨N, ?_, hN.trans_le (min_le_left _ _)⟩
    by_contra hc
    exact absurd (hN.trans_le (min_le_right _ _)) (not_lt.2 (hm N ⟨N.2, (not_le.1 hc).le.trans (le_max_left _ _)⟩))
  obtain ⟨D, p, F, o, e, β, hb, b, hos, htb, hbe, hleft⟩ := fl7_path z hlow' hr (fun D p => hF2.2.1 D p) hread
    (fun r V F b hL u hu v hv => (hH z rfl r V F b hL u hu v hv).1) (s := s) (t := t) (NNReal.coe_pos.2 hs0)
    (NNReal.coe_lt_coe.2 hanc.1) (by
      intro v hv i
      have := hanc.2 ⟨v, s.2.trans hv.1.le⟩ ⟨hv.1, hv.2⟩
      have h1 : coord i (incrZ (lengthPair γ (h x) η) a s) < coord i (incrZ (lengthPair γ (h x) η) a ⟨v, s.2.trans hv.1.le⟩) := by
        cases i
        · exact this.1
        · exact this.2
      cases i
      · exact (sub_lt_sub_iff_right _).1 h1
      · exact (sub_lt_sub_iff_right _).1 h1)
  have hst : (s : ℝ) < t := NNReal.coe_lt_coe.2 hanc.1
  exact ⟨D, p, F, o, e, β, hb, (hJ D p F o e β hb t ⟨hos.trans hst, htb.trans_le hbe⟩).1 ⟨s, b, hos.le, hst, htb, hbe, hleft⟩⟩

end MoT.S25FL7
