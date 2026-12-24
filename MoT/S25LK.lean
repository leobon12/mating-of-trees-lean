import MoT.S25LKC
import MoT.S23BR

/-!
# Lemma 25.1: the flats of the plane component `U_t` are the flats in the beads

Text `38-flats.tex`, Lemma 25.1 (`l:criticalchord`), the clause: "Each has one positive filling interval [...]. These intervals are exactly the
interiors of the nondegenerate maximal intervals of constancy of `U_t` = component at zero of `ℂ \ F_t`, `F_t = η([t,∞))`, `t > 0`. Here the
intervals are viewed in the original area time."

`Sk25.thm25_1` and `Full.thm25_1` say the flats with `leftOver`, in the chart of one bead. Here is the link to the plane.

* `flats_of_text`: the words of the text, for the future half at zero.
* `flats_link`: the same for the future half at every fixed time `a`, with more: the flats are compact, they are the same in all charts of a bead,
  they are the closed filling intervals of the components of the chord, and they do not reach the ends of the bead.

**No condition at the ends of the beads is needed.** The equivalence is exact. The area time of a bead is the time of the curve itself: `leftOver β u`
belongs to the time `a + u`, so nothing has to be carried over.

**Proof** (`S25LKC.link`, one sample). Both kinds of flats are the closed gaps of the ancestor-free set `F` of 25.2.
In a gap the curve fills one component, whose boundary is still to be visited (25.Fl4), so `U` stays. If `U` has one value on `[s, t]`, then `U` at a
rational time in `[s, t]` is a bead of the past at that time (22.C1); its last visit is before `s` and is a simultaneous minimum, so it is
a weak ancestor of the times after `s`, and the times of `F` which have none are dense in `F` (25.Fl8). The way through the pinch points of the beads
is not taken: whether a pinch point is visited again later is not decided here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25LK

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sec25Comp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- Almost every sample has the properties which are used. -/
theorem ae_sample (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      Sample γ (h x) η a (lengthPair γ (h x) η) (ancFree (incrZ (lengthPair γ (h x) η) a)) := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨h0, hγ.2⟩
  have hthin : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have := hC.prob
  obtain ⟨σ, r, hσ, hr, hall⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ'
  have hZ := (hall P h ξ hC).1
  have hB := S31B1.planar_of_pair (S25FL9.pair_from hZ a) (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, S25J.n25_J1 hγ P h ξ hC a, S25J.n25_J2 hγ P h ξ hC a, S25FL9.n25_Fl9 hγ P h ξ hC a,
    S25FL10.n25_Fl10 hγ P h ξ hC a, gaps_iff hγ P h ξ hC a, S25FL4.n25_Fl4 hγ P h ξ hC a, S22C1.c22_1 γ hγ' hthin P h ξ hC,
    S25FL10.beads_disjoint hγ' P h ξ hC a, MoT.S19BRA.n19_3_lift γ hγ' P h ξ hC a .right, MoT.S19BRA.n19_3_read γ hγ' P h ξ hC a .right,
    MoT.Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, S23BR.ae_once γ hγ' P h ξ hC a, hZ.cont,
    MoT.Sec25Fl8.fl8_a hσ hr hB, MoT.Sec25Fl8.fl8_c hσ hr hB, Pf.S02_C4.ae_unbounded_ancFree hσ hB, Pf.S02_C4.ae_no_gap_zero hσ hB]
    with x hF2 hJ1 hJ2 hF9 hF10 hgap hF4 h22 hdis hlift hread harea hq honce hcZ hgood hdense hunb hzero
  intro η
  have hz : Continuous (incrZ (lengthPair γ (h x) η) a) := by
    have : Continuous (lengthPair γ (h x) η) := hcZ
    unfold incrZ; fun_prop
  refine ⟨hq.2.1.1, harea.2.1, honce, fun q V hV => (h22 q .left).2.1 V hV, hgood, hdense, Pf.S02_C4.isClosed_ancFree hz,
    Pf.S02_C4.zero_mem_ancFree, hunb, hzero, fun D p F o e β hb => ?_, fun D p F o e β hb u hu => (hJ1 D p F o e β hb u hu).1,
    fun D p F o e β p' F' o' e' β' hb hb' => ?_, hF9, fun D p F o e β hb => ?_, hgap, fun D p F o e β hb V hV => ?_, hdis,
    fun D hD => exists_strict hlift.1.choose_spec (fun D p => hF2.2.1 D p) hread hD⟩
  · obtain ⟨-, -, -, -, -, g, g'⟩ := hF2.2.2 D p F o e β hb
    exact ⟨g, fun V hV => (g' V hV).1⟩
  · obtain ⟨s, k1, k2, -, -, k3⟩ := hJ2 D p F o e β p' F' o' e' β' hb hb'
    exact ⟨s, k1, k2, k3⟩
  · obtain ⟨g1, g2, -⟩ := hF10 D p F o e β hb
    exact ⟨g1, g2⟩
  · exact (hF4 D p F o e β hb V hV).2.2.2.2

/-- **Lemma 25.1, the intervals of constancy of `U_t`, for the future half at any fixed time `a`.** Let `2 < γ² < 4`, let `η` be the curve on the cone in
quantum area time, and `U_t` the component of `ℂ \ η([a + t, ∞))` which contains `η(a)` (`rootComp`). A *flat* is a nondegenerate maximal interval of
constancy (`IsFlat`). Almost surely:

1. **The clause of the text.** An open interval `(l, r)` of area times is the interior of a flat of `U` on `t > 0` if and only if there is exactly one bead
   `D` of the future half such that `(l, r)` is the interior of a flat of the domain left over (`leftOver`) in `D`. Here `[o, e]` is the time
   interval of the bead, and `β` the curve in the closed bead, in the same area time.
2. Every flat of `U` is a compact interval `[l, r]` with `0 < l < r`.
3. For every bead and *every* chart of it: (a) the flats of the domain left over are the flats of `U` which lie in `[o, e]`; (b) they are the closed
   filling intervals of the components `V` of the critical chord; (c) they do not reach the ends `o`, `e` of the bead.

So "these intervals [the filling intervals] are exactly the interiors of the nondegenerate maximal intervals of constancy of `U_t`". -/
theorem flats_link (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let U := rootComp η a
      (∀ l r : ℝ, (∃ J, IsFlat U (Ioi 0) J ∧ interior J = Ioo l r) ↔
        ∃! D : Region, ∃ p F o e β, BeadPath γ (h x) η a D p F o e β ∧ ∃ J, IsFlat (leftOver β) (Icc o e) J ∧ interior J = Ioo l r) ∧
      (∀ J, IsFlat U (Ioi 0) J → ∃ l r : ℝ, 0 < l ∧ l < r ∧ J = Icc l r) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ J,
        (IsFlat (leftOver β) (Icc o e) J ↔ IsFlat U (Ioi 0) J ∧ J ⊆ Icc o e) ∧
        (IsFlat (leftOver β) (Icc o e) J ↔ ∃ V ∈ (inChord p).faces, J = Icc (fillStart β V) (fillEnd β V)) ∧
        (IsFlat (leftOver β) (Icc o e) J → J ⊆ Ioo (o : ℝ) e) :=
  (ae_sample hγ P h ξ hC a).mono fun _ hx => link hx

/-- **Lemma 25.1, the clause on `U_t` in the words of the text.** `2 < γ² < 4`; `η` is the curve on the cone in quantum area time, `η(0) = 0`, and
`U_t` is the component at zero of `ℂ \ η([t, ∞))`, `t > 0`. Almost surely, for all `l`, `r` the following are equivalent:

1. `(l, r)` is the interior of a nondegenerate maximal interval of constancy of `t ↦ U_t`, `t > 0`;
2. in exactly one bead `D` of the future half at zero, `(l, r)` is the interior of a nondegenerate maximal interval of constancy of the domain left over;
3. `(l, r)` is the open filling interval of a component `V` of the critical chord of a bead.

Text: "These intervals are exactly the interiors of the nondegenerate maximal intervals of constancy of `U_t` [...], `t > 0`. Here the intervals
are viewed in the original area time." -/
theorem flats_of_text (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let U := fun t : ℝ => connectedComponentIn (η.η '' Ici t)ᶜ 0
      ∀ l r : ℝ,
        ((∃ J, IsFlat U (Ioi 0) J ∧ interior J = Ioo l r) ↔
          ∃! D : Region, ∃ p F o e β, BeadPath γ (h x) η 0 D p F o e β ∧ ∃ J, IsFlat (leftOver β) (Icc o e) J ∧ interior J = Ioo l r) ∧
        ((∃ J, IsFlat U (Ioi 0) J ∧ interior J = Ioo l r) ↔
          ∃ D p F o e β, BeadPath γ (h x) η 0 D p F o e β ∧ ∃ V ∈ (inChord p).faces, l = fillStart β V ∧ r = fillEnd β V) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [ae_sample hγ P h ξ hC 0, MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC] with x S hq
  intro η U l r
  obtain ⟨k1, -, k3⟩ := link S
  have hU : U = rootComp η 0 := by
    funext t
    show _ = connectedComponentIn (future η (0 + t))ᶜ (η.η 0)
    rw [zero_add, show η.η 0 = 0 from hq.2.2.2.2.1]; rfl
  rw [hU]
  refine ⟨k1 l r, (k1 l r).trans ⟨?_, ?_⟩⟩
  · rintro ⟨D, ⟨p, F, o, e, β, hb, J, hJ, hi⟩, -⟩
    obtain ⟨V, hV, rfl⟩ := (k3 D p F o e β hb J).2.1.1 hJ
    rw [interior_Icc] at hi
    have h1 := ((S.beads D p F o e β hb).2 V hV).lt
    have h2 : l < r := nonempty_Ioo.1 (hi ▸ nonempty_Ioo.2 h1)
    exact ⟨D, p, F, o, e, β, hb, V, hV, by rw [← csInf_Ioo h2, ← hi, csInf_Ioo h1], by rw [← csSup_Ioo h2, ← hi, csSup_Ioo h1]⟩
  · rintro ⟨D, p, F, o, e, β, hb, V, hV, rfl, rfl⟩
    have hJ := (k3 D p F o e β hb _).2.1.2 ⟨V, hV, rfl⟩
    exact (k1 _ _).1 ⟨_, ((k3 D p F o e β hb _).1.1 hJ).1, interior_Icc⟩

end MoT.S25LK
