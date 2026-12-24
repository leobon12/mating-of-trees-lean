import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S32Walls
import IGBlueprint.S76WeldingData
import MoT.Pf.S20_N20_4a
import MoT.Pf.S17_N1a
import MoT.SfcConeDef

/-!
# 20.N20.4: the minimum formula

For all pairs of marks `s < t` and both colours, the minimum of `Z^i` over `[s,t]` is `Z^i_s` minus the length of the walk
from `s` up to its merger with the walk from `t`, and this is also `Z^i_t` minus the length on the other walk.

Three facts that are proved elsewhere are taken as named premises: the landing time of a merger (20.N20.2), no jump there
(20.N20.3), and the order of the mergers (18.N18.6): an intermediate walk joins the walk from `s` no later than the walk
from `t` does.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_4

open MoT MoT.Sfc

variable {Ω : Type} [MeasurableSpace Ω]

/-- The order of the mergers: a walk from an intermediate time joins the walk from `s` no later than the walk from `t`. -/
def MergeOrder (γ : ℝ) (c : Contour) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ u ∈ S, ∀ t ∈ S, s < u → u < t → ∀ i,
    ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c u i)).1 ≤ ((walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i)).1

/-- The conclusion of 20.N20.2 for one pair of marks, colour and landing time. -/
def Landing (γ : ℝ) (z : ℕ → ℂ) (n m : ℕ) (i : Side) (τ : Contour → ℝ) (c : Contour) : Prop :=
  let v := fun q : ℕ => c.through (z q)
  let W := fun t : ℝ => walk (γ ^ 2) c t i
  let p := (W (v n)).run ((W (v n)).merger (W (v m))).1
  v n < v m →
    τ c ∈ Icc (v n) (v m) ∧ pt (c.η (τ c)) = p ∧
    ∃ a b : ℕ → ℕ, Monotone (fun q => v (a q)) ∧ Antitone (fun q => v (b q)) ∧
      (∀ q, v (a q) ∈ Icc (v n) (τ c) ∧ v (b q) ∈ Icc (τ c) (v m)) ∧
      Tendsto (fun q => v (a q)) atTop (𝓝 (τ c)) ∧ Tendsto (fun q => v (b q)) atTop (𝓝 (τ c)) ∧
      ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace

/-- 20.N20.2, as used. -/
def HasLanding (γ : ℝ) (z : ℕ → ℂ) : Prop :=
  ∀ n m i, ∃ τ : Contour → ℝ, Measurable τ ∧ ∀ᵐ c ∂curveLaw γ, Landing γ z n m i τ c

/-- 20.N20.3, as used. -/
def NoJump (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (z : ℕ → ℂ) : Prop :=
  ∀ (n m : ℕ) (i : Side) (τ : Contour → ℝ), Measurable τ → (∀ᵐ c ∂curveLaw γ, Landing γ z n m i τ c) →
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let s := η.through (z n)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η (η.through (z m)) i
      coord i (Z s) = increment γ (h x) η i 0 s ∧
        ((ξ x).through (z n) < (ξ x).through (z m) →
          coord i (Z (clock (planeArea γ (h x)) (ξ x) (τ (ξ x)))) =
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal)

/-! ## Net lengths of good walks -/

section Good

variable {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ}

theorem start_ne (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) :
    (walk (γ ^ 2) c s i).start ≠ (walk (γ ^ 2) c t i).start := by
  rw [(G.ends s hs i).1, (G.ends t ht i).1]
  intro e
  have e' : c.η t = c.η s := by
    have := congrArg (fun p : Sph => p) e
    exact (OnePoint.coe_injective this).symm
  have : t ∈ c.η ⁻¹' {c.η s} := e'
  rw [G.single s hs] at this
  exact hst this.symm

theorem walk_ne (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) :
    walk (γ ^ 2) c s i ≠ walk (γ ^ 2) c t i := fun e => start_ne G hs ht hst i (by rw [e])

theorem len_lt_top (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) (i : Side) {a : ℝ} (ha : a < 1) :
    wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 a) < ⊤ :=
  lt_of_le_of_lt (measure_mono Icc_subset_Iic_self) ((G.common s hs i).2.2.2.1 a ha)

theorem len_split (G : GoodWalks γ h c S) {s : ℝ} (hs : s ∈ S) (i : Side) {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) :
    wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 p) =
      wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 a) + wallLen γ h (walk (γ ^ 2) c s i) (Icc a p) := by
  set ν := wallLen γ h (walk (γ ^ 2) c s i) with hν
  have h0 : ν {a} = 0 := (G.common s hs i).2.1 a
  have e : Icc 0 p = Ico 0 a ∪ Icc a p := (Ico_union_Icc_eq_Icc ha hap).symm
  have e' : Icc 0 a = Ico 0 a ∪ {a} := by rw [union_singleton, Ico_insert_right ha]
  have h1 : ν (Icc 0 a) = ν (Ico 0 a) := by
    refine le_antisymm ?_ (measure_mono Ico_subset_Icc_self)
    rw [e']
    refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
  have hd : Disjoint (Ico 0 a) (Icc a p) :=
    Set.disjoint_left.2 fun x hx hy => absurd hy.1 (not_le.2 hx.2)
  rw [e, measure_union hd measurableSet_Icc, h1]

/-- The net length is read at any pair of the common tail. -/
theorem netLen_eq (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) {p : ℝ × ℝ}
    (hp : p ∈ (walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i)) :
    netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) =
      (wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 p.1)).toReal -
        (wallLen γ h (walk (γ ^ 2) c t i) (Icc 0 p.2)).toReal := by
  have hm := G.merge s hs t ht hst i
  have hle := hm.2 hp
  have htl := G.tails s hs t ht hst i p hp
  set A := walk (γ ^ 2) c s i with hA
  set B := walk (γ ^ 2) c t i with hB
  set m := A.merger B with hmm
  have hm1 := hm.1.1
  have hm2 := hm.1.2.1
  rw [netLen, if_neg (walk_ne G hs ht hst i), ← hmm]
  rw [len_split G hs i hm1.1.le hle.1, len_split G ht i hm2.1.le hle.2, ← hA, ← hB, htl]
  have f1 : wallLen γ h A (Icc 0 m.1) ≠ ⊤ := (len_lt_top G hs i hm1.2).ne
  have f2 : wallLen γ h B (Icc 0 m.2) ≠ ⊤ := (len_lt_top G ht i hm2.2).ne
  have f3 : wallLen γ h B (Icc m.2 p.2) ≠ ⊤ :=
    ((measure_mono (Icc_subset_Icc_left hm2.1.le)).trans_lt (len_lt_top G ht i hp.2.1.2)).ne
  rw [ENNReal.toReal_add f1 f3, ENNReal.toReal_add f2 f3]
  ring

theorem swap_mem {a b : Curve} {p : ℝ × ℝ} (hp : p ∈ a.tailPairs b) : p.swap ∈ b.tailPairs a :=
  ⟨hp.2.1, hp.1, hp.2.2.symm⟩

theorem netLen_anti (G : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (i : Side) :
    netLen γ h (walk (γ ^ 2) c t i) (walk (γ ^ 2) c s i) =
      -netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) := by
  by_cases hst : s = t
  · subst hst
    simp [netLen]
  have hm := (G.merge s hs t ht hst i).1
  rw [netLen_eq G ht hs (Ne.symm hst) i (swap_mem hm), netLen_eq G hs ht hst i hm]
  simp

/-- The net lengths of three walks add. -/
theorem netLen_sub (G : GoodWalks γ h c S) {s t r : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hr : r ∈ S) (hst : s ≠ t)
    (i : Side) :
    netLen γ h (walk (γ ^ 2) c t i) (walk (γ ^ 2) c r i) - netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c r i) =
      -netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) := by
  by_cases hsr : s = r
  · subst hsr
    rw [netLen_anti G hs ht]
    simp [netLen]
  by_cases htr : t = r
  · subst htr
    simp [netLen]
  have h1 := (G.merge s hs r hr hsr i).1
  have h2 := (G.merge s hs t ht hst i).1
  have hfin : ∀ u ∈ S, (walk (γ ^ 2) c u i).run 1 = pole := fun u hu => (G.ends u hu i).2.1
  set A := walk (γ ^ 2) c s i with hA
  set B := walk (γ ^ 2) c t i with hB
  set W := walk (γ ^ 2) c r i with hW
  set P : ℝ := max (A.merger W).1 (A.merger B).1 with hP
  have hP1 : P < 1 := max_lt h1.1.2 h2.1.2
  have hP0 : 0 < P := lt_of_lt_of_le h1.1.1 (le_max_left _ _)
  have hPne : A.run P ≠ pole := by
    intro e
    have : P ∈ A.times pole := ⟨⟨hP0.le, hP1.le⟩, e⟩
    rw [(G.ends s hs i).2.2] at this
    exact hP1.ne this
  obtain ⟨w, hw, ew⟩ := tail_forward h1.2.2 h1.1 h1.2.1 ⟨le_max_left _ _, hP1⟩
    (by rw [hfin r hr]; exact hPne)
  obtain ⟨b', hb, eb⟩ := tail_forward h2.2.2 h2.1 h2.2.1 ⟨le_max_right _ _, hP1⟩
    (by rw [hfin t ht]; exact hPne)
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le h1.2.1.1 hw.1, hw.2⟩
  have hbI : b' ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le h2.2.1.1 hb.1, hb.2⟩
  have q1 : (P, w) ∈ A.tailPairs W := ⟨⟨hP0, hP1⟩, hwI, ew⟩
  have q2 : (P, b') ∈ A.tailPairs B := ⟨⟨hP0, hP1⟩, hbI, eb⟩
  have q3 : (b', w) ∈ B.tailPairs W := ⟨hbI, hwI, eb.symm.trans ew⟩
  rw [netLen_eq G ht hr htr i q3, netLen_eq G hs hr hsr i q1, netLen_eq G hs ht hst i q2]
  ring

end Good

/-! ## The visit times of the marks -/

theorem dense_visits {c : Contour} (hc : MoT.ContourFacts c) {z : ℕ → ℂ}
    (hz : DenseRange z) (hat : ∀ n, c.atMark (z n)) {a b : ℝ} (hab : a < b) :
    ∃ n, c.through (z n) ∈ Icc a b := by
  have hne : (c.interval a b).Nonempty := ⟨c.η a, a, left_mem_Icc.2 hab.le, rfl⟩
  have hint : (interior (c.interval a b)).Nonempty := by
    rw [hc.regular a b hab] at hne
    exact closure_nonempty_iff.1 hne
  obtain ⟨n, hn⟩ := hz.exists_mem_open isOpen_interior hint
  obtain ⟨u, hu, e⟩ := interior_subset hn
  have hmem : u ∈ c.η ⁻¹' {z n} := e
  rw [hat n] at hmem
  exact ⟨n, (show u = c.through (z n) from hmem) ▸ hu⟩

end MoT.Pf.S20_N20_4
