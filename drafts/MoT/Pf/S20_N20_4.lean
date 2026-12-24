import MoT.Pf.S20_N20_4a
import MoT.Pf.S17_N17_3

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

/-! ## The formula -/

/-- **20.N20.4.** -/
theorem n20_4_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) (h2 : HasLanding γ z) (h3 : NoJump γ P h ξ z)
    (hord : ∀ᵐ x ∂P, MergeOrder γ (quantumCurve γ (h x) (ξ x)) (markTimes (quantumCurve γ (h x) (ξ x)) z)) :
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (n m : ℕ) (i : Side),
        let s := η.through (z n)
        let t := η.through (z m)
        let A := walk (γ ^ 2) η s i
        let B := walk (γ ^ 2) η t i
        s < t →
          IsLeast ((fun u => coord i (Z u)) '' Icc s t)
              (coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) ∧
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal =
              coord i (Z t) - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal := by
  have := hC.prob
  -- the good walks at the marks and at time `0`
  have hG : ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0) := by
    have H := (lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1
    filter_upwards [H] with x hx
    obtain ⟨s, hs⟩ := hx.exists
    rwa [Subsingleton.elim s Fin.elim0] at hs
  have hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x))
      (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    obtain ⟨σ, r, -, -, H⟩ := thm19_3 γ hγ
    exact (H P h ξ hC).2.1
  -- 20.N20.2 and 20.N20.3 for all pairs
  choose τ hτm hτ using h2
  have hτP : ∀ᵐ x ∂P, ∀ n m i, Landing γ z n m i (τ n m i) (ξ x) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    have : ∀ i, ∀ᵐ x ∂P, Landing γ z n m i (τ n m i) (ξ x) := fun i => by
      refine ae_of_ae_map (p := fun c : Contour => Landing γ z n m i (τ n m i) c) hC.curve.1 ?_
      rw [hC.curve.2]
      exact hτ n m i
    filter_upwards [this .left, this .right] with x h1 h2 i
    cases i
    exacts [h1, h2]
  have hN : ∀ᵐ x ∂P, ∀ n m i,
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let s := η.through (z n)
      let A := walk (γ ^ 2) η s i
      let B := walk (γ ^ 2) η (η.through (z m)) i
      coord i (Z s) = increment γ (h x) η i 0 s ∧
        ((ξ x).through (z n) < (ξ x).through (z m) →
          coord i (Z (clock (planeArea γ (h x)) (ξ x) (τ n m i (ξ x)))) =
            coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    have H := fun i => h3 n m i (τ n m i) (hτm n m i) (hτ n m i)
    filter_upwards [H .left, H .right] with x h1 h2 i
    cases i
    exacts [h1, h2]
  have hat : ∀ᵐ x ∂P, ∀ n, (quantumCurve γ (h x) (ξ x)).atMark (z n) :=
    ae_all_iff.2 fun n => MoT.Pf.S17_N17_3.n17_3_once γ hγ P h ξ hC (z n)
  filter_upwards [hG, hZ, hτP, hN, hat, hord, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x G hZx hL hNx hatx hordx hclk harea
  intro η Z n m i s t A B hst
  obtain ⟨-, hproper, -, -, -, θ, hθ, -, hθr⟩ := hclk
  have hcf : MoT.ContourFacts η := harea.2.1
  set S : Set ℝ := markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0 with hS
  have hmark : ∀ k, η.through (z k) ∈ S := fun k => Or.inl (Or.inl ⟨k, rfl⟩)
  have h0 : (0 : ℝ) ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have hsS : s ∈ S := hmark n
  have htS : t ∈ S := hmark m
  -- `Z` at the marks
  have hZmark : ∀ k, coord i (Z (η.through (z k))) =
      netLen γ (h x) (walk (γ ^ 2) η (η.through (z k)) i) (walk (γ ^ 2) η 0 i) := fun k => (hNx k k i).1
  have hdiff : ∀ k l, η.through (z k) ≠ η.through (z l) →
      coord i (Z (η.through (z l))) - coord i (Z (η.through (z k))) =
        -netLen γ (h x) (walk (γ ^ 2) η (η.through (z k)) i) (walk (γ ^ 2) η (η.through (z l)) i) := fun k l hkl => by
    rw [hZmark, hZmark]
    exact netLen_sub G (hmark k) (hmark l) h0 hkl i
  have hmAB := (G.merge s hsS t htS hst.ne i).1
  have heq : coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal =
      coord i (Z t) - (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal := by
    have e1 := hdiff n m hst.ne
    have e2 := netLen_eq G hsS htS hst.ne i hmAB
    change coord i (Z t) - coord i (Z s) = -netLen γ (h x) A B at e1
    change netLen γ (h x) A B = _ - _ at e2
    linarith
  refine ⟨⟨?_, ?_⟩, heq⟩
  · -- the minimum is attained, at the landing time
    have hthrough : ∀ k, (ξ x).through (z k) = θ.symm (η.through (z k)) := fun k => by
      have e : (ξ x).η ⁻¹' {z k} = {θ.symm (η.through (z k))} := by
        ext r
        have h1 : (ξ x).η r = η.η (θ r) := by rw [hθr]; rfl
        have h2 : θ r ∈ η.η ⁻¹' {z k} ↔ θ r = η.through (z k) := by rw [hatx k]; rfl
        rw [mem_preimage, h1, mem_singleton_iff, ← mem_singleton_iff, ← mem_preimage, h2]
        exact ⟨fun hh => by rw [mem_singleton_iff, ← hh, θ.symm_apply_apply],
          fun hh => by rw [mem_singleton_iff] at hh; rw [hh, θ.apply_symm_apply]⟩
      change sInf ((ξ x).η ⁻¹' {z k}) = _
      rw [e, csInf_singleton]
    have harealt : (ξ x).through (z n) < (ξ x).through (z m) := by
      rw [hthrough, hthrough]
      exact θ.symm.strictMono hst
    have hτI := (hL n m i harealt).1
    refine ⟨θ (τ n m i (ξ x)), ⟨?_, ?_⟩, ?_⟩
    · have := θ.monotone hτI.1
      beta_reduce at this
      rwa [hthrough, θ.apply_symm_apply] at this
    · have := θ.monotone hτI.2
      beta_reduce at this
      rwa [hthrough, θ.apply_symm_apply] at this
    · have := (hNx n m i).2 harealt
      rwa [← hθ] at this
  · -- no smaller value: at the marks in between, then by continuity
    rintro _ ⟨u, hu, rfl⟩
    set L := coord i (Z s) - (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal with hLdef
    have hcont : Continuous fun v => coord i (Z v) := by
      have := hZx.1
      cases i
      · exact continuous_fst.comp this
      · exact continuous_snd.comp this
    have hclosed : IsClosed {v | L ≤ coord i (Z v)} := isClosed_le continuous_const hcont
    have hmarks : ∀ k, η.through (z k) ∈ Ioo s t → L ≤ coord i (Z (η.through (z k))) := by
      intro k hk
      set r := η.through (z k) with hr
      set C := walk (γ ^ 2) η r i with hCw
      have hrS : r ∈ S := hmark k
      have hmAC := (G.merge s hsS r hrS hk.1.ne i).1
      have e1 := hdiff n k hk.1.ne
      have e2 := netLen_eq G hsS hrS hk.1.ne i hmAC
      change coord i (Z r) - coord i (Z s) = -netLen γ (h x) A C at e1
      change netLen γ (h x) A C = (wallLen γ (h x) A (Icc 0 (A.merger C).1)).toReal -
        (wallLen γ (h x) C (Icc 0 (A.merger C).2)).toReal at e2
      have hle : (A.merger C).1 ≤ (A.merger B).1 :=
        hordx s ⟨n, rfl⟩ r ⟨k, rfl⟩ t ⟨m, rfl⟩ hk.1 hk.2 i
      have hmono : (wallLen γ (h x) A (Icc 0 (A.merger C).1)).toReal ≤
          (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal :=
        ENNReal.toReal_mono (len_lt_top G hsS i hmAB.1.2).ne (measure_mono (Icc_subset_Icc_right hle))
      have hpos : 0 ≤ (wallLen γ (h x) C (Icc 0 (A.merger C).2)).toReal := ENNReal.toReal_nonneg
      rw [hLdef]
      linarith
    have hsub : Ioo s t ⊆ closure ({v | L ≤ coord i (Z v)}) := by
      intro v hv
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set a := max s (v - ε / 2) with ha
      set b := min t (v + ε / 2) with hb
      have hab : a < b := max_lt (lt_min hst (by linarith [hv.1])) (lt_min (by linarith [hv.2]) (by linarith))
      obtain ⟨a', ha1, ha2⟩ := exists_between hab
      obtain ⟨b', hb1, hb2⟩ := exists_between ha2
      obtain ⟨k, hk⟩ := dense_visits hcf hz hatx hb1
      have hk1 : a < η.through (z k) := lt_of_lt_of_le ha1 hk.1
      have hk2 : η.through (z k) < b := lt_of_le_of_lt hk.2 hb2
      refine ⟨_, hmarks k ⟨lt_of_le_of_lt (le_max_left _ _) hk1, lt_of_lt_of_le hk2 (min_le_left _ _)⟩, ?_⟩
      have h1 : v - ε / 2 < η.through (z k) := lt_of_le_of_lt (le_max_right _ _) hk1
      have h2 : η.through (z k) < v + ε / 2 := lt_of_lt_of_le hk2 (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have huc : u ∈ closure (Ioo s t) := by rw [closure_Ioo hst.ne]; exact hu
    have := closure_minimal hsub isClosed_closure huc
    rw [hclosed.closure_eq] at this
    exact this

end MoT.Pf.S20_N20_4
