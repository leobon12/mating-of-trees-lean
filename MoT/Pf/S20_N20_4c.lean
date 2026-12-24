import MoT.Pf.S20_N20_4b
import MoT.Pf.S20_N2
import MoT.Pf.S20_N20_3

/-!
# Node 20.N20.4: the minimum formula, under its statement name

A REDUCTION. It rests on `Pf.S20_N20_3.n20_3` (no jump at the merger, typed and not yet proved) and, through the landing time
(20.N20.2, `MoT.Pf.S20_N2.n20_2`) and the order of the mergers (`MoT.Pf.S20_N20_4.mergeOrder_marks`), on `lemma18_1` and
`Pf.S17_N17_3.quantum_clock`. The numbered statement `thm19_3` gives the continuity of the pair of lengths.

The argument is that of `MoT.Pf.S20_N20_4.n20_4_of`. It is repeated because the premise `NoJump` there asks for no jump at
every time with the short landing property, while 20.N20.3 is stated for the landing times of 20.N20.2, which also name the
visit at which the outer walks join.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_4c

open MoT MoT.Sfc MoT.Pf.S20_N20_4

/-- **20.N20.4.** -/
theorem n20_4 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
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
  have hord := mergeOrder_marks γ hγ P h ξ hC z
  -- the good walks at the marks and at time `0`
  have hG : ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range Fin.elim0) := by
    have H := (MoT.SkB.lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1
    filter_upwards [H] with x hx
    obtain ⟨s, hs⟩ := hx.exists
    rwa [Subsingleton.elim s Fin.elim0] at hs
  have hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x))
      (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
    exact (H P h ξ hC).2.1
  -- 20.N20.2 and 20.N20.3 for all pairs
  choose τ hτm hτ using fun n m i => MoT.Pf.S20_N2.n20_2 γ hγ z hz n m i
  have hτP : ∀ᵐ x ∂P, ∀ n m i, (ξ x).through (z n) < (ξ x).through (z m) →
      τ n m i (ξ x) ∈ Icc ((ξ x).through (z n)) ((ξ x).through (z m)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    have : ∀ i, ∀ᵐ x ∂P, (ξ x).through (z n) < (ξ x).through (z m) →
        τ n m i (ξ x) ∈ Icc ((ξ x).through (z n)) ((ξ x).through (z m)) := fun i => by
      refine ae_of_ae_map (p := fun c : Contour => c.through (z n) < c.through (z m) →
        τ n m i c ∈ Icc (c.through (z n)) (c.through (z m))) hC.curve.1 ?_
      rw [hC.curve.2]
      filter_upwards [hτ n m i] with c hc hlt
      exact (hc hlt).1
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
    have H := fun i => MoT.Pf.S20_N20_3.n20_3 γ hγ P h ξ hC z hz n m i (τ n m i) (hτm n m i) (hτ n m i)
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
    have hτI := hL n m i harealt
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

end MoT.Pf.S20_N20_4c
