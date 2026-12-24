import MoT.SfcCone
import IGBlueprint.Lib.N17_2Window

/-!
# 20.N20.1: the walks up to their merger lie in the interval image

`n20_1`, for the marks, the deterministic times and almost every finite tuple of further times together.

The proof is a REDUCTION to two statements which are not yet proved: 18.1 (`MoT.Sfc.lemma18_1`) and 17.N17.3
(`MoT.Sfc.quantum_clock`, for the continuity of the curve).

It is the argument of the reading of Sections 17 to 20, 2.6 (S6). The conclusions of 18.1 hold at all times of the set in the
statement at once. Take a point of the walk from `s` before the merger which is not on a walk from `t`. It lies on the common
boundary at `s`, so it is visited before and after `s`; being visited before `t` and not on the common boundary at `t`, it is
not visited after `t`. Such points are dense in the arc, since the contacts have no length and the length charges every
interval. The interval image is closed. The same for the walk from `t`, with the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N1

open MoT MoT.Sfc

/-- An arc lies in a closed set if it does so outside a set of times without length. -/
theorem arc_sub (X : Curve) (ν : Measure ℝ) (hν : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) {Z : Set ℝ} (hZ : ν Z = 0) {K : Set Sph} (hK : IsClosed K)
    (h : ∀ a ∈ Ioo 0 m, a ∉ Z → X.run a ∈ K) : X.run '' Icc 0 m ⊆ K := by
  have dense : Ioo 0 m ⊆ closure (Ioo 0 m \ Z) := by
    intro a ha
    rw [mem_closure_iff]
    intro o ho hao
    obtain ⟨l, u, hau, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((ho.inter isOpen_Ioo).mem_nhds ⟨hao, ha⟩)
    have hlu : l < u := hau.1.trans hau.2
    have h0 : 0 ≤ l := by
      by_contra hl
      have h1 : (max l (-a) / 2) ∈ Ioo l u := by
        have h2 : max l (-a) < 0 := max_lt (not_le.1 hl) (neg_neg_of_pos ha.1)
        have h3 : l ≤ max l (-a) := le_max_left _ _
        exact ⟨by linarith [not_le.1 hl], by linarith [ha.1, hau.2, le_max_right l (-a)]⟩
      have h4 := (hsub h1).2.1
      have h5 : max l (-a) < 0 := max_lt (not_le.1 hl) (neg_neg_of_pos ha.1)
      linarith
    have h1 : u ≤ 1 := by
      by_contra hu
      have h2 : max 1 a < u := max_lt (not_le.1 hu) hau.2
      have h3 : (max 1 a + u) / 2 ∈ Ioo l u := by
        have := le_max_right (1 : ℝ) a
        exact ⟨by linarith [hau.1], by linarith⟩
      have h4 := (hsub h3).2.2
      have := le_max_left (1 : ℝ) a
      linarith [hm.2]
    have hpos := hν l u h0 hlu h1
    have : ¬ Ioo l u ⊆ Z := fun hs => hpos.ne' (measure_mono_null hs hZ)
    obtain ⟨b, hb, hbZ⟩ := not_subset.1 this
    exact ⟨b, (hsub hb).1, (hsub hb).2, hbZ⟩
  have key : Ioo 0 m \ Z ⊆ X.run ⁻¹' K := fun a ha => h a ha.1 ha.2
  have h1 : closure (Ioo (0 : ℝ) m) ⊆ X.run ⁻¹' K :=
    closure_minimal (dense.trans (closure_minimal key (hK.preimage (Lib.N17_2Window.continuous_run X))))
      (hK.preimage (Lib.N17_2Window.continuous_run X))
  rw [closure_Ioo hm.1.ne] at h1
  exact image_subset_iff.2 h1

theorem merger_swap {A B : Curve} (h : IsLeast (A.tailPairs B) (A.merger B))
    (h' : IsLeast (B.tailPairs A) (B.merger A)) : B.merger A = (A.merger B).swap := by
  have sw : ∀ (X Y : Curve) (q : ℝ × ℝ), q ∈ X.tailPairs Y → q.swap ∈ Y.tailPairs X :=
    fun X Y q hq => ⟨hq.2.1, hq.1, hq.2.2.symm⟩
  refine h'.unique ⟨sw _ _ _ h.1, fun q hq => ?_⟩
  have := h.2 (sw _ _ _ hq)
  exact ⟨this.2, this.1⟩

/-- The walks of the two times lie in the interval image up to their merger. -/
theorem walk_sub {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hw : GoodWalks γ h c S) (hc : Continuous c.η)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) (i : Side) :
    let A := walk (γ ^ 2) c s i
    let B := walk (γ ^ 2) c t i
    A.run '' Icc 0 (A.merger B).1 ⊆ pt '' c.interval s t ∧
      B.run '' Icc 0 (A.merger B).2 ⊆ pt '' c.interval s t := by
  intro A B
  have hm : IsLeast (A.tailPairs B) (A.merger B) := hw.merge s hs t ht hst.ne i
  have hm' : IsLeast (B.tailPairs A) (B.merger A) := hw.merge t ht s hs hst.ne' i
  have hsw := merger_swap hm hm'
  have hK : IsClosed (pt '' c.interval s t : Set Sph) :=
    ((isCompact_Icc.image hc).image OnePoint.continuous_coe).isClosed
  -- a point of a walk at a time before its end is finite and lies on the common boundary
  have fin : ∀ u ∈ S, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ p : ℂ, (walk (γ ^ 2) c u i).run a = pt p ∧
      p ∈ (walk (γ ^ 2) c u i).finiteTrace ∧ p ∈ cut c u := by
    intro u hu a ha
    have hne : (walk (γ ^ 2) c u i).run a ≠ pole := by
      intro e
      have h1 : a ∈ (walk (γ ^ 2) c u i).times pole := ⟨Ioo_subset_Icc_self ha, e⟩
      rw [(hw.ends u hu i).2.2] at h1
      exact ha.2.ne h1
    obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have htr : p ∈ (walk (γ ^ 2) c u i).finiteTrace := ⟨a, Ioo_subset_Icc_self ha, hp.symm⟩
    refine ⟨p, hp.symm, htr, ?_⟩
    rw [hw.frontier u hu]
    cases i
    · exact Or.inl htr
    · exact Or.inr htr
  -- the common boundary at `u` comes from the two walks there
  have split : ∀ u ∈ S, ∀ p ∈ cut c u,
      pt p ∈ (walk (γ ^ 2) c u i).trace ∨ pt p ∈ (walk (γ ^ 2) c u i.opp).trace := by
    intro u hu p hp
    rw [hw.frontier u hu] at hp
    cases i
    · exact hp
    · exact hp.symm
  constructor
  · set Z : Set ℝ := {a | a ∈ Ioo 0 (A.merger B).1 ∧ A.run a ∈ B.trace} ∪
      {a | a ∈ Ioo (0 : ℝ) 1 ∧ A.run a ∈ (walk (γ ^ 2) c t i.opp).trace} with hZ
    refine arc_sub A (wallLen γ h A) (hw.common s hs i).2.2.1 hm.1.1 (Z := Z)
      (measure_union_null (hw.same s hs t ht hst.ne i) (hw.other s hs t ht i)) hK fun a ha haZ => ?_
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hm.1.1.2⟩
    obtain ⟨p, hp, -, hcut⟩ := fin s hs a ha1
    have hp' : A.run a = pt p := hp
    have hnt : p ∉ cut c t := by
      intro h1
      rcases split t ht p h1 with h2 | h2
      · exact haZ (Or.inl ⟨ha, hp' ▸ h2⟩)
      · exact haZ (Or.inr ⟨ha1, hp' ▸ h2⟩)
    obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := hcut
    have hr2t : r2 < t := by
      by_contra h2
      exact hnt ⟨⟨r1, le_trans (mem_Iic.1 hr1) hst.le, e1⟩, ⟨r2, not_lt.1 h2, e2⟩⟩
    rw [hp']
    exact mem_image_of_mem _ ⟨r2, ⟨hr2, hr2t.le⟩, e2⟩
  · set Z : Set ℝ := {b | b ∈ Ioo 0 (B.merger A).1 ∧ B.run b ∈ A.trace} ∪
      {b | b ∈ Ioo (0 : ℝ) 1 ∧ B.run b ∈ (walk (γ ^ 2) c s i.opp).trace} with hZ
    refine arc_sub B (wallLen γ h B) (hw.common t ht i).2.2.1 hm.1.2.1 (Z := Z)
      (measure_union_null (hw.same t ht s hs hst.ne' i) (hw.other t ht s hs i)) hK fun b hb hbZ => ?_
    have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, hb.2.trans hm.1.2.1.2⟩
    have hb' : b ∈ Ioo 0 (B.merger A).1 := by rw [hsw]; exact hb
    obtain ⟨p, hp, -, hcut⟩ := fin t ht b hb1
    have hp' : B.run b = pt p := hp
    have hns : p ∉ cut c s := by
      intro h1
      rcases split s hs p h1 with h2 | h2
      · exact hbZ (Or.inl ⟨hb', hp' ▸ h2⟩)
      · exact hbZ (Or.inr ⟨hb1, hp' ▸ h2⟩)
    obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := hcut
    have hr1s : s < r1 := by
      by_contra h2
      exact hns ⟨⟨r1, not_lt.1 h2, e1⟩, ⟨r2, le_trans hst.le (mem_Ici.1 hr2), e2⟩⟩
    rw [hp']
    exact mem_image_of_mem _ ⟨r1, ⟨hr1s.le, hr1⟩, e1⟩

theorem n20_1 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (k : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ u : Fin k → ℝ,
      ∀ s ∈ markTimes (η x) z ∪ range T ∪ range u, ∀ t ∈ markTimes (η x) z ∪ range T ∪ range u, s < t → ∀ i,
        let A := walk (γ ^ 2) (η x) s i
        let B := walk (γ ^ 2) (η x) t i
        A.run '' Icc 0 (A.merger B).1 ⊆ pt '' (η x).interval s t ∧
        B.run '' Icc 0 (A.merger B).2 ⊆ pt '' (η x).interval s t := by
  intro η
  filter_upwards [(lemma18_1 γ hγ P h ξ hC z T k).1, quantum_clock γ hγ P h ξ hC] with x hx hq
  filter_upwards [hx] with u hu s hs t ht hst i
  exact walk_sub hu hq.2.1.1 hs ht hst i

end MoT.Pf.S20_N1
