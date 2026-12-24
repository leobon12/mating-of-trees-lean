import MoT.Num.N25_3Path
import MoT.Num.N25_3Record
import MoT.Num.N25_3Point
import MoT.Pf.S02_C8bb

/-!
# 25.3: which times of the ancestor-free set are visits of the boundary

`paper/proof.tex`, lines 12937 to 12989 (label `c:occtime`), the qualification after 1.13 of the paper of Duplantier, Miller and Sheffield. The first and
the third clause are in `N25_3Domain`. The second clause is an example of positive probability, `N25_3.n25_3_example`:

The event `E`: the pair `(L, R)` of lengths stays near a fixed path up to time 4 (`N25_3Path`). On `E`, let `(a, b)` be the gap of `F` around a time in
`(3, 4)`. Both coordinates have before `a` a value below their value at `a`. One coordinate returns at `b` to its value at `a`, the other one does not
(`MoT.Pf.S02_C5.ae_gap_increment`); a simultaneous record `w` right after `b` (`N25_3Record`) gives the times `s < a < t < b < w`, and `N25_3Point`
the point of the curve. Unlike in the text, nothing depends on which of the two coordinates returns, so the independence of the labels is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

open MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sec25Comp MoT.S25LK MoT.Sec25Fl8 MoT.S25FL9

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

namespace N25_3

/-- **25.3, the second clause.** On an event of positive probability there is a time `t > 0` with `η(t) ∈ ∂U_t` which has an ancestor. -/
theorem n25_3_example (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ᵐ x ∂P, x ∈ E →
      let η := quantumCurve γ (h x) (ξ x)
      ∃ t : ℝ≥0, 0 < t ∧ η.η t ∈ frontier (connectedComponentIn (η.η '' Ici (t : ℝ))ᶜ 0) ∧ t ∉ ancFree (incrZ (lengthPair γ (h x) η) 0) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hthin : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have := hC.prob
  obtain ⟨σ, hσ, hρ, hbm⟩ := MoT.S27GD.exists_bm hγ
  obtain ⟨-, hB⟩ := hbm P h ξ hC
  have hρ' : -1 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨E, hE, hpos, htube⟩ := exists_tube hσ hρ hB fL_cont fR_cont fL_zero fR_zero 4 (δ := 1 / 10) (by norm_num)
  refine ⟨E, hE, hpos, ?_⟩
  filter_upwards [htube, ae_sample hγ P h ξ hC 0, MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, MoT.S22C1.c22_1 γ hγ' hthin P h ξ hC,
    ae_single_dense hγ' hC, MoT.Pf.S21_main.thm21_2 γ hγ' P h ξ hC fun _ => 0, hB.cont, MoT.Pf.S02_C0.ae_eval_zero hB,
    MoT.Pf.S02_C5.ae_gap_increment hσ hρ' hB, ae_record_after_gap hσ hρ hB, MoT.S27UB.ae_null hσ hρ hB]
    with x ht S hq h22 hs h21 hc hz0 hinc hrec hnull hx
  intro η
  set Z := lengthPair γ (h x) η with hZ
  obtain ⟨z, hz, hlink, -⟩ := h21
  have ht := ht hx
  let y : ℝ≥0 → ℝ × ℝ := fun u => Z u
  have hz0 : Z ((0 : ℝ≥0) : ℝ) = 0 := hz0
  have hz0' : Z 0 = 0 := by simpa using hz0
  have ey : incrZ Z 0 = y := by
    funext u
    show Z (0 + u) - Z 0 = Z u
    rw [hz0', sub_zero, zero_add]
  have hyc : Continuous y := hc
  have hinc : ∀ a b, IsGap (ancFree y) a b → ((y b).1 = (y a).1 ∧ (y a).2 < (y b).2) ∨ ((y b).2 = (y a).2 ∧ (y a).1 < (y b).1) := hinc
  have hrec : ∀ a b, IsGap (ancFree y) a b → ∀ ε : ℝ≥0, 0 < ε → ∃ w ∈ Ioo b (b + ε),
      (∀ u ∈ Icc b w, (y w).1 ≤ (y u).1 ∧ (y w).2 ≤ (y u).2) ∧ (y w).1 < (y b).1 ∧ (y w).2 < (y b).2 := hrec
  have hnull : leb (ancFree y) = 0 := hnull
  -- a gap around a time in `(3, 4)`
  obtain ⟨q, hq3, hqF⟩ : ∃ q ∈ Ioo (3 : ℝ≥0) 4, q ∉ ancFree y := by
    by_contra hcon
    push Not at hcon
    have h1 := measure_mono_null (μ := leb) (fun q hq => hcon q hq) hnull
    rw [MoT.S32L5.leb_Ioo, ENNReal.coe_eq_zero, tsub_eq_zero_iff_le, ← NNReal.coe_le_coe] at h1
    norm_num at h1
  obtain ⟨a, b, hg, hqg⟩ := MoT.Pf.S02_C8bb.exists_gap hyc (ey ▸ S.unbdd) hqF
  have hg' : IsGap (ancFree (incrZ Z 0)) a b := ey ▸ hg
  have ha : 0 < a := (gap_facts S hg').1
  have hanc := (MoT.Pf.S02_C4.gap_isAnc hyc hg ha).1
  obtain ⟨⟨r, hr, hr1⟩, r', hr', hr2⟩ := tube_anc (z := y) ht hq3.1 hq3.2.le (hanc q hqg)
  have hP : ∀ r : ℚ, PastRead η Z r := fun r => by
    obtain ⟨g1, g2, g3, -⟩ := h22 r .left
    exact ⟨g1, fun V hV => (g2 V hV).1, g3⟩
  have h0 : η.η 0 = 0 := hq.2.2.2.2.1
  have fin : ∀ t : ℝ≥0, 0 < t ∧ η.η t ∈ frontier (rootComp η 0 t) ∧ t ∉ ancFree (incrZ Z 0) →
      ∃ t : ℝ≥0, 0 < t ∧ η.η t ∈ frontier (connectedComponentIn (η.η '' Ici (t : ℝ))ᶜ 0) ∧ t ∉ ancFree (incrZ Z 0) := by
    intro t ⟨t1, t2, t3⟩
    refine ⟨t, t1, ?_, t3⟩
    have e : rootComp η 0 t = connectedComponentIn (η.η '' Ici (t : ℝ))ᶜ 0 := by
      show connectedComponentIn (future η (0 + t))ᶜ (η.η 0) = _
      rw [zero_add, h0]; rfl
    rwa [← e]
  have hin : ∀ u ∈ Icc a b, (y a).1 ≤ (y u).1 ∧ (y a).2 ≤ (y u).2 := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | u1
    · exact ⟨le_rfl, le_rfl⟩
    rcases hu.2.eq_or_lt with rfl | u2
    · rcases hinc a u hg with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨e.ge, e'.le⟩
      · exact ⟨e'.le, e.ge⟩
    · have := (hanc u ⟨u1, u2⟩).2 u ⟨u1, le_rfl⟩
      exact ⟨this.1.le, this.2.le⟩
  rcases hinc a b hg with ⟨e, e'⟩ | ⟨e, e'⟩
  · obtain ⟨s, t, w, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ :=
      link_points (f := fun u => (y u).1) (g := fun u => (y u).2) hyc.fst hyc.snd hg.lt (fun u hu => (hin u hu).1) e e' hr hr1 (hrec a b hg)
    exact fin t (example_point S hs hP hz hlink hg' (i := .left) (j := .right) k1 k2 k3 k4 k5 k6 k7 k8 k9)
  · obtain ⟨s, t, w, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ :=
      link_points (f := fun u => (y u).2) (g := fun u => (y u).1) hyc.snd hyc.fst hg.lt (fun u hu => (hin u hu).2) e e' hr' hr2 fun ε hε => by
        obtain ⟨w, hw, h1, h2, h3⟩ := hrec a b hg ε hε
        exact ⟨w, hw, fun u hu => ⟨(h1 u hu).2, (h1 u hu).1⟩, h3, h2⟩
    exact fin t (example_point S hs hP hz hlink hg' (i := .right) (j := .left) k1 k2 k3 k4 k5 k6 k7 k8 k9)

end N25_3

open N25_3

open InteractingSLE (IsConformalRadius) in
/-- **25.3**, `2 < γ² < 4`. `η` is the curve on the cone in quantum area time, `U_t` the component at zero of `ℂ \ η([t, ∞))`, `F` the ancestor-free set
of the future half at zero.
1. Almost surely, for every `t > 0`: `t ∈ F` implies `η(t) ∈ ∂U_t`.
2. The converse (DMS, source line 867) fails with positive probability, for the statement on all `t` at once.
3. Almost surely `U_t` has at zero a conformal radius `ρ(t)` (there is only one) for all `t > 0`, and `t ∈ F` if and only if `ρ` is not constant in any
   neighbourhood of `t`. -/
theorem n25_3 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let U := fun t : ℝ => connectedComponentIn (η.η '' Ici t)ᶜ 0
      let F := ancFree (incrZ (lengthPair γ (h x) η) 0)
      (∀ t : ℝ≥0, 0 < t → t ∈ F → η.η t ∈ frontier (U t)) ∧
      ∃ ρ : ℝ → ℝ, (∀ t, 0 < t → ∀ r, IsConformalRadius (U t) 0 r ↔ r = ρ t) ∧
        ∀ t : ℝ≥0, 0 < t → (t ∈ F ↔ ∀ N ∈ 𝓝 (t : ℝ), ∃ s ∈ N, ∃ s' ∈ N, 0 < s ∧ 0 < s' ∧ ρ s ≠ ρ s')) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ᵐ x ∂P, x ∈ E →
      let η := quantumCurve γ (h x) (ξ x)
      ∃ t : ℝ≥0, 0 < t ∧ η.η t ∈ frontier (connectedComponentIn (η.η '' Ici (t : ℝ))ᶜ 0) ∧ t ∉ ancFree (incrZ (lengthPair γ (h x) η) 0) := by
  refine ⟨?_, n25_3_example hγ P h ξ hC⟩
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [ae_sample hγ P h ξ hC 0, MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC] with x S hq
  intro η U F
  have h0 : η.η 0 = 0 := hq.2.2.2.2.1
  have hU : ∀ t, U t = rootComp η 0 t := fun t => by
    show _ = connectedComponentIn (future η (0 + t))ᶜ (η.η 0)
    rw [zero_add, h0]; rfl
  have hR : ∀ t : ℝ, 0 < t → ∃ r, IsConformalRadius (rootComp η 0 t) (η.η 0) r := fun t ht => rootComp_radius S.facts S.cont hq.2.1.2.2 S.once ht
  choose! ρ hρ using hR
  refine ⟨fun t ht htF => ?_, ρ, fun t ht r => ?_, fun t ht => mem_iff_radius S hρ ht⟩
  · have := boundary_of_mem S ht htF
    rwa [zero_add, ← hU] at this
  · have h1 := hρ t ht
    rw [← hU, h0] at h1
    exact ⟨fun h2 => InteractingSLE.Certify2426.isConformalRadius_unique h2 h1, fun h2 => h2 ▸ h1⟩

end MoT.Num
