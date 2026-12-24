import MoT.Sk31Join
import MoT.Sk35JoinC

/-!
# DMS 1.18 and 1.19 (statements), derived from the numbers 28.1, 31.1, 33.2, 34.2, 35.2 of the text

DMS 1.18, source lines 1007 to 1016, and 1.19, lines 1025 to 1028. Range `γ ∈ (√2, 2)`, `κ' = 16/γ² ∈ (4,8)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## DMS 1.18 -/

/-- **DMS 1.18.** `γ ∈ (√2, 2)`; `h` the wedge of weight `3γ²/2 - 2`, `c` an independent `SLE_{κ'}`, `F` the two forests of Figure 1.10
below the real line.
1. `c` divides the wedge into two independent forested wedges of weight `γ² - 2`.
2. **[each fixed `u ≥ 0`]** As path-decorated surfaces `(h, c)` and `(h ∘ f^{-1} + Q log |(f^{-1})'|, f(c))`, `f = f_{𝔮_u}`, have one law.
3. "The entire image is invariant": **[each fixed `u ∈ ℝ`]** the law of the figure does not change under the shift by `u`; for `u ≥ 0` the
   shift is the actual cut; for `u = -w ≤ 0` it is a figure of the same law whose cut at `w` is the given one. -/
theorem item1_18 (hγ : Range γ) (H : Full γ P h c F) :
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => deco γ (cutNat γ (h ω, c ω) u)) (fun ω => deco γ (h ω, c ω)) P P) ∧
    (∀ u : ℝ, IdentDistrib (fun ω => (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) P P) ∧
    (Recovers P (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) ∧
      Recovers P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω))) ∧
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
      codeOf γ (cutNat γ (h ω, c ω) u) (lower s) = s) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, codeOf γ (h' ω, c' ω) (fun e => F' e ω) = (codeOf γ (h ω, c ω) (fun e => F e ω)).shift (-w) ∧
        deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧
        ∀ e, lower ((codeOf γ (h' ω, c' ω) (fun e => F' e ω)).shift w) e = F e ω := by
  refine ⟨(thm31_1_sides hγ H.setting).2, MoT.Sk31.thm31_1 hγ H.setting, (MoT.Sk35.thm35_2_law hγ H).1, (MoT.Sk35.thm35_2_law hγ H).2, fun u => ?_, fun w => ?_⟩
  · filter_upwards [MoT.Sk35.thm35_2_unzip hγ H u] with ω hω using hω.1
  · obtain ⟨h', c', F', h1, -, h2⟩ := MoT.Sk35.thm35_2_zip hγ H w
    exact ⟨h', c', F', h1, by filter_upwards [h2] with ω hω using ⟨hω.1, hω.2.1, hω.2.2.1⟩⟩

/-! ## DMS 1.19 -/

/-- **DMS 1.19.** `Y^e` is the path of the code of the figure.
1. Unzipping: the net changes of the lengths of `ℝ₋` and `ℝ₊` are independent totally asymmetric `κ'/4`-stable processes with downward
   jumps (`-Y^e` has upward jumps); **[all `u` at once]** they are the actual changes.
2. Zipping: independent totally asymmetric `κ'/4`-stable processes with upward jumps, right-continuous convention `v ↦ Y_{(-v)-} - Y_0`;
   **[each fixed `v`]** almost surely equal to `Y_{-v} - Y_0`, which for every fixed `w` is **[all `v ≤ w` at once]** the actual change of
   length in one figure of the same law which has been zipped up by `w`. -/
theorem item1_19 (hγ : Range γ) (H : Full γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    ((∀ e, Lev.IsAsymStable (ctr γ / 4) (fun u ω => -Y ω e u) P) ∧
      IndepFun (Lev.path fun (u : ℝ≥0) ω => -Y ω .left u) (Lev.path fun (u : ℝ≥0) ω => -Y ω .right u) P ∧
      ∀ᵐ ω ∂P, ∀ e, ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    (∀ e, Lev.IsAsymStable (ctr γ / 4) (fun v ω => Xm ω e v) P) ∧
      IndepFun (Lev.path fun v ω => Xm ω .left v) (Lev.path fun v ω => Xm ω .right v) P ∧
      (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
      ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Full γ P h' c' F' ∧
        ∀ᵐ ω ∂P, deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧ ∀ e, ∀ v ≤ w,
          netChange γ (h' ω, c' ω) e (w - v) - netChange γ (h' ω, c' ω) e w = Y ω e (-(v : ℝ)) - Y ω e 0 := by
  have := H.prob
  obtain ⟨h1, h2, h3, h4, -⟩ := MoT.Sk35.thm35_2_lengths hγ H
  obtain ⟨hp, hp1, hp2⟩ := pIdx_eq hγ
  have key : ∀ {X : ℝ≥0 → Ω → ℝ}, Lev.IsPosStable (pIdx γ) 1 X P → Lev.IsAsymStable (ctr γ / 4) X P := fun hX =>
    hp ▸ (MoT.SGAP.isAsymStable_iff ⟨hp1, hp2⟩).2 ⟨1, one_pos, hX⟩
  refine ⟨⟨fun e => ?_, h1.indep, ?_⟩, fun e => ?_, h3.indep, h4, fun w => ?_⟩
  · cases e
    · exact key h1.fst
    · exact key h1.snd
  · filter_upwards [h2] with ω hω e u using (hω e).2 u
  · cases e
    · exact key h3.fst
    · exact key h3.snd
  · obtain ⟨h', c', F', g1, -, g2⟩ := MoT.Sk35.thm35_2_zip hγ H w
    exact ⟨h', c', F', g1, by filter_upwards [g2] with ω hω using ⟨hω.2.1, hω.2.2.2⟩⟩

end MoT.Zip
