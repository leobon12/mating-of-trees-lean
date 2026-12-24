import MoT.FullZB
import MoT.FullZC
import MoT.FullZA
import MoT.ZipItems

/-!
# DMS 1.18 and 1.19 with their full wording, for every embedding of the surface

DMS 1.18, source lines 1007 to 1016, and 1.19, lines 1025 to 1028. Range `γ ∈ (√2, 2)`, `κ' = 16/γ² ∈ (4,8)`.
`item1_18_any` and `item1_19_any`: `(ℍ, h, c; 0, ∞)` is any embedding of the surface (`SurfFull`). `item1_18` and `item1_19`: the embedding in
the chosen chart (`Zip.Full`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.Sk35 MoT.S35Z2A

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## Almost sure equality -/

theorem identDistrib_congr {X : Type} [MeasurableSpace X] {f g f' g' : Ω → X} (i : IdentDistrib f g P P) (a : f =ᵐ[P] f') (b : g =ᵐ[P] g') :
    IdentDistrib f' g' P P :=
  ⟨i.aemeasurable_fst.congr a, i.aemeasurable_snd.congr b, (Measure.map_congr a).symm.trans (i.map_eq.trans (Measure.map_congr b))⟩

theorem recovers_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f f' : Ω → X} {g g' : Ω → Y} (i : Recovers P f g) (a : f =ᵐ[P] f')
    (b : g =ᵐ[P] g') : Recovers P f' g' :=
  ⟨i.1.congr a, i.2.choose, i.2.choose_spec.1, by filter_upwards [i.2.choose_spec.2, a, b] with ω x y z using by rw [← y, x, z]⟩

theorem hasLawOn_congr {X : Type} [MeasurableSpace X] {f f' : Ω → X} {μ : Measure X} (i : HasLawOn P f μ) (a : f =ᵐ[P] f') : HasLawOn P f' μ :=
  ⟨i.1.congr a, (Measure.map_congr a).symm.trans i.2⟩

theorem posStablePair_congr {p a : ℝ} {X X' : ℝ≥0 → Ω → ℝ × ℝ} (hX : Lev.IsPosStablePair p a X P) (he : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    Lev.IsPosStablePair p a X' P :=
  ⟨posStable_congr hX.fst (he.mono fun _ h t => congrArg Prod.fst (h t)), posStable_congr hX.snd (he.mono fun _ h t => congrArg Prod.snd (h t)),
    hX.indep.congr (he.mono fun _ h => funext fun t => congrArg Prod.fst (h t)) (he.mono fun _ h => funext fun t => congrArg Prod.snd (h t))⟩

/-- Beside every embedding `(h, c)` there is the one `(h', c')` of the chosen chart; the two have everything in common. -/
theorem SurfFull.same (hγ : Range γ) (H : SurfFull γ P h c F) : ∃ (h' : Ω → HField) (c' : Ω → Curve), Zip.Full γ P h' c' F ∧
    ∀ᵐ ω ∂P, deco γ (h ω, c ω) = deco γ (h' ω, c' ω) ∧ Same γ (h' ω, c' ω) (h ω, c ω) := by
  obtain ⟨h', c', H', hd⟩ := H.chart hγ
  refine ⟨h', c', H', ?_⟩
  filter_upwards [hd, ae_same hγ H'.setting] with ω a b using ⟨a, b _ a⟩

/-! ## DMS 1.18 -/

/-- **DMS 1.18, for every embedding.** `γ ∈ (√2, 2)`; `(ℍ, h, c; 0, ∞)` is any embedding of the wedge of weight `3γ²/2 - 2` with an independent
`SLE_{κ'}`, and `F` are the two independent forests of Figure 1.19 below the real line.
1. `c` divides the wedge into two independent forested wedges of weight `γ² - 2`.
2. With the forests `F` the two sides are independent doubly forested wedges of weight `γ² - 2`.
3. The capacity time `𝔮_u` is strictly increasing in the quantum natural time `u`.
4. **[each fixed `u ≥ 0`]** The path-decorated surfaces `(h, c)` and `(h ∘ f^{-1} + Q log |(f^{-1})'|, f(c))`, `f = f_{𝔮_u}`, have one law.
5. "The entire image is invariant", **[each fixed `u ≥ 0`]**: the surface after this cut, with the two forests which then hang below the real line,
   has the law of the figure.
6. The same for signed times, **[each fixed `u ∈ ℝ`]**: the law of the code of the figure does not change under the shift by `u`.
7. Code and figure determine one another.
8. For `u ≥ 0` the shift is the actual cut.
9. For `u = -w ≤ 0` the shift is a figure of the same law, whose cut at `w` is the given one. -/
theorem item1_18_any (hγ : Range γ) (H : SurfFull γ P h c F) :
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) ∧
    HasLawOn P (fun ω => (For.doubly (For.exterior γ .left (one (h ω, c ω)), forestOf γ (h ω, c ω) .left, F .left ω),
        For.doubly (For.exterior γ .right (one (h ω, c ω)), F .right ω, forestOf γ (h ω, c ω) .right)))
      ((For.doublyForestedWedge γ (γ ^ 2 - 2)).prod (For.doublyForestedWedge γ (γ ^ 2 - 2))) ∧
    (∀ᵐ ω ∂P, StrictMono (qnt γ (h ω, c ω))) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => deco γ (cutNat γ (h ω, c ω) u)) (fun ω => deco γ (h ω, c ω)) P P) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
        (deco γ (cutNat γ (h ω, c ω) u), lower s .left, lower s .right))
      (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) P P) ∧
    (∀ u : ℝ, IdentDistrib (fun ω => (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) P P) ∧
    (Recovers P (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) ∧
      Recovers P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω))) ∧
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
      codeOf γ (cutNat γ (h ω, c ω) u) (lower s) = s) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, codeOf γ (h' ω, c' ω) (fun e => F' e ω) = (codeOf γ (h ω, c ω) (fun e => F e ω)).shift (-w) ∧
        deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧
        ∀ e, lower ((codeOf γ (h' ω, c' ω) (fun e => F' e ω)).shift w) e = F e ω := by
  obtain ⟨h₀, c₀, H₀, hS⟩ := H.same hγ
  have eD : ∀ᵐ ω ∂P, deco γ (h₀ ω, c₀ ω) = deco γ (h ω, c ω) := hS.mono fun ω a => a.1.symm
  have eC : ∀ᵐ ω ∂P, codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω) = codeOf γ (h ω, c ω) (fun e => F e ω) := hS.mono fun ω a => (a.2.code _).symm
  have eF : (fun ω => (deco γ (h₀ ω, c₀ ω), F .left ω, F .right ω)) =ᵐ[P] fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω) := by
    filter_upwards [eD] with ω a using by rw [a]
  obtain ⟨i1, i2, i3, ⟨i4, i4'⟩, i5, i6⟩ := Zip.item1_18 hγ H₀
  refine ⟨hasLawOn_congr i1 ?_, hasLawOn_congr (sides_doubly hγ H₀) ?_, hS.mono fun ω a => a.2.clock,
    fun u => identDistrib_congr (i2 u) (hS.mono fun ω a => (a.2.cut u).symm) eD, fun u => identDistrib_congr (figure_invariant hγ H₀ u) ?_ eF,
    fun u => identDistrib_congr (i3 u) ?_ eC, ⟨recovers_congr i4 eC eF, recovers_congr i4' eF eC⟩, fun u => ?_, fun w => ?_⟩
  · filter_upwards [hS] with ω a using by rw [a.2.fullSide, a.2.fullSide]
  · filter_upwards [hS] with ω a using by rw [a.2.exterior, a.2.exterior, a.2.forest, a.2.forest]
  · filter_upwards [hS, eC] with ω a b
    show (deco γ (cutNat γ (h₀ ω, c₀ ω) u), _, _) = (deco γ (cutNat γ (h ω, c ω) u), _, _)
    rw [b, a.2.cut u]
  · filter_upwards [eC] with ω a using by rw [a]
  · obtain ⟨⟨R, hR⟩, -⟩ := MoT.S35Z2A.reads_figure hγ
    have H₂ := slid_full hγ hR H₀ u
    filter_upwards [i5 u, eC, hS, ae_same hγ H₂.setting, (MoT.S35Z2B.shifted_code hγ hR H₀).1 u] with ω a1 a2 a3 a4 a5
    intro s
    rw [show codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω) = _ from a2] at a1
    refine Eq.trans ?_ a1
    exact ((a4 (cutNat γ (h ω, c ω) u) ((a3.2.cut u).trans a5.symm)).code _).trans ((a4 (cutNat γ (h₀ ω, c₀ ω) u) a5.symm).code _).symm
  · obtain ⟨h', c', F', g1, g2⟩ := i6 w
    refine ⟨h', c', F', g1, ?_⟩
    filter_upwards [g2, eC, eD] with ω a b d
    exact ⟨by rw [a.1, b], a.2.1.trans d, a.2.2⟩

/-- **DMS 1.18**, in the chosen chart. The clauses are those of `item1_18_any`. -/
theorem item1_18 (hγ : Range γ) (H : Zip.Full γ P h c F) :
    HasLawOn P (fun ω => (For.fullSide γ (one (h ω, c ω)) .left, For.fullSide γ (one (h ω, c ω)) .right))
      ((For.forestedWedge γ (γ ^ 2 - 2) .left).prod (For.forestedWedge γ (γ ^ 2 - 2) .right)) ∧
    HasLawOn P (fun ω => (For.doubly (For.exterior γ .left (one (h ω, c ω)), forestOf γ (h ω, c ω) .left, F .left ω),
        For.doubly (For.exterior γ .right (one (h ω, c ω)), F .right ω, forestOf γ (h ω, c ω) .right)))
      ((For.doublyForestedWedge γ (γ ^ 2 - 2)).prod (For.doublyForestedWedge γ (γ ^ 2 - 2))) ∧
    (∀ᵐ ω ∂P, StrictMono (qnt γ (h ω, c ω))) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => deco γ (cutNat γ (h ω, c ω) u)) (fun ω => deco γ (h ω, c ω)) P P) ∧
    (∀ u : ℝ≥0, IdentDistrib (fun ω => let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
        (deco γ (cutNat γ (h ω, c ω) u), lower s .left, lower s .right))
      (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) P P) ∧
    (∀ u : ℝ, IdentDistrib (fun ω => (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) P P) ∧
    (Recovers P (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)) (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) ∧
      Recovers P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => codeOf γ (h ω, c ω) (fun e => F e ω))) ∧
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
      codeOf γ (cutNat γ (h ω, c ω) u) (lower s) = s) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, codeOf γ (h' ω, c' ω) (fun e => F' e ω) = (codeOf γ (h ω, c ω) (fun e => F e ω)).shift (-w) ∧
        deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧
        ∀ e, lower ((codeOf γ (h' ω, c' ω) (fun e => F' e ω)).shift w) e = F e ω :=
  item1_18_any hγ (surfFull_of_full H)

/-! ## DMS 1.19 -/

/-- **DMS 1.19, for every embedding.** `Y^e` is the path of the code of the figure. A pair `IsPosStablePair (κ'/4) 1` consists of two independent
totally asymmetric `κ'/4`-stable processes with upward jumps and the same law, `E e^{-λ X_t} = e^{t λ^{κ'/4}}`.
1. Unzipping: `(-Y^L, -Y^R)` is such a pair; so the net changes `Y^L`, `Y^R` of the lengths of `ℝ₋` and `ℝ₊` have downward jumps.
   **[all `u` at once]** They are the actual changes.
2. Zipping: `v ↦ Y_{(-v)-} - Y_0` on the two sides (right-continuous convention) is such a pair, with the same speed.
   **[each fixed `v`]** It is almost surely equal to `Y_{-v} - Y_0`, which for every fixed `w` is **[all `v ≤ w` at once]** the actual change of
   length in one figure of the same law which has been zipped up by `w`. -/
theorem item1_19_any (hγ : Range γ) (H : SurfFull γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    (Lev.IsPosStablePair (ctr γ / 4) 1 (fun u ω => (-Y ω .left u, -Y ω .right u)) P ∧
      ∀ᵐ ω ∂P, ∀ e, ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    Lev.IsPosStablePair (ctr γ / 4) 1 (fun v ω => (Xm ω .left v, Xm ω .right v)) P ∧
      (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
      ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
        ∀ᵐ ω ∂P, deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧ ∀ e, ∀ v ≤ w,
          netChange γ (h' ω, c' ω) e (w - v) - netChange γ (h' ω, c' ω) e w = Y ω e (-(v : ℝ)) - Y ω e 0 := by
  intro Y Xm
  obtain ⟨h₀, c₀, H₀, hS⟩ := H.same hγ
  have eC : ∀ᵐ ω ∂P, codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω) = codeOf γ (h ω, c ω) (fun e => F e ω) := hS.mono fun ω a => (a.2.code _).symm
  obtain ⟨l1, -, l3, l4, -⟩ := MoT.Sk35.thm35_2_lengths hγ H₀
  rw [(pIdx_eq hγ).1] at l1 l3
  refine ⟨⟨posStablePair_congr l1 ?_, ?_⟩, posStablePair_congr l3 ?_, fun v => ?_, fun w => ?_⟩
  · filter_upwards [eC] with ω a t
    show (-(codeOf γ (h₀ ω, c₀ ω) _ .left).path t, -(codeOf γ (h₀ ω, c₀ ω) _ .right).path t) = _
    rw [a]
  · filter_upwards [hS] with ω a e u
    rw [a.2.netChange]
    show _ = if (0 : ℝ) ≤ u then _ else _
    rw [ite_eq_left (NNReal.coe_nonneg u), Real.toNNReal_coe]
  · filter_upwards [eC] with ω a t
    show (Function.leftLim (codeOf γ (h₀ ω, c₀ ω) _ .left).path _ - (codeOf γ (h₀ ω, c₀ ω) _ .left).path 0,
      Function.leftLim (codeOf γ (h₀ ω, c₀ ω) _ .right).path _ - (codeOf γ (h₀ ω, c₀ ω) _ .right).path 0) = _
    rw [a]
  · filter_upwards [l4 v, eC] with ω a b e
    have a' := a e
    rw [show codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω) = _ from b] at a'
    exact a'
  · obtain ⟨h', c', F', g1, -, g2⟩ := MoT.Sk35.thm35_2_zip hγ H₀ w
    refine ⟨h', c', F', g1, ?_⟩
    filter_upwards [g2, eC, hS] with ω a b d
    obtain ⟨-, a2, -, a4⟩ := a
    refine ⟨a2.trans d.1.symm, fun e v hv => ?_⟩
    have a5 := a4 e v hv
    rw [show codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω) = _ from b] at a5
    exact a5

/-- **DMS 1.19**, in the chosen chart, with one speed for all four processes. The clauses are those of `item1_19_any`. -/
theorem item1_19 (hγ : Range γ) (H : Zip.Full γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    (Lev.IsPosStablePair (ctr γ / 4) 1 (fun u ω => (-Y ω .left u, -Y ω .right u)) P ∧
      ∀ᵐ ω ∂P, ∀ e, ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    Lev.IsPosStablePair (ctr γ / 4) 1 (fun v ω => (Xm ω .left v, Xm ω .right v)) P ∧
      (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
      ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
        ∀ᵐ ω ∂P, deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧ ∀ e, ∀ v ≤ w,
          netChange γ (h' ω, c' ω) e (w - v) - netChange γ (h' ω, c' ω) e w = Y ω e (-(v : ℝ)) - Y ω e 0 :=
  item1_19_any hγ (surfFull_of_full H)

end MoT.Full
