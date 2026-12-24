import MoT.ItemsP

/-!
# Duplantier, Miller, Sheffield, "Liouville quantum gravity as a mating of trees", Section 1: items 1.18 and 1.19

The words are explained in the table of `Items.lean`. The range `√2 < γ < 2` is `4 < κ' < 8`, with `κ' = 16/γ²` (`ctr γ`).

**The setting, Figure 1.19 of the paper** (`SurfFull γ P h c F`): `(ℍ, h, 0, ∞)` is a quantum wedge of weight `3γ²/2 - 2` in any embedding,
`c` an independent `SLE_{κ'}` from `0` to `∞`; along the two halves of the real line hang, below `ℍ`, two further forested lines `F .left`
and `F .right`, independent of one another and of `(h, c)`.

**The code of the figure** (`codeOf`): for each side `e` a path `Y^e` on the whole line `ℝ`, with a quantum disk for each downward jump. The
jumps at positive times are the disks which `c` cuts off on this side, in quantum natural time; the jumps at negative times are the disks of
the forest `F e`. `shift u` moves the time origin to `u` and subtracts the value there. `lower` reads the forest below the real line from a
code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Zip MoT.Full

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- **Theorem 1.18 (the quantum zipper for `SLE_{κ'}`).** Let `√2 < γ < 2`. Take a quantum wedge `(ℍ, h, 0, ∞)` of weight `3γ²/2 - 2` and an
independent `SLE_{κ'}` `η'` from `0` to `∞`. Then `η'` divides the wedge into two independent forested wedges of weight `γ² - 2`. Let
`(f_t)` be the centred Loewner flow of `η'` and `𝔮_u` the capacity time at quantum natural time `u`. For each `u ≥ 0` the path-decorated
surfaces `(h, η')` and `(h ∘ f⁻¹ + Q log |(f⁻¹)'|, f(η'))`, `f = f_{𝔮_u}`, have the same law. The entire Figure 1.19 is invariant under
zipping and unzipping by quantum natural time.

*In Lean:* `cutNat γ (h, c) u` is the surface after the cut by `f_{𝔮_u}`, `deco` the path-decorated surface, `qnt` is `u ↦ 𝔮_u`.
1. The full left and right sides of `c` are independent forested wedges of weight `γ² - 2`.
2. Together with the forests `F` below the real line they are independent doubly forested wedges of weight `γ² - 2`.
3. Almost surely `u ↦ 𝔮_u` is strictly increasing.
4. For each fixed `u ≥ 0`: the invariance of the law of the decorated surface.
5. For each fixed `u ≥ 0`: the surface after the cut, with the two forests which then hang below the real line, has the law of the whole
   figure.
6. For each fixed `u ∈ ℝ`, of both signs: the law of the code of the figure does not change under the shift by `u`.
7. Code and figure determine one another by Borel maps, almost surely. (`MoT.Full.thm35_2_law` has the paths of the code as right-continuous
   paths with left limits. The code also determines each side as a topological space, by the rules by which the disks are attached to the
   contour: `MoT.S35TP.full_topology`.)
8. For each fixed `u ≥ 0` the shift by `u` is the actual cut: almost surely the shifted code is the code of the cut surface with its new
   lower forests.
9. For each fixed `u ≥ 0` the cut only moves the tip; all disks hang at their old places. On the side `e` let `sideSpace` be the glued space
   of the exterior beads (listed by `d` before the cut, by `d'` after it; `IsExtList`), the forest of the curve and the forest below the
   real line; let `skel … t`, `t ∈ ℝ`, be its contour, with the tip at `t = 0`, and `DiskAt … r φ g` the disk which belongs to the time `r`,
   with its chart `φ` and its field `g`, whether it is a bead or a disk of one of the forests. Almost surely such lists exist, and there is
   a homeomorphism `Φ` from the side after the cut onto the side before it, with `Φ(P'(t)) = P(u + t)` for all contour points; and the disk
   of each time `r` goes by a conformal map `ψ`, with the change of the field, to the disk of the time `u + r`.
10. For each fixed `w ≥ 0` the shift by `-w` is the zipping: there is a figure `(h', c', F')` on the same probability space, in the normal
   embedding, with the same law, whose code is the shifted one and whose cut at `w` is the given figure.

*Difference from the paper.* The invariance is claimed for each fixed `u`, not for random ones. "Zipping", which the paper describes by the
picture, is made precise by clauses 6 to 10. -/
theorem item_1_18 (hγ : γ ∈ Ioo (√2) 2) (H : SurfFull γ P h c F) :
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
    (∀ u : ℝ≥0, ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let x' := cutNat γ x u
      let F' := lower ((codeOf γ x (fun e => F e ω)).shift u)
      ∀ e, (∃ d, IsExtList γ x e d) ∧ (∃ d', IsExtList γ x' e d') ∧ ∀ d d', IsExtList γ x e d → IsExtList γ x' e d' →
        ∃ Φ : sideSpace γ d'.out (forestOf γ x' e) (F' e) ≃ₜ sideSpace γ d.out (forestOf γ x e) (F e ω),
          (∀ t, (Φ ⟨_, skel_mem d'.out (forestOf γ x' e) (F' e) t⟩ : For.Pos) = skel γ d.out (forestOf γ x e) (F e ω) (u + t)) ∧
          ∀ r φ' g', DiskAt γ d'.out (forestOf γ x' e) (F' e) r φ' g' →
            ∃ φ g ψ, DiskAt γ d.out (forestOf γ x e) (F e ω) (u + r) φ g ∧ ConfOnto ψ hWin hWin ∧ g' = chg γ hWin ψ g ∧
              ∀ z ∈ IGBlueprint.H, ∀ hm : φ' (pt z) ∈ sideSpace γ d'.out (forestOf γ x' e) (F' e), (Φ ⟨_, hm⟩ : For.Pos) = φ (pt (ψ z))) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, codeOf γ (h' ω, c' ω) (fun e => F' e ω) = (codeOf γ (h ω, c ω) (fun e => F e ω)).shift (-w) ∧
        deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧
        ∀ e, lower ((codeOf γ (h' ω, c' ω) (fun e => F' e ω)).shift w) e = F e ω :=
  have ⟨a, b, c, d, e, f, g, i, j⟩ := Full.item1_18_any hγ H
  ⟨a, b, c, d, e, f, g, i, fun u => places_any hγ H u, j⟩

/-- **Corollary 1.19.** In Figure 1.19, as one zips up, the net changes of the quantum lengths of `ℝ₋` and `ℝ₊` are independent totally
asymmetric `κ'/4`-stable Lévy processes with positive jumps. As one unzips, they are independent totally asymmetric `κ'/4`-stable Lévy
processes with negative jumps.

*In Lean:* `Y e` is the path of the code of side `e`, on all of `ℝ`; `Xm e v = Y_{(-v)-} - Y_0` (left limit) for `v ≥ 0`.
`Lev.IsPosStablePair (κ'/4) 1` means: two independent processes, each with `E e^{-λ X_t} = e^{t λ^{κ'/4}}`, `λ ≥ 0`; they are `κ'/4`-stable
and have upward jumps only.
1. Unzipping: `(-Y^L_u, -Y^R_u)`, `u ≥ 0`, is such a pair, so `Y^L`, `Y^R` have downward jumps. Almost surely, for all `u ≥ 0` at once,
   `Y^e_u` is the actual net change of the length of the real half-line of side `e` under the cut at quantum natural time `u` (`netChange`).
2. Zipping: `(Xm^L_v, Xm^R_v)`, `v ≥ 0`, is such a pair, with the same speed.
3. For each fixed `v`, almost surely `Y_{-v} - Y_0 = Xm_v`.
4. For each fixed `w ≥ 0` there is a figure of the same law on the same space whose cut at `w` is the given surface, and almost surely, for
   all `v ≤ w` at once, `Y_{-v} - Y_0` is the actual change of the length when this figure is zipped up from the cut at `w` to the cut at
   `w - v`.

*Difference from the paper.* The value at a jump needs a convention: the right-continuous process `Xm` of clause 2 already contains the disk
at the jump, the time reversal `Y_{-v}` does not; by clause 3 they agree at each fixed time. All four processes have the same speed. -/
theorem item_1_19 (hγ : γ ∈ Ioo (√2) 2) (H : SurfFull γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    (Lev.IsPosStablePair (ctr γ / 4) 1 (fun u ω => (-Y ω .left u, -Y ω .right u)) P ∧ ∀ᵐ ω ∂P, ∀ e, ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    Lev.IsPosStablePair (ctr γ / 4) 1 (fun v ω => (Xm ω .left v, Xm ω .right v)) P ∧
    (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
    ∀ w : ℝ≥0, ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Zip.Full γ P h' c' F' ∧
      ∀ᵐ ω ∂P, deco γ (cutNat γ (h' ω, c' ω) w) = deco γ (h ω, c ω) ∧ ∀ e, ∀ v ≤ w,
        netChange γ (h' ω, c' ω) e (w - v) - netChange γ (h' ω, c' ω) e w = Y ω e (-(v : ℝ)) - Y ω e 0 :=
  Full.item1_19_any hγ H

end MoT.Items
