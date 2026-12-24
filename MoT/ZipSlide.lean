import MoT.Sk31Join
import MoT.Sk35JoinB
import MoT.Sk35JoinC

/-!
# Numbers 34.1, 34.2, 35.1, 35.2 of the text (statements)

**[all times]**: almost surely for all times at once; **[fixed time]**: for each fixed time almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-! ## Section 34 -/

/-- **Lemma 34.1 [fixed time].** For every fixed `u ≥ 0`, after the actual cut, almost surely on each side:
1. the marked process is `Y_{u+·} - Y_u` with the same marks (disk, field, final root);
2. the disks of the new chart are, through the cut map, the disks of the old one which are disconnected after `u`, with the same rooted
   disk, and the real bank of the disk of time `r` has length `d_r(u)`; for a circle disk of the new chart both are zero;
3. each disk which is disconnected after `u` is obtained. -/
theorem lemma34_1 (hγ : Range γ) (H : Setting γ P h c) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let x' := cutNat γ x u
      let g := (capOf x.2).unzip (qnt γ x u)
      ∀ e, (∀ t, netPath γ x' e t = netPath γ x e (u + t) - netPath γ x e u ∧ markAt γ x' e t = markAt γ x e (u + t)) ∧
        (∀ U' b', IsBubble (capOf x'.2) e U' b' → closeNat γ x (g '' U') = u + closeNat γ x' U' ∧
          openLen γ e x'.1 b' = realLen (netReal γ x e) (closeNat γ x (g '' U')) u ∧
          ∃ b, IsBubble (capOf x.2) e (g '' U') b ∧
            For.RDisk.mk γ (bubbleField γ x'.1 b') = For.RDisk.mk γ (bubbleField γ x.1 b)) ∧
        ∀ U b, IsBubble (capOf x.2) e U b → u < closeNat γ x U → ∃ U' b', IsBubble (capOf x'.2) e U' b' ∧ g '' U' = U :=
  MoT.Sk31.lemma34_1 hγ H u

/-- **Lemma 34.1, the arcs [all times]**, in the original chart of the disk: for all `0 ≤ u < r` at once, the accesses which are original
real accesses or are swept by time `u` are those with `0 < z < d_r(u)`, modulo sets of length zero ("exceptional real contacts of zero
length" are allowed). -/
theorem lemma34_1_arcs (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e U b, IsBubble (capOf x.2) e U b → ∀ u < closeNat γ x U, ∀ᵐ y ∂For.rootLen γ (bubbleField γ x.1 b),
        ((((along e y : ℝ) : EReal) < b.op ∨ (b.op < (along e y : ℝ) ∧ natClock γ x (b.T y) ≤ u)) ↔
          zCoord γ e (bubbleField γ x.1 b) y < realLen (netReal γ x e) (closeNat γ x U) u) :=
  MoT.Sk35.lemma34_1_arcs hγ H

/-- **Proposition 34.2 [all times].** Almost surely for all `u ≥ 0`, both sides and *every* real point `y` beyond the outermost hit
through `u`: both lengths are finite and the net change is `Y_u`, right continuous in `u`. -/
theorem prop34_2 (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, outer (capOf x.2) e (qnt γ x u) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
        bankLen γ (cutNat γ x u).1 e (Ioc 0 (imgPos (capOf x.2) e (qnt γ x u) y)) < ⊤ ∧
        bankDiff γ x e (qnt γ x u) y = netPath γ x e u :=
  MoT.Sk35.prop34_2 hγ H

/-! ## Section 35 -/

/-- **Lemma 35.1 [all times].** Almost surely, on each side `e`, with `Y = (code e).path` on `ℝ`, `P(t)` the contour and `ch` the exterior:
1. (slidetime) for all `s < t`: `P(s) = P(t)` iff `Y_s = Y_t = inf_{s ≤ v < t} Y_v`;
2. there is one disk for every downward jump, its perimeter is the size, its field and root are the mark;
3. (slidepass) the disk of the jump `r` is attached with its root to `P(r)` and with the coordinate `z ∈ (0, l_r)` to
   `P(sup {v < r : Y_v < Y_r + z})`;
4. the contour is continuous and proper, and side = contour + open disks. That these rules determine the space with its
topology is a theorem of its own, `MoT.S35TP.full_topology`. -/
theorem lemma35_1 (hγ : Range γ) (H : Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, IsExtList γ (h ω, c ω) e d →
      let s := codeOf γ (h ω, c ω) (fun e => F e ω) e
      let X := forestOf γ (h ω, c ω) e
      let Q := skel γ d.out X (F e ω)
      (∀ t t', t < t' → (Q t = Q t' ↔ s.path t = s.path t' ∧ s.path t' = sInf (s.path '' Ico t t'))) ∧
      (∀ r ∈ falls s.path, ∃ φ g, DiskAt γ d.out X (F e ω) r φ g) ∧
      (∀ r φ g, DiskAt γ d.out X (F e ω) r φ g → r ∈ falls s.path ∧ For.RDisk.mk γ g = s.mark r ∧ perim γ g = -Lev.jump s.path r ∧
        φ pole = Q r ∧ ∀ z ∈ Ioo 0 (-Lev.jump s.path r), φ (zPt γ e g z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z})) ∧
      Continuous Q ∧ (∀ K ⊆ sideSpace γ d.out X (F e ω), IsCompact K → IsCompact (Q ⁻¹' K)) ∧
      sideSpace γ d.out X (F e ω) = range Q ∪ {w | ∃ r φ g, ∃ z ∈ IGBlueprint.H, DiskAt γ d.out X (F e ω) r φ g ∧ w = φ (pt z)} :=
  MoT.Sk35.lemma35_1 hγ H

/-- **Theorem 35.2, invariance [fixed time].** The law of the figure is invariant under each fixed signed shift of the tip in quantum
natural time, `u ∈ ℝ`; and the code determines the figure (the upper surface with its path, the two lower forests) and conversely. -/
theorem thm35_2_law (hγ : Range γ) (H : Full γ P h c F) :
    let s := fun ω => codeOf γ (h ω, c ω) (fun e => F e ω)
    let fig := fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)
    (∀ u : ℝ, IdentDistrib (fun ω => (s ω).shift u) s P P) ∧ Recovers P s fig ∧ Recovers P fig s :=
  MoT.Sk35.thm35_2_law hγ H

/-- **Theorem 35.2, unzipping [fixed time].** For each fixed `u ≥ 0` the shifted figure is the actual one: almost surely its upper surface
is the actual cut at `u`, and below the real line hang the two forests of the negative part. The contact points and disks are the old
ones ("the very same two decorated sides", the tip is moved): a homeomorphism `Φ` of each side with `Φ(P'(t)) = P(u + t)`, which on the
disk of `r - u` is the conformal identification with the disk of `r`. -/
theorem thm35_2_unzip (hγ : Range γ) (H : Full γ P h c F) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let s := codeOf γ x (fun e => F e ω)
      let x' := cutNat γ x u
      let F' := lower (s.shift u)
      codeOf γ x' F' = s.shift u ∧
      ∀ e d d', IsExtList γ x e d → IsExtList γ x' e d' →
        ∃ Φ : sideSpace γ d'.out (forestOf γ x' e) (F' e) ≃ₜ sideSpace γ d.out (forestOf γ x e) (F e ω),
          (∀ t, (Φ ⟨_, skel_mem d'.out (forestOf γ x' e) (F' e) t⟩ : For.Pos) = skel γ d.out (forestOf γ x e) (F e ω) (u + t)) ∧
          ∀ r φ' g', DiskAt γ d'.out (forestOf γ x' e) (F' e) r φ' g' → ∃ φ g ψ, DiskAt γ d.out (forestOf γ x e) (F e ω) (u + r) φ g ∧
            ConfOnto ψ hWin hWin ∧ g' = chg γ hWin ψ g ∧
            ∀ z ∈ IGBlueprint.H, ∀ hm : φ' (pt z) ∈ sideSpace γ d'.out (forestOf γ x' e) (F' e),
              (Φ ⟨_, hm⟩ : For.Pos) = φ (pt (ψ z)) :=
  MoT.Sk35.thm35_2_unzip hγ H u

/-- **Theorem 35.2, zipping.** For each fixed `w ≥ 0` there is a figure `(h', c', F')` of the same law on the same space, a function of the
given one, with these properties almost surely: its code is the shift by `-w`; the actual cut of it at quantum natural time `w` gives
back `(h, c)` with the forests `F`; and, for all `v ∈ [0,w]` at once, from `0` to `-v` the literal net change of the bank `e` is
`Y_{-v} - Y_0`. (For `w ∈ ℕ` these are the charts of the text, which are used for all `v`.) -/
theorem thm35_2_zip (hγ : Range γ) (H : Full γ P h c F) (w : ℝ≥0) :
    ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), Full γ P h' c' F' ∧
      Recovers P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => ((h' ω, c' ω), F' .left ω, F' .right ω)) ∧
      ∀ᵐ ω ∂P, let s := codeOf γ (h ω, c ω) (fun e => F e ω)
        let x' := (h' ω, c' ω)
        codeOf γ x' (fun e => F' e ω) = s.shift (-w) ∧ deco γ (cutNat γ x' w) = deco γ (h ω, c ω) ∧
          (∀ e, lower ((codeOf γ x' (fun e => F' e ω)).shift w) e = F e ω) ∧
          ∀ e, ∀ v ≤ w, netChange γ x' e (w - v) - netChange γ x' e w = (s e).path (-(v : ℝ)) - (s e).path 0 :=
  MoT.Sk35.thm35_2_zip hγ H w

/-- **Theorem 35.2, the net lengths**, `p = K/4`, normalization `E e^{-λX_t} = e^{tλ^p}`.
1. Unzipping: `(-Y^L, -Y^R)` on `[0,∞)` is a pair of independent stable processes with upward jumps; **[all times]** `Y^e_u` is the net
   change. 2. Zipping, right-continuous convention: `(X^-_v)_v`, `X^-_v = Y_{(-v)-} - Y_0`, is such a pair.
3. **[fixed time]** The literal reversal `Y_{-v} - Y_0 = X^-_{v-}` agrees with it almost surely at each fixed `v`; **[all times]** they
   differ at `v` exactly by the size of the disk of the jump `-v`. -/
theorem thm35_2_lengths (hγ : Range γ) (H : Full γ P h c F) :
    let Y := fun ω e => (codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    Lev.IsPosStablePair (pIdx γ) 1 (fun u ω => (-Y ω .left u, -Y ω .right u)) P ∧
    (∀ᵐ ω ∂P, ∀ e, Y ω e 0 = 0 ∧ ∀ u : ℝ≥0, netChange γ (h ω, c ω) e u = Y ω e u) ∧
    Lev.IsPosStablePair (pIdx γ) 1 (fun v ω => (Xm ω .left v, Xm ω .right v)) P ∧
    (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
    ∀ᵐ ω ∂P, ∀ e v, Xm ω e v = (Y ω e (-(v : ℝ)) - Y ω e 0) - Lev.jump (Y ω e) (-(v : ℝ)) ∧
      (0 < v → Y ω e (-(v : ℝ)) - Y ω e 0 = Function.leftLim (Xm ω e) v) :=
  MoT.Sk35.thm35_2_lengths hγ H

end MoT.Zip
