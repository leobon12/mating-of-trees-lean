import MoT.ZipCode
import MoT.ZipSkel

/-!
# Lemma 35.1, last sentence, words: a space which obeys the rules, and a map which carries one such space to another

Text, Lemma 35.1: "These rules and the marked paths give the full topology." `Obeys` says what the rules are, for an arbitrary topological space;
`Carries` says what it means that two such spaces are the same figure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35TP

variable {γ : ℝ}

/-- **The space `Y` obeys the rules of Lemma 35.1 for the marked path `s`** on the side `e`. Here `s.path` is the two-sided process `Y_t`, `s.mark r` the
quantum disk of the jump `r` with its marked root, and `Zip.falls s.path` the set of times of the downward jumps. The data in the space are
* `Q t`, the contour, called `P(t)` in the text;
* for each jump `r` a closed disk `φ r`, a map of the closed half-plane with `∞` (its values elsewhere are irrelevant), with the root at `∞`;
* for each jump `r` the field `g r` of this disk, in the chart `φ r`. -/
structure Obeys (e : Side) (s : Zip.SideCode γ) {Y : Type*} [TopologicalSpace Y] (Q : ℝ → Y) (φ : Zip.falls s.path → Sph → Y)
    (g : Zip.falls s.path → HField) : Prop where
  /-- **Rule (slidetime)**: for `s < t`, `P(s) = P(t)` if and only if `Y_s = Y_t = inf_{s ≤ v < t} Y_v`. -/
  slidetime : ∀ t t', t < t' → (Q t = Q t' ↔ s.path t = s.path t' ∧ s.path t' = sInf (s.path '' Ico t t'))
  /-- **The marks**: the disk of the jump `r` is the quantum disk `s.mark r`, and its perimeter `l_r` is the size of the jump. -/
  mark : ∀ r, For.RDisk.mk γ (g r) = s.mark r ∧ Zip.perim γ (g r) = -Lev.jump s.path r
  /-- "Every jump disk is attached by its root to `P(r)`". -/
  root : ∀ r, φ r pole = Q r
  /-- **Rule (slidepass)**: "and by its length coordinate `z ∈ (0, l_r)` to `P(sup {v < r : Y_v < Y_r + z})`", for almost every `z`: "It suffices to make
  the identification on a full-length set and extend continuously on each circle." -/
  slidepass : ∀ r, ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo 0 (-Lev.jump s.path r)),
    φ r (Zip.zPt γ e (g r) z) = Q (sSup {v | v < r ∧ s.path v < s.path r + z})
  /-- The space is metrizable. -/
  metr : TopologicalSpace.MetrizableSpace Y
  cont : Continuous Q
  /-- … and proper. -/
  proper : ∀ K, IsCompact K → IsCompact (Q ⁻¹' K)
  cover : ∀ y, y ∈ range Q ∨ ∃ r, y ∈ φ r '' half
  /-- "All attached disks are embedded": the closed disks are continuous images, … -/
  disk_cont : ∀ r, ContinuousOn (φ r) (closure half)
  /-- … one to one in the interior, … -/
  disk_inj : ∀ r, InjOn (φ r) half
  disk_off : ∀ r, Disjoint (φ r '' half) (range Q)
  /-- … nor each other. -/
  disk_disj : ∀ r r', r ≠ r' → Disjoint (φ r '' half) (φ r' '' half)
  /-- Distinct disks shrink: "for convergence through distinct disks one can replace the points by their roots". -/
  shrink : ∀ (r : ℕ → Zip.falls s.path) (w : ℕ → Sph), Function.Injective r → (∀ n, w n ∈ closure half) → ∀ y,
    (Tendsto (fun n => φ (r n) (w n)) atTop (𝓝 y) ↔ Tendsto (fun n => Q (r n)) atTop (𝓝 y))

/-- **The homeomorphism `Φ` carries the figure `(Q', φ', g')` to the figure `(Q, φ, g)`**: `P'(t)` goes to `P(t)` for every `t`, and the closed disk of
each jump `r` goes to the closed disk of `r` with its chart and its field. As the root sits at `∞`, two charts of one disk differ by a map
`z ↦ a z + b` with `a > 0`; in this chart the field `g r` becomes `g' r`. -/
def Carries (γ : ℝ) {J : Set ℝ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] (Q' : ℝ → Y') (φ' : J → Sph → Y') (g' : J → HField)
    (Q : ℝ → Y) (φ : J → Sph → Y) (g : J → HField) (Φ : Y' ≃ₜ Y) : Prop :=
  (∀ t, Φ (Q' t) = Q t) ∧
  ∀ r, ∃ a b : ℝ, 0 < a ∧ g' r = chg γ hWin (For.affChart a b) (g r) ∧
    ∀ w ∈ closure half, Φ (φ' r w) = φ r (atInfinity (For.affChart a b) w)

end MoT.S35TP
