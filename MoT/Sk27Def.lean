import MoT.Sk25Def
import MoT.Sk26Def
import MoT.Pf.S27_G1
import MoT.S27F6G

/-!
# Section 27, words of the

Text `40-forest.tex` 649 to 822, `41-unforest.tex`. `2 < k < 4`, `k = γ²`.

The sample is the future half at the time zero of the cone with its curve `η` in quantum time (`Coupled`), as in `Sk26Def`:
`z = futPath γ h η` is the path of the two lengths, `S = ancFree z`, `ℓ` a clock of `S`, `T = invR ℓ`.

* `halfForest`: the two forests of the half, functions of the sample: path `v ↦ z^s(T_v)`, disk = the component filled in the gap `v`.
* `halfChain r`: the half `r` with its critical chords instead of the fillings, directed outwards. This is the chain `m` of `Welding`.
* `Lift`: the curve `u ↦ η(u)` in the closed chain (its coordinates in the beads are those of `Sk25.BeadPath`).
* `Trace`, `Disks`: what Sections 19 to 26 say about this curve: at the banks, at links, along the chord; in the gaps.
* `HalfCut`: all of it together. 27.G2 and 27.G3 are deterministic statements about `HalfCut`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26
open MoT.Sec27G1 (Linked recPath IsCut)

variable {γ : ℝ}

/-! ## The forests of the half -/

/-- The two coordinates of a plane path as a family over the sides. -/
def sidePath (z : ℝ≥0 → ℝ × ℝ) (j : Side) (u : ℝ≥0) : ℝ := coord j (z u)

/-- The timed disk of the gap with the label `v` (unique almost surely, `Sk26.IsTimedDisk`). -/
def gapDisk (γ : ℝ) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : TDisk :=
  Classical.epsilon (IsTimedDisk γ h η (invL ℓ v) (invR ℓ v))

/-- **The forest of side `s` cut out of the future half**: the path of the colour `s` at the ancestor-free times, in the clock `ℓ`, and at each
of its jumps the component filled in this gap, with its root. -/
def halfForest (γ : ℝ) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) (s : Side) : Forest γ s where
  path := recPath (sidePath (futPath γ h η)) ℓ s
  disk v := if v ∈ jumps (recPath (sidePath (futPath γ h η)) ℓ s) then (gapDisk γ h η ℓ v).disk γ else default
  off _ hv := ite_eq_right hv

/-- The clock `ℓ / κ`; its right inverse is `v ↦ invR ℓ (κ v)`. -/
def slow (κ : ℝ≥0) (ℓ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 := ℓ t / κ

/-- The two forests of the half as a pair, in the clock `ℓ / κ`. -/
def halfPair (γ : ℝ) (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) : Forest γ .left × Forest γ .right :=
  (halfForest γ h η (slow κ ℓ) .left, halfForest γ h η (slow κ ℓ) .right)

/-- The area-timed fillings of all gaps, as a point measure on (label, timed disk): the variable `B` of `41-unforest`. -/
def fillings (γ : ℝ) (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) : Measure (ℝ≥0 × TDisk) :=
  markMeasure (gapLabels (slow κ ℓ)) (gapDisk γ h η (slow κ ℓ))

/-- The half with the critical chord in every bead, directed from the opening to the closing point. -/
def halfChain (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := outwards (Sk25.chorded r)

/-! ## The curve in the closed chain -/

/-- `b` is the curve `u ↦ η(u)`, `u ≥ 0`, in the closed chain of the half `r`: its coordinate in the bead `i` is the curve in the closed bead
(`Sk25.BeadPath`, read in the outward chart), constant before the opening and after the closing time. -/
structure Lift (γ : ℝ) (h : PlaneField) (η : Contour) (r : RawChain (Dec hWin 1)) (b : ℝ≥0 → Pos) : Prop where
  base : ∀ u, (b u).1 = 0 ∧ (b u).2.2 = fun _ _ => pole
  none : ∀ i, r i = none → ∀ u, (b u).2.1 i = pt 0
  bead : ∀ i l p, r i = some (l, p) → ∃ D F o e β, l = (outward η 0 .right).firstIn D ∧ Sk25.BeadPath γ h η 0 D p F o e β ∧
    ∀ u : ℝ≥0, (b u).2.1 i = exchange (β u)

/-- **The curve `b` in the closed chain `m`**, `z` its two lengths, `ℓ` the clock of the retained times.
`links` is 21.H3 for the half, `bank` is 21.H2 with 22.C1, `chord` is 25.Fl10. -/
structure Trace (γ : ℝ) (m : RawChain (Dec hWin 1)) (z : ℝ≥0 → ℝ × ℝ) (ℓ : ℝ≥0 → ℝ≥0) (b : ℝ≥0 → Pos) : Prop where
  maps : ∀ u, b u ∈ pts γ (forget m) (noForest γ)
  cont : Continuous b
  proper : ∀ K ⊆ pts γ (forget m) (noForest γ), IsCompact K → IsCompact (b ⁻¹' K)
  onto : ∀ w ∈ pts γ (forget m) (noForest γ), ∃ u, b u = w
  /-- two times have the same point exactly when finitely many scalar links of the two colours join them -/
  links : ∀ u u', b u = b u' ↔ Relation.EqvGen (fun a c => ∃ j, Linked (sidePath z j) a c) u u'
  /-- at a record of depth `y` of the colour `j` the curve is at the point of the bank `j` at length `y` -/
  bank : ∀ j u, ∀ y : ℝ, 0 ≤ y → coord j (z u) = -y → (∀ u' ≤ u, -y ≤ coord j (z u')) →
    b u = (0, bankVec γ (forget m) j y, fun _ _ => pole)
  /-- at the retained times the curve runs through the chord of every bead, without stops -/
  chord : ∀ i l h c, m i = some (l, h, c) → ∃ θ : ℝ≥0 → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧ (∃ v, θ v = 1) ∧
    (∀ v w, v < w → 0 < θ v → θ v < 1 → θ v < θ w) ∧ ∀ v, (b (invR ℓ v)).2.1 i = (c 0).run (θ v)

/-- **The disks in the gaps.** In the gap with the label `v` the curve `b` fills the closed component `emb v '' (closure half)` of the bead
`idx v`; `α v u` is its place at the time `u` in the closed half-plane, in the chart of the forest `F`. -/
structure Disks (γ : ℝ) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (z : ℝ≥0 → ℝ × ℝ) (ℓ : ℝ≥0 → ℝ≥0) (b : ℝ≥0 → Pos)
    (α : ℝ≥0 → ℝ≥0 → Sph) (idx : ℝ≥0 → ℕ) (emb : ℝ≥0 → SphereMap) : Prop where
  face : ∀ v ∈ gapLabels ℓ, ∃ l h c, m (idx v) = some (l, h, c) ∧ IsComp (half \ (c 0).trace) (emb v '' half) ∧
    Extended (emb v) half (emb v '' half) ∧
    ∀ s, v ∈ jumps (F s).path → ((F s).disk v).rep = chg γ hWin (localCoord (emb v)) h
  lift : ∀ v ∈ gapLabels ℓ, ∀ u ∈ Icc (invL ℓ v) (invR ℓ v), b u = beadPt (forget m) (idx v) (emb v (α v u))
  cont : ∀ v ∈ gapLabels ℓ, ContinuousOn (α v) (Icc (invL ℓ v) (invR ℓ v))
  onto : ∀ v ∈ gapLabels ℓ, α v '' Icc (invL ℓ v) (invR ℓ v) = closure half
  root : ∀ v ∈ gapLabels ℓ, α v (invL ℓ v) = pole ∧ α v (invR ℓ v) = pole
  /-- a scalar link inside a gap is an equality in the closed disk (26.Tr13) -/
  links : ∀ v ∈ gapLabels ℓ, ∀ j, ∀ s ∈ Ioo (invL ℓ v) (invR ℓ v), ∀ t ∈ Ioo (invL ℓ v) (invR ℓ v),
    Linked (sidePath z j) s t → α v s = α v t
  /-- at a suffix minimum of the jumping colour the curve is on the circle, at this height (26.Tr13, 26.Tr14) -/
  circle : ∀ s, ∀ v ∈ jumps (F s).path, ∀ u ∈ Ioo (invL ℓ v) (invR ℓ v), (∀ w ∈ Icc u (invR ℓ v), coord s (z u) ≤ coord s (z w)) →
    α v u = (F s).onCircle v (coord s (z u) - coord s (z (invL ℓ v)))
  /-- every component of the complement of the chord is filled in exactly one gap -/
  once : ∀ i l h c, m i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U → ∃! v, v ∈ gapLabels ℓ ∧ idx v = i ∧ emb v '' half = U

/-- "A suffix minimum inside a gap is below the value at the closing" (26.Tr5, the hypothesis kept in 27.G1). For the returning colour it is empty. -/
def SuffixBelow (z : ℝ≥0 → ℝ × ℝ) (ℓ : ℝ≥0 → ℝ≥0) : Prop :=
  ∀ j v, ∀ w ∈ Ioo (invL ℓ v) (invR ℓ v), (∀ u ∈ Icc w (invR ℓ v), coord j (z w) ≤ coord j (z u)) → coord j (z w) < coord j (z (invR ℓ v))

/-- **The half cut along its chord**: everything which 27.G2 and 27.G3 need about one sample. -/
structure HalfCut (γ : ℝ) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (z : ℝ≥0 → ℝ × ℝ) (ℓ : ℝ≥0 → ℝ≥0) (b : ℝ≥0 → Pos)
    (α : ℝ≥0 → ℝ≥0 → Sph) (idx : ℝ≥0 → ℕ) (emb : ℝ≥0 → SphereMap) : Prop where
  cut : IsCut (sidePath z) (ancFree z) ℓ
  suffix : SuffixBelow z ℓ
  path : ∀ s, (F s).path = recPath (sidePath z) ℓ s
  reg : ∀ s, S27F6.Reg (F s)
  trace : Trace γ m z ℓ b
  disks : Disks γ m F z ℓ b α idx emb

/-- **The formulas of the gluing map**: the contour point of time `t` goes to the curve at the retained time `T_t`; the point of the closed disk
`v` where the curve is at the time `u` of the gap goes to the curve at the time `u`. -/
structure Glues (γ : ℝ) (F : (s : Side) → Forest γ s) (ℓ : ℝ≥0 → ℝ≥0) (b : ℝ≥0 → Pos) (α : ℝ≥0 → ℝ≥0 → Sph) (φ : Side → Pos → Pos) :
    Prop where
  contour : ∀ s t, φ s (contourPt γ bare (F s) t) = b (invR ℓ t)
  disk : ∀ s, ∀ v ∈ jumps (F s).path, ∀ u ∈ Icc (invL ℓ v) (invR ℓ v), φ s (diskPt γ bare (F s) v (α v u)) = b u

/-- The fibres of the gluing map: the field `fibres` of `For.Welding`. -/
def Fibres (γ : ℝ) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) : Prop :=
  ∀ a b : Side × Pos, a.2 ∈ filled (F a.1) → b.2 ∈ filled (F b.1) → (φ a.1 a.2 = φ b.1 b.2 ↔ Relation.EqvGen (EqualTime F) a b)

/-! ## First facts -/

theorem invR_slow {κ : ℝ≥0} (hκ : 0 < κ) (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : invR (slow κ ℓ) v = invR ℓ (κ * v) := by
  unfold invR slow
  simp only [lt_div_iff₀ hκ, mul_comm v κ]

theorem invL_slow {κ : ℝ≥0} (hκ : 0 < κ) (ℓ : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : invL (slow κ ℓ) v = invL ℓ (κ * v) := by
  unfold invL slow
  simp only [le_div_iff₀ hκ, mul_comm v κ]

theorem slow_isClock {κ : ℝ≥0} (hκ : 0 < κ) {S : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock S ℓ) : IsClock S (slow κ ℓ) where
  cont := h.cont.div_const κ
  mono := fun a b hab => by unfold slow; gcongr; exact h.mono hab
  zero := by simp [slow, h.zero]
  top := by
    have := h.top.atTop_mul_const (r := κ⁻¹) (inv_pos.2 hκ)
    exact this.congr fun t => by simp [slow, div_eq_mul_inv]
  supp t := by
    rw [h.supp t]
    refine forall_congr' fun ε => imp_congr_right fun _ => ?_
    exact (div_lt_div_iff_of_pos_right hκ).symm

end MoT.Sk27
