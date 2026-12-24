import MoT.ZipSweep
import MoT.ZipSlide
import MoT.LevLadder
import MoT.LevGood
import MoT.S29N0Def

/-!
# Sections 31 and 32, words of the skeleton (task SK31)

Section 32: `drops`, `LadderPath`, `backAt`, `plainRec`, `plainInt`, and the concatenation of a list of excursions, `concatList`, `flagList`.
Section 31: the shift of a forest and of a list (`shiftForest`, `shiftList`), the second sample (`Shifted`, `Triple`), and the map of the
second half-plane into the domain which remains (`MidMap`, `GlueMap`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk31

/-! ## Section 32: one path -/

/-- The old minimum just before `t`; the infimum omits the time `t`. -/
def oldMin (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sInf (y '' Ico 0 t)

/-- The times at which `y` jumps strictly across its old minimum. (A new minimum which is reached continuously is not in this set.) -/
def drops (y : ℝ≥0 → ℝ) : Set ℝ≥0 := {t | 0 < t ∧ y t < oldMin y t}

/-- What 32.L1 says about one path `y`; `Lev.infSet y` is the zero set of `R = y - inf y`. -/
structure LadderPath (y : ℝ≥0 → ℝ) : Prop where
  /-- the zero set is Lebesgue null -/
  null : Lev.leb (Lev.infSet y) = 0
  /-- no jump starts at the infimum -/
  start : ∀ t, Lev.jump y t < 0 → oldMin y t < Function.leftLim y t
  /-- every gap ends by a jump from strictly above to strictly below the old minimum, which is the value at its left end -/
  gap : ∀ a b, Lev.IsGap (Lev.infSet y) a b →
    (∀ t ∈ Ioo a b, y a < y t) ∧ y a < Function.leftLim y b ∧ y b < y a ∧ y a = oldMin y b
  /-- the ends of the gaps are exactly the jumps across the old minimum -/
  drop : ∀ b, b ∈ drops y ↔ ∃ a, Lev.IsGap (Lev.infSet y) a b
  /-- `-I` is the sum of the drops -/
  sum : ∀ t, HasSum (fun r : {r // r ∈ drops y ∧ r ≤ t} => oldMin y r - y r) (-Lev.infOn y 0 t)
  /-- the drops are dense in the zero set -/
  dense : ∀ t ∈ Lev.infSet y, ∀ ε, 0 < ε → ∃ b ∈ drops y, t - ε < b ∧ b < t + ε

/-- The last zero up to time `t`. -/
def lastInf (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 := sSup (Lev.infSet y ∩ Iic t)

/-- The height `R_t = y_t - inf_{[0,t]} y`. -/
def aboveInf (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := y t - Lev.infOn y 0 t

/-- The current excursion read back from the time `t` to its starting zero, with left limits; zero after its age. -/
def backAt (y : ℝ≥0 → ℝ) (t s : ℝ≥0) : ℝ := if s < t - lastInf y t then Function.leftLim y (t - s) - y (lastInf y t) else 0

/-- The record of the excursion `v` without marks: `(a, d, V)`. -/
def plainRec (ℓ : ℝ≥0 → ℝ≥0) (y : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ × ℝ × (ℝ≥0 → ℝ) :=
  (Lev.preHeight ℓ y v, Lev.undershoot ℓ y v, Lev.backExc ℓ y v)

/-- The integral of `f` against `dv c_p (a+d)^{-1-p} da dd P̂_a(dV)`: `Lev.ladderInt` without marks. -/
def plainInt {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (f : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, (∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (Lev.cStable p * (a + d) ^ (-1 - p)) *
    ∫⁻ ω, f (v, a, d, Lev.untilZero fun t => a - Y t ω) ∂P) ∂Lev.leb

/-! ## Section 32: the concatenation of a list of excursions -/

section Concat
variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The lifetime of a reversed path. -/
def life (V : ℝ≥0 → ℝ) : ℝ≥0 := sInf {s | V s ≤ 0}

/-- The starting time of the excursion `v`: the sum of the lifetimes of the earlier ones. -/
def startTime (J : Set ℝ≥0) (r : ℝ≥0 → Lev.Rec 𝓓) (v : ℝ≥0) : ℝ≥0 := ∑' w : {w // w ∈ J ∧ w < v}, life (r w).2.2.1

/-- **The concatenation** of the excursions `r v = (a, d, V, D, (D_k))`, `v ∈ J`, in the order of the labels, as a list of downward jumps
`(time, size, mark, final?)`. The excursion `v` starts at `startTime`, is `V` read back, and ends by the jump of size `a + d` with the mark
`D`, flag `true`. A jump of `V` at `s` is a jump at the age `life V - s`, flag `false`. -/
def concatList (J : Set ℝ≥0) (r : ℝ≥0 → Lev.Rec 𝓓) : Measure (ℝ≥0 × ℝ × 𝓓 × Bool) :=
  Measure.sum (fun v : J => Measure.dirac
    (startTime J r v + life (r v).2.2.1, (r v).1 + (r v).2.1, (r v).2.2.2.1, true)) +
  Measure.sum (fun q : {q : ℝ≥0 × ℕ // q.1 ∈ J ∧ 0 < Lev.jump (r q.1).2.2.1 (Lev.rankJump (r q.1).2.2.1 q.2)} =>
    let V := (r q.1.1).2.2.1
    let s := Lev.rankJump V q.1.2
    Measure.dirac (startTime J r q.1.1 + (life V - s), Lev.jump V s, (r q.1.1).2.2.2.2 q.1.2, false))

/-- The list of the downward jumps of `y` with their marks; the flag says whether the jump crosses the old minimum. -/
def flagList (y : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) : Measure (ℝ≥0 × ℝ × 𝓓 × Bool) :=
  Measure.sum fun t : {t | Lev.jump y t < 0} => Measure.dirac ((t : ℝ≥0), -Lev.jump y t, D t, decide ((t : ℝ≥0) ∈ drops y))

end Concat

/-! ## Section 31: shifts -/

variable {γ : ℝ}

/-- The forest after the contour time `u`: `X_{u+·} - X_u` with the disks of the jumps after `u`. -/
def shiftForest {s : Side} (u : ℝ≥0) (F : For.Forest γ s) : For.Forest γ s where
  path t := F.path (u + t) - F.path u
  disk t := if t ∈ Lev.jumps (fun t => F.path (u + t) - F.path u) then F.disk (u + t) else default
  off _ ht := ite_eq_right ht

/-- The part of a list after the time `u`, with the times counted from `u`. -/
def shiftList {S : Type} [MeasurableSpace S] (u : ℝ≥0) (N : Measure (ℝ≥0 × S)) : Measure (ℝ≥0 × S) :=
  (N.restrict {q | u < q.1}).map fun q => (q.1 - u, q.2)

/-- The pair of the two lists of a sample. -/
def lists (γ : ℝ) (x : HField × Curve) : Measure (ℝ≥0 × ℝ × For.RDisk γ) × Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  (Zip.cutList γ x .left, Zip.cutList γ x .right)

/-! ## Section 31: the second sample -/

/-- **The welded surface of the shifted lists**: `(h', c')` is again a sample of the setting, and its two lists of disks are those of
`(h, c)` after the quantum natural time `u`. (docs/reading/sections-29-35.md: "`Ŝ` is the welding of the triple"; here on the same probability space.) -/
structure Shifted {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) (h' : Ω → HField)
    (c' : Ω → Curve) (u : ℝ≥0) : Prop where
  setting : Zip.Setting γ P h' c'
  lists : ∀ᵐ ω ∂P, lists γ (h' ω, c' ω) = Prod.map (shiftList u) (shiftList u) (lists γ (h ω, c ω))

/-- **The triple, on one sample** (R12B 2.c). `x'` belongs to the shifted lists of `x`. Its forests are the shifted forests; its disks are the
disks of `x` which are disconnected after `u`, the real bank of the disk of time `r` has the length `d_r(u)`. -/
structure Triple (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) : Prop where
  forest : ∀ e, Zip.forestOf γ x' e = shiftForest u (Zip.forestOf γ x e)
  disk : ∀ e U' b', Zip.IsBubble (Zip.capOf x'.2) e U' b' → ∃ U b, Zip.IsBubble (Zip.capOf x.2) e U b ∧
    Zip.closeNat γ x U = u + Zip.closeNat γ x' U' ∧
    For.RDisk.mk γ (Zip.bubbleField γ x'.1 b') = For.RDisk.mk γ (Zip.bubbleField γ x.1 b) ∧
    Zip.openLen γ e x'.1 b' = Zip.realLen (Zip.netReal γ x e) (Zip.closeNat γ x U) u
  back : ∀ e U b, Zip.IsBubble (Zip.capOf x.2) e U b → u < Zip.closeNat γ x U →
    ∃ U' b', Zip.IsBubble (Zip.capOf x'.2) e U' b' ∧ Zip.closeNat γ x U = u + Zip.closeNat γ x' U'

/-! ## Section 31: the map -/

/-- The open pieces between the two walls of a chord. -/
def midOpen (c : Curve) : Set ℂ := ⋃ p ∈ {p : Piece | IsPiece half (For.wall c) p}, pt ⁻¹' p.U

/-- The half-plane without the two walls of a chord. -/
def offWalls (c : Curve) : Set ℂ := IGBlueprint.H \ ⋃ s, (For.wall c s).finiteTrace

/-- `D_s`, `s = t(u)`: what remains of the half-plane at quantum natural time `u`. -/
def remains (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : Set ℂ := S29N0.rest (Zip.capOf x.2) (Zip.qnt γ x u)

/-- `q` carries the chord of `x'` to the chord of `x` after `u`, at equal quantum natural times. -/
def Follows (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (q : ℂ → ℂ) : Prop :=
  ∀ v, q ((Zip.capOf x'.2).η (Zip.qnt γ x' v)) = (Zip.capOf x.2).η (Zip.qnt γ x (u + v))

/-- `q` is conformal from the open set `A` into the remaining domain, and carries the field of `x` to that of `x'`. -/
structure ConfOff (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (A : Set ℂ) (q : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ q A
  inj : InjOn q A
  maps : MapsTo q A (remains γ x u)
  field : restrictField (win A) x'.1 = chg γ (win A) q x.1

/-- **The restarted middle inside the old picture** (31.B1): the closed middle of `x'` is mapped onto the part of the middle of `x` which
is traversed after `u`. -/
structure MidMap (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (q : ℂ → ℂ) : Prop where
  cont : ContinuousOn q (closure (midOpen x'.2))
  follows : Follows γ x x' u q
  conf : ConfOff γ x x' u (midOpen x'.2) q
  disk : ∀ e U' b', Zip.IsBubble (Zip.capOf x'.2) e U' b' → b'.op = ⊥ → ∃ b, Zip.IsBubble (Zip.capOf x.2) e (q '' U') b ∧ b.op = ⊥ ∧
    Zip.closeNat γ x (q '' U') = u + Zip.closeNat γ x' U'

/-- **The map `Π` of the whole welded surface** (31.B3), on the closed half-plane without `∞`. -/
structure GlueMap (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (q : ℂ → ℂ) : Prop where
  cont : ContinuousOn q {z | 0 ≤ z.im}
  follows : Follows γ x x' u q
  /-- conformal off the two walls -/
  conf : ConfOff γ x x' u (offWalls x'.2) q
  /-- a real point never goes into the remaining domain -/
  real : ∀ t : ℝ, q t ∉ remains γ x u
  /-- every open disk in the remaining domain is the image of an open disk of `x'` -/
  onto : ∀ V, IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) V → V ⊆ remains γ x u →
    ∃ V', IsComp (IGBlueprint.H \ range (Zip.capOf x'.2).η) V' ∧ q '' V' = V
  /-- almost every point of a wall, by length, goes to a point of `ℍ` which is visited just once, after `u`. The point of the wall `e` at
  length `y` is the point of the chord of `x'` at the contour time `τ_y` of its forest `e`. -/
  once : ∀ e, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
    Zip.OnceAt (Zip.capOf x.2) (Zip.qnt γ x (u + Lev.lineTime (Zip.forestOf γ x' e).path y))

end MoT.Sk31
