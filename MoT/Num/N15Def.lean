import MoT.Sk15Def
import MoT.Anc13Def
import MoT.Anc11Def
import MoT.SrfLaws

/-!
# Definitions for Lemmas 15.2 and 15.3 of the text (`l:armzoom`, l.5914; `l:pointzoom`, l.6005)

The experiment is the **contact Palm experiment** (text `eq:contactpalm`, l.5630-5637):
`P(F) = E ∫_(0,1) F(η,h,x) m_h(dx)`, its probability normalization. Here `η` is the chord `SLE_k(0; w-2)` (l.5316),
`h = G_1 - (w/γ) log|z|` (l.5318-5324), independent of `η`, and `m_h` is the measure on the contacts of `eq:realcount`
(l.5335-5340). The chain is the chain of beads between the incoming path, reversed at `x` back to zero, and the interval
`(0,x)` (l.5882-5884: `MoT.Sk15.contactChain`), and `B_L` is the record of l.5879-5881 and 5885-5888.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Sk15

/-- `E`: "real contacts `E` in `(0,∞)`" of the chord (l.5317). -/
def contactsOf (a : Stage) : Set ℝ := {x | 0 < x ∧ ∃ t : ℝ≥0, a.η t = (x : ℂ)}

/-- The gaps `(l,r)` of `E` with both ends in `E`. The gap which starts at `0` is left out: the test functions below vanish
near `0`. -/
def gapsOf (E : Set ℝ) : Set (ℝ × ℝ) := {J | J.1 < J.2 ∧ J.1 ∈ E ∧ J.2 ∈ E ∧ Disjoint (Ioo J.1 J.2) E}

/-- **`m` is the measure `m_h` of `eq:realcount`** (l.5335-5345) for the chord `a` and the field `h`, up to the constant
`K_L`, which drops out when the Palm measure is normalized: `ε^a ∑_{gaps (l,r), ν_h(l,r) > ε} δ_l`, `a = 2c/γ = 1 - 2w/γ²`
(l.5307-5309), tends vaguely on `(0,∞)` to `m` as `ε ↓ 0`; `m` sits on `(0,∞)` and has finite mass down to zero on
bounded intervals (Lemma `l:realcount`, l.5349-5355). -/
def IsContactCount (γ w : ℝ) (a : Stage) (h : HField) (m : Measure ℝ) : Prop :=
  m (Iic 0) = 0 ∧ (∀ R : ℝ, m (Iic R) < ⊤) ∧
  ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioi 0 →
    Tendsto (fun ε : ℝ => ε ^ (1 - 2 * w / γ ^ 2) *
        ∑' J : {J : ℝ × ℝ | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ h (Ioo J.1 J.2)}, f J.1.1)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂m))

/-- The law of the pair (chord, field): independent. -/
def base (γ w : ℝ) : Measure (Stage × HField) := (fwdLaw γ w).prod (modelH (w / γ))

/-- `M` is a measurable choice of `m_h`. -/
def IsContactKernel (γ w : ℝ) (M : Stage × HField → Measure ℝ) : Prop :=
  AEMeasurable M (base γ w) ∧ ∀ᵐ q ∂base γ w, IsContactCount γ w q.1 q.2 (M q)

/-- The total mass of `eq:contactpalm`. -/
def palmMass (γ w : ℝ) (M : Stage × HField → Measure ℝ) : ℝ≥0∞ := ∫⁻ q, M q (Ioo 0 1) ∂base γ w

/-- The first time at which the chord is at `x`. -/
def hitTime (a : Stage) (x : ℝ) : ℝ≥0 := sInf {t | a.η t = (x : ℂ)}

/-- **The chain at the contact `x`**, with the field increased by `b` (l.5882-5884, 5915): the beads between the path from
`0` to the first hit of `x`, reversed, and the interval `(0,x)`. -/
def chainAt (γ : ℝ) (q : Stage × HField) (x b : ℝ) : Chain (Bead γ) :=
  contactChain γ x (q.1.segment (hitTime q.1 x)) (shift q.2 b)

/-- The total exterior (left bank) length of the chain exceeds `L`. -/
def LongerThan (γ L : ℝ) (C : Chain (Bead γ)) : Prop :=
  ∃ r : RawChain (Bead γ), Chain.mk r = C ∧ ENNReal.ofReal L < ∑' j, entry (beadLen γ .left) r j

/-- **The record `B_L`** (l.5879-5881, 5885-5888): the beads whose exterior prefix is below `L`, complete and in their
order; "for a finite piece use a default if total exterior length does not exceed `L`". The default is the empty chain. -/
def recordB (γ L : ℝ) (C : Chain (Bead γ)) : Chain (Bead γ) := if LongerThan γ L C then record γ L C else default

/-- **The probability, under the contact Palm law, that `B_L` of the chain with the field increased by `b` is in `A`.** -/
def palmProb (γ w : ℝ) (M : Stage × HField → Measure ℝ) (L b : ℝ) (A : Set (Chain (Bead γ))) : ℝ≥0∞ :=
  (∫⁻ q, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ recordB γ L (chainAt γ q x b) ∈ A} ∂base γ w) / palmMass γ w M

end MoT.Num.N15
