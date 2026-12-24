import MoT.Anc8Def

/-!
# Anchor 8.2: the actual components of the two reverse explorations (text Corollary 8.2, `c:actual`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc8

/-- **The chordal experiment**, seen in the terminal frame of the reverse block, where the slit is the forward
process: a chord `SLE_k(0; w-2)`, and given the chord the free field `- (w/γ) log|z|`, modulo constants; `ℓ`
is the local time of its zero set, normalized by the count of gaps. -/
structure ChordPair (γ w : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Stage)
    (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField) : Prop where
  meas : Measurable a
  law : P.map a = stageLaw (γ ^ 2) (.one .right 0 (w - 2))
  clock : ∀ᵐ ω ∂P, Lev.IsClock (zeros (a ω)) (ℓ ω) ∧ Lev.GapClock (1 / 2 - w / γ ^ 2) (zeros (a ω)) (ℓ ω)
  field : Anc6.FreeGiven (MeasurableSpace.comap a inferInstance) P hWin S03F1.kerH
    (fun _ z => -(w / γ) * Real.log ‖z‖) h

/-- The **clock in reverse order** on `[0, T]`: `lam v` is the limit of the normalized numbers of the
components of size `> ε` whose excursion is in `[v, T]`, uniformly in `v`. -/
def BackClock (γ w : ℝ) {a : Stage} {T : ℝ≥0} (f : ArcGap a T → HField) (m : Anc6.Size)
    (lam : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ ε : ℝ, 0 < ε → {g | ENNReal.ofReal ε < m.of γ (f g)}.Finite) ∧
  TendstoUniformlyOn
    (fun (ε : ℝ) v => ({g : ArcGap a T | v ≤ g.1.1 ∧ ENNReal.ofReal ε < m.of γ (f g)}.ncard : ℝ) /
      (Anc6.tailOf γ w m ε).toReal)
    (fun v => (lam v : ℝ)) (𝓝[>] 0) (Icc 0 T)

end MoT.Anc8

namespace MoT.Anc

open Anc6 Anc7 Anc8

/-- **Corollary 8.2** (`paper/parts/11-geometry.tex`, lines 422 to 429). Let `0 < w < k/2`.

*Chordal half.* Stop the chord at the inverse local time `T` of a deterministic label `u > 0` and fix the
constant of the field by a deterministic smooth density `ρ` of mass one in the chart at reverse time zero,
that is after mapping out the whole stopped slit. On an extension there is a sample `r` of the Poisson
process of intensity `ds n_w`, independent of the field at reverse time zero, such that the complete
components cut off through `T`, with this field and in reverse order, are an initial segment of `r` through a
finite label. The normalized counts of the components, by area, by either bank and by lifetime, converge
uniformly on prefixes to a continuous clock, constant on gaps and equal there to the label. The upper bank
of a component is its real interval `(p, q)`: its quantum length, as a measure, is the actual length on the
real line for the same representative of the field.

*Radial half.* For the inward ray and the whole-plane field, with the constant fixed by a density `ρ` in the
chart at reverse time zero, the components after the first collision `S₀` at or after reverse time zero, in
reverse order, form an ordered chain with the law of the thin wedge of weight `w`.

Readings and repairs (`docs/reading/sections-07-10.md`): the finite block is written in forward time `v = T - t`, as in §8.1
and in the use in §14 ("the forward block through `T_v`" with the constant `C_v`); by the elementary identity
of §7 it is the reverse block. The order of time is therefore reversed in `ArcGap.before`. G7 (the record
before `S₀`) concerns the proof only; its trace is the independence of `r` from the field at reverse time
zero. G9 (area zero of the ray) is not needed in the statement. -/
theorem anc_8_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField), ChordPair γ w P a ℓ h →
      ∀ (u : ℝ≥0) (ρ : Test hWin), 0 < u → ∫ z, ρ z = 1 →
      let T : Ω → ℝ≥0 := fun ω => Lev.invR (ℓ ω) u
      let back : Ω → ℂ → ℂ := fun ω => QuantumZipper.fwdMapInv (a ω).realDriver (T ω)
      let hp : Ω → HField := fun ω => pinIn γ (back ω) ρ (h ω)
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω) (r : Ω' → RawChain HField)
        (Λ : Ω' → ℝ≥0) (e : ∀ ω', ArcGap (a (q ω')) (T (q ω')) → ℕ),
        MeasurePreserving q P' P ∧ HasLawOn P' r (thinRaw γ w) ∧
        IndepFun (fun ω' => chg γ hWin (back (q ω')) (hp (q ω'))) r P' ∧
        ∀ᵐ ω' ∂P', Initial (r ω') (Λ ω') (range (e ω')) ∧
          (∀ g : ArcGap (a (q ω')) (T (q ω')), ∃ F x y, ArcChart g F x y) ∧
          ∀ (F : ArcGap (a (q ω')) (T (q ω')) → ℂ → ℂ) (x y : ArcGap (a (q ω')) (T (q ω')) → ℝ → ℝ),
            (∀ g, ArcChart g (F g) (x g) (y g)) →
            let f := fun g => chartField γ (hp (q ω')) (F g)
            SitsIn ArcGap.before (fun g => Bead.of γ (f g)) (r ω') (e ω') ∧
            (∃ lam : ℝ≥0 → ℝ≥0, Continuous lam ∧ Antitone lam ∧ lam (T (q ω')) = 0 ∧
              (∀ g : ArcGap (a (q ω')) (T (q ω')), ∀ v ∈ Icc g.1.1 g.1.2,
                (lam v : ℝ) = lab (r ω') (e ω' g)) ∧
              ∀ m, BackClock γ w f m lam) ∧
            ∀ g, bankTotal γ (f g) .left = qLen γ (hp (q ω')) (Ioo g.p g.q) ∧
              ∀ s : ℝ, bankLen γ (f g) .left (Ioo 0 (Real.exp s)) =
                qLen γ (hp (q ω')) (Ioo (y g s) g.q)) ∧
    ∀ (a : Ω → PlaneRay) (h : Ω → PlaneField), InwardPair γ w P a h →
      ∀ ρ : Test dWin, ∫ z, ρ z = 1 →
      let hp : Ω → PlaneField := fun ω => pinIn γ (rayChart (a ω) 0) ρ (h ω)
      ∃ C : Ω → Chain (Bead γ), HasLawOn P C (wedge γ w) ∧
        ∀ᵐ ω ∂P, (∀ g : RayGap (a ω), ∃ f, g.IsField γ (hp ω) f) ∧
          ∀ f : RayGap (a ω) → HField, (∀ g : RayGap (a ω), g.IsField γ (hp ω) (f g)) →
            IsChainOf RayGap.before (fun g => Bead.of γ (f g)) (C ω) := by
  sorry

end MoT.Anc
