import MoT.Sk16Def
import MoT.Item15
import MoT.Anc12Def

/-!
# Skeleton of Section 16, second part: incidences, the sphere as quotient, uniqueness (rows 16.C4, 16.C5, 16.C7)

Text: `paper/parts/22-zip.tex`, lines 390 to 430 and 795 to 861. Report: `docs/reading/sections-14-16.md` C4, C5. Every theorem is a piece to be proved.
16.C5a, 16.C5b, 16.C7 are deterministic: no probability, no length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-- **16.C4, the incidences.** For almost every ray: the pieces of the slit plane are all components, their order is the same on both banks, the
contacts of adjacent lifts are the pinch pairs with their limits, and nonadjacent lifts meet only through those between them. For `W ≥ k/2`
there is one piece and no contact. No length is used.
Text: 22-zip 390 to 430, 787 to 815 ("The ordered contact set is closed with dense complementary intervals").
Suppliers: 8.S1 (`coneCut_eq`; `Sk08.n8_S1b`: every component is a piece), `S08C.contact_pairs` with `ae_ln`, `S08D.components_gaps` (proved),
`S13C0.determined`, library `n29_2`, `N29_5FinCell`. To do: pass from the clock of `PlaneRay` to the clock of `Curve.run` (a homeomorphism of the
time lines), and `chain` from the order of the line and its translates. -/
theorem n16_C4 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d → SlitGeometry (q.2 0) d := by
  sorry

/-- **16.C5a, beads shrink** (general form, for the sample, for a competitor, and for 34.x). Let `p` be a continuous path on the sphere, `G m` conformal
maps of the half-plane onto different components of its complement, continuous up to the boundary, such that the bank `s` of `G m` runs in
the part of the path over an interval `J s m`, disjoint for different `m`. Then only finitely many images have diameter above `ε`.
Text: 22-zip 800 to 811. Proof: the two arcs of a bead share their ends, so their union shrinks; it contains the boundary of the domain; the
connected complement of a small ball about it is in at most one of the domains. -/
theorem n16_C5a {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {I : Set ℕ} {G : ℕ → SphereMap}
    (hG : ∀ m ∈ I, ContinuousOn (G m) (closure half))
    (hc : ∀ m ∈ I, ∃ U, IsComp (p '' unitInterval)ᶜ U ∧ IsUniformization (G m) half U)
    (hi : ∀ m ∈ I, ∀ m' ∈ I, G m '' half = G m' '' half → m = m') {J : Side → ℕ → Set ℝ}
    (hJ : ∀ s, ∀ m ∈ I, J s m ⊆ unitInterval ∧ (J s m).OrdConnected) (hd : ∀ s, I.PairwiseDisjoint (J s))
    (hl : ∀ s, ∀ m ∈ I, ∀ x : ℝ, 0 < x → ∃ t ∈ J s m, G m (realPt (s.sign * x)) = p t) {ε : ℝ} (hε : 0 < ε) :
    {m | m ∈ I ∧ ε < sDiam (G m '' half)}.Finite := by
  sorry

/-- **16.C5b, the sphere is the quotient of the chain** (universal property). Let `p` be a continuous path and `G m` continuous maps of the closed
half-plane whose banks run along `p` at the times of the bank points, with images which shrink. Then there is a continuous map `Φ` of the
sphere with `Φ ∘ c = p` and `Φ ∘ F m = G m`. (So a function on the sphere is continuous as soon as it is so on the compactified chain, and the
fibres are those of `fibres` in `Sk16Fib.lean`.)
Text: 22-zip 795 to 815. Proof: `p` agrees at pinch pairs, hence at their limits, hence on fibres (`fibres`); continuity along a sequence of
different beads by the shrinking of both families (`n16_C5a` for the sample); in one bead by compactness of the closed half-plane. -/
theorem n16_C5b {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) (hg : SlitGeometry (q.2 0) d) {p : ℝ → Sph} {G : ℕ → SphereMap}
    (hp : ContinuousOn p unitInterval) (hG : ∀ m, (d.out m).isSome → ContinuousOn (G m) (closure half))
    (hl : ∀ s m x, (d.out m).isSome → 0 < x → G m (realPt (s.sign * x)) = p ((d.piece m).u s x))
    (hs : ∀ ε > 0, {m | (d.out m).isSome ∧ ε < sDiam (G m '' half)}.Finite) :
    ∃ Φ : SphereMap, Continuous Φ ∧ (∀ u ∈ unitInterval, Φ ((q.2 0).run u) = p u) ∧
      ∀ m, (d.out m).isSome → EqOn (Φ ∘ (d.piece m).F) (G m) (closure half) := by
  sorry

/-- **16.C7, uniqueness with a competing continuous curve.** A competitor (`ConeCompetitor`: continuous path from `0` to `∞`, conformal maps of the
input disks onto distinct components, both banks landing at a dense set of times) is the sample up to `z ↦ a z`, if the ray is locally
removable off `0`. Text: 22-zip 817 to 861.
Proof: the maps extend (`S05M7.exists_extension_path`, proved), land everywhere by density, shrink (`n16_C5a`); `n16_C5b` gives a
continuous `Φ`, injective and holomorphic off the ray; `hr` (`S12R4.ray_removable`, proved) and `LocRem.whole` make it a Moebius map, first read
in a chart where it is finite; it fixes `0` and `∞`. -/
theorem n16_C7 {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (hd : IsSlitCut γ q d) (hg : SlitGeometry (q.2 0) d)
    (hr : LocRem {0}ᶜ (q.2 0).finiteTrace) {p : ℝ → Sph} {G : ℕ → SphereMap} (hC : ConeCompetitor d p G) :
    ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p u = atInfinity (mulChart a) ((q.2 0).run u)) ∧
      ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half := by
  sorry

end MoT.Sk16
